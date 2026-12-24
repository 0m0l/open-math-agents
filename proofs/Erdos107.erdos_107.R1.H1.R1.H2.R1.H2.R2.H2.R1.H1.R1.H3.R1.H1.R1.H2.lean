import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step h1h3_r1h1_r1h2.
-/

namespace OMA.E107H1R1H3R1H1R1H2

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
  g 6 7 8 = false ∧ g 7 8 9 = false ∧ g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = true ∧ g 9 10 11 = false ∧ g 7 8 10 = false ∧ g 4 5 6 = false ∧ g 2 3 4 = true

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
(n (l 0x825848c16bcde81d84957d9b8c005af7806bdef005b7bd3a594845c99151736250048dbc69bcde4a4d91c6bcdef81d848d17362467af2b69ebacd0daf7be6eb9ad1a6f7be0631248ed91e6afbcde4e9a522176245865891d5c6b78818c4963b648a9b6e6b1273645 0x5af353c6b4856de62a6febcd05af7bd07361208db7bd8fabde67af6b067cdef86588dd8eabcd4a4d92001236b6bef73a6fbade19ef37a196245048daf467bdef04db7be3b647a8ed95ea096125004da6d1736451a6b37a3b6579571a9e29fbade01af37a196235 0x4e55d200126be6befb34236bef57269e15c6b9a975a6b26f9bde0da6b361b6247979af353b574a97daf79071645464995c69cdef0048db93c6a4841c8c50126def00db7bd4b578a0ef37be2963571a6b7be1762350daf378136bde0049af66ebacd8ed92265e69ad 0x4148c525c679b06f37bc016cde09af7be1b62358ed96295c6b790049aac01bdef575ade20961359759e6c01bcde4615c90236bde82d848e0761240049a6c1236ab529a5626ed9ac02f37be2b63798658920136bcd01b37bc1236bc08ef7bc03bdef41c4c919fbcde 0x26f37bd1926379ba6f359fbecd86d95e4169ade41c5890036bde81d84d413bdef67f7ab12a694852de6280126ef9759ef001256b4a8e51d1936274e9a51e9febcd4ede52816cdef048da6d2935484f269215c9b780048da57e9bad0db37bd1726350e6f7be3d657b 0x495bd7e9b8d04da6f823bcde04ef37a1b6237005afbc0123ef048daf93c6b5857669f026bcde575adf00136bd0048db40136de04d5eae1b63799799ef5193647575ae312936579bef3793a57488658d5c1236de8f9a6b69fbcde04db3780136ef0049af00136be 0x9bf6f380126de08daf360931248658d1c269ade4f669212837454f1ed281369bf41cd8523d65ab4e9a5625d67ab19e2af55c6b7a0da6b78069bde9bf9f34012bef8acd5e8013bde048dafc01239b4144c912a3948424d048369def00ef3792a364882584de096127 0x5a6f813579b8ad95e4169acd09a6b36096157571ee2a2b657a4a4dd223c657b9badf340123ab4a9a55e1b32464a9a560123def56da5e90912454648d1d3c6b479799e6d7e9d8c01a6b363d69ac01a6b7a3b658982d8494016bdf575a9f01236ef0048efd4a6957) (l 0x4b0ed5d29364545c8d165d678b0048f7c1236df9bae6b17e9c8d5b66df009bdef004af340169bc865895c069bcd8f1966e5f6cde5f6f268136bce82c48d80136ab0d26b34369bde5b6f268169bcd460dc915d9b8c0048efa3cb69a468995e1b62458f592ae5f69be 0x26b37bd3d6a584a5195e0b3126864c9183479bd9bb5ef18fbdce4a8d91e9fdbce00daf362b35790491ead2a59489bee6b009bcde04e6b7819bdef67f7af17ebd9a86d8dea3f6bde048ef78016bce04db3bd7ebcad0048ef15e9b8d0049afe1b23699bedf7a0b3124 0x8f6da6812369d8f59e6d7fbdce464991d2a37489bb5e326d97ab864c958013bef8f2d269061324979a6f401256e9759e713b594a8f2d1e55dab7c08e6b799fbdce8f191e4169bde8f195e4236cde4f16d291857234acda2a1b62398ad8d640136bf8ad962a5f679b 0x4da755d69ab46499213c6b578f5966d1925470d26af4239abd0da6fbd1935475fa6f361b63494f26d225e69bc8f591e61b63599ba5f34039acd5f66eb23d648c066f37839bcde5726e2a3e6bcd4f5ed2a0b61398f99ef51927485faf6b0236bce57a7235073412 0x8f651590736240491e6e5e679d97da6f59fcead67f36b95d9a788f592282369ef86588e15d7c8a4acdd2826cdef9799eb53d9a4c575e6321b635786d95ea1c657b005b3be3c647b46495213c6a5804dafbc236bcf4f5ad623db9ac82cc51a07614586cc9a5192357 0x5f6ae322b348a04da6f02369be8f19e6c013bcd4609d1401236c5766e28026bde8ad8d5c126bde5ff7ab20b613757a763067bcef41c98513d6b4c4e9a55d5d7b8c4f1e9215d6a78824c4982369bd4f269612c6b579bb66f03459bd4a8d5200236bd824c51834569d 0x4244c9119352404daf7e5d678c4655c925e67bc049b3bc36bcef00dafbd193648464d91607623508da6fd3d6a48575aa3119462700f37bc013def0048ef469bcef8b595ec679abd52d66280236de0da6f38349ade00e6b796d9a7c469a4921932475fefb3402bcde 0x4a4dd155d6b9a1ab37bc02369b8f6d1e93c6948004af7839adef004b7bd1a364704da6f51923450049b7e39645700495b53a59474248c514c9a788f656ad5d9bac0e6b3797fbcde575b1e65e6acd9bee778019bde8b2ce6829bcde09a737a19635887188dd085712) (l 0x4e6f83479bc579ae358facde4ed66295d9b7c872cd5d1a25484f169200169de4f5e9326ec9ad86e48d829bdef8ae4da91b26578f59ef10835124208c523c64890049b38036cde460d4921d627b009b7be0b61274acd9294d798c4a55d200136bc5ff3ab63ebacd 0x86d89254d9a8c424d8492b458a4acda265f67be048efbe5f67bc005af3c036cef048db390736154f5e5323f67be4acde257fabde00da6fc02bdef8b6ce6a6fb9ad0d337be1b3469864d15c0169bd8ea515e0932468f65aac039abd0da6f7c369bcd8acd1e52b468a 0x81d89156e9b8d0d1e6f812469b82d856412458a9759eb001579b09a6f78169def63efb361db23682e449a1cb69a8f2d66812369e8f59eac239acd08da6f0012bdf8b2cda63d648b4ee252a3f6cde831848c026bcd4b1ed2a1c637b9799f362b637a4a4dd612b378a 0x8fada755d9a8c4f5ad226eb9cd4b1a95e3f679b575aeb001246b8acd1a619325782448d93c5b484eda55c01269d00da6f52c9a489bf5f3a5d69ab579b5e16cab78468e49d6f9dbc08e77bd5cab78004ef7c0124690048e793c6b9a8fda6f90623140d2f379193624 0x8f99e6e0b6135576ae323dc4790dab37a6eb8cd01a6fbe096235832da6a3d659a8f2d1ea8f9cde4f5a5202bcdef004a77a5d69bc4f1e52a3d657c8f596f10726458b18e6d0834124204c90126bcd4b5ed28126cde531ad6107162397d9ef52b478a4f565315d697c 0x8daad2a39578b6da723db49a82cc91812bdef008f7bc12369f049a6f4367abd4b26d5d3c9b580d5e6f519264563eaf3929354704915b56e9d7800495a4039def0d15af55e6d8c04e6af63a9456464d49c3579cd4b51aac369bcf00da77a3e96ab82e44d95e9bad 0xd1ef360961244f56d295d7b8a52d5e263c649b571ee692b574a531ee294c578a009b3793c574a87189ee1c62358b58ded1923480d1ef7a2b648a4ad5e291935285faf274236cef63a6f340236be04daf3d09134582c84d95d698c008dafc0169bf82c48e53c7948 0xd5e6f03478cd4695c923cb4780d5e6fa5f69de97da6f12b594a86d89641235ab9bee73a6fe9bd04e6b359fbdac5faae357ead8c8ae4dea6fe9ac82d84a401269f8bada751a29578b70da62eb6ad004a7be1cb36904da77908361201a737a09623709a6f360c6137) (l 0x8f591ec1239bd05a6af63d69ab9b6e6ac12356d8e591e10a4512824d1596e9dbc0d16af53c6b450d1aaf43456ab0d15e241239df8ea51622934565316e293d6c478258d5c23cdef00b37bc36adef00da7bc01239f00da6fa3e657b57aae352c4b9a0d1e7363b947a 0x535ee325f67de4b565322c357b048f3bc0236bc00daf391927588ad96255d6b9c4f1a95d3c5748575adea3fbade4b531e60c31240d2f7be0b314986cd1e52c6a484a9195c136abd468991c347abd4b0ee692a69475b26de22934570e6f3bc0129bd858c9142579bd 0x66b7801cdef872c8d8269bef8b2da68012bce8b2cda801379b575eeb12b794a8f5962e0c61278b595f036bcdf8258d211823458b19e6e2b63894ad1a252b37484ed5d2508152386d89295dbc8a4204914123bcd5ff36ba2c637b048db352d9a4882d8d5c357bde 0x5ff7af29fdbde539eeb54c5b788658d215ead8c01a77bd3d6c4801a6f3e09612801a6f3a3d6579095ef795c798a09a6f3c69bcdf09a6f3a6fb8de05a6f7d7e9dac9be6af81239ef5b66e315ead7c9ba6b361d63ab0066f361b937a4f5e130019acd9bfa6f23d67ac 0x4f1ade80236df0d15b7c0136df19e2b3402356d464d09e39645804e77bd5e6d7c5ba75f001239d9be6af52a49588e5115834569e579b6f12c369a8fda77a3dc69a004e7bc1269bc00da6f00236ef41cd4483479ce0da73be19325853669e0013bcf4615cd17e9dbc 0x875891e2b358a00daf7d1935488ad922519452805af3bd071245048dead5d7a8c00daf3d5fabde86c8da93c5948468e51e3db6ac82c8da63db69c8f6d66a3db478575b1e1092415864d1622d36ab4184c94019def8b4d5ed2a394504da77e2d639b4f26d5d5f9bce 0x86e4daa2e96ad46ca4d82369de5362970169bce8f99e763c648b82584e20b62398b18de62d659b5326e292c7b5a4ad19657ecd9a4f66d291b25498b8def52b36494ad5d2519372886d8d68013cde4b572260c612557a6f343457de4b55e323e657d5355e314d7bac 0x86a491c12457a469a4d00169ef46964d13c5b789799e3519253701a6f7e5e679c00ef3be2b647905a6f3e5f69ce1a6b3bd6ebdac5faf63016acde09a73bd5e9d7c86e4d5e1cb379469a4de6f9789872ce6a2d63ab8f596b001269e4f66962293458424591426acde) (l 0x4a915e15fbdce04915a6396456864d1596e9d8c8f6516d3d6b474b4da6a0cb1368b0d5e55d6b79468d51c01369f9bf9ef001369e82e48da3b957a8fa5ab62b33698fae6b55e7bad8f9966e0b313642054916dab7c53669f03479de82e45aa1c657904922ac3579de 0x4b5ad5c3459bc8748eac1239de579b6b12cab488fb66b22d93ab4688d153cab484588d141357bd04d6af53b69450d1a6f53c7b45048def51a29378a58d626fd79b08de6f53a794800496742359bd52965e0069abd09a6af63965789bf66f92936785bf79e0129abd 0x8f991f61b6347464dc960b615786d895e1d657b08daf7e2eb59d8fad6755e6a8d8b18d6e5f67ce8f995f25f6bce8f99ef0346cef4b0e9e12d794c049af3e2964584b5ad613d6b454f5ad5d2d3b574f5ad6a0b13694a9255e2db36a4b1a5221b325663eb739094512 0x4f26d2a3d649b57af66a2d379b8758ded5f9bde8f596252c5b4a8b995f4026cef8b18e2d1b274846c9d254d7b5a8ff9b352b36574ad1d692d7b5a04d5ef01237bc8b1966d19362846cd4a52b37498f996f61c327b97daf352d5b898b195ee3f67de82d88dd2d478c 0x5fa72b41358ab0049b361b257957a71f4169bef8b2cd5d7eabcdaffb3795d9b7804de77813579d57af6321b96788b596ad6f9ebd46899221a93578b591e8139abf9bede353d9b5853669721c236b86ccda53d5b484ed65221c627986d89e63c658b4f625326fcbde 0x4e7791a35289ba63360b91238b8d5ee3febcd00e6afa09614582d8d651735240da73792d694804d1eac139bcd82c45a61b627a04de6f93d6c57979a7361b658a97dab781246ab04da7bd3d5c4801a6b391a26374b16e2a0b65794ad66296ebc8d9bee6b97ebc8d 0x4244c9e2964780da6af63fd6bc00915b4359abd57a6e300239de8ea59e00245699b65e2d2d49ab0d277be6d978c469189d6ebd8c0e6af7d2a39780d15a7e3b9456008e6f41239ab9b65e2a2935780e6af7a2b64595fa6eb13c6b790d26afd8f9bde4b5e93001239a 0x4f5a9155fadce8f6d5e26fdcde9bb62f4679bde469249e3cb4580d15e6d0a13450d15ab56ead7c048eaf50a124546918943457ad4188c562d346908daaf609145604a77bc0169df97d9e751a29478ff6f392a39584e9a51401235604de6f63d645b8ed916a6fd9ab) (l 0x9bf9e694d7b8a4b669310935124f66d214d9b8c8b8d5f53d7b454f5ed621b659a19eb3bc123bdf4b0e9623eb6ad8fedaba3ec69d8acd224123bcf8b8d5f00123ce01af3bd5e7c9d8fd9f392947580d15e6a3f67bc19e6bbc1269bf00915ae1db37a004926e6ed78d 0x4f5f1623c65898718e261c635719ef37e3b745a8b596f21d625b8ff5b793c8b4a05af37c06bcdf82d84a21b62894acd914678bcf8b996f62e67bd41c984d1b37494f62d2a2c347b4ad1e254c5b9a004db395d7c9a57ab2361b6389874c9ec357bcd8f591f13d7c4a 0x8b98e6c0129be832c49a2cb37941c4d1426adef099e3361b269a872cdaa3cb57a8f2d5e53c69588ad8da62d96ac4ede5152c468b8718e2c346cde67ef6b93b795a048de6d5d8bac4b4f1611b37288f9a6f52d3b584b0ed612c794a009af392b795a53625712b7958 0x8ae4d5c12356c048ef3813579c049afbc26bcef5befab4159bde055e7793d574c8b591666fe7bd63eaf357eac8d08de77a2cb59a05a73792d6c574244d1d5d79ab579ae762b635a575e6b22d63794f569301239bea7fab366f9ade8ae5158257acd4f66d322e69ad 0x870c9ae09312742450963eb69a4f5a91c013bce0da6b3d19452742458481346ab8f2d1a20b139a04e6f7a1cb37a8f652ad4b795a871962d4d6b78539f6b21d6379428548d4d79ab86a49221b3579066b378167ade531ade107152346964921a624704d166c139abe 0x5356eb12b398a468d4912d469a832c8d92d39ab428d4492d36ab4a8dd152d3b5a00e6afe3dc579864c9223d678c86cc9e51a36288f652303469de049a7793c9b6a8fe5afa1b926a8acd1e92d6a4841849143457be0d9eb78349bef5baae352c3b5a8f99eb43579ce 0x99eaf62d369b818c5160632458a4d9e00369df529e5603457bd059eaf52a59478a595e00139bd1a6af7d5e9b7c57eaf380134564a919e00129df8b656ae2a957886491581235698ea51e00139df4a925e26f9bce4f26d156f9dce048e7352a36788f991ee0b6345 0x4b4e9e22db6ac095e6ae0b245682c515a2db6789beeb3a2db59a41d1449192658465195e0b31278ff6f7a0b36780d15ead7c9b8a41c509517462586cc9643459ab00a77be0921364648d592a69450066af54cab584a8d9150613458bb5ab11a36458e9915d1a2945) (l 0x4b4ee695e7d9c4acde692b479a8f99af52b3647575ee713c7b4857af6b11934288fb5a70346bdf0d5ef3d4e7c9d871891e3e647c8fdaf3a3e65bc8f991714d6b5741cd8954d795c4b1a9612c6b584f1e9151a6923531a5621db26a8f6d5ea2db37a4b52dea2b346a 0x46c98d608612446c9924237bde46c9d652c469b86d962538574546d1ca61c629b4b66d291b36294f1ed6a3e659d57672295c7b8904def7a1c625b4acd52a1c628b4b62d2a2c65898b195e8012cef9bb1e693c5b895f6f2253d5b894f56d253d5c494f572243458cd 0x4b37be1b339a4b51a2d9fbeac42058923d69bc4ace5223d679c8b19e280126cf9bf1e2a6c778a8b18e252d7c584b4f1662c63578758a6d2c9b4a8edda695ebd8a8b58e2e2d635b4b51a6c137bcd8b596262d37bc8b59e722d347b531ed690716254acd9e60b6138 0x4b569323e95ad8f656b16e9bad8758d693d6a4c4f5e9222c636b099e27e1d65ab08e6f362a93788aa515e1a93788b5a6b11a27484689d162d67ab41c8d163d658c86491621924578aa59e22dc69a09af37e0c123b04daafa3d657a04da7350923454648d613b6958 0x579adf15dab78876ce693b798a095e77a0c65791a337bc069cef0d15b3a6eb78a5baf1f4169cef048de701579bc004b3782579bc08d5eae6fd9ae8b6da681579bd4f165295d798a8b996753c5b47979a3341359be0966af8123589099f37909154786495e23d6489 0x46518961b326a4188d152c3b789bae6ac023bef46495e15e9a8d00ef37e0931258acd164369ace005b37e3db4688ee51e0016abd04d1e6e1a63474f1662a1b6348059eb353d59ab04d16ac1249ab832c5a53c6b5a53a6eb63b647886d8d154e9b8d4f669f12d6b78 0x8ef7e2b649a424905d0912470d167798f9ecd04a6af96e9b7d8fa6f360b936a8b2cde81269be0d5eb7a0b3129531ade92a69785befb34039bef979a6b00135ab4b0ede801456e8a991e219647882d88d51a3925864c914359ade872ca6919245753669614c6b57 0x8258d1402356e579b2763eb6cd0048ded19362586989163d649a428d8492b465a4b4edea0cb1398f651680139bf9be737802369f9be5f7a0c23699bf1f7a2c369b4b4f15d4cab7882ccda63d96bc019e3343678ad00491e52a465800daaf52d795c4691ca22e36ad) (l 0x966af63d64568658d166ed9ab569a5e12b369a4a4d5e003456d04d15b5293478468951e3a9578469149c1345694a959e20932565bef7383456cd8f2515869abde04915ba3ed69a531e5695d6c9b4f1a91e3e645b57eb37a3cb45a0d1673616323557efb350a3412 0x9b6de2919233626af7be1d32ab874d2ad0a14254288d161d92ab8fb5ab22d3456874c9a4357abd0d15e761d236908d6af66ed7ac8e9916002369d8764d6c2369df04915be061235529a5e16c9a7886a49163f679d049a77c067abd4e9e5166fd9ce46498d401456d 0x9bee6ae061123066b7be2a9357876d9e20b2139876cd5e9fbacd4b4e95d2d6a7800491ee3b54564b5a9613d6a5c876ca681267898f6d16a3db4584f2691e2db5784b52e6801259b9bb5ef63cb4598ee515d6d9b780d162ac34569b8f2d15e6db7ac0d1a6ad294658 0x8f991752d458c04d5f7a395458424548e1b634a535ee714e7d9c5faf6714d5b9a539ee752d3a580d5e6ac2357bc8f195e8126bce5255de23db59c8f196695ebcad57f3ab54d7958535ad615e7b9d009afbe6eb78c049e6ad5eabcd57a6a313cab45575aa713d6b5c 0x874d1ee3974585faf22825bdef8b4d5f12c7b584b0ee252c3b479ae1e690b36898ff9af50716124acd5255d7b894b0de6e3ec6bd0d6f37a1b625a9bb1ef61b623846cd9252d5b4a8ad91623b67895ff7a692c5b378708ded4d7b894f1e9623f67bd4b5ed61192745 0x4ace1293d7c8b4204d163c6458420dc4a0b63794b625321d638b4a4d9612b39580d66f353b79584f5f1693d8b4c8b1962e6fd78a4f5e5293d7c594f5f2252d7c59048db3e0c623786189166c879a4b4de6d5fcdae4b1162a1d628b4b22d2a4b75898fb5af1193748 0x5be7a321b935a8ae4d6a2ed6bc86a4d613d694c0a6b3782379be8aa5160267ade4f5e9721b939a8b6e6b16ebc9a4a0d914136acd9be5e34267abe86499e10513128770da53d6c584f5b1ea1db69a5bb35e034589f424515e1b247a8bb5a721d236b86c966a1d658b 0x8ed52256ebc788b195e4678cdf4ae2529091647424592012579b048e6f01579ce04d67341578ab575a1f17ecd8a86c8de8269def4f1691e5e678b049e77a2e69ab095eb7a1cb27909a6b38157cde4248d1d4c78560966b791a2347424588e2e65ad8ba56b61b925a))
(n (l 0x535ea314d785c4f9f6b21d62370491e754d5a9c97da37a0b31695356e30347ade471a4d21cb24504d5efa1cb23504d15e50916789bfab352c5b78019eb78012579571a5e812bcde468a5215c69784f569215e6bad4f5ee293b578a00496ad2b5937095e734257bcd 0x4926f94c9b58468dd214c9b780d66f78013cef4b1ade14c6a784b0e95c02356b8fad6353d68470d2f3be6fb78a46499e14c6b5a04d15b01379cd5baf66813cdef00d16295eab8c0099e25091325575a6b10a1324005a7360c12368770d5e1c669a86d89213d57ab 0x41c90551a2658535a9723fe9bd8a8d9e22e379d0048f78039bde468e4a0039ace8b8daf402369e468e52034acde8ee522a1a92584b1611e2a936882c8e68239bef8f65ab12b3957049a7be0b913782cc9a61cb26a9badeb11a6925864d9e107461282cd1a54c9b56 0x8fb66f02369cd8b4e6b00123798fe6f7a29645753269622d35798b0cda62c6369830c49a1b24794ad5a2a0cb3698f2d1a60cb6788f59aad4b6957535ade8126bdf86cc9251a36275b66eb21dc269535b15e0c314600492294d798b4ea2522091136864d1e067abde 0x4a8d1e23fb6de0055eae0611354b55d313d598a4f56e2801356da7eeb394b895a9ba5e311a37258b6cd655d69788f6d2300135794b519e401256c8b0cdae2dc3798308dad3d6c7800515bd2b36594288c51092614579f6b11a3527832ce6a4d66ab8fe5aae3fb69a 0x8f9a6f25e67ac57ef37a6fc79b57a72b517562457db9e25db9ac535aeb16f9ecd00d15b803456f57ebb363eb45a9b65ef15e9dac0d5e73d3b695a460d19d3d5b47469a4a13b5947575aa2e3e945b5b6ae314c5a78424d9155e9d789b6e6f17fbcad46cd9223fb6ce 0x15a6af412379d4f1ad64159abd82589162d39ab5be76323d945c008e77e6e9abd0d19e243456894ad19620c61354b4e62e3e69cd4b0e62e6fe9cd4f16e2823579c424d890369aef4b1e5699fbcae19e27362c6479008f37a0611244f1a55d3d5c474ad651d3d6c59 0x4d5bc01356e004d5ac013569004a6ac0124565fe6f356dab788249158029abd8f659e11a264542890562d34ab04deaf4126abd874d1a63a647808deaf429bcef0e6b3bc678cef4eda51c19bcef8f6e6ae6edabd0d1a77c3479df9bf5e762d69ab048d6753c6b78) (l 0x4d9e241359ab04d5e241349ab04d15bc13456e04d15ac1269ab04966ac12478904915b012456b04915a812356f048d5b812356b01a6afc069abe019e6ac0678ab00da6ac03678900d15ac034569009a6ac0239ab008d5bc0169ab0059e2401456b00515a40139ab 0xd162b034589b0d15f383457cd0d15ef034579c0d15bbc3456de0d15afc3456be0d15af034569a09a6afc269abe099e6ac2678ab095e2ac239abf08e6af82379ab08de2ac2369ab08d9e242359ab05a6afc169abe059e6ac1678cd059e2ac1379ab04de2ac1369ab 0x19e2b78678abf19e2af86789de19e27386789bf19e26f86789bd19e26f039abef0da6afc369abe0d9e6ac3678cd0d9e2ac3578ab0d26af83479ab0d1e2b03478ab0d1b7bc346bef0d1af78346bce0d1af34346ade0d1a7bc3469bf0d1a6f83469bc0d16b343458ad 0x4f1a9153a69784ad1a692a35784a519e12945784a0d15d283447468e5e11936784588cd469abef19eb7bc67acde19e77bc679cef19e7378679bef19e6f7c679bcf19e6f38679bcd19e6b78679ace19e6b34679abf19e6af8678def19e3378678bde19e2f38678bcd 0x86cd26a1b345686cca6a1b245686c8e6a1a967886595e219637885d8d160b967882d9a6a0b345681d8d1606214581884d60612456bef3798f9ade63a6b357ebd8a5f6f2297d9c8a5f66e296fbe785bef5e16ebd785b6f1e16d9a7852d5e693d7c454f5b1153cab58 0x8ed9e6a3b678a8ed9a6a3b659a8ed926a3b64598ed91623b64578ed915a2cb6788ae59e22b679a8ad9e2a2b669a8ad966a2b639a8acde6a2b378a8acda6a2b36788acd66a2b349a8acd15a2b339a8a995e22963788a4d1e21cb67886d9a6a1b639a86d8a6a1b369a 0x9ae9e6a6ba78a9ae5e6a6b978a9adde6a6b778a97da6ae5e69ab9759e2a5d678996d9e6a5b678a92d9e2a3f69ab8f9a6ae3db6788f6d1723db4598f6d15e3db4568f591723d645a8f591663d64578f2d9e23cb4568f1916e3c64598f1915e3b96788ee516a3b7459 0x9bf5eba6fb79a9be5eae6ed79c9bb5e6a6ed78a9bb1eb66ec79d9bb1e366ec78a9badeb66eb79d9bade6a6eb78d9ba5eb66e97ab9ba5e366e978b9b71e6e6dc79a9b71e2a6dc7899b6de726db79a9b6de326db7899b65eb26cb79a9b2de2a6cb7899b25e2a6c779a) (l 0x8e6fd2c3a48099e6fe0a9678026b7bc029acd876cdaa3b4456535a9623ba4568edd15a2db57a9bedf352c35484f5a95d5e6d9c0d1737c01246d4b0d2292d4b698f7115a2b34578b6d1594d9b564f66d593d7b56535ad593d6b569bfa6ae6fe7ad9bf9eb26fe78a 0x8748dee0c657b5315e692c7a580049ead2b569a4f5ed215fdeac9fae6b53d9b454f56e695d7b9a055e6ad3c6b4992d9e695d6a798ed526a2c357a5bf39e52d6b48004dead092648579f2366fb7ce9bedeb54c7958579ae30346bcf57daf78236abf019f7bd2c5748 0x57af5f01235bd4b4ee252c574a8acd6252c578a86cca253d574a535f228357cde4b0ed653d794846c94e0347bce86cde692c369b4b15e6c357bce4e55d161652354ad5e681357ce8718e6d2b358a4ad16693c7b584f22d152d574a8b191ed4a895881844954d5c9a 0x9bf5ef11b26398b59ef22d658b8b99e763c6789871895d2d3c894b0da260c63578f591622c67890d15f3e0c615787196240137bc19e6b7e1c62384f631161d639b4b51e6c347def8edd1611947288b4d66c237bcd8f2de691836254f62d163c648a8fdaf342357bd 0x4f2ad5e3a657885889151837254ee25151b36784f5ed666b878a420d9166c978b9b1de2e1b628a4b629321b638a4b0ee293a89454b4ee293d7b5a19e2f7e6fd9bc8ed9a292b59484b5e5293d9b5a46d5d210826144a9e5162b638a5f66a313a79584a9e5200127bd 0x8bb59e21923568ad99e0267acd00da2ac01bcdf82c849a2d67ac87648da1db39c4b0e5222e67ad04da2ad6fac788bad9e02678ad099e2b16f9e780d15a721b22364b0d9221b336a86d8daa1b249a08e6f7d1923468bb1a7412bcdf8bb66f10d26128f2d5e2193578 0x9a6f7c12359b0566afa1a657805a6b381235798b9a6b22cb3594f6691e2cb57804df37a1b23798b995ec135abf08de3352c6a4782c466a1a95788b65af0129bef8a8d15d5e7b8d9be5efa2d65ac04a6f362d96ab824849a6ebabd86a5158019abf46c8e6a1b235a 0x825449e0b659a82c449a1d93ab00a6f360b967a019e2b609212500495e93d8a4c42498dd3d5c8a4f1ee292d5b8a8718d6e2cb57a4b16d221b248a8ae55e98faecd469a4d63a74588e951622e657c8718d656ebd7c4f1a51e2db59c0566f7c1359de04d66f62d659c) (l 0x8f596294d695c04da7390a3469424915d4e9dac8758d241678ad42491e21db35805ab7bd08346786e495e1cb25746da4d14d79bc8ee5a691c6b34539ef3509347886d95e21cb3588244d593d9b7c86c8d593d5b7c41c4c480157894f169e12d5b784f269e12c5a78 0x4de6f21c336b8f6d1e55d9c7886ccd5a3db46a04e6b7c136ace8f6d9f21db368872cda0139bef424d09e061345424589d09452742458961cb34500926ac367acd86a4d1413457c4a1155e3b65784245891081367469a4e20cb23504d1e741357cd5b671e26ed79b 0x5ba6e313c9a570d66fbd2c3a47829848e3e6acd01ab3795c9b7a4f16dea3e658b85cc9166ebbcd08de738359abe4f565212c6b48091e2ad0923174648de11946785baf2b402bcef464d5e10936678718de63c678a8304da61c6369579af360c136b8770dae1db379 0x8ef7909451746515e12d694c424509e3e958b4b129611a39240d1a738019abe8b2cda20921468ae4e682369ce049a73a0b91354b1ad68357abe8b8da6e0b226a8a98d5e2e39ad0d9eaf8367ace5326d5d2c4b7a824d9e14c9a565326da0346ace5326d692c4b68 0x468dca26fe78c08e6b38029bde4f59d321b927a86cc9e83678bd4b59d321b348a4f1e1152d6a5c468d520129bde00dab79073514468d920236ade8f6522c01678a4f19d14239bde535e97034589d5355e2a3fe9bc8b4deb26da78c46918a12d9a5c424495c124579 0x8ef352c69578f6d5e60c336b8f71a6e2c369a870d15a3fcbde0048f3c39cdef8fef37a0cb1230d1a7340369cd0d1e6fc1269cd4a91d614d6b5a874c9ad2c59485366d5d2c9a5886cd1a8367def4acd9e0346acd872c9a63dc4578f2d1aa3d678a8f996b55d798b 0x82d8e682358ab832c8e53d9c580d6f7be0cb67908de6f20621234f5aa713d6b9a08de7351a374508dab353d9c480d1e2f4129acd4b52da22b93588b6cda034579f8a98de13c9a458f291583acdef4a559e2294456009aaf60b913a8fb52316e9c780d9e26d2d6b5a 0x8fa51aa3f96de46915e10a36789799ead7e9c8a4ede5220b1136004db3c0136cd004d5b11a342741cd9163ba69a08d5e754fcd564f5ed315e7b8c9beef7a2d64798b4d1e60964574a965e23b646a4a9e5613d5b784f66de21db2594f5a9e13d69784b2ad1e1d62ab) (l 0x491b95fabcd4b0ede401246f8fad1580345ab19eaf7d4d59ab875a6ac359def575e6f14b697a57f7af15e69cd8fd9e795e79ad86e48d55d69bc4695ca25f679e539e6b55e69ad4e965154dab8c4ed65151a572346964a00159de535662e1a6235468d5e23c946a 0x5bf39e23e65ac8f996723db47c9bf6338136cdf0d15e794e79564f16d254e7c560d1a2ac0679bf008de6c0679be53566314d5a784acd9a94d5b9c4f26d1c02359b9bee7355f6ebd4f26d58345ade0d5a6ac346abe8ee51a839acdf468d9e11a34785be6eb13d9c45 0x87188ed2c467b535b1e401246c9bb1e6d2b498a008db3d2b39478f99f352b57485fa76297fcd8a9bf5e712d368b4b0da2e3c658a67efab412359c464d95c0123cd874d15a2c348a8ff9a6a3d66bc19e2b396ebc9d531ade40124ab006f3be3f69bd8fda6f11b368a 0 0 0 0 0) z z z)
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x79ac578d369d235989bccdef9bde569a69de7acd036948ad6bde069b2367235823792459348978cd24789acd48ac13577bcdacde6acd579b1235457969bd169b012469bc2357136b3579369a3578458c48cd36bc36ab2457abde69ac9bcd2369236b01341369245812360136bcde578c8abd36bd6bcd8acd0123478c369b4578 0x16b469b236a69bf9ade367b124616bc2479278c3bcd269b79bd3479145759bc369c1459458d26bc36be47ac6abf25797abd1245015689cd1579237b013558ab79ad5bcd379b457a136769ad2348579a478d57ad5abd137936de58cd6adeabcd0126245abdef57ac69be125614588cde6abd89bd9abd468d58ac79bc1247bcef 0x45696abe8acf26bd5acd458a59ad78bc48ab36ce7ade126b139b359b589a69ab79de578e357c2378125857cd69cd036b2578459a39ab57bc678c23562456469d039b469a6bef0146578b36cd1257abef4589579d01458abc34780125239b123758ad1478235b16bd36ef123b13598ace348a7abe8ade1239016904584acd357b 0x356b145656ad257a246939de256a67ab346936df578a567c39ad9bce236c345aacdf169c124837891278249a358946bd2789125957de0236246b59bd79ab59ab3459269a12340234489a569d568c236d479b56cd56ac7ace169d169a56bc26ab47ad67bc248aacef127937bc0245257b259b6bdf68de357a678b359a379a3457 0x6cde1267157839bc58bc26deabdf46bc6bcf36bfadef239a569b456d035b137b57bd89ad78ad5abc57894abc346b3458568d8bde246713563679167913450247bcdf234756ce1249369e247a457c9cde1269137a79cd04570167069c489b589b289a278b24891358457b4abd57ab59ac23bd6bce67bd579c59cd567d78bd478a 0x389b279a168c89ae068b134926ce679d56bd789d689d679c567b456c14679abc78ac78ab789b67ac678d4789456b3569346c3468156a78ce8cef239d29ab19ab679b56792679067923456abc279b067b356f39be129a689f026c248c8bcd3bef2569012767ad16ab0256237a9bef269c1689479a145a58de237c57ae267b7bce 0x349b147949bd258a345c37bd356d569c36ac0269abce89ac89ab7abc789c68ab679a468a467b36893678356e2567234c234a134603560359025768cd67cd7bde478f156b349a58ce5abe5ade9bcf347a1bcd458f456a379d149a689b12bc036c245c0139689e013b459b23490246146945cd167b68ac047879ae135a2678129d 0x5ace346a456e456f457d45ad045a139d6cef478b578f39bf49ac345b789f589c39bd36ad467934ab369f79ce23bc36cf39ac9abe347b28ac48bc13bd1567368b029b3bce39ef4568259d0147136c467c135b389a235a238937ac26be378a0129127a012b9bdf45ac567a268b267a58bd48ae01280178068926897bcf59de16cd) (l 0x489c06bc02486adf 0 0 0 0 0 0 0) z z z z z z)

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

private def initPktList : List Nat := [0x3456, 0x6789, 0x678a]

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
(n (l 0x9b 0x6f 0xb641393344ae3cb600f 0x46058216c672ba 0xb059738d 0x191608a71a62ec21941 0xb643606546a16447171 0xd5c18db19828819a63) (l 0x704b045383404c6cdb728c 0x38258229d490070120d0130b5 0x1608a71a62d10036e 0xb04538d30c0801b7941 0x582e08538d3 0xb04d08ca19d175318a50b0dbd130a1 0x1608a719c2d1318db4028d463226 0xe09608a7) (l 0x58229867145 0xdd61c0610c87c4b745f 0x5721b0470090ca16402971 0x2c128e98c628090caa560845f4468d1b8035 0xe09609470c80241ac5e 0x160a361948e82d94404e3753100f 0x298662b914837c128dd0060d462971 0xe0960947) (l 0x1c12c18be024d98de 0x2c146c51a2f80904c194679b5 0x2c11be09c93865 0x1608a604e48c928a419e314a00b4 0x2c104e4f14900f 0xe0960c5f 0xb0511293366020679b5 0xe0960a93) (l 0xa68bca48f8b88 0x1608a68bc49c8480c11e0b92436e 0x582a4804827046e26308cf3f64580110f 0x1c12c1 0x1c1460 0xed26a3301d08b 0x3825705ccc08ed26a548aa0660d4520d099d8202c8cf8a617a19413002 0x6806) (l 0x8806 0x880c 0x1801d 0x64067 0x7808 0x9808 0x980e 0x1201f) (l 0x19013 0x1901f 0x20039 0x65069 0xcb13d 0x13021 0x2d059 0x4207d) (l 0x42083 0x82103 0xe61cb 0x1a021 0x21035 0x1d027 0x21027 0x2103b))
(n (l 0x2c83a 0x30842 0x6606b 0xcc13f 0x3185a 0x3285a 0x32862 0x46884) (l 0x47884 0x4788c 0x628bc 0x638c4 0x4b884 0x4c884 0x678bc 0x688bc) (l 0x688ce 0xb895e 0xb9970 0xef9cc 0x678c4 0x698ce 0xba970 0x181afe) (l 0x4b06d 0x6706d 0x6d0cf 0x67097 0xcd141 0x698c6 0x698d0 0xba972) (l 0xbf173 0x99119 0x6e0a5 0x750dd 0x990a5 0x99125 0x998ea 0xa18ea) (l 0x10e9ae 0xf81ef 0xff1fd 0x141281 0x6f0a7 0x760a7 0x760df 0x930a7) (l 0x9a0a7 0x9a127 0x9a8ec 0xa2934 0xcf145 0xd8145 0x10f9b0 0x119a1e) (l 0xc8982 0xff9f0 0x1009f0 0x141a74 0x142a74 0xa4946 0xd19a0 0x1109f0))
(n (l 0xd9990 0xd0147 0xd9147 0xd91a1 0x11aa20 0xd1992 0xd29a2 0x108a00) (l 0xdb992 0xdb9b4 0x111a00 0x112a00 0x153a84 0x154a84 0xd1149 0xda149) (l 0x11ba22 0xdb1a5 0x112213 0x154297 0x1552a9 0x1129b6 0x11c9b6 0x11ca24) (l 0x11da26 0x11da26 0x15faaa 0x160aaa 0x160abe 0x16b2c1 0x16c2d7 0x1ba373) (l 0x1c00a 0x1d00c 0x1d00e 0xf803a 0x11c190 0x1691fe 0x1c3282 0x2410803) (l 0x9c0180f 0xc5793f 0x34c0281f 0x14ba81f 0x140fb03 0x140fbb9 0x14a08b3 0x34c1280b) (l 0x2c12975 0x3482b 0x51c158cb 0x1c10bb9 0x1ca08b5 0x51c168cd 0x69811 0xba811) (l 0x36831 0xc467947 0xdb867 0xa4867 0xb04da867 0xb0464947 0xd7464947 0x32609947))
(n (l 0x2469821 0x24ba821 0x99c04821 0x2410b03 0x2410bb9 0x245a941 0x9c6980f 0x9c8d80f) (l 0x9c07975 0x9c079e3 0x99c1380f 0x9c07b03 0x9c07bb9 0x3c52859 0x30c0d945 0xbca38cd) (l 0x69813 0xba813 0x133813 0x181813 0x1dc813 0x2f4a1813 0x29c0f863 0x314a281f) (l 0x36833 0xcc67947 0x6dc51851 0x5246d851 0xb04a08b3 0xdb869 0x80569869 0xa4869) (l 0xb04a38cb 0xd74a38cb 0x104ca38cb 0x314a2821 0x36835 0xd467947 0x6dc51853 0x524298db) (l 0xb04a08b5 0xd74a08b5 0x104ca08b5 0x6dc308a7 0xdb86b 0xa486b 0xb0466947 0xd7466947) (l 0x33609947 0xa38d3 0xd08d3 0x1498d3 0x1978d3 0x1f28d3 0xd991b 0x11a975) (l 0x15c975 0x1aa975 0x205975 0x1679e3 0x1c1a67 0x229b03 0x53865 0x1946f9a3))
(n (l 0x1946fa11 0x1946fa95 0x194939b5 0x60432a37 0x60432abb 0x195689ef 0x195b69ef 0x3b4d288f) (l 0x4d4db88f 0x4d51288f 0x4d55488f 0xa28c7 0x31d5f99f 0xb04d890f 0xb5c87a1f 0xa38d1) (l 0x68468a3b 0xafcd08d1 0x685ad8d1 0x1044d08d1 0x3462cb2f 0xb04d9919 0x46552b8b 0x5cd6ca35) (l 0x5cdbaa35 0xae5c6973 0x5ce2eb55 0x1185c1a65 0x16cdb8a5 0x16d128a5 0x16ca48dd 0x2f5ae943) (l 0x6dc318a7 0xdb86d 0x1b500ad3 0xa486d 0xb04da86d 0xb0467947 0xd7467947 0x33e09947) (l 0x1174a0b5d 0x11d9a5 0x15f9a5 0x1ad9a5 0x2089a5 0x1b8a13 0x1c4a97 0x1609b7) (l 0x1ae9b7 0x2099b7 0x16ba25 0x1c5aa9 0x64d6ca39 0x64dbaa39 0xe34c9abd 0x805c7ad3) (l 0x118542b87 0x160949 0x1ae949 0x209949 0xb5d13949 0xdcd13949 0xe2d55949 0xb651d9a3))
(n (l 0xdd51d9a3 0x10ad1d9a3 0xe355f9a3 0x110d5f9a3 0x1175ad9a3 0xb5508b8f 0x117db8a11 0x1185c4a95) (l 0xb5d11b8f 0x1185c5aa7 0xb05c6947 0xb0621947 0x1174a3b5d 0xb0630b8d 0xc811804 0x200f834) (l 0xd004025 0xe00d861 0xc86709f 0x2c8a009f 0x29442059 0x29c42061 0x508bc 0x80620a1) (l 0xd0670a1 0x98630a1 0x3401d0a1 0x80860a1 0xd08b0a1 0x2d0a00a1 0x98870a1 0xe88c0a1) (l 0x5085d0a1 0xd0b813f 0xe8b913f 0x5186710f 0x518670a3 0x5206d10f 0x459101d7 0x8d0b81d7) (l 0x668eba3a 0x214fd9ac 0x7f4469ac 0x96cef2ce 0x96d681ea 0x510630a5 0x340a30a5 0x190a1980) (l 0x34853946 0x29d009b0 0x804a3226 0x68100a3a 0x1009b2 0xa1555146 0xa155f1a0 0xa156c234) (l 0xe2149321 0xe3190ab8 0x1109ebab8 0xf5e2e354 0x8e9129a2 0xaa55f1a2 0xaa56a210 0xaa56c236))
(n (l 0xd15c62ba 0xb4dc7b46 0x1185c3bfc 0x1185c5c2a 0x1c1082a 0x9c0682a 0x140f82c 0x940582c) (l 0xc01280b 0xc01380d 0x19832811 0x54811975 0x51c6496a 0x64c33994 0xc81380f 0x19434013) (l 0x34c128ae 0x34c128b2 0x32863813 0x28c65051 0x29c6505f 0x3493c 0x50459950 0x94ba950) (l 0x5505793f 0x55012975 0x550a18b9 0x550a38cb 0x5b05793f 0x5b0a08b3 0x51cb60cb 0x80434a2a) (l 0x34c5a027 0x2d052859 0x358b4 0x28c66053 0x3302c8a5 0x29c66061 0x29c8a061 0x29c3093e) (l 0x558a08b5 0x55813975 0x5585d943 0x55861945 0x64c35956 0x558a38cd 0x558db8a1 0x558a48d9) (l 0x5b8a08b5 0x30cb7145 0x5b8a38cd 0x6dc5096e 0x524b70d9 0x64c35998 0x80435a2c 0x1946f8ce) (l 0x3b4478ce 0x16c670a5 0x29c67063 0x19493916 0x4d447916 0x8d940 0x19493940 0x4d447940))
(n (l 0x16ca00a5 0x50053863 0x36940 0xba970 0x60432970 0x63c47970 0x5c0cf8c7 0x5c0879b1) (l 0x5c05e943 0x5c062945 0x5c0a38cf 0x6dcb80a3 0x5c0a48db 0x5f0cf8c7 0xba99a 0x6043299a) (l 0x6c4cd10f 0x64c3699a 0x194ef1ef 0x31cef20d 0x5a4ef233 0xf1a2e 0x195171ef 0x7f447a2e) (l 0x31d1720d 0x80436a2e 0x19531273 0x31d31291 0x43d312a3 0xadd31169 0xb35311d7 0xb0531141) (l 0x133ab2 0x19539ab2 0x31d48ab2 0xb34ebab2 0xa1436ab2 0x505aeafe 0x50609bb4 0x6dcb90a5) (l 0x6dcba0a7 0x5d06f949 0x29d33297 0x29d332a9 0xb0533145 0xd7581145 0x104ca2bb8 0xdb982) (l 0xa4982 0xdb9a0 0xa49a0 0xdb9b2 0xa49b2 0x89ca49f0 0x112a0e 0x109a34) (l 0x112a34 0x89d1a149 0x154a92 0x64d492bd 0xa4900ad3 0xb04daa92 0xa496ba23 0x14bab8)))
open T8 in private def ml1 : T8 := (n
(n (l 0x154ab8 0xae100ad3 0xae155949 0xae16aa11 0xae16ba23 0xb04a3ab8 0x14bace 0x154ace) (l 0xaaca4ace 0xafcd1ace 0xcb8c9b59 0xcb942b87 0x6d5aeb2e 0xcb9c5aa7 0xd5142b87 0xd51a3949) (l 0xd514ab89 0xd5153b8b 0x1a2b6a 0xa15c3b6a 0xa55c4b6a 0xa9dc5b6a 0x1a2b82 0xe0900b6f) (l 0xe09a3949 0xe09b8a11 0xe09b9a23 0x6d609be4 0x1028a4bfd 0x10e22db43 0x1fdc52 0x88e29429) (l 0xa9e20c52 0x51e29413 0x38271a6cd42a67 0x38271aa15330a755689801ab2 0x230a8514f0296cb8f 0xe09c691a50a64d330a7 0x1b00486b 0x8c2e355c1b350ae18532d72ea51d59002) (l 0x8c2e355c1b314cb5cbaa260060d467064 0x11a71c0d40d085502a9110114 0x230b8d5702996b97571c684a32a50d850001864 0x1c138d366a156b975 0x46171aae08d0a65aeac8361a128c4940138a 0x1185c6ad70d8684a0125006a94679fb05c2141a857 0x1185c6ab850ab5cba2b23425189238a 0x704e34d9a855aeac8d0946) (l 0x8c2ac804b8b0063f030a73 0x14744c09c41009768328a2413 0x230ab84ea2991114744c338138034208301a884 0x230ab83669d4532d7086348a38ce04e00d6920e 0x8c2e341197128231c19ab1 0xe09c69b350ab5c360d228e33807003 0x2308650d8ae1c72103662394097443c52552002 0x7041946738d71c840d9a8511ca050f147) (l 0x1c106519ce3507ad5 0xc24d4fe0668166dc17803 0x298471495aee395c0650c6e350f461066ac9c3002 0x5703b615a3a0065c413235 0xae16a38e 0x292ae032c61 0x1b0768dc0c200807832 0x1495701951a002))
(n (l 0x1490060d54a009 0x1491d71811a01a19cb48fe8cc6aa020619fa 0x292ae032a3406ad54429fb 0x2923b413008 0x5255c065 0x1b552ce2e208643028d56c02752b17c0497006a0c441063 0x52ce2d1aad852b17c049240420ac07a36 0xae073b8d424318bac6041a2802d38e) (l 0xa4ab8 0xa4ad78c20d508971 0x5247580828a3100d081 0xa48ed1b80082c88f 0xa48eb0041640d832 0x5256b8dc71800807832 0xa4ad71b918404971 0x293184b800f286aaca2b8d) (l 0xd9184b80020b26bd31b83 0x14921c88807a10 0x14921c03d11065 0x1495ae02462132 0x22619443807944 0xa4ad771c37230802 0x1491d631004883 0x292b5d6a8dc8c0b4c62009) (l 0x292b5dc70dc 0xa48dd 0xa4ad7 0x5249397001203c158ba55117d4b460 0xa49815571842eb8f 0x524c08da0c4e31c7003 0xa48358c2025a1a63 0x14918808630b88556e3c2f002) (l 0xa4927 0x3a863026 0x1498c0008100ea 0xeb2e03391d08f 0x526300020405c0c02d9 0x5263017004c4d551944 0x526300020405c0c006504c4089a833 0x526300202e0b60b60c52640cd1d935) (l 0x15f0022e03396c032 0x2be1d65c06708f 0xb80c603c03ca12aa 0x1498c000810170 0x52630002 0x1498c08dc04981 0xa4c605b08dc04970 0x1498c0b611b809) (l 0x5263013233e8ec3181a6d62e40304d 0x1498c0b611b864 0x5346036e2146d01a712238b736a 0x1498c0b611b99c 0x2931816c2376d62389aaa9 0x526302d8 0x52630035 0xa4c60) (l 0x14930218d55b8f 0xa49810c60cdc6347 0x524c0834 0xa498168e40c30063 0x524c080e 0x1493024ccb4063 0x2309814ccb3c2fa37 0xa4981))
(n (l 0x14971c03c130c711e5b06d170 0x5256ca3601e0a845971 0x292e391b00f 0xd0a3a71823c63970 0x292e391b16d 0x16c2d414c2697d 0x6643a8d80717c 0x525c7236) (l 0x14971c98c070ea 0xa4b8e4c63ac40064 0x292b653185201c3ac3288e 0x292e38be80e 0x14971c5f4b8803 0x525c717d 0x292e387500f 0xcc03829904) (l 0x525c70ea 0x525c7024 0x292e3801a63 0xa4b8e 0x29231955826 0xa480f 0xa48eb 0xa4808) (l 0x52431935 0x149 0xdbb8a0a68d4019052dcbf0458de52ce3cfead9 0x34214d6b00320a98045881300b64c7a3b 0x4d03188c 0x2e04d031905010b651d16e 0x908d8 0x928dc) (l 0x6e143 0x92143 0x6f127 0x6f145 0x93145 0x113223 0x1552a7 0x260d8) (l 0x280da 0x6e056 0x6f05e 0x290da 0x2c0dc 0x6f060 0x1130d8 0x1550d8) (l 0x6f062 0x1130da 0x1550da 0x6f064 0x1130dc 0x1550dc 0x1a30dc 0x6f226) (l 0x6f2aa 0x6f346 0x20c6c133 0x6d10f 0x214998da 0x4d4468da 0x37047935 0x805552d3))
(n (l 0x17026818d1d064 0x5b25be30225 0xb81340c6414042d9 0x29b8f41eaa46dc61 0xd400dc790e0cab3c2b9dd 0x1b720ae28c5460 0xb81340c6414040c8 0x1a15ac8edc6ad9) (l 0x5c09a0630128e15488e 0x2e06ddc518e5b28ec1338d 0xd08091bcdd4298db 0x2e04d1c79af1da09d679df 0x5c09a063 0x298d08df10a99807ad94703100ba3b 0x2e04d007b8e 0x20a719e50412803) (l 0x200c01c0583185e 0x200c01c18c2f8a7 0x17c17064524a2910ad7 0x1a8cf8c26d96ba23 0x3544f184b896f57c891b8ab9 0x2145300305c0d4198640ae34867b8e5a4501529a1 0xae4db382 0x1a83340233d699b6) (l 0x6a0cd008d219ee3d6cc61 0x2342f80305c0d41986411ca15009831a433dc79b6 0x1a83350a804690cf71e5c51d461 0x82144685f14c00c1702c06a190690cf 0x862345300304e0cc4702350a804608cd1a4338b7ad728eb55c6c61 0x318351beb651d225 0x4310a18c468a600609c1a8331be64c4702350ac85008c119a3486738e 0xcd71eb64a3c61) (l 0x10a18c4680306a0cc3208e50a15c669b319ce3d6935c36a5be302d9 0x21401835066a14668ce8c0e351a971 0x2d728233d00835 0x20a636c33d134122aee355f461 0x200a0be2980186511e75dc71b6 0x10050630be2980186521e23cebb8e 0x299c79b628233dc5835 0x40760582f8a601023dc79b6) (l 0xe3cd09340660d4b88cf 0x105300204e20dc71b611c33c1a461 0x488336cb5c199478c2e34cda27 0x18a0a80494706b18411aa571a8985a171 0x17a18c468c521a298150091066d96b8db11c33819c61 0x152d719c51c11865 0x665c55f227642891b8b8c 0x318a600409dc706c3426cc198cf) (l 0xc6234db970 0x3188d18a2981500904e16441b8e36e0cc6708e 0x11a29804b8f36c33c47035 0x208d14c0081388371e6d86788e 0x1209c9a88f 0xb62340488371e89099ad96ea36d5408e19c684a3865 0x8d012e3d6c88e06aa14fec61 0x2346282a012e3d6c88e06651c1a82350a885c5971) (l 0x100908d18a2981500204e20dc79b6 0xa601209c41b8f36e5c4198cf 0x200c01c0580f02a 0x10a17c5302b0666d9c70cf0060d4129a1 0x678084446ccdaac1 0x14c6d867803010094d00652df18511140 0x17c018cd8c26055cb8d 0x28429cd21a0ccdb38e19c00c04065))
(n (l 0x383188d0be0cc362d719c51c4700306a19142a0116a0be30b8d 0x202b36ce386714701220c29065 0x411a31415b8e5aa2380488306a08e30a8154ae35132d2 0x100600e02c078db38e 0x18cd04a194dab5d 0x469a4448b646db8f550338a388e04a0201a865 0x11a17d6cb8f28e238018351bea14fec61 0x410a18c4685f056b65c78ce28e2382b8030c808d42ad271689ca2171) (l 0x200c01c0580f1b6 0x100500e0c62342f8a60661b0db8cf 0xd43380196f5ae094a3865 0x200c01c18c4685f0566dc01b8e 0xd85c46700904eb5ca3865 0xccb885919c20dc7834 0x40180380b01e 0x40140480f9b619e00c0d38e14c17c3088e) (l 0x2526a00c1388f 0x16c8b514e6811a201 0x28e683336c33c0183571c29c8d0a415e7bcb802e 0xa10a07cdb0cf0340d410b8e14e468521ef2e80bc15c61 0x208503e6d86780371e2982f9a1 0x4281f36c33c0183571e2982f9a08c05c5c4a01 0x8504a6d80181a19ae3e3038b2805c0fe99432c1a828865 0xcc6780204ee38531a1) (l 0x10a0ccdb0cf00409c41b8e14c1341aa01 0x36c024470a63400d5f20633f9049c6c61 0x10a7340f9b619e0081388371c29826835 0x16c0f9b601272dc70a7340a49973e40402d4868ab 0x10a6d86780971e29846035 0x208503e6d86780204e20dc78a6 0x100500e02c07cdb0cf 0x508539a0ccdb0ce71c00c040210a618c289fb) (l 0x68430a018c237d69b8d 0xa10a7340f9b619ce380180803414e3006a144ae428863 0x8503e6d8670275ae298048350c7184fdab8 0x214999a10120846096c 0x8528ee396bad501280410ab8 0x82140f9b619c09dc70a60be02441a01 0x8526615cd0ad714e06810c6150aae53338d 0x36c29d00ad3) (l 0x10a07cdb0a428e15dc70a70060200d201 0x28e29c0181a5a3185c685f 0x1cd04a6d8a3803042b4461acb712e2cf7975 0x8539a4cca3803042b444090b186b2dc5c433de6c55caab 0x10ab6404c613f6ae410b8d 0x4281f36c51dc70a701220e30a01 0x165ae155330c0 0x7c75862106b4555020) (l 0x1cd03e3aca386201272c41acb5a2e25c5b54 0xf93328e18841ad1716e355c820 0x80280701603e6d82cb8e 0x10db0db19c51dc78a600608430c61 0xf94704237c35063 0x51dc78030c260493ad16ab1162982f 0x8503e6d8a3b8f0be00c108618c037d4298124e7c5692d1 0x51c2f80371637cb7aab) (l 0x16c4281f36c339c78a60be00c1a8210c31811a2d7 0x1b651d1d0030a6e2c288de 0x10a8916c94700718113a85166aa9080cd 0x14771f185080de 0x4293328e02410c13 0x4281f36c339c78a601236426c61 0x7c6714771e45831ad7 0x1335b2dd46d8ce28ee3c048837161456b065))
(n (l 0x402407cdb0ce04ee3c53002106e2d4a020 0x36c51dad8cb 0x6d85214771e29d6bc61 0x5b2469c78a75ae89861a01 0x6d8521b371e29d00c61 0x2d88504a89099ad928e15c5380301006810a27403181c5975 0x7d122d91d6290a3b8f14e18841a27403181c5820 0x40180380b1b6) (l 0x208503e1a8d091a0ae33dc7003 0x401c07c351a123415c67b8e 0x104281f5801a8d08cf0bee3d10803 0x100701603e6dc2b8cf 0xb60cd601a13f4dcd00a938c2afc6e8cd 0x10a7340f9b70060681094685230d69ab9596e35c4863 0x66b0001a125aa5c5ebb738c283ca88cd 0x335806d4d98ce71c17c018350c21456ba012e22d46fbd70c421511226) (l 0xf9b75b200c1086104e51db9ad344f02db78c38c2aa4b8063 0x20a07cdbad900602030a258c2874992a9172d1c61863 0x342b642fad644b1846fb8d 0x38e264d0e222d0 0x68404aab06a4ca30971 0x1f36eb641382f44e7e9b9ad318b184b81353fa805548de 0xf9b719cb645300904e0bd5583544e4c8fd3735a618c62c61 0xe681f36e339c70a601209ce582f5aeaac1aa27264288a2063) (l 0x36eaad698df402ee230b8b 0x6842fad31be80630b8d 0x8285b066b00d0ad90be024a32273f4dcc28ad30c480533461 0xe681f36e339c70a601209ce582f5ae18c990de 0x8285b10a7340f9b719ce385305f01209ce588305eb5ca3c61 0x1f36eb640490344a6bc28863 0x82ad90be0250ea352642886f8217185f5a39a3 0x414d0ad90126bc10a3b) (l 0x16c4281f3262906911a0ae339c70a704e7be051552a2aa16aa2600630e30b8d 0x1600a423429ca3ab88147c5b9b8c 0x40180380b38e 0x3e6dc6738f14c00c0d0215ae518fd063 0x250666ddc780306a0855593246b185680de 0x7c351a10060846f863 0x10a07cdb8a600606810aab26489461c6005e5c09a88e46e844d1ad85a836940aa8 0xd08030c24c817aa7476604f7aa8) (l 0x20a16c4281f36e339c78a60be00c0d0350421856b146 0x20a16c4281f36e339c78a60be00c0d0350421856b132 0x4281f6b81a86738f14c00c1a85128e36cb8a35 0x16c428ce71e2982f8030a6145139471b65b4b79574688e954460 0xce71e298018610a289ca38db2de8d23082f 0x4c91aaab4745b5b82a8 0x1050b6214d0b8f0be024992258c0e355597060437d42853 0x219050b6214341a171e2982f8090364c912c6071a5195583514414460821) (l 0x1f36ee3c04903264896302ab06a1446293550201d428de 0x20a16c429a171e17c0493244b181c68211be289429a3 0x1a141e8edb88cb 0x20a16c429b50d0685c78a60be024992258c0e34a3821 0x3e6ddc78a601209c8193244b180100de 0xccdbb8f01209c992258c2b40318de 0x1ae1b53422902f93246b1856c0641beee155aa8 0x1f36a1a0d08ce71e0256b863) (l 0x6b86842c8ce71e0bd6bc6050ab48b6932 0x16c4282514815dc78a728e5d40180803408539ad6 0xa4234e3c539476a9029682d7 0x803007016 0x16401aab4cc8d46fb8b8827896c01b770c08b71a3 0x860388285b10a05c1583336e164530035ace3ca346026414c312a8 0x214a3a858c0e2ca0354 0x6e3900a3510606ddc445))
(n (l 0x100600e36e29801ad6 0xa600689113b731beae63081b770999549a3 0xb00fd3730a68063082f770afc6d99f 0x73614c6059637d810da 0x19ac071c5c500c60 0xd6b9471b65bc28a27 0xf82b342894318df 0xf82b04e6dc530092064c96b063) (l 0x4142d885056684530095564c91286271f181c68da 0x15aab46a37cf10518c0e346d9a3 0x104281714c025559321be084b838f8c2b516c1a3 0xe682b36e02513a2485237c10a010a2e3969c60 0x2185b10a07c128a423415c539470c05d5c7808 0x8616c429cd03e09d601931483488d05714e180ba8ce2aa545c7003 0x8030071b7 0x866d85338f00668428a8524f114179ef106e1dada35) (l 0x36c51dad8c9 0x180282d8850560ccdb0a671e00c1a9470a214c31460 0x40180385338f 0x401803853008 0x19b8e19e8054a460 0x8030070a6 0x14ee3cc99ec5a7170f7b02 0x429b614ee3c0182128e64c301ec106b4cb7144) (l 0xdb0a771e290a3c61 0x200c01ce3c040ce 0x651d68c6105e7bc61b8b 0x1993314e00ca39936de7b0418818c20bcf7ac1 0x4cc0194710606ddc413 0x10cdb0a700651c520d940020e3081b 0x428080ae7ecb7226 0x100600e) (l 0x3cdb38f04e51d3f81314aa105e82b 0x40186d9c78a7 0x3cdb0a655051c2c88519cc0810c60 0xf03e09c318ca 0x79a428e8e82c8637160cc138ca 0x3cdb38f14c51c2c81f00e04c13b8b 0x40186d9c7947 0x24db38f14c21467821) (l 0x7603cdb38f14c5185988f 0xb65c797444e491c5862056688659a1 0x262f49238b056d6a2eaa1 0x3cdb38f14c5182c82700e04c0f8bd19c49230064 0x3cdb38f14c5182d85904e01c0986603e8045e8ce 0xb65c7a3606607d008cf71618c93064 0x8030db38f 0x1b628f1855c8cb) (l 0x79b671c29c138a509404cfdc60 0xf36ce38138a53f718555945 0x7b8e14c164a38858c233967b8b 0x36c7ed333028c0b4c6f8dc 0x1803c99935856e396b8a628c33e30027 0x16b94650a5d23092471a0acd08cb 0x3cc1ad714c164a300702607d42c6119c4903238d 0x10061b6) (l 0x1803cdb8a7 0x79b70b251c13933027115c582b 0x79b70b3180a382726604d1282b 0x79b70b3180a3bb860437d00b8e1444d42888385217c108ca 0x401829230147 0x6dc19c6028c2151a933 0x80323014604e18d128ce 0x79b70b31815582726604d1282b))
(n (l 0x803052460 0x3cdb8a60b3184a38275ae4cc0982b 0x6dc52461770191c7ad426417d1a8dc 0x10060a404e2156ca1d46ae30108ca 0x803052147 0x1e6dc520598c2aac139320be83d1ab8f 0x1b717b184ba1e277037d429330260ad6b0dc 0x200c) (l 0x436c29013c60 0xb646902b8c280465b8f 0x86d852027 0x2d904c51dc78a74022f419ad7 0x214719429832a26 0x34816ca3a3a7161946e833 0x1b6148099698a7 0xdb05b8c03794a8dd) (l 0x436c290a3c60 0x130a7036804a1226 0x86d852147 0xdb0a404c519c78a7 0x86d852460 0x46119e0ccdaac1 0xd24615663441c9a1 0x10db0a4) (l 0x10db147 0x86d9689413f8e2c21832 0x21b6 0x10a38a7 0x410ae3d6b2d9346d546e224 0x6dc130631bc215c6970 0x851c13460 0x16c6f4613470a9590dd) (l 0x10a3826 0x1e328922aa 0x21472e0e2d6b224 0x428e491c58dd 0x10a3b8f 0x2147 0x8e3d1a0cf2aae2d008df 0x447420c15b5b) (l 0x88d5c5971 0x104238b0b3115080ca 0x2460 0x4 0x13 0x17ae3ca38a771689d692d98568d11802a 0x4601a029d13ad24688c019030554dc8594242a85483000f 0x17ae3ca397114ee2d13ad25b233813832) (l 0x89d170dd172a10ba945 0x1180b88ed44e3383100e04eaa9170cc6e02e542175 0x4482f63038f28e5c453ad6 0x51c768645b233e2ead2142e1cba80f 0x8c0e3ca397114eb5cdb0cf 0x428eb71e51cb8ad719c80007ad2 0x71e51cd68ed0c8b5dae17511c80052b870b0024100cf 0x44821475c6071e51cb88a7) (l 0x8c0e3ca39ad14cb65c48cf55517569175 0x340530301be10c07803 0x46071e51cb88a65b2e2467aaa8bab4807064 0x1411be03832802 0x449181c79472e2298db0cf 0x1d651cb89a44748d1c586c11c16c078de 0x2163038f28e5c4532d97163385200e5a419155175 0x215c79b314ce24670a43e2191550352e89fd6bb54)))
open T8 in private def ml2 : T8 := (n
(n (l 0xeb19c03819002 0x2e2298670431bed5401c5d 0x36ca39713488e9c58ce11c16c13865 0x449181c794714c6dc078cf 0x1121338c0e3ca397114c6dc070cf 0x890429338c0e3ca3971 0x2e03391d00f14eb48a2032 0x22471e51cb81b6284e2c07ad3) (l 0x112085266e3ca397071603c53064 0x890429338c0e3ca380f 0x851d6e3cb80ce5b28e8070625a4aaa22832 0x19c508072aa194450620a5 0x21499c602e03391d00e14eb49550ca2d85a8b711460414119145 0x10a3ae301472e06d91d00e14eb4913234 0x17019c8e9c580e04e29d692ab198322298a5 0x890429338c0e3ca38a7) (l 0x8c0e3cb82d9474038530a455408d4282588a7bc638c51860ccda0c8 0x10b181c797036c299690df344a156b945 0x42c6028e5c0db0a65a4190d118124e31419a34 0x5d16cb8b55689e22945 0x10a4ccb82d20a0b5831a34 0xdb2e03383608e474298660632dd14c1aaff 0x429338c0891c7947 0x34d181ff70e3350000f0c066c5935a) (l 0xbd1da4d4320d34688c1692aa544e1d6b00f 0xbd0c834d1a2303feaa9c38a188a89807941 0x46071e34dc5a34460b495594201e18222941 0x51900aaa 0x1c78cf2e203d6c827 0x71e5185338b28403d6ca3446016cd08b05ac0c22e803 0x1c794619e2996938b28403c9aad94688c02d826520684a0c5d 0x11238f28c33cb88a671689ca100f5b2dd42d9a10d84984545d) (l 0x11238f28c33cb88a65a4e2ca100f36c16d481a1 0x11238f28c33cb88a671689ca100f36eb64012d6 0x6588b1710835a 0xa30cf01e68401b5b 0x33dc59b70cab6097860 0x38f19ee2d55ad934219001b4f01215c30c5d 0xe3c6797114ce2cd98435b2684320595ac00ca045d 0x1121338c0e3ca30cf2e2299009f1716038db1a1) (l 0x89099c6071e5186797114cb48071b6 0x10913328c038dbb7569f11404802 0x33cb8b8b5566851a831 0x224267181c794619e5c4531f17166cd13aab01c6dccd864 0x38f28c64d69ad73dc03c479b6 0xe3ca3171326b4d6b8653f87b8071b6 0x22410a4ce3038f 0x4605a6b2d68ad519e51d130a7) (l 0x1668341bee3621aaa0ba0e45d9d7 0x8c0b4d668cf28e37c531b6 0x16997106037c6eb8d57c29852201 0x99c605a6b5d65acd5a2b5467947 0x168b7314e34d0038b6de03d13941 0x4003449780f280460010b2 0x11c4605aeb4453a0065c3440801e25e03c132bf280168588a0 0xc19338c0b6569ad719e5185320101c191081b6) (l 0x6786c65e03832802 0x46028ca4c47935 0x892302d359a33ca32010c603801826 0x118166ad119e518c9a003f81742f88f0060eceb9b6 0x1941380f 0xdcc3280306850466825 0x22410a4ce300cf 0x21499b835a6b5c0180e1900d513809))
(n (l 0x22410a4ce30201 0x4242f63038e1ce098fe85a140e3419aaa 0x22417b181c70ce28e800010a725e0982d0a0 0x22410a4ce30002 0x3ad65ad128e00c313891060d42baaa 0xdc583555632050809 0x44821499c60 0x4491846780971e29d13947) (l 0x8c2805c79a0 0x892308cf402025c78a7 0x3ae308cf004e3cd08a628e4bc4700f 0x2242671846780271e68453147 0x461402e3c2d8a5 0x2308cf402009c78a628c4bc9a80f 0x89099c6119e8040138f 0x461402b6453a9257edd4b88b3) (l 0x230a01004b656b8a744e34c07971 0x1184c98021a65c08b032 0x999058c233d00993004b656b8a7 0x3ae308cf402009c72d75aa298a39b6 0x1120eb8c233d0080271c298a380f 0x4484ce308cf40200853147 0x89a8260ca88819140 0x1120bd8c233d0080271c298a300f36ce3413171) (l 0x46119e8040138e14c03d60864 0x33c012d928c4d560abf0ca0bc6f9a1 0x46119e008a31356eab0432826064a50d00d0 0x80793558216c190de 0x2308cf402009c72d714c518079356eab055f971 0x47118500b8e5aeaac418cd50a0bdc6917 0x201c1956086d 0x11208526633d00802) (l 0x2308cf00603dc78a60d8b2821947 0x19e00c079a114cb60218df 0x118467a0100603dc78a644e4bc9ab8d 0x892308cf40200c07b8f 0x2308cf40200c07ad95ae29cafb8d 0x6780301eb5c53147 0x8c233c0180f5ae29913aab284e355a1a1 0x1838c233d0099300603c292d95ae298a138d) (l 0xd982614ce31c52b8 0x44833d6aa277186855c831 0x890679b300603d6a8a628c89dc61a1 0x8c233c0180f0ca519608d0 0x11246119e80453b8f 0x19e804538275b31856bb8d 0x89082c6119e804070a7 0x118467a010060385322771e4d4a32d9) (l 0x46119e00c218a6342165c69465b0190c0809 0x2308cf00610c5338f3422902cb8d5745196c064 0x2308cf00610c5322771e29155ad459ce2032147 0x2671846780308629913b8f3422902cb8c36eaad1a864 0x22426718467a01006038532d6 0x46119e8056bb8f 0x2308cf23400c218a65aeb54b89ad0c6191c6947 0xcf00610c532d70c8e3159947) (l 0x11246119e7c401ad73421910838c57251830809 0x892308cf40200c070a65ae68432947 0x1124610060396c9a10ca51913aab71aae1111fd0340d0352b3 0x6cd6b9a10ca89dc62b8 0xe30da86d 0x1a10ca519c606d 0x46119e6cc0184314c1902cb8d33465093809 0x2308cf36600c218a65ae51913b750c816560809))
(n (l 0x22410a4cc67a01 0x230a000061956bb73076e34d0aa828c0d05a030 0x118467a000061956bb73076e34d0946 0x118467a0000617dc69b3336ae0a38df1b20247e285 0x2308cf006194c99fc3dcb5c2180e71a6801a227 0x200006195b983b19f185c61a1 0x84875c6119e8000186401cb5dc69a1 0x118467a00006b5c5aad2) (l 0x230b8d340ae1699fd 0x6780314e09dc6147 0x47118467a000061900738c 0x44833d0000314e03c300d2 0x538d340018160941 0x42518467a0000403d6b9a1 0x230ad71a60980db8f 0x1184d00d304c06d69b8d) (l 0x448214998cf 0x60c758db8c2338d080301cb5c32a0f572321c538d 0x890429330060396b865 0x671a10068040702771aaf91d0bb2e05a862834 0x854020396b86457ce38661702d4078a00a6 0x2f6308ce2348040706471a8991a034 0xa38df04a0183180b 0x36e308030c8e35131702d43202c8355285045a0a6) (l 0x448214998034020396bb8d 0x3380738c5720d0630a7 0x22410a4cc0180e0c8e316aa27284ae464034 0x2308030c83201a8250b2501baac170618c26009 0x8d2010c8e31b9ab8 0x21499c6119c00d6b38f5a423813865 0x8c200c21b8f1be080301711b8844d18a6 0x230b8f1be84542ad9) (l 0x4293344e8d06401f 0xce28e1901a9711483756c0a6 0x85267184a3a0144ee3cf7970 0x89099c6119c51c0180f0cab5c9f171 0x11846806c00603c2d8de71e3b46ea3559468cb8b8d 0x4610d800c0785b71e374efa95 0x11208526600c07865 0xbd8c2338a380340203c538ed5aee351d171) (l 0x1008a7507185c78a0 0x22410a4cc01a01 0xce4000386e834 0x44821499803 0x22410a4cd6b80e 0x448338a380201e5c5c60a6 0xa3ad7402e30322b8 0x22419c51c012d701e804b8b8c) (l 0x42ad94025c1c72b8 0xce5ae03cb801b574e0c59065 0x414078ca706b040f027 0x10519c0080791626a06dc1ac10a0078130a6 0xce0128006c832 0x11840788e14f02a09387 0x2248c2338a380201e800b8ab9 0x1e800470a6) (l 0x44821499ad7 0xce01e2980d832 0x2308ce71e80453834 0x89042933 0x44821500971 0x36edccfd2d94025c0199448c2afd54865 0x1b72e0b4d5d065 0x60c429b75ae7ea1487f4025c00703344e51230065))
(n (l 0x22436e0d5c68df11800d5f863 0x224264804b80358c0a586f88c5a6b2d5c803 0x22410a80407146 0x1b71065c007863 0x89042a01 0xdba00060d3c04803 0x112085 0x842e20388d2278c2519558a65aee39c69a1) (l 0x4217101c8056ca268c229d42b8d 0x2242e2039009b6 0x890b880e 0x2242e280630946 0x66cb50b3 0x3645e04d 0x48426904 0xcdc1a63) (l 0xba81f 0xfb03 0x5c419ab9 0x5c419b55 0x5c419a35 0x5c419c0b 0xf9e3 0x6cc8b833) (l 0xcd679df 0xcdb59df 0xce109df 0x4806 0xcd141df 0x1983181f 0xf816 0xfa67) (l 0xe25468b3 0x1982a 0x59c0f96a 0xce29aff 0xce1ca63 0x36c288c8 0x3140f8c8 0x68467833) (l 0x33d97833 0x33df2833 0x5c41994c 0x5c419952 0x1185bea47 0xdd4aaa2f 0xa08b3 0xf82a) (l 0x66dad8b3 0xfbb9 0xf82c 0xe3d649c3 0x2e08ed54132 0x4768916c82b712cbd118cb 0x476314db3890b6cbc53062 0x10889c538ce1943215cb835aee31608c6) (l 0x1b61a71856ba0059ab04a0002 0xdb06414e33c69c615ae80166ac1 0x22419e344082000b46cc8c003 0x36c8ec310a7 0x6d91d862 0x36c8ee3038f 0x1c5238319c09c6ea63 0x423890cc1954a827))
(n (l 0x6d91dc60 0x6d91d865 0xdb23b 0x8e96080f14c16cd0864 0x36cb0630802 0x474b04b4026 0xdb2c1 0x6d80785b1bc51c6ec60) (l 0x36c09913a7228f18419971 0xb64134616b45c0cf38f 0x210130a728e988b8ab882443cd8c61556dba202d7 0x6d8130ce14e0cd31171 0x6d8130a728e5c230b8f 0xdb00f04c998d08a728e988b8461 0x134452d3171b4afe 0x1b601e099c18ce) (l 0x1b601e33cd0b8f5a429863c60 0x890078cf400b5e309a1 0x1b601e0985ead613e28469c61 0x1b601e09867832 0x36c09a30a0028e33819ad2 0x1b67040cc1aa63 0x36c099c11b334280419835 0x6d81338228068500833) (l 0x6d807826 0x6d807b82 0x6d807a018c2840f638f 0x36c03ca3461 0x1b601e518b80ca88a7b1538dd 0x36c03ca317043a5b1190dc 0x1f101e0cddc0ca33e8d9c7c452e016cf60dd 0x1fb01eaf95d05b4025b0b82d3) (l 0xdb00f 0x36c1610f145 0xdb058 0x36c9996b945 0x36cae5c7226 0x6d97f2bf 0x36cae5c70dd 0xdb235) (l 0x1b6 0x2c1 0x35d 0x413 0x192 0x1b4 0x67 0x69) (l 0x6b 0x6d 0x182 0x1a0 0x1b2 0x99 0xd3 0x11b) (l 0x38d14cb5c9a92419c328079a2 0x46057289d6b9702d803cd1864 0x1c5aab7685ad6b0032e00d50f8653464d497809 0xe2cb800f4760cc65064 0xe2c07a243460ccb81724688c8a2065 0x1c580f448aacb60dc 0x4485c0131a333ce2819a3b 0x19cae1b92d7))
(n (l 0x2241a1184b8946 0x98420338c2ae11a155708e3d670a4 0x468e3ca3b8c 0x4c33953146 0x4480cc1345f 0x89019826 0x1120332e1179c5865 0x4480ccb845e716aaccfad6) (l 0x2242e0dcc6380f 0x22419cdcc018350c68e8931a2 0x4485c22f0c7 0x24b800f056191dc1a371aae96b926 0x210b837301e0ac323b860468dc6ad7 0x890b845e 0x890b8032 0x890b8034) (l 0x890b8373 0x890b8065 0x842e117c97864006ed0ef059550e3dc68c8 0x890b8003 0x842e00cc1392f01e77864c6171f115381a2 0x112170556e2dba9a3 0x4485c2309a3 0x112170) (l 0x4481945e8ce28e00e30ad7 0x448374ba06519c51c01c61 0x448374ba06519ee3ca338b88ad68b9b75 0x89230946 0x22419f1856b8a6 0x4485d467c61 0x224 0x2d7) (l 0x373 0x200 0x1f0 0x20e 0x234 0x175 0xa7 0xcf5a918032860) (l 0x33c21ad48c00391d803 0x19e519c7c60 0x68eb650fc44346e302c8d911e43d08a48 0x67946 0xcf 0x2aa 0x8677c019a21b82ed67ad8 0x171346aa16c08f) (l 0x7171 0x3810904 0x5aa07c82ad8 0x82b025b2598c5b8f 0x71321be8416a862 0x1c4c8750df 0x38990ea 0x72d855268801862) (l 0x38991355b037c12803 0x38992d946c37c019a3 0x38992d0 0xe 0x8 0x6 0x322d9 0x64))
(n (l 0x5a 0x62 0xdf 0x27 0xa5 0x145 0xc6 0x1de) (l 0x33 0x146 0x1b 0x59 0xdc 0xa 0x170 0x3) (l 0x2e 0x10a 0x1349a38e 0 0 0 0 0) z z z z z)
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
(n (l 0xd086cf410ed672f1d78c8e2db4444559aaf232289314b20882c93e2a1777363c440406a4882008d2b3e4348aa40cec82db7915875843759890f4542f0d596aca551905855b44b251558d0a195e1263d04ab3e3444f0de160031b5300033c3749a8dc2c84872ab9780a941222a10b5b58e91a0433275a1a8aa408085e16ae16a6 0x2ab86531eb3e0b5f0bbbf112288080d4a1e71a567c869154819d965b6f22b17f7a203ad9350ea086eb3121e8a85e1ab2d59490a20751905855b44b35438ac95a0072c82067c5ed858f68a088e44d22489ad9c7bf1d04430a6f2322820f2ad5a09924110c290676d12f23228a27f3e8486d152824488afeb18b20ab0680087e2a 0x5904097956ad541d6c9af250453150af0545b44445680b350b3fe121b504ab3e3288a8405765287521c8aa41943d150b3e067bb512309b8044f22ea1b569a2b179091643520210fa2ad22a83aed243421b179086b42d9c0ceece487a00825d30036593fdd915580931cb20882c2259114a2f8442ada2680049c5b1a1e4496342 0x41954352b61220945f1b568808869b50c9bd869b655798a205383cb411b1581045915c86959f270047e721a979a8080d08fff659798a205e5a08ae62b1b55604c9cad43429c1ed0231a132cbda67c8b9e703b0020caa1a95b09104a2fe8c0d362d10a794a1c50ea9c0118106550d4ad848820954dcac16ba065ed6401fe158e 0x7e372b697288910dc85c15eb485b2ae3049e234b12345e4889045b055b309a2232802091b115cad15e7a46122aad443426e169ab4579e88ac3ad91564a45d387e89aac1a00264872d090da2a52228245fd66c7f92ad448c26e0113c8ba86d158ad34cba0ca2a8ae5590684362885566c8aac1a01038712868724450a2f642cf8 0xce2f410da91c5be860d8dc8af42dbda42d9571824f79199511af41338adf4306c0ad1c31ee093512171326611529b6fb7923291d512a147c2398ff700768e2bc0156cda20be2bd29c16d1224455a46d13ff6ea08de08f28f78cd2bc88ca7696e28d811ac2dacc5162332af27b8b8ef25b6992c51708ce2c12349a20463045f00 0x62cfa18d2011dd13ab79232851f690c7a1b905586bb89923aa255e9a46d694e0b661715b444c9e3404c8a144e802d9cc1b90da99d4df0d4007480104316d22c1690f49234a4ac02db2c86e454a4c9cb1511ab81468768130d448584713a1b90b82bd7a2ae150fa049d144df2e04b12340b48895e4d216cab8c5cf88d332adb4 0x68d43184797258b3fa40b1411fa490c19cfe922c504714a431142f0d1a407ffaaa24455a06b6cd20c030b8a2e156cda20b47544a91b5a51985c5611ed70288d33a82399a2705942ff00500806594e008d0c23ca285c96677fac91e470a8bf5544886d430f8d6bd456726795c0ae25e8ab8543ea08787915485c78ab4407cb2d2) (l 0x454ab4195f28688207a2885bb99f4b105a055a36862da3a8200005902d34c37c1bd234be2615b66a17f206e56d208fe30be517a3e22328241861da3499a5897257e1a06df0d416866d105b442ad23699d4897db4823f85b98af559b0609b651a82bd7a2ae150fa049d144b13444449be162a2ef431a422756f24650106f811db 0x456af03a7142f0fe262581fe377c548037669060185c1ad847b33a85bf932f18806cc218f64eec62d939bdcf4a236add512a47544c8d2f82c2af94105f15ce400f7516d1072b13f8482b6048710c3cf447c04ebbd88fa1700502ad1c4b103e2c47708e288121c1c1195881e2e0d4336882e2648ea0cdbaab2085a04063480b7b 0x14686f811067d19f00feb21ccf900defd34377b1e9dc44087046a1be0de87c5f0465ccad620b40995931acaf56da2cd7c830971a591898000c898451085a05a40e3045c2459be4e88b11a848cc2c23186e7170ed104d05c19be47490b8ad4e83506a053a70865e0ad8ed2b26358483240be47c4c4b4386a052432b2635964be4 0x92059cb4407bd70e59f334c0a4860a0be9e18f85b18d68cb80430570400d0a1008f20c0c60cad3ad0023c0f9722003c22094710c6200305f032b1bd2c48d0111681306f4ec19e42d18e29c5918960cb9a807362e00a242806fc6b4c3dbe33898e1a848529c8f013312eb83429000804790606306569d68011e07cb91001e0947 0x80182ab8c1195c5e822627152091e30821000198b1048b37c67104030800234437f5d2e343679186f83e19e5a209a095c74ae915a8a9006f216cd73a0d42466165aa4895708b972c1716f98df10e1a88b9da41d02c92a0bc028193241142f0e2d4df0d47ccd38d12bc0ed0fe37c350cf24717d0b2d005edf19e47f0d45ecad85 0x64b3c049b05408894024b8b303000012ff650b934d8e60111285742dd4682cc0c0002abb89468b950e2b3c024feca9d04fecd0fcf038a0015d162044030d02d20093a5045116e85a1660cf9ac8b14e88c54d8171e6f84f6e1b7c8bdcfd85583d749d6124c5b20036616157ca272007ba8b6881d7c1a24802b98b14686815c4b4 0x348d0b9f5e009165584a313fff011a00611365d25491a8c5655b8009d067e4024e2124f8317360eb4490d8b1ae72007b70b6ce41669a8b00fc2ada20a6fc049f43a98e5fc8cd5f8485009b69123cf0d0e578027492205061858359f5071518a0517320b06b32ad104d1af690b97246a6c7a68e7e80f615604eb2d9055b44f694 0x78af4037c6882558a3051ccac5a04a77c869807037dcd868d7d44852509b092a092e2dd0cbf363da438a1c900c14b8f837ab9d06db8d8d2a0bff9a001e00063af1e9e158cdfb9d604eb2d97be8cac7c78c90a17085a4dc00da48255e9941b4410ba34d84950268f204a4eae8573ae689128d8d17ef22dd24cbdd5ee24957b6b5) (l 0xddd8bda5f82abbad470be051ba21bc7451b263d143bcf82ecc9f069481c4292556922b946a882c31784e6c04b36a08d5246a315956e0027418fe80523cc2f941a4d97039a02d553805d7acf413a0015e033f2043580b641c6e72007b709b3e2ead216801625c89d80de9be4681c8140a15d480a5d285d3873536398239e73025 0x172aee5801c0472af05aea35494af8d7dc38c265afe04c71fc0137f63e24326c187271590725f0a177640c25daed40cf83bb8bfcc2c02073941e78300df73d00d1072130c0966d105ba4dac5dbafe13438c2e0e481cdbbc097e40c25db505da92845b2f7d055b44d01360259b50680ac05b249560048d5e0cab09d04b734c804 0xe466a6e7ca92a57f1214137c9629b8033809b1786c4f12d94419af1e9fc0468942e0ed7448fbc028b7e9867e0234690136dc1a46e135c9324a573809a66a17c8bdc5eea780699c9bd4e394016da32a5048b8327fe21559003177ee7178a69d256aee48aa7811ca4a91c5b8009d7c2af0489ae0c31f3cbb5855925e133d10abbd 0xabc054a091067b38b70013a0ab049cb261758394007f6aa0c8a533516d12f351b209ce1d57ce8523aa09ce6995e68271a3651d232b103ef25f2a179e8182f2cd42f990d88a4d90651ed954572bf8610203c0bb94728d621e846f178ec4ebc5ca96235032bb9501caf00000c025e32ed2849508c001bf5d16c862d1a4134cd218 0x2ac0e1bc748279af25a905e9be85ce1a85f224855f878069a1c83adb2e8ac51e242801f95794bda5f835fe3b412acf8416a2ba348855641b115c80320dea9a857a281841d6404bc00eb611d493b02641dec277be65ce03ad84eb684bc534e92b41ced134892ac8362bd55e8913495a20cff7088528d3f9109071ff07b6915563 0x881eed1244562f8c13fc02ef3319f6018cbc7cd5f5a0f362f7c56a38bbf08aa8f55ecbee7d4be342f6c0f6eeb51c2f8146e89e72711b2f89564bb504e8a842f5c19ecb9577a0494bb0992249c0106b20d88b3fa013ed801030eb65621a5185f28ccbbc8a2f855905a342c8cdb09ee35deb061583bb84c5ffb9de0fa504e82257 0x36346c00d801b003650ec9dd9d3b1977f1c2bc2bc2bc4bc4b3a3673eccaccac5ed937b2836316c3ed8c9b39b630ec1dd83bb07764e6ce5d839b07360e6c2878920be77e2af950b028596af4b90042497c20a9008f593f057ba1d97deb067dc92d4373fdab3ac0296a00da9414ac1008fc7cbec5118cbb79181013210a0e0a067 0x57ecafd95db2bb678ecadd95bb26b7c17c17c16786cacd93fb3bf655ecabde35e35807b1b36366c20d841be2be2b0d761aec35d8d7b1af635ec67d854a0cec2950d36356c1bd837b1036206caad955b3bb676ec1e52a77fd7fd7956766c63d8c7b3af6756c3fd951b2a3653ec69d8d3b0df61bec37d94db29b60fec1fd8d1b1a) (l 0x2258631862f862d825782178af4315c314c313d0eab290c4b0c472348621bca430fc30ed1320926186e1866185e1856184e1846183e1836182e1826181e1816180e180617fe17f617ee17e617de17d6b910caa3228c6a30a8c0a2fa8bca7aec82c82c2ac2ac2acb0d961ba8ba8ba8b1bb6376cf4d9e7b3cb610ec21d8dbb1b76 0x5c344c343d18a1a160a0e1a0e455690fb10d030cff05170cfb0cf70cf37b08677bf14133c33ad7ba4450ce70ce3043b0cdf0cdb156866b912566a6416800a2619a6199e19968950cc70cc30cbf0cbb0cb75e01966195e1956194e1946193e19364750c970c930c8f152864586438641863f863d863b863986378635822f86338 0x6f386f186ef86edbee487ac6a86ebbe4413dc374de9a08661b9e1b961b8e1b861b7e1b761b6ebe90db30daf0dab0da70da30d9f0d9b0d977281b261b1e1b161b0e1b061afe66d0d7b0d773441ae61ade1ad61ace1ac61abe1ab61aae1aa6b7516c86a786a586a386a1869f869d869b86998697869586938691868f868d913434 0xe7b0e770e730e6f0e6b0e670e630477436bcb4397c90a1cb61cae1ca61c9ef717ba8725872387218255871f871d871b8719871787158713bf04388c387c386c5721c2e0a361c261b124a8251868411bc383c129d13a1c161c0e1c068d978a914437fc123c37ed72a1bee08d6f1d79ea1f5672f090df30def0deb4448233822d8 0x90f2b0f270f230f1f05235f08287878d878b8789878787858783828facc43c0c3bfc3bec3bdc3bcc3bbd70a1dd61dce1dc61dbeb5d045379290f413a2a104bf7c2a2448ca6617c81db61dae1da61d9e1d961d8e1d861d7e1d761d6e1d661d5e1d561d4e1d46f310e9f7aaade43a6deda1d2e4390e930e8f0e8b0e870e830e7f0 0xe20061ffe1ff61fee09861fe61fdeac83fac3f9c3f8c3f7c3f6c3f5c3f4c3f3c3f2c3f1c3f0c3efc3eec3edc3ecc3ebc3eac8da0a161f4e1f461f3e09fe1f361f2eac1692b5559287c987c787c587c387c187bf87bd87bb87b987b787b587b387b186e43d7c3d6c3d5c3d4c3d3c3d2c3d1c3d0c3cfc3cec3cdc3ccc8e21e5eb8 0xaafcd062ec96ceac4467dbc2a9fb8e3b0ff65939e6408c66bbc5f35901f198e116c1ad8a4e77a8d6bc99d40a3eb312040a360a2645d035b2b16e79f1c3f7ca5e83551c37f920cbd4ac8ad905318960c400db1bf6406c5eb87bb202e2e1c8098b7700559d50df885b4e1dbd584e6675a8527071b301c41ddf69615201e2016200 0x54f400898a4c15ee828b8920523087b207e0ad165b29f7cf2fc4396d6a74c5260a7a103b056b9e0a66c290371caf49447cd2590040cc3ba7814a279e1fa28fd011b01f614ac49208004fc15eebe400cfb93c0a3738c0f1f2473cd6588cb1dbc0a157a5cb060e5b4c5c8179637d0b013dbb52056e8b2e946c08f6409c136d8571) (l 0x26358a3208a56b1015856e9011a5b00d622214784a1824f5f2227228da98354ad41f534d42c47828d8a8101453a14ea40733e812023594b6052f480fdd001e0100c56ad124bf138de43ae0c790352d24d2512145650e14ea51c54ea1c6a010925f09e05289fb20d16785559ac6a51b0a6ca847b02761527cd4156a91768375fd 0x9050465b1ad4202a20019d9657ea0a7611bcc4049b1995f2fd48e2a5890917684b54b1830bc5d01994452877b44d41c7d0b0854a870fd515548d7e3b4c842c51da001ce651b530ab113554347008011d14f251b95020dab6122b0594ea53b57541d4ccc0e56ad12454920a65916c0a6efe105a8299bf2096b7a18adda0c80a54 0xf8208ebfd259e3002a38704ee0ec4a51e5fed14aed6a6cc2f590aa9e1729b0448782833e8ba805ac4d12a4ab2116a51c1502030b19040a56762aa8a5a28046ab52140252cf130a8605be52c125d2319fd255dc3850ed5e4096b833a033288a50ef689a838e6312c1880490431b2bfca2d8230015bf91259fee5520a7e543d1c5 0x9e6505395ff114cf2906d4030a94443c59deb494807baf44270f56153c4e2537ab180772b605a8bd4873f43b40b97fa8a3f98a6ebfe2299e420814aced55554b550b9464048a901ab59098442d4c85861298c0551d5405ca86a81ea61ca42c040061c82781050156434d72948cc0008f2825f89904b054b23cbd10805097729c 0x82a1eab844c91dcffd055b5241350503007435cabe262a66285572a80c946670255a656bd41277a0416c6abc846294065065c32d5613aab0e010db5c01385e59ecbf70aa62c9c82b8bd744df2d8b59cab0a5c28e7b28bde2cf851d141020452b0714f05a88a48220eefb4b529e8aa62cc733ff91384a548888299901b40b917c 0x37114cc50a066a95e4080a9726a95559449e05da08f73d029583f5fb1446303d048ac82fbf653c0001878411ee7a076bfa20236901517d0b09d4515003d92da650f544150f979ac70d8bebf920cbc71d98c4b06204ad0353011342fd7480fdcaa4170ee02653180662d04fd50cd422192a40415464264abe055f2a8708900000 0x4003c48b8852950aaefd9ab000589a15484ac2e7f4834f6a829ab5e8ba417255fcda7f040c0e7ec19000027504bc2c500b14ac5a801e01856b8400656ab3583ba5214003a455203014037fe89c45858046da0510543e59097358bebf920cbc71d98c4b0620b3d97ee154c593a5e88318ae77cb62d473dadaabc2ab1e158c2238 0x40fb5103628fd249c7fca445f924405ca44415adf601874a53628130ace3b0c71fac4e3863328baa2eaa58883380098ec3608c153711e057f510b55b05eab04d127ec46801858b599f9840f9514b6092c53700098ec525225c0d00bffda295c2c5449fb11a01c6c95120004897024613133b02711248c8875cf0100187049e3b) (l 0x13f2a30a4e0e36603e009c2f2498441ddf696e53e14bc5a88f28320529f8a0b1ca578c5354173319123a0304624750d0ec0d2a15bcab3a78a19fb6aa45281cc09184c4cec48cb3c0e4330ac6138d602000044833785cfe9069e71fe41392202e4002cd7a268d504c1b5830e6d103fe0071c0500dd334172da4794d56a7a812b8 0xf1618f9efb9f0d1916a1b2fe6b8a984a333e95ca62caee641cc1979b6a45615dced641bc22002b3152c2b988359bd53db6270fe0cea71825c65fe0c80da23c4995a54650c1413fd88d0030bd44423c6400a02f5d30134684029b6b03f8580c14c3002e1815ac5a51a695a4c928100bb9e088db576b1101120b12a003dc491fc2 0xe554d508812aa6ca1d2874a12a8a4088182210e707c02142c9293f50af60a83214a56e543e0b80295315708992921055f5a4740017000018420c5f2b4862e48a907f0400bd358e9809814a0061251d53b51a95b654d16b4b4874311118fd03d20a811083d800db58054bd40c34017bc4c1105c20ee0d3cc245200c06eaa1b50a 0x1bc261e002d57b553d4065140bf34c48cbe951857f408e9aaa08a3e21b00817b553d4fc714d5651bbc31704854f1159dc0b81d32283aa72a1eaaacccad1ebc2e0562530949380270bc033ca4441ddf697453f943c50099998c85d531517482e40228a05f83da3b81da91c4cd50252dd6631b0083f4004f8da465a6d07fb88045 0x600000c025e5d28cca6bab60a7e79186bd516594fd2299340b886a9dc2fd1808b24e02329a6cb124561d0101acb9141d53952e55430001ea820c4972a5d22f5366ab62b03b87f1eacbf4152c45621ed115ff074a9665322b3b85920b517a802136d4b51d37f43aa142e3210e0f86c96e611d2b4d929aa9aa270422c363fa0207 0xe30032461225f2af8a8d2a18a6b280aa29ec567531d4db500f7341246074d0b3103190402317993d543f508766cbfe5745017629ee70996bb501f4af423e274d4f9510178399824dc0048acd85d0a76a011d256c55a1567543f52cfc453cccd84f8000ab02e530d3688847aff4967c303090c11a5270602107dce50804e1bd53 0x5465c38545549a180b92425c0804ac2e006a02ac8cc307997030d3241ab409444545d4b7f067e04f0e8a0aa0ca042e0a9a2f1d76007976a5963ca966ab72982abfaa1ea6caa67d130d4fe56d94fa55b54de56dd404514cf35050daa21262e3c534794c2627421923688325929259e5bbb82a3e192018000097aac649850001fa 0x553011342fd7480b1e3c544ac2e1dc4c888a5145d4002649c27fe84d57a1d91d0a1aa2ea162c6ab909b088a6e01270b0ee4ca608382c0aaaca01a80aa3d28c01df70111154351d06e39208003501541226ab841db600306418a0a8110820a63824b516a0cc8c4b542e2acd703e02205837241012aa01a80aa812888a8baf8430) (l 0x44570d235081c93b9410006a02aa6e82c49a8c7429a33eda20d564a496796ee4130c0a601a82000f24f232480b6c8700f4a2161118c721e464838202a0aca6457b99063d2fc76196db527c5380270bd41f1088bb6115585595444dc26b52994a01b80e08062ff3021707437791845d4b393125abe141ddc450300011d504bd1 0x55a1c385d701aa8fa87c188bf12dddc45440e329b0931018000164cab037525d5a851194c0491a984ec974501871235308dba860007c483930ba97596f50845c5a97f4b0aa41b28a6188ca37ae0e86ef01d4b7f4954026229c0adca824e97a91860551f54454db50297c2802827f2317d10154fc55bd70841002c085b6c82296 0x1445d826a00a894a8eabacac2a9bea8d29343017c42e1742f05c0f33210f831d514538d5bc5029408508892a8e2b08bf99214304f500465b0167d870bc52156eb05d1735c94c6501d4335190111445214e21465cf101383f3c84059b36dec2aab2a165cdc293936c87d55a3ee379213e54bd6e3243c83f21a1240ba52e8b6170 0x6742d4ba38b1d02e106012e6413af04ac2e29ca9a2e2408824013be33b9a9be8b9a38a42bc4d0e30b8771eacbf44e3560f2a7e79080b366dbf3207ab52e32bad0e168c1922e81d2800bff03750fd42a0c8088ae2807e25aa3ca000c9545940350e8097887f2052818ac32822a82aa02aba29caadf28c4045465d755521524538 0x859f0b0412a55294fb5aeb12d586500d7074377acaa237805bd54054e556f940459ccf2cb7da0eaefa8c412714e4f400282864ad48a8a00ac16ad9916b3a54ba05a7000a9c215160a2b5992ad4f868874294a25a9f8a0a0e95eb85d3320029b8325406f3702a04b51908f2833ef432acd573ab088011a1ae2821e65e0334412e 0xb83a1bbcb7745947953955be518808a25aa3cac32c5de0600005eb272e277785b3165ec00f143f5925250a612f327002416053271005b8c9854bf13ec0b19904594c32dfcfd50050a61c388006e5f9e3216bc5961e296ee00cc75ac5ce9ca0d906a83f5c50b19dce0a25043c6ceb52e3ef26e000f151538525074040c21002f2 0xb465a7b0e2036521bc976a29202e5144f022396a4103f5b1061a9b5a38a0122687185cbca843291e6b1a748c806c8305c0d84f8c525a08a102e62412b1f50080e8e5a8fa83379c08b0b2530a4056f095ff03a054088182d840b6e2166440207ac5862bd9036539acaa59b69ff19180dd4f207ea01fa0aaa1806a5eaa2709822 0x704b5e1aa7200a2176c3100cecb56b4e52c600a94d13c1485bbac0a236c00f4696730b7e147cca55a5485b9b4700fcc758b9cb8da90ecda83ca29a20abc2810a22ec175467c329980aa672998ac529c8a88a826aca02dd86d5331374ac036580aaa7aab6a9aa904a65a0dd372a4c4a48ac1e85054b57007e37815204003b372b) (l 0x422804f235e203b98bd816332042fc012c011ddb3184aab1462cec81b2cc908a1c2c8b04ca8943520d560508b9ea8808c0082f820f9661f28a84a140759cc2df851f88cb7704b0b9620879332422994b0c2c65bf97c00c07500dec4104940560835008694d3889c8028835940171c5615270d51041510e3b40f2a9e2b7682e19 0x1800822ffe0880ea12803b181b92186527eb2e9a8ca86aa1ca173c187ffa82ff0794060069960f2a1cac39d715af725d010008ae4ab36a373aa75d67e298596febc299aa04288bb05d403500fc0e504171049da21153c4013d87221170f465a04b469c0343300632c1e570e463a6d5108a65a9300313c49da1e57b2e4e06cb32 0xaa30010272a9ea1903307f4402959622b134901c20e5e80ccb6188c0011082195c6f95d22ca880395617c18bdd3f51795c9530c4610821940274a95caa1f7021165657aa401c8feb1241ca4fd45e57256c2d0b578d4d2f1152b2708395ab4fd703402f8b0a13ec6b71994865118e3253d50a8b825ec1f44c0d00be232530b0e 0x124b09980088814382aaeac56230865210e37d85a48bb9e0a4043942e7830f219e0bbffd417f83ca5d0b86e40451b9ccd50214c2c03572d4be03ca291b155e140352dde2f769552253a54865bb605d76342b0b93721d22e8080835150e7a808aa1aac0a5f13340f290c70dbe291b156d542e99324901c23d0e8833288c94f541 0x5b942b717979a066c828b43a9400f18c1a1a8a295ed4db53455ab5335210add2b1880a898429542ce23f29d2ad02846a8a2884da53414d3500d058080742844a89a864c298aa8726214940339d5a854ed51d56354860b0a8231237891c52f8102a22a09bc8c41c92ca18ccf500aeca6b2998baa0855181597ca1aa0f2808a083 0xb01d80f284aa8b28c742310567740080573c018823ef1445a6d0676f90cc7ed412100c2264a00342310562c8ee989a40a0c7844ea5091515516815fa708742a8a82a8aaafdad8c695128659640b940307413592c018dea188cb34399701da1509151550c5dce573541437a80298b8fec03134205ecab50503a028d92c3c95c0f 0x8a89aa98799aa7d6791336194db54d542b54715c5715842a805b14aa9108248fab186daa6aa8c2a60e3914b94a262f44cb56eb6c945430aa15b9b2a122985825389448517141318844a6c28b812364611017c4cd42954694a27029aca3160610f5609532518b030226d31509d5185208400150ac1c8176c53204284a25290d30 0xb49bf41909054f90dfb4004a0040244b55216230c5ec662aa2ef13142f193e5db06fde340bbe6fd4c5864188482b902b0482906a20f2f829148508865845441dc8120a560be1068520c452140c764331da9c9d15d55c0756544d53e7699780de1da8d068a80db189d90cfa483188036e932311a00417c198ee2b50a207f44427))
(n (l 0x971f78ed826285e71586155c95c590bfe037a6aa15aa38a30b8e0971215818ef171896a84a807b605eb098ae020bce2b0023bacce5ac25b420003409a4c9871356821e440b4d542b54714daf9ce030582c0f60ec0d1b1039518825a9a2a09a4c8c0082085f1dc533125c0f106ea25a80800be1236618182155ce51317b605e34 0xa5b95d8561d431700ce3f55c250be611bc33571d102dead5285aa8f2b68a0078653754a54f35389baa6d2841b35dcd755e158852305f1103baa9b2858a8ea9a4775ef94436410db198f8c22f5db4426acba85c004c38318ba00c65d0f71dc5103c4e5131440096ae529182f8881dc50bde21ae3d05f0cb5971638298a42818c6 0x1bac7329d4942b6a5fb91022154b561d42d54794d451894317008cabb40d850f90e6b7294ea4a003baca13c09b60003a2866e18a09ca01cc4f7b75856e27a807307aa0454c0e1285f308de1996fe46284456d7c333d063ea022d141407aa0454c0292ae0c654b5eccdcb2c01929130006f0c601adb31c242909e0b4067dc149f 0x70a12a9e4db56154e5513948805ff28821c6dc8844f5220c17116cc70d05ee17ec6624b8adaba0a8a2b0ea00fdc643a8189814be802d94409cbb33732f20fd1580d8492a7eb1a45f14438482fb9c149903607cb1c10df7786eb0e90e6272808b4cdc5107f666e452053b529430f5682a0795ef9e186c4b84613217c0f91b0bde 0x683514701b8a6d3a1cb2033a8c6a4302e1a084ac675b31ef0e30c060194c2912c8738635c6d0b03d81a0d451c0020dc512d44f50fdc515160019cd92011820d2b96272a18a29a89ea50f87450d425bb91abb50f60b0010690e8e989ca25a9c6232f818b8bea992b34a9529e8a01bb10aae284ead5a85ca8fac5fedaab12a6f2a 0x614edcc55714f456ad42e547d461735565405400fe2d94ce5c71282853500ce3782c0340a6b63003d83d5189312250182c7d6d002b9eb102a080a8a38ae662370dd7ff04f51395cd5bcc61f4b8291ee2e0a11033088bea25a8264936b4c156413438c2e10c38e883cc3c51c9b100051886a29a0b0631e1074103038065060580 0xaeb8157194b81c152d7b338247a862ecb01400c2d5487582074e1017bb203428e8948980037863370dd7ff04f51395cd5bcc5f512d4132ddc22066c42ab8a7a2b56a172a3ea7f2801e33ae402186ca85cfa1b720c0a2b1189ca2fa9c04c959a54a94f4500dc675db1ef0905c801f2365473010b96690e827af5074ce017c00b2 0x55794f6501b63cecdb5381431f6194e6517868acc64982004b0ea6ea9ceabdab14a6fa9bca962852a182a42a8900ba6b119f4a17aa40a811ed71d41b0d95290ee00c6dc83028ac462fa89ca09c463328000b0c96e9388b663868faf1308aa912a862806942d8856ad42f72202d0f450b951f5da095296fe8d61a243140418fdf) (l 0xc3e2a04d504c2752309d28442ddc72292841b35dc33ff0b252112640f01b0704291494ba1aaaa12031241c54d63801f1d5e3eacac80c5352d5e5d4136f03975082a5636e83c060f2d8117c61514145409aa0984ea790e2418d03895ad56dd568f2309d28c3ed96ca1cb5d6a5288de000880b42dfcda562d4007401403f45d59c 0xd4034f836832c019291300c62917256b55db5148700be1eca01b801e5d0d458085c1a124053521e621de1a14d55b21890ba2e7ab042432aad0529582173120958f8ccd19738948362d5ad50e826a9c03f7c6154d148540a1384352868874000948451300b418c2a0648001740b463706a28c2a2aa9b8ff828a8a0ae7ade630a8 0x514f6c011620910300871f7b3abe205183492b4ad9286aa932ac51402ca00280ab1a07210ff7dc25947ad80e8d14d7122240b2c00452f8baa866a922a84e3508c3c21f609065022504826a012d2a2008e149487bb1600cb910dc500a30a2a012abaaaca2918b50c55225488a2a175ddb0ac6340d84aa97c1482a03a44414d522 0x814438f2c51da11af0d5016b8a1434025c8d38613032aa578709924e2a040478049ba32986c29e88bfe1d50e13249c540808f14c36142408522c436354e253d06d2a22ef22bd0bdb31a38df02036136a492f8ada8e9e35aab4da0ae2a64a29a800ee2f8aca2905418596eef0a893b47559053994fc56cd436549d572dea8c426 0xca9aa8444a2246bcf8255e3401462e76185d31aed10f08838a30f01b1ee5013e6d1cb5fc810868d456720ac3ed83ee29a82ea70ab72aad1225c7d450f17b97c5e154456721e136a1e03643c34d15421d009b1f04ab389460f46340fb60fb96ae43236968c00931e8c68530761b0aadac5fe0ba9c2a79686a299910ac2a4e65a2 0x33068b1c5fe3197c71d4407192fcf00bc28071800a743c0ce4845065093c854a89454066e5823e81332a4351588103f09b535d1ac8925f22f4d709b51151c40216340c83f06b5221264a0a7cb001d4747488adaabaa1138945357915c6705d4d854ce8e1e5867c04c8a6aca63945f8f80f60683615ca3e00c365a055042140a4 0x4d16b34914b7f1787f2862add2ce5b7ea410654f8546be0ac4ad955861f63ea28738d5425671428537d4e8564d4dc53a959a5fcc72daa870a94ab25ad52216267cc399939088756970f0175385532031960e0aa0294848a92caf22914220980e0738c8d135cb001d445499018cb0705c8928c89152595e45331351ba20c05d5 0x5606e6137402fc018188384223e193005d9cc59412f60180bb2908f81487310967c00598a428eb8aca1f0c4e469446f0c7c315a674e20057805b805475a910f10c80598f81480c4e00d47402bc02ac382dc675a90c85a5031c80f599768268b5986230a1e5fb8045b50b09ba3612b400c874002664e42081696440e00c636aed) (l 0x781082f053391595551153650cd5b2732854a6f29d8ace2fe6490482618a8aea4106a5769724444ad9018cd1822f5c88b8c4724b8383dec5c56b8ba1e856c006012f018670938822260154b68094e60414ba05c5c710176d65ff86230a1e2d28aaa4503c084f0b2895aa062f0149463d822507eb2441b26844224c80a3a5c02 0x515208cd32646d214d4ee75211cea156c3371a34a503ad4a1aa860a5938d4ec565d5b950f152d57492caa329658a45c5008bca09db87328bcbe567129d6acb2bd6a0600318067b4664a9733f1c43d80cb3e471189c608eaf22362197be6c839565d4031c282a8c030161ee082a882e83ab4014bdf1e0916030c0116d5d95365 0x605208382bc0a7f280d34d48c65a28598a6b93ab0809ab92b43f2b6496226dc5180f29d0a7229daaaa7fc6791ba50f552e5788baa7029ccacc2fe6610b5e006e6cff6005b31e58a2b33a0f1112328833100ab93a0414e759a51f8b33a510016ccd3264447c4f7878853514554629081e5645553f4b82eaa8c075667534a51097 0x1cc030a52afa5b6ea4cb86cef8449c973167782954da48824e0656f55191102353f36dba932e18ede1cd6bb21d4a18dc5da92836d446ee006d806ba2262c0d51483dd41850c9d4a672440dda0002147d452a4a030037a0ebb4031f0e95c8544a7aa5ab84463518a96a2f297ee0904c385409d0a78ab38adf2882a992c4483de0 0x87855aa31ef61ee02ca122e4ead2d6040ca777ae80d851b7280152621e156a44ad8e26d40779e49cc5e55014058cca51267c23b218e39488201bb8a14433b1403942810f71746380c7e0f02103153cd7f3179602c64590c6655afc42396061ee00bf4d889414aa06042093807713def70405930844790bd728e2206a86644652 0x8249882c5a44c1286e9240a01a33528585ee76aab8ad72aa6fd8001465a49552852895f2160ed56f9248b1f2473ebaced5265d985275403531a4a14864562848aa9fce6a0290cb27997fe450882603803180492842b92a910c940f71dd768298a9f2b7ea212a66b193a54f256754e65fcd12f6146156a11ac0851000ec052c98 0x80b5949196a1e158c501aa2fbc175c50a1a012e469c309825552be735684a122b3a964f42d6f0203614eaa92f81da864b19bcaa44dc317b663a78bea2d168523044cc0fbbe0ad5006f92458f9239e037c812b546e95758c4e260a2533d112f13de66aceb50b7c8589ad446dda0001026f467a9b9018f3327215a590c82453e16 0x7f7b97703d822764a5522c2a805c0510d534590a88ace14ea7c3181a688747c12ace205cead14b50f25c4a52a30026d4700738f41540f02105e076a192bcaa038c237ad7f05643240942353b55c452394bad85ef215cb8bb662c85ff3b57284219548a54420bcc598c3b6768009618d4023b164a88ed5ed18f2171c0219c4002) (l 0xc3a00eb07a81406cb294c5089f8da594ab8c5b528d4ee7acc821148a3572d208a66272d43af1915434114034e5a61558552f945c725018bca08eff19d4cf418dca161eaa84130ed46650bdceb53d152e30cae0a86630ac5de852b50acfa888a9aaca4e85fcd3211012b9280418509943640520193824f100c4ed2600c863cd4b 0xa9f0b6509e06283b5ad6f704149964a0036c06120820a2296b58c8a77ae148dc4192c20a6c06e30942dae287a14befb28056c2a13cdc018a0ed0e5e33aa08a191d84ac2904db9ad016a220b6a150b3dc1ff00061282a61488a185b50d90280c8e01d609b6412a44a419283e6ef39411dfe093832a20a0cb1994d1728d46250c7 0xa5155c310643057b20151c773500ef2e09c94e283441329e0a3eed23549d4dc65288a58ee55cd5c2554857b2015b9f0007000bd91470d5eca0330c7c7f51d1291302c6318041285a88aa9b2cc4355509d8a7aab40a112291043087680001888a4a620c54a289e6e0067ca350076278193ce626154be5171c4bdb0ca18b8cea76 0x64500dc45471e235d5543511d53853b95a250107010d53dd6830228264ac8b4973de1c78b217ff124d6836016832987edae8aa82ce4328329daa7b2b42b03ab9aa734b8271482a84cb640a652fd49406891ad2658f919de0a0075a50477f834a9c20cb4155cd403bcb8272538a0d104ca7828fbb49d5235ca9028535384ae62a 0xc03d40da5110ca40e287400d17c0cb3c1507503529c9ce4453d97a3754aa924016886074ea03f6dcb417ba9680d53aa9cd4e8b2e49200b5b614e454a81ab6c65a807bb2c42df899b4100b3f5052d00f304aead030b80518aa52e766aa5117687b16715c712f78a32b499ad20c7d450e027cda3850a792904730a8aac4fa51a14 0xfe6c1329133fd9276476f804860fdbda01707e512b07942050b9af3b24ec9b4f3c9823a859073d1168ff5f7964002753d1dae12b924f254254fed9fbb54d545571944954e94f0569154d56d546650107010f53e56a2f6287450c13032865d0564aeea31f8c1e5a08454c0ea83eade241054af649d939e88b47eafbcb20a7a3b5 0x57495b30829e4a7dab4ca8d7b90a25aa78b610ed7f368a848397a37539ca5549200b58236c29c8ac50356d8cb500f765885bf1336821465059c4ac82334ca06d21854079a902908dc4162a00a1f2b246b519d53050e8a1c0eae8ab4403d40f21c04414fa5ac8857857b542245a34139eb041feb6134317d76e047a85043c8762 0xa2dfc140004c070070544554d48da9f6a96a863f398097295e0970f0b55db046208c259642d50b9404f9a2f1ff73aa9d92a088c595a1b950b53d973050a79feae0a8f8a9628dea0184b2316d822d0168d04dda0b82567b2804da548137416a932e7fec125b388ce7f2b5eada787450c32020685380a7ac10a296dd579551d511) (l 0xc8dc43ea8b2a03ec7ba984bbd865f18ee3abffc22ae1b55eb50e86ca2a55b8504c4352fdd275652d013c5306f18e5088bd2b60ae4aba6ae18454f353f14f053f95ae5fcc922f045510834a807ed3a898a9eada56811400878ad90054a6af2c6a93c7f1432d83b44130d400a5c0033b0065726038088a8f3b7d554d48da9f6a65 0xf047cdc5641cc1fc1c176a0e2b6d65ff87474e774921ca00ff4d5d1c2a89c2861f63ea28722c62f8e4a860f06a80ca61403cc896d706e501195a82b2ab1cd7a53cd4ff53f15b0517822a88420541310d4695711c0e4199ce61ee115f115b01c83339cc3dc3591ece219eea198c362e38954763546f51c1541438ac876d67ba9b 0x2878d4a20f9aaafda8048a08404945a8572944d54f96e21eab846c51bd76a487611b2066b10aa032fa0180c42afbc98559833563045eb9c608b9debed6312f95be43651f0a7b28bc1154815a40298daaa8a2a54421fcad72fe66104c4353cd4fc540943a3a634aaf4a5fb97c3dd54e406a020638cc23eaa6eac86e4c1013ec4f 0x88686a3e1731436ae3895470c7e1c15415016392c867c28dca6f27b1443000f90d942f0aa56e552e06689aaf6af72bdea5fb9a407d8003e40393980ed0cc63947155050e4b6d65ff8dea020aac431ccf855050dab8e2035e3c0003791a55471b96d344d4f454014fd53fd7f3178232977b0cbe31dcaa504c445d8bc4d4950b36 0x7e168ac7a085456006b11a8d7486a75d60398a3e9498f2ad56f5c8928280e41a1cc07690f57310cc06f65079ae922006b7c46455d758082623a8e8b6d73827ed4fa5003c054e8a8268a348b45024222e7828eaa36ab2713531602cb777f95ab540151657354505505712202be422800564b0081412f621e20c0901f2ba40217a 0xc9689c00116f4b02e552d54c5535590c1277e95975515268a45add9050459ca6a960cd69aa956b0164a44bba006f22d54646626a64495247d282533068b18c6f70bcdb43e010d04120e394b6431cc703f0b45c70c707e6c84c8e521376f731c0ec02539843d4745b6b1d1dcc4dd6ad281070b9e0deca0f0b362879f4a5a3e648 0x324b02dd4a61e5a25cf08454d7122404b356e33aeead9884a13ec4ff23143072cc00773d5ff54fd43353d14facaa71d947751bd4631c83aec235c15459e292a86b0910db5b6cad17e66436b541247222e674104602390225008ebbc15459e1911564680634ab9c17289ae58042a19bd1b00661e880d86dbec00e2a8a80cd9f8a 0x237322298e517e019f99a13b68967b0341a89ae24478ba09c75101c64bf2635e021e3e424648328e3797c6515cf57fd53f5003db31095b219a9e8a7d6183b8ebc038ca203e4ca2445f8056d12cbe011b9ab65140e445dd3ca7b92a0d64a0a0a84720d0e8296089619401016187882a5b43b112c021180bc610f1c2121140108) (l 0xb2b1120d55656f94bcdb43e1878a4aa1a801f30ab20e60fe004e0323792da105005740ec001cd65b508752391ec0d0046dd052c19ae6ac3280202f1843c708484505ba86402145ea5814c3cba3845fcdca1d87a08bd8b2f6b819dcdcbe4284546a2488e8288a7eabbac04a43afc59305395c6754101ad1c01fe3cb26019cca9a 0x92844436d6dcab60ae928aaaa32ec4455fce42f11ca28c609110d446a10c05c45e279a8f0a2d21050084742e1148e4a3aaca45a328a5f03318de11876689454472359064f254cd025713dee0eea37abd8168153702c4088dd21e1044cd9acf611836d40b964094037380999e40c8483c8d32b74719d025117d805109612d910b 0xb6375a01b0c8023c5d29e80485db4082983b3330b2e1afeb3771652cb2b8be126ccc58e00dd8ec231666b18a002085f196550d083e14edca5b218e10403766b25256382393aca3b0343a0a580c500405dec1d55b31e1643659461f32b0f7c765ec281482504ce40cae0ac86207c0474f0d94f553dd57255d147951e947251690 0x867b0ebe802b62aa52012697114c0d12c25a4190ba55d0d7002701ce0910f012c027a22f4d7122174a8a25806470b1d93165af8ec14e382cc0953ca80861e1329c451511ca584688a3573cba53590fccd522870bc854a89454066e584ca8ac23e90d46b235d244c610f0f83e42432cae37974a09811294054b570906bac60563 0x486445d43250a55e650cf61d7de751b1d1e5a0a54b0aa829e5ab81858944f5e4890a812b66a6ca7c8119cdc5b95867f3a2b9c135a2ca142e1082019806831a3abc1779672494055b254a5447502165854d953104e488895b20319b1845eb918f188f0705806842567a4e11e1479513d5ba5dcb92b2984d5e550b36287a2aa89a 0x2f918b559d47283ab70ae82d8422418ad70064ba112c0898087a36000b71374009481f83b16454814515ec894a822b6aa6ca7c821a4825e15a8a30af91f141345d5e23da8260102161f83b0123aa8040858084e92050e8a0c88ba852b84224d42c040005e5191989a80d08cb87550213a48143a288c980178e953313501a2dc0 0x58450e56e9663425662045c030df980e88c4acab8be19304148539010301a8e3dc982027d89fe08f924a0329851ec0d046201d1a2832acab8ae8979b26b88e28446c0d717441aad80007239633f14495c15365178a1104c5451ed446f8c85ca1828262a2b80fe963fa8f4a044c043d1b0005b881a37448d7e226abc8b692dfc4 0x19b065623dc1f564350009328a0b7979d7024b0c059c84a0db42c28beaa82800a494255ba56cd6e20900c08f8001301d003dd39a207616008d9cb45ca6a84d64b0560e447542f59cb781524576d45e553d7f2f2adc482842b72a8029f5cc6852da4584e60115d502e60341a839ed0048c35cc5d026c83dc0c961601a3e27fa9f) (l 0x3916d9712046c03bc3a23666e83440012050c947ddcd46e8394e1068a7c48d65ca0d0e4f9474322ab2a900bf90d162495cd537d0ebeebad75a84a0104919f4465ca9114343bf23a2c861e89b5c48a320b06626a3741f940341a0c16ec09180ad87fe1149d4585779461554940257a171228aa16ade2b6ab81161398b4a9903d1 0x989194cc4d414d4b7fb0b6eaeb2e4409180c2daa003984ac8a8b4a6fa16139868b280b9d6a161600337a080660935d62d2bc0a29abacb9137d0b09cc46f0c7c5c518d55450114d286ab7ca3a78240f494abd4b99548a409393050d554d405ec2bd8e8050862a68a2c27327149d551943ea056e6a1048201981494029429be84 0x8449901474b981812a79401fa48c01837110ab24ab72bc2a322aaaa2a2bcaae968329f5cc6882e66b37ad7421aaa968e2f32d8480548d50e56fd4584e63117556201158100345ace720ac2f94db4049c1ea0504b13159c8452ca5104347c13009b801a6158912868ae523ad68a5c482d90aa402a44a468c037cd5003989ef209 0x71ce59ca38c9825c41003ace565a9ce596253908c80d4642809e266c565ea0073c42a1d1cb48c7844ce10649e1108932028e46ac0c05b88c2e0af3a800f3ca12f601ac4af1a8ccaaba80ea8429f5cc6892ce5bdabb10dd54b4811ccd0812f42862e412a4aaca2a20ae0ab74ba9161399045f5608442242aa44ac9107e87e4d08 0xe9aa22ae12bb8aa3a895e089e111ab384193c46022672a8e39c809583a006e04cc1d08c132e190a426ea12e065290191dc50d260d1e51d044541012f11a718deee2b984b9cf2133ee6274bcd9236ae5288be4c08841717055894565ce910deeca86eb82a8b3de9552d0e5cb48100cd09e8504808f96a411962d7803a26004ad4 0xc1307cd7156ed422db748835b49b1001d3559c81a6d3ea1c947350d2e0f166488d439acd2a7d427ec9ef1c9c7e644845898e6a46a15934a01a69f5070a01dc4f7862828720b6061f30c5114822001e4112655c54575c0b76b9dace910deed2c42a632b2aa41ada4d89a3eb1a8ceaac28b09cc92c9b4805d2c605026e19bc32 0xc522c33b539965dc56f551357115d5565d573559552f51894595e0e45b299159393ac104db418a2290442093905609831d596574b00863e30ab4522892b86a51026e19bc42ea28240938140c43d58992c1c80002a1b898911af069f044235662801ed3f21d97739d221bdda531959555cb20d6d26c7b3d809838e6a0c6c3c545 0x1f2613906955694d172211309c8d123414fe822065ee4c4834f803d98a054088ea29f95a474d008f4b1e14020003a286f82f27b3d804c79d5be78212f70c5114822104347c2e190ad1201d7bc32d4983449041a09bc41ffcfeba8785ee17c9c93f2bd8d5292836d1c6b118d2aad29d5804317003c137908e74886f026e19bdd2) (l 0x350eab34a9f509fb27bc7274a1530720b63f00c14697085513061ac18adda1436410db5df08d992e064ef066a828fe19f95ec158622decf0804af82bd4a033f86460be3a88941c6b11813f064770522d25ec0276f08182316d25c6093cfcad30f10eaa44a99888c50ebc22d8fc031690a34b90d2c16a61a91883144171582603 0x813143518fe723952b5553c8d518c74584960ac0f142bd8768a158d0bd6b1ac5df8906648131432d89603422b4cd1b50eb551d3154a9530fd0c50a68fb8cabaa8d6aae2818a91baeaa943d7f31b02fa84804ba45b5e8902a83326425a8d8008bcbc970bcea352ab6a05a86aa1e2d146710acd0869b4fa87451d5434b83c59922 0x44a38167aa0e018a0d59751b823861011048f200c708289c566557af1476475ff119400c420211125ca0d995237e87fc0ef87d4c55f083a791bb11b71f6e742a03b10f7a9640a904a017a151d573562854354fac8d5225563049d495bb1c2c2eda0c4506504c5345513503059685ae788094a5a7306da395435380c004bdda2 0xde473c816cd2543144d54196415447f00a194f41aac41efc22283299236adee09ca5f10c52506da225483558dc751b155d5035402773ac4f6f669523761752882fe636060509011788b8bd938139498e678b6ac0c45f0ce29480438d245433c404a2396cf911c71c47a150d53eb880c4286a717bb0d463f9c74703764a1ac503 0x20e99faf08461765450f700244a807f6430413ab9400c40200a38485ff04741d02a0448754895000472805325c9921ca7d620b942ab168ea994c90e4a89ab8320a818a2290442f5dbb44111453d8692a66e3aa38a06aac4cb5000472805325713d7ad630d5e2080008e54514b2e8040d0d2543153313550638ea8e2a64a06a9d 0xc941182360625090114655f153288a162f242c68304f504c04422f2fa40a1b281e4029e12501a92d50d563a94905dc8aa24b5490512506b706b3107b43d4f372136475c9ff80ab3c6a6511e52db6a0b9f591d309fe88afe647a8e44cd43e50e8e9914acda932e541723606150908c2be0b92163418272805f2191757c2052caa 0xb544c8f988f7835f80646803358420481781406a51a140201cf95067026c55b01261f524952f512506bb06b77846c19f2795402460a82f2ac945088a9f5903e0924548f5850f58d061941414231528646c04844d4530918d7f317d7e2f628deab02820acea9b088f384841508f188ef80e423a4497f34414fac0200791db6503 0xf48b1544052ceaa3285012359d1300d0106c733846572e4e7ab3892aa58b17b916944409b0c54508acefe1811f26e8055b6a1200286491f30860e480ad8e30e917287aa1b0d0db815741ee31a8caa054c7bbba0a94aba64605b51855ce54a152e208f4b8495e8574d5a155f956f51b146a523ee6b93a234502c601a020a11211))
(n (l 0x5490110f9408f9bc6e423f638f64468ab97591a01201e04224aab19fd12aa7028c8ae8ac15955cc696ac60b1c2b88e2f06d571bc7558294131ad62f700762122a55eb5010010e8e9922ad1286412922860700c858068022e68911ea7f412123508c5fe6800293ace8980680836399c232b97273d24aa9629168d14362735add4 0xf8194c171505b92305047c9757a546b58bd4985cd9250aea288de922ba0a47a9fd4c6bfaae0a36a8a67bab8ce680481c0a322a54a0320d1b905c59b90b03dd4440dc340982a64a52af240306b1b547558294131ad511754129ca8147baa5ca6812a14abc900c1ad2a50196e474966886450bf67ba83834098a94abc900e7ad29 0xa65b2b8eab408855395035120019860f5241e94fb2a42482d198a9445155849207405f2f174b85b2d164b0572b154a85329144a04f271349f5987f32c985944c2c926164121b63921b63121b6292fb6210918ba5c868160045cd121f8de3b31194a405c731b22ce068160c938c85d920306844b5cac4097be60b023fe9cd1af1 0x45cce53a9f415af2fa05c1191108b6f9cb00cbfd83586586cb29eaa5acbaacaac5ee142241c29e350951356175e05cdb0433415ae01c2acaa9a83ca95002c1048512054f60881b8aaaaaea0f2912a5d2ebc0b87b046444214d19f60824249462ff32941321655413471d4d584555257e5490526962f501129955654558143a3 0xff6eaa4117241401ed4a2121f13098aaa9000e440546b553d4fe12000c4a43906b52f1672c2e174baf02e08c8530abc884672cc5bc0d6b8202e012f00e80d4486c2521c9a5372178a237e6c94f5dc80d688ba07b127cba56017997aa27bb2aa18f9c491602c6f17d018de828a35d09121750486f601b9090980d4eba3891c631 0xc6506c286af1244653d11680ad82e2451636600eec24ffd9ccb9288924015b5f49d10a3ba0929ea1160179a0ca36787ff16aa489141d42e78c36832f9b4a900cea055d07b8fcaa92b98908a8851564503b64b2bc6233aacafeab32a4f2c66a09928a022932ca87474cba572d61258bd4be50ce5694e55555fc5d78170d5405a1 0xc4cf439eb0d66551180328360033aa5416e42fd412d40545979814f3005416e438106cf1941b0a1aa2c749c480d581a9ea502754053c1efbae8e3961404f1252b8a8e7803bb093fe21202be13fd62c133965014f503107eeec2a403f2aa4b0a2ac8af3a81db2595e3cc1429ea9faa0a66a980a01b66712489fcc1041ed5441b3 0xa8e3813f013b3b8088e1ae97b0340645305200001810885a8e406d806b9dc0443e1ff376148030a167149222212a6500a471a890aa2900a296d1cfc8f53735566521d48f518ffb31a540aba0f71c5475524540a98f775555cc053b5614a058d54bc504c9650112029186a961457e941605044d806e45591a4aa1aa840b8ae283) (l 0xdf5003f62c6a654f101b4d4a145557bdcd566d56651476a7fa10a015514805717f4646f25406853d74546f2d02a0a211c6f0e8151c2ba1d9400a92274158bc70ae802c6c5d68885829ea1222ffa0d130aaa2cf28007027e0276770111c35d2f606424dc573515c4298941a1a231148000a181842d472e6ab36ab3290eafe291e 0x52cadb8412beec000061c2d174a87c2524cfd212a36106228328501cd5599480571bd4f541d7fe784dd99fa4296220d80588314f5450035c036c110beddc49ef70a9eb761f0ec86522901700001850a8ea2410a5d21594510c118e3d889806ed4619c3e5532c0c1f034d14821d3d8b28e2035794c4330067711a3a198059c1f1 0xa409932b262bb486a6968c152abd2902c04aa4aacac00a4baa260421150642900600f4c118e69094c42022f5d554800f951581baacca987aaa896122b00c14005aca6036d95442ea06386db016b0740011a130f50dcd55994361a1b70c7d8207c0cddf5925400fd8b1a9953c406d306d742052143a2acb405422d2509084741 0x46dc8c7d022d0e5cf4ce222c18894b292194a4086a908aac2b980a7663298aab12aa0a7541128e59c2aab11608c68254b292194a4086a908aac2ac4a0f19c1a6a99aa6eab2a37e71a14b62978cc4524c6aacfa806ee8a903e022445bcc36b0c2ab8b01ab5cab52922f095e6028264d28a8291639586940600a836f8fc5a40a30 0xd2d0186c0b02e66097aaaa1a4c190347875551d148031a6a565491ba20f24c0851b8b0ab8aef957d62850a1472c2c188a02a158110011a1b00d4d3115ea557a52058215554371889419182016f41c6c03532a0948c4545824a58962410fb123dc5744d4c5840983923369478a39e4e298ea6a280669a800e6328648b5561553f 0xfd29120c45021654054247e0ed2b2a1bbc1bac6f0240682ab855524531160e2b08285089a6a6a286701717db00445d18c22f5e02ae27a42c0762e880b5c5702f07e126a9934a40d6396622955c5ee62ac1c0dcecc92e457554745200b992a4c7a525655ae2e80f02f093582b5a9c24126aaba06b015491da735d02c07645fe81 0x2ab2780cb9aa019ecd1126a17ec1c0bc2715c6f57d560552d54745234c48104d05844030d81db4140894492cae03c3b6924502de5c85afb048396809e1247076837783758de094108141db49229b8acc00fca843ec48f4d0e701811c31152854092430e6eada824e6a29a6a63280699cf581771c881412c12900fb2e0a826c47 0x14851d187f362088061b018aab12844b0718206f7360d3d0d418a2c058a4ab3857bd555271562cd5446267d49318c77717c92c3798fdf761014892f9545f0b043c2ed98ca763e9c8eff2115fe556174c43514958a0521b02c4a0f1339eb54dde26a29a6a01aacb982853cc4511bc92d906724ae3ddd575110494c1b0927b5c4a) (l 0xb1298aaaaa94814f67c1146a08e440a02c28c0293b098241c225081e396d806a69e916292ace1555381640a0e112872f3d40620dfe0df6f081100c36004bc6c20c328501c57ca824a5894c5538123eb07037f837dbc2044030d8012f0deecf56541252c4be1035d9b018002151c7031109b1b0650a02a6a499c6005800af00b3 0x55750cb60f0ba2a033825e3aa908a45aab0affa926a4aaab2a566cf77805472d07de8607ee9354b949430d90dfa4a12108e82a074559508b49424211d054b2b6e104afbb00001880bc612c1f094933f486a8d8450650a02a6aaaad04802422bfcae635040a106da0bb0b049aca300a4ec202de1cb6c03511610fb123d495a50 0x8a2f028138ae378f7bd411c88142aaa16146014906304d450d8f07108da92ace155583870247d40c4426c6c194280a9ac5fe4961bcc7efbb08ee758974e477faa8aabaa37ef13154d353194d453f14a02aaa86ad24a090055750c806c1030052caa20e9a4a12108e82a59584aef184b046652443546c194280a9aaaab9f2a090 0x2208711361cc70555553d068788080c320fc2715d24aafa5ab2a0a7c4aa4c0c2519360fbc38aada91aa432b22a3ba80e308df30a927702cf23a8261d538942a7d048289005dc7220504b04a449cd07040f608ebad450d8e49bc39b8454c5890b12e30b644f4a0e068160afa810a142938a8e3ae0bb223045ebc1c24b0a14422a 0x12c12872dcb7ea1536a12b6ea9029dea782b96a0902f62a5db4562b2506161ccf55c14d656494e399d48a034020750e65948b6adfa854da82adb2ad4a8fa9dea772b94a0154c93f8d5733956f524f6229cd556454e39995e553f9474da3ca81b52a9f286686a8ec3452e86b807a95042552ac381a8540124102c445510529943 0x1c488de0ef28193e08b52354e75961180c4915881dd408af20ee2473c02b6168020922c5e087d9c04b01ac0ead12a48ad9aac2aa43a61cc8fa27cd4091a865cb41580181549553957a64d2e673928cca33aa581a951b50089689c58a8221ba50ea446a0e99a9a04db056bd6980dc9651eccce6f51c9e991ca4a2c0cd49126abb 0x8d41a9a04ca955ad4324ca88814f4c2a544474c9114b81311b4fe522a3be9b34952bf17b209968f57dc049128f4aea7521ccd89dd47adfc68945bee181bf396a4a060e456f8154a9514cf8c40d1885a60a453b15e009c866b43b8cedaab6ca01807b301da454994e9405fc602885861225049d0a064f821d48a5565170661150 0x4560c6432a48a09d51070f0c4fb92ca0e164915f602506f82d5a645fe79002b72b6878824736bd40e767042c18a6d3b459c280c19695120dd120529143838675fc9a70bd4342934b850f62c6b0faa4eafb0e850327c112a462b302e09c159425a28955a56201e134a700020e2446f013502654aad6a09188968a258a8701ba48) (l 0x74d0c050e001253e3ed5b956ed5a45c01613584a6c5704e4897c8ea75a9c8accac62b072c06a19b92ad8297ca96298c1c02724bd5036f1493446a929749c01462856885620e02c64a4c1c4cada24d1d6998122ad9a2e09aa2e8f025abf565c96d00f6da60abb48b10f554b60a8578af05a161f19aa23cd5b4492040d729c0271 0x2bd4b15070e72ef013536aadea81870d020ee2cf3001aca2b1dd2f033553353ffc02716d15335335492128a2ffb51252871b3e7e7729ceace2c68a992b66a3429a378a81b80b6a249515870063350012d2a0a9daa220c1511f6522fe4220371ac396b22350364a798cde56299860b38a59ab06abaa804332546fc81c5d44a11f 0x1593c2aa6b43f000909d09e8a7829b08a5431f698060d0aa8cc9154ec0723434785018b35ab144300f3648356c61d05101583b132012d2c9578560f2a99294ea9625c0ec77d12ab12a72549cf54d1438f9667569702258408c22a502b862280cb89f8d244842a0caf1aab4a6ba9ccae82800849431f84d584140a0f1465885eb 0x34ce48002907caba6ac7a863ef197ea5c2998009e48c81930ac20947f52a952c370a220ad522001031e2d94b75330001d556b1f5287409a246f16987741b89a2bf09e5752520f551202d038154b01bc2876614389402f32e9c04d14a7c1b08a54fdf059996d41e142b1cb5bc8507d10aaffae6bc1a214521d80b18c3a013d148 0x43daa41b20ab479c2a782ac8b2f18c1828fa1c8d5d03857127ea5a2b58065cefa6f154055ed53e54f540025034dd95769584031e011cd7c524e1c53cd4a551a0bd2826ad62d84f956877b153a20628244837088166802494a3302605a853a70ba40106026ea4acd3e14346c0bd50e3e599e8b50ef95eac905a033ed33d20105a 0x468a3300e01830843239b02a49f665158856225390292868f0a03167c54514f1a0604228b50efaec5b8c91c35481cacc915d4b617d53e81214a318711440780785b0b70182a40e4e648aea25533e88e1f42481222ff10eb41d5894a8f87d27ca9faa140d8462a3324e57b94f45789482acf128604248bb3a26caa7ea9224416d 0x1ea2a94446b00c0650c5dd555a5532c7ac11f0e660ce18538e905003e8b5a0d24e4182b574c6184282a602c389780f0b852201cbcaf20336301be16331d282a58a9f45187325eb110a41ac45fe0e0001a6efaef45e889189565d5c657094c5504cc751e0e214a3a0630f0aa21018785b07728054c526a092d16206014226c028 0x70f25a582a12b240d180bf9365a216185095a2d30f2164b9222ff68b321630562558a57856b0864f0e0e287d981d68934da1a255a9705b0067c83ab94a91607043ece2358916285f186d3911bd51304ad978c0c779158a9f2733e3100228e7491224515ca4aed15b97aaa0a97ea61aa8caa1a990a94ab8aae3292b720dee3a8d) (l 0x2c7620c1512800a804aab2a04a89b4b62a642b30a915081c6d122146524979022d5435d6918c3d80927d8e33cf80e266cd244acc3594b47a06a4b1cd2b873b35bfefa57fc83f8f72d0bd919e0182ea00a804a5210ad81af01ab0737067f45723ac2ab082cecb11a81a713ce8ba92c32a7e4afc88fb9aa84ec8979dd4c1d892e1 0x52aa69198d30e54950bd5259684dd4750e86781400106b5ab2eaf0a86be81611ed297504d614970581c5f8f14454150e7e877d43557d0ea9245036e290dba05501b3158b9014c52ab2e0134a1ae142c03822ff2794bc53ed45045fa863e6c0fc57d15032ccb855e112033e337c46b122ca6be9119e475369dc67051164b27146 0x51164b271462c70e0c1512929a8cc0980e1b1540542219c40c12a84a210e96849096002802a5210250c7da6784b951682338b5982ab70c81b07714c85319419f0092598504aaca0105a0359480e8e6c5501500c8260a9982494496784af3194c856615dc57d15e247d2ac0ab40d41489a05a6fce8970a615bd55559700d994c 0x1556c01601bf01bb35057fd242c284246832e3782195ba85c46d67c5601417d8e90025e60e280eb1d107500962958f540e20cb2629d88104580f6142a381c7551942e0a690758b009257bc027f29feb132d3aa5f2938111d32444457ffca064642e01a7069e1d3c5b2fe40d90f2b88a6d203fa9221c858dd62958955e1534d03 0x25912db0a88ec0c07eb648e19465bf92d73f8ba731e02c66bb29ada3ab7112b2881dc9c83188c15d02c084f4a62a201009541550958ad508593963f5ad06c0664b4b1f281c71d4b4e1da90f50d0430385b4c282402d5a70607e42f940248ce8bee879b863565bfd15d149bc02c22966a58f940c59f0c3abd59dc8f540e189698 0x558d01d30a1e073c642c32ae72b9ea06ac05a9780b858a875b069e1d5cb22f30a6298ea642ac68164072c287a08a9516256e112fd6d7d5907597cf98a31411e1d4c65384895ff1390a6f317f9e6f4aea71d0b7f0c7c7281866233825e71d32a007c359a6337e2723052946418b562c59714065a5165054914c641b30a1f0a632 0xc5d206bd0ca875f3c403bd92cc80ed842f2a158192c3850324c5d3eb812450a69dd509c58049726441c5f3cdc32dff10464aefa3d16f2ac2aca80eb842d4f5aca9caa62bc882e16aa1d6c1a782aa56390d6d0e63120e385d71590b062c0762003e3abc2e084881d8c4537992961e58e917fa08a82accca099de92240aa5314b5 0x1b3ed41800ac6f0472055a7d627508e008bfca248542d1ac0f50c873306741ac42b36a9c74ca801f082a14a0710956a150292df026b0a160717da641cfd0efa94b592e1578610efa59529eaa62a654e50396d6d36e815406cc5aaabeb205654c53cb2e0134a62e142c03822ff29d4c554115fd5321503141170abc22400018f9) (l 0x9189403140d58e886a85090d42e3c8839d834f2dd77e0a45e1560431aaa8c155314f2ab0ab323c15eca8d4d404f44c0322982394fac4ea2905a6fc3054020eab068a40b1755ece31590567c1b09015c5f6294b38bfc135a0660d425c6148070dbf1802f0ae72d80c6aaacb80c6c0353055bc53caac29e09e6546a8dd01bf01bb 0x2ff3b105c7a13e2e077c1a7be7f1d031f40e0259867132865c6caf729a651801e3378e6c8a9262195540b598563158c94e3a796995d8ee4d2f1af29c0018170a4b9c5e0a23c69e746323c54c5b43aeb2228cbe721facf370f000041350cca35481cad23031d9e7aea5b05118d509069263ae22490f88181705b0b40430ec6340 0x229dd408af200b39e6b613a658461301545b89b475564f588d4cff7916a5675880115af22451d483b381c2feab5782c9d257a13e2f79bcbaaaaa29dca4913e3e6f17faaaac82aa6a79ad814d2740b9961125461303c82a8a88a85c8a86d24419feaa2f905e877a070183caaaafeab578d00ca12b09bcbaaaaa29dca4909449f2 0x5b9a7084094c406c24555abcb4489641522333604f1a3a92f8421afa4908ba8208ed43c1680845b02400228a28849a3ad3302e55b3432f9dc7abc403e27a8420b82d85a0ef2a2eba704a76722aea896af04af0a2b2d1320b26ae00051422199462f24f588d432e365003c2848ca87a81c4395429914d3bca064f82e94bc539d1 0x927428193e0b752e95981704e0aca12d1a0aad28700f0c85221710b8e02c041c4642e088cc98ebb61a369fa8d60d05331e504b5150317719cda20619b32aee2ba4b2217a6f47bd5d65003cd75355582d62d34a6324a954a318711440780785b07f2bce8c64f1a1451c806145a877d763f5adc648e19465bfa54a6320f0b60fe5 0x530aa94699f0fa4e3a9169f505118ab271462c70e0d451293328cc0980105a028a0011450553d283b58165018c9e5ca88859940e0043294cb52e04400b986e33cacfab40ae12a24a513255515218512c38011ac17500b4c119de33494cc516b14ad38b212bbcaec29b2a0984979271d42a7996619946d10084301250b88929e5 0x5bdc55455403288a12c2ab28a2862c3342d6bf69866a910698395594d55288068c05fca52d10b0c5c5a618cb92065f508078c8cfc5ff880843d59783b8512d20822f55abd9650695ea43e225d684891b4c04141c0b59aaaf3a9785080aa82cb1d02e22ca18fb3caceab38b222bf5b86233844f30cde15003c42e96c54da53714 0xb43607efb0612074b03869808299aa2d01450554165459431f119c5acd555b8640021d5c5e2b6e9b0219b33556955a956e0b406b04874738aa019e4bba1668024cea330264f82cd16a1df3315545008c905a1b0359419f069412d3046778cd5533122292ef095ee338288c65938a3163b106aa8945a942e03816b3554bc2840) (l 0x293bf1c2d07a994618fa661ac1251ea59564413037dc30b715004da30bb925fe6f1d128c2c5491067fee48329018f9e6897d868f0e6e0cfe255465497b8b6725e6443c0d389e74103d71c2828efaa861e019a74eaa65a06bfac72ae9c661983871551556595e7463278d0a28e4030a2d43bebb1fad92386b9210d30cd5559710 0x2a889dcac1cd0dd86c6617615ae06ae4b4383581602cd4ec42c356208109103b48a27b32b2c54b17fce4a852826079cb222f57cc186aac28e6b1a16b26261ab2e159f31462823c3a98ca70912bfe27244f64f38bfcb7f2881cb0a1f4720ede261e233d634074c287d655858957cc01ab02ea4c2d047fce95ff5891307154f4d 0x298f88e106498baad453516393220e2f9e6e196fff5ad8d173eab2a4487b4ac293170e4857d9dc3683d71eafb8810ee614c7c0ac18eab555541144e0125e12453baa138b0092e4c8821fee2f96feac2888e4b587714cff0412b2afaabb0a0b38adbd589a259548adc7ca1e6f62561dcab4b41aa0a2168e5d95892b8bb930572c 0xc08c22b8d5526462600ba2c1e10eee14c98f8082bebd958563d57814fff7755425a8d4d7577d56257e56a158f15de473aa3d520823b3540f5b5c747ee181b1eb64c6df16086cb07668f4b30234a51a8ba92f391601a90a6040461fff1e2c5feeeabb8a6ba9acaef2ac2afc2c76b3daaa681281d70105756265035e0ebe975502 0xad5f0315012282e20814d3ba81148facc0f20b0aac4acead4ab1fabf6a8badc47367963e53ce1322049d46a742e910315018aa8211d5ecf64fa52489f1f378bfd1d50b818feae9981703900e0c951510edbbaa6d17a48804de159416a459095fa5a895036114331cd9d58f54935a101ef4e0a453268980642c1e1d9103096638 0xaa169252e08c2c4b2e0134b12e142c022f8e09096fc5d8868fad55a64138c4cbc87eef346d29604590a63e25c02685a16fe84ac748d475b940eb913591400500d782e11b0469612540e9b59ca2494d5fe52656264e004603ce32153a2c891229a3b13c882e222a8bacbab18ac7ebd21de464a9ceb2c23032572c6ca973270012 0x78353803fef316b281fb04b75269a645822ff98d56601f7218ab528f123c83bfa1a4b4a08d6541decb3aad2a7ffce0a1dbd173cc05377ce95ff58954ca4efc6722a9c0b38ac08a6faa34b0aac88a3aa036ef31b0a3bd2c88999b6640aa03e633140f58025f299aa6e2a36b41906093608e2c28a6faa062822e157888b34e5211 0xa29c4a71aa9aaf4abd4af5aa3aa902adaa0729c4d2293b1cb19a65b8ce13ed49619d5ca007c08b57ad58b23ab1897860a3907d019409bd45a570e5ac54c0cb9eb4b42aceac2000542a011cda65a4c08b01a9a755ad0493179322c70b23299ea3411d5231f19a0ab98f804d524833fb589f168569153a1fff0b2a0628244922a8) (l 0xd2aa76b260790209ca96a55ad5a6598d5923411f53fdd205dc9d882e3d09f1703be0d3de857a13e2e02a9ffeb52a08a4909449f1f378bfc9219639ba6d3ac98b242c6681b1ca694cb24c5e4cab1ca8a4e1e1c73a0616cea904e4aa701186cb6575c00ca511eb2cd0ea2b06322003aaccd8d173e9128b811984cc4e8a5bfa6cb1 0xb08bb1021e3aa08a3aa902c30ba313d58755e857a55ea57ad56d581d5df53951c2b4a20a9400686a250cd95c0ab19d245279215c671555bc5ad4e8a340234d94c31a2a7434d54d57a15e957ad51d548156d50394d25cb0b9a301f04cdc692e58d952e64e00b55abc105a62de27414d3c8816f2451d49503d6872074c287a50b4 0xad984ab299383612fa81c0f16491b3a5854272e0308d05b2a480861b404a08abd424597d40e4675e2bf40e07b0161bca2622f5290afb292043813a82eb694f9da1056ade13c1200215f600403924aa25ffa3b39356485bcca2c2251552d68d351a16f02347552059d14c30c2a744f561d57a15e957ad56d581d4022303a1854d 0x20ec98b8bfc0e50082621546b64c345c78a73c452a9341180406cb903284aaa62c05089c6a1e3d190c558c0801a8a73c420ab022a9c57101a263b01638bea600e56cd5bf8bfe839c9430f0a1663503927af6729ac9ca3327e5f0e1e56c921c4d90048894e250c020316450fc07b18bd61c5538a94381528f8008299b8b04ad60 0x599d75a41c8ce32061d81eb267e295d4158d9510dc7eaaa2933b13ae081c2b3be4b332cf2af326f01e4c121c181a41f6afca825eb504542d4ed06017490e066aa82bdaa010ea1c4aadbafca2175c2cccb3c2c660194c463e2b32aca4a082bd4a72af700c56f41644d143050ca591ec0582003026820012ae5c53035204558143 0xe4a4d12574e013a3110514ad32a7ab6b5e1c5ca018a972003085d56a2202c81ca820b060100802c18a01d183b2334e4a217df0505961554405b3c389d5b2487136515a81fe0115b714af6b432caebd9cb6b2b28e88f2cf414c1d913aa480f163d16ce81a5b52a18430305f40f2e6d1422cd2a40a96140cacc16a030fcb5495f0 0x6617a82d464a9ec1312b6b04aa82a870b5476a44c3402c3a901c73cc9bc14406d5f600444bd345fa18859bd7b39814a2e833f3c8adcc2a1e6f624a80415aad76c40b323b42340481bc10c3680daa083c175941a7a46830c3ef38bfcfff74e33a4b0cc00f0d553959fd452797168b5a71538596d670503899b0d43c798c06c978 0x3410461e6c78792692c33b09400f4dd70202284ea9d29066105948a340de103394f157aa23b143cd43ec008026c3a506bc8a74b41c85906de396144bb96035288da2463e001b7bf0730c955f79857624a80415409e0a4d1daca0d3ecd5ae0782e58a9aa35378288d21a6580d512faa836a470f050c942394c60134348c3b8511))
(n (l 0xc3cd8f0f10c5fe3304c5f16adaa82bb6ac801e28c5660e69c6401d369a2485575410385670bbda758e0832a0eafaad9aa07bcb42a450646f03d7382fa2baa471a6580d6115959686034830280a413d80b1c5f8e0faa836a87abd8bf8458a13179c180a56ad2beeab31c61008826326ac11d80414cec57ed66f556de2ffc480c2 0x2e8d24e0ae9c58a1e7d9003d5200590306408b153478620061f5b54361c62e500eb85b8090cc70419507528beab66a86010082ac22a3b0e2199c0b4269951552394e16a0ec8cd3928d7f86974622003de382987d541b583d4702baa75166460af6243d7ce1629f75269686956653820168c44007ba5858c020a6762ab6ea1a08 0x5c059f5540510d4405128d7aceca0705e4feb29ade6e9876a196e0a9269f2cc2b3329442f0da0182f826a657133044b70328208a20059a2e69a2a0c12083c1e8cf503959d15a85e094c2269e7c0920bc448a820906dca422a4919a627654ed4a02464807b41daff4128b578d8d751dc9e553c49aa3414f5d7134ca09a8482495 0x27b92bc04b70e2a9c5194465128daa8601005a0524080031da8329455048d8a0d65751a0d8287ab048a5d1f40381804021ab0cac6ea5012310d5b246058d5ed51515b41e9c919784f0681b403010157c0245711708214a21783a55733ad14424d1dc1ed1d2a420b833058560e54383e27553f3ca2e83d614545394ca0c3f4c02 0x1ea89ad84f58a80c2322dab052c16a918e037d54ae095020120082d082555152105b0460d0118daaff4a5d416b3fad34a1f59fd61a5f001d4e407893541958e14e006b40d444f7b7a26aed8c55dacfe918268344021a8bca1d65b59a54d80cca6567d50381e19f4b715c5680601a288caa1aa8ea1427d53603329859f153554c 0xf0820902a00f5ef19b18abb041e7a8b3fd0ea919c5784d59e596fb14e0a556df715712a66f374e33a4b0cc5e51cb312801e252a9ca197382ceaa2938e6de285024d43082d08b42a81c535683502ce2a71dbab6c2f069b45d696a9eab300308c905ac18a0417607870ee045ca882d4548d0c050a1169b44d8c4d7db82f297a1da 0x1783c0615a0da01045101672d5145d06a835851514e53294f534d061879a02f0820902a00f5ef19b18abb041e59fe87548c3d98f14920ed43c0b54b9e3440b9ea8714e40c55960378129eab404207803b741289ea71128df2ad5f998a7072b64f29150f85e8b2f09e0c34f05153ce9828ba0f5851514e53294f534d061879a02 0x2070ace177ceaab3fde814944a4e0ab57d258676ba801ea62b64dc9482a9a09b7bc3100180b43400f0a82324dac8d6393e15735c80ba3d9232b48ab04a2006a2f85cf4b44e1ee4c128a412dca8a327c65cf546bf404112921aad5ec9821348aa310f6e249b0b2b198262c66d93725b0226ce3a92483b50f0108029cab2e98219) (l 0x43ec13250d004168c87bf086bd00783d9486a0411041ab17a9082d82319551494fff8297c45c4a231ee434012dc4aa3278d011912abdc972526e6221c2ef108949d569455abef40a2aaaa9000c104adc01e0b403c010048450c08704a87bb1caa2aadcd374a340230c821b0217143e0d23d15d5c12af504354eaabeb2ea87a30 0x28700f109522017aa0836881b74a198272237a332a0e17a460b6c2c2eb8900db4acc2c5eb6bac2ca441065065444064ad616870b8820da206dc28676c2fd465d4f3487ac5ca69818f220a66013b596155041604461456327a0800780c055008137b486b22a80609510d33459fc2286083a1d4433d1412b06010f810d84013771 0xd10c918770a20043e390e6ac4d17e83f3e7c57714f38bfc387bee070b0c464d44c45ea044e205248b81ba2830792881f58394a3d36a3c42401b0861b41eb101504440a8eaa36a442db5b882b1d41e8a3103e189bf81150083804b34abd0138c56dc5b655db58796185465614545d7a41f6a7426605c206270540aca12d222aad 0x4d4036cfa5f984c0099b32672a8e39c809583a2b5e4e0c97bce4260ea279955ef045eb81690586769d153713e41e9b50900fc2186d07ac2051115044acb122a42a8fac66dd1c1514d1857510dcdd50b0d89ac1d0572154b535947a37804561714435410d995562354814d41104354f751c83106396521aa16a18026294d9451e 0x7514a40f418d46e784b83975c04ca252e86842a2cab705a16fe9ea271658d25400abc230f3ad1ab1caa4ab19d26f22ad8a9442b2538af2805cc56d9188883095449504c46a9229188e155e518bbaa261b10fd51884e1ce8a8dc1606e27355d5554171e0f41855e554954443c5a26ac905a28a83e59a1f4d8caa8ec1294534657 0x2b1d4208a310564b6a840a478707f0a7164500d268ba81ea2d066008ad5498f57921ad24a187dd4af62a54b44abd2a0003233a8c4a31ac84b74ac80b418ecaaf2915969064b187fa8d47a55c4158ea10251882b25b5420193d161cc2a03700234aa3aa9b0380ec0588ba870a000b044266f3aa4cb6d2943f8538afa9eea0c06c 0x2c0d6b50040120a104b8b992a233aa47a8bd69699951f99aa4d92dac205381fa90887e64cb80048d691f23baaac28f41a546e71e142c514155e118a4d63f54ad4054661245bad65a4191ef48228c4271e65d6a00801a9710563a84114620ac96d508064f45833a8dc04808cc68795008d260205a427b9b8151ad931ad51f5b88 0x430da0f5a084c9430fa0952558bfd205e0e930387ff944ef7aa65c76ae9c66b57d25866007cceb1aa8a4f792be4b4cac5ea982c56a972ac6055bcd4e3be15a209ac828230b108c27367c1266902bd8b75520a6f1fc20b11f4a3016e5e71c607cf63eaa03900823ee1242b648b62d0f5b1c60c0272e2f502370cbe4e4c9fa9749) (l 0x954ee5312321a87c53ec44bd20549569348944218fb002225fb12541691b941753cef301032a931f4c29ffef101653683d6820834913ba4097663cca710988381e4a207f8b15d3458cbfbb21c55424412a2a56f44c39620eb631e60cae9022a03700151c55d45baa261b110a5188ef28dc160ed2eb0c78f12bc41e9b509002ca 0x5c134aafd1e610c3694e28a8d2aac59c281040b39503510e2a81e0ca275654040a6dd2b954a56631556821e60ba906a915d1440e0430123e048da56a53410daa3528f8bb32774921f0144288430b6fdd90e2b4320c1029df5044e3a147a2482f02aaa08b4861e4412a4b48a80647bd0f5802a510715448c62b08e0c4b17f9648 0x475415516833004576a4c7abc92569850c3c3659eb514836840654a51bc20e0cea86c3409b0d0f0cd502b774f9aed04a83948165f51c54a349f06dea81c289e8f57bd56af047642d7e613054d1c570461ec885689da557e8029c4329d54e28a8d2aac59c281045101672a06a21c55023f28d0b698cc30f41150b5f984c153471 0xa661252ef296a03071809bd149636a801e0100872aa42a912a52b5c2b14ac42af0b13ac50b14ac54b4f24e55b150fa60bbe235ac546b50c8246954224daa4497d4f254071510aaca020cc572a94a836840654a51bc22ff61c29b5ddd2540cd0daacea86c3409b06cf048687808da02d3d3732a35b2638a870a50fe14e2d4a31 0x2d20ca88abf0b9a360104078efad84273ec5935a79551cf02d166ba1d24a9b28f5a8478d5f65368481042a2aa3328238af1283c6815c4fd803d0575da879a840b839a8e0b1baa68bd18487ad4ba106ef2bc45ad4da208047e7c969958d95da55a95f750701428454c55f05f380c3620fc8c449fa96c0fae9295104a498165844 0x22b82a4866997aca06ea555407dcaaa9d4a336e29092057d1412f2a9a078945e3c41e8b927c84e9c2378b6bb536a479a843681707751d16f854e17838d546e71915de5458fd1e6284368b8a078d22a40b9237a4446c105d182ce54022191b0122f858bfd2f54c55c45038fc2c76a9b2ba7542c62a9a2f30005498274698d2480 0x9655403ee9d4a31485b712157d55e6508bc6b4105e272b17b9a01e8b927c84eac2378b8bb5042479a840b83c290aa3aa8e0b7ca8dce982deeafcad3eb1e2a6eae9d52b192a6aa918069649c8c08a2bdab435bd354ad5aa4ebf160f3f22b4a9c4090c687ac58ae9a2f181f06a1520500ce6b9a2a0141ab57e8f31421b41eb05bc 0x5861a551cd57140f1a554857246f4888d820ba3553ca20caa8b1337e98c0f8352a90a826735cd3f47c03d6e2fa8405bca8048a592723022aaf6ad0d6f4d5ab58a39aa50bf160f3f22b4a9c4090caa7824343c47515d2b697652898c0f8352a90a826735cd1500a0d62bf47c0a107ac16f8bdf42b8a8846c24866997aca06ea55) (l 0x3135a9904d96300253636a943b483ef86a5e6093c8b028362b6726c4d72bf4a010fb644c3c2b40489b0125a43343d3754d55b959a01e2e8bb727a96ba8fa1a4908da2d60b42a838a622a491899a94048db279447162a178e8b28981a78bc1b351d55735cce26f328b4c944854cda6503464f08201239425108c757c29e609171 0x5c00d9b712f59417001e5845715e95888f7aa39e1aa47174354dded5053c5e3e45ad47a2e487c594954058014c826eb13a83c4b97435b601e25cb280362b7e9b0b67049622f61aaa588cad3e9f24d8adc860bde1540100f4a8a0141b259a94d076a9483500c60049e04a6c6d07df528769364be1c4c0fc650b74d3850bfc7e52 0x67e310d46753200008051ed65b5c0953b5a0c8f5579552880a814a3784daae2c9401f9c0170b8c18d2960faa462e30c59502b91501ae51009a04337a990553c3548fae869e2a74b7baaa6e5402836ca0946b64c825bb148c02533b4836260ad628643ed8223daa261e012023326c04969b54c85eaa9c29b8805fb264259088a4 0xe0a830ccc74ad0ac80a216d39710cf551923f548e2f79891f2a80b20aaf8a693e883f388351294d2070513ae4ded1744a5743a4e055811663290ff09d79d351280e07f55fd462d5e1187b943f59f341bac69402095058626c443d8a99b64ab12a8cca096abe6a0f1b15713f603e41e8b828d0a64000102a3e2cb8aa2aa78bd18 0xbc1dc05bdf0406b60280cac1a90ca41a894d791d489db973498767038038513c0eb5428207c966382156af9515d38ce92c33003efb5a6560a58256b1597564e552d452760de644592161e551d5495cc858a71e22b86293b3046232a1442046370a421a2704b6687dc1545141c5b8258155a4faaa6d025735aa2a6ef4175906a 0x9c60d462af0732626d4ed26f15be566ba51b7a7f1be25d129c60d4a3f1894a372abc2ca98321c1bacb19e2ca513c16aa22c5eea12d76a4c3ad4ee1a8b6a9e1041c4f221bc6a12a04f370c040fca8948970048962af8571174d0ff478c885c9c13bb366893475a4b159817029fcba7e8f1910bbc0a0654ea02098f2883da210f5 0xe4b4e28602d04c29e554e0d47a90a489747d0d2386a0e22d0016cf653cab64578962b06a4128304a562f764d02e9e4a128f8a62274a641235b8c905a0cc0380207e5b5143f59f341bac684108553136f8ab6ea212f15bb54cd553f3213b2cf0b7fa9502296f457c55bc5df1306a295785014450c3c6c0484d0de2928bb7adf12 0x7d02c24a542ef0bf7a1d52aa5ac1aaa22918ae530b5292cd0fb207889be88fc1cc70d51650716fa9625a8958470d418686cf598d51045ef3ca82692c33003cf556a2c6448e62086017a89d2a84b68ab22b202c82b212c86b4f254964f572943e982ef60163c5b2952c55b8b980805d044f65e831a093b80d6775bfd4322f0103) (l 0x277e72932acd107f32d1ed901825eae52a54553c03f48fd6a44e028f01083da850a8d3058a05d93e481318f84282e42ea9b9f8c0eaa0fde4595b28040b4a12a42fc14ba591824e3da96f42ba54bcc195e0f5cd04137a50e113078fd01218d0f9cd73417f9509296405c61546504be3c3d2955adf1862ca81335aea99c380bbba 0x441e326296d14fd69e46d09552202bac0681ea77a2f4910099a74726acaa394a90fd1c351083f28507014444897672a42e695a2b9e5420ac4ad9f04e160c50891eab90e941ba6187a8eaeda81c199e1058bde4d531767f3c92aa62944f07aca6b19b8df802d3ca95786ad3ea71e2cb872d6eb42aa9cb11ae22af8286685621 0x5e351d4f370d5202083558874410e9d06187cb4a32aef4038020c038e8385101c64bf0827803f009ac1fdcb1ec04586532428c9115c051f153853e50a05f8f31714bba84d4160887d95336f15c4f2a0120a028eaa4aaa0bd191ea4c3b27a95c87474c667a0e1050c3c133ba41d093156605c2a649c09e1959425a51d5502b4a5 0x44e1ad46982c502ec9f24098d181d541fbc7c2141721754dcfa2c3f0142165473c0b4a12a42fc14b549042356125cd04137a50e113078aa78fcafd1c358c14b1ed52716f49e1423e022949957c0c19189e02c4da154f9cd734541161f80a15b2a39e17f825f1e1e96285fbd0d2390d71b554dd47523d498784162f764c4350a6 0xa3e2a70b51a3e50a05f8f81422785d92e29774ae08d50dd3eca471bc554dca804851d550523d7a328091930e1e9c9e002cbc17004bce8e407fb372ee42a8ea9fabf5aa4881e6e194580820d7204186c550434e52a43f470d4420fca141c0511159ca90b9a568ae79a88a8415895b3e09c2c18b52af00e52a4532a108192295f 0x46fd5295cc8201c47a3d8067cae1fa386a912a52bf30982a6ac2f30e14b82473cb9510061f86a20bfca811ea1d2e2e9c67c1861f26a944eba2aeea020533316baa8eb5a2cc7320b42f08502400c76a935d4999189e09743029a47215527980820d4c038e8385101c64bf03ffbc013c71f804d60feed819168b114194c91222b8 0x80711e88953d8067cae0123f470d411d9295f984c15356130f6532b44ef814227845870a5c11f8ad96445473cb9510061f86a20bfca811eb710e84e290cae9816b29ac661879a289837ea94ae6400e66a644531ca0e5e1a1c5f0310b1ba8847a340e1a8a01016890482473c4eda25972a18ed2253a8465f117e0a5917b9ed06 0x8e2ab63aca0aa9ab8de0123141d2aaaaab92b141fc29c2189e0023ec220a12e704a819a24576844c1d4254a7d2188116f3613cb7807295222981a06e1cc34537ea4c3335322298e5072f0d0e2fa52a062cc82c6ea211e8895340fa270d44ed8a01016890482473d12cb950c76910034ea1197c45f829645ee7b4191bf54a5732) (l 0xae02cd8e6e0b20d8394a90dad0eaa4aa9ca4f4d9ea349228509482088a31400fc0b0b7e4787c40a1554850781b2502b83f15029413625d04f3dda01e428b6715a1f890cbd70a08b0d075cdc850f0d19b12e8079da2ce006317aead0fc150458fb2b7d4c05499f9f461924e292eb422efc8f0f321862a9eb082dbcb49448d84 0xa749a861f4981c5e80e02840ab57ab8de513d76b0da9a6337f9433c71400f4abc6d6ad58716c45985452795d65b58c555a55716c5587561e5c396ac5c7d723542b02775569138f2459611029984eabbca5a80c1c6586b371ade848129aca4aa6aa98a882930a0115459555dc59515ea226e2548a408ce52594541b5530386541 0x3702d5ab942ffa8d0a05d954c6701c15c066b385489dd248d98972bcc15d07057019a04dedd905fe8a6e8150fa86c4a917baa2aa6293aa9b29307510c4a81052f046e0b081140054a917beb0da87990c5315b6441bc41e82129b40e941d0504023f3a749aabcbc1861f49bd2a071a30156000a05f8f315c44ca2e90b2874a8b 0x8427eaf565e0ee2786dd4f249a3ad27eacc0a7f2e05d3f478c885eba5197cf3011000502fc7c0167c4f5c4ca5712f8958091721704fd4ba68749930e5170b2b26cb2f88271499525961a51281401040ab31d5eae37d36b342ba8189596fba5e54528501f08b28b01607030ea7e22fc14b00556f44c396266b631e60cae9022a 0x3e283a154a4d292aa4b2ba60cad26a1879f085054c6701c15c1444adc34b5303803695c78619a1419c1ce13db574a472aa6f5227749236625caf808627815d07057009bc9503344e28d8fbb20bfc36298ac993ab4320c102a0b5044e45147a2482f040aa08220950ee5312320040e855292cae9832b49a861f17bd264c3ae64e 0x589a2fd017f950aa62a6ca390620c7dd15bf3f1c8249bcd931276a7094134a21a9e6020915750312b2df74bca8a50a03e1164160703400b1161849c51b1c867c45f82969e086002af8082132a542bdeb961304f0f8a350fb112f4810dc4584e28d8e5402d50bfd3651c831063ee85bf91c54554c52395932757d279886a47262 0xc3e9386d6af52895742b831d5d15489712a172a8fc11122873954658117263d286a450458190905004458b24c270ae82dc8a99503263d28400d48a0141d15108a68a5df91e1f17baaea4ea990c495c6fa2d59318aaab49aad4f4e2930f8e2944e0ba1e522bb218203c2969002d43004c529ba6a3da918430ee278fc87c721cd 0x8b5c49593275722a716231a71430f261e9b5a51454501140e0089ed064b1899ae4c1a8f4ab882b1d426ca310564b6a84032782c0e01b06e2b8398687ae8102e72041a3c91cc04e628946c71026a3199d484551553146a4acc88eb1fe2a61650a00e01040ab31b8de892895a2968b5c49593275762022af45883871be735a0f83) (l 0x407e5caaaaad26ab53cac1a8a927141040aa35256644758a90a00e01040ab31d5ea89788891439caa32b94a7ca261432090d0fc98350328b0d0726d46c7a80120a062c4e95c2e5668636ed53fb90222c592613857416e454cc98a97d400a0e8a930a210486878d414936a363efc8f0f8bdcc82aaa91ad4f0b2d14ae37880a256 0x212030255549510556af538af2755ad035091553555550c3cc82dc168330045ceb3da0c8f7a4d946266c0581c09950d83715c1cc44bc121a1e35174081739020d1e48e60273144a4e28d8e9101b4204d46313a9958350a850d85108d14b17b91ca14aa98a9b28e418831f7456fc925bfd275dac36a512ae857063aba2a912e25 0x51045ee7aa8c8208c992693d4b896e35b9168c50cc12e37dceb2c22054ecab52d389198240a3141e5445446398a421c6fa855858304cc2300949a9ca096cd0f930ea6aaaaadb2b68ad22ca6b2a2caab2b2d28b4f2595662577562d5b75410081f02e840d8795fe0b41ec830093b53153f5101462aa05481c9cc915d44aa3e849 0xd4ed43c0425158f8b987e79a03ccbc4aeae70185acaaa7e22b57a850bcd5002df5da8e70d29275d2ad4f67a945928b0ca932a915b395615801320502fc0f668b96bc8f145aa7c017fa489457231e0210281785017ce030d883f23112d6b290b65843eba765b91510518a0100888abaca94aadcb7d4baad44ac23aca0c00759d9 0xfcf7ab3b988ad5eb672850bcd500bcb616ac5ae96d6505bc9c51294f016526d57836868d53c0a0a9d6e48b4340d30092f0be14255cd7c6be9b22486814782841f1730fcf0497d2bce922720bc3f59e6e196ffb1936a5528a09905a34c0f06685aad790a0104e991b1ec088064449129ac51ebe17303ce8b908276c0b2224894 0xcb1ce1b517849a15813baaba8152ad638fad62a71e50b602a2db1cdeeb52557235b7d6d95ab56bb50cae6be07c0245712d06e952249a3ad284acc0a7f2e1fa3c6442f5f2c3cb35ad7ab0eacc65bfb3cb30aa7858d6000a000d485f8cd01b5d3017fac6b000502fc06d6535c8c123c042233ebe0d01785095732f0421a0527087 0x95184c0f20ef29d0ba454c9435105e6605c159425a1056368bd2440272fa99feb53aa064c3b50e8e22efe99c5b59303c8078aef287aae9d06187bbea3d289aa3419353fdd9451ad4ec4171e84f8b81df069f2e2bd09f171e54fff1e565f577957852484a24f8f9b86717fa06072bc5289c031056338097125ac17205c9d40370 0x56954be2aec05161a51c375a362d931a9953c4050a7d6d050383309750d1433140b1ad24b3f0100a0f5912e8b42d4ed017e2403481201e500aa006141e5538e9850b41430f64fc453eb4c2bc089c54cb654ef1e459625d55cc9c28cab3a659c115e41de55e80e2a6429a7791e673a1f1172e90b9b4051953a6580456c68b9fc3) (l 0x2aa2c1de955527de27d6325c9f3953f1c913e307427be106614b2b55a8a21a8aea818cdea1779ba741861e01884b19c06b89ad62a957902d64b90ae50a85604eeaad7271e52a4b2e48bd9d82b5e2806bd510cac5c878a50d57305d7a02d0d917c368a4e2824343c7e19028b467e001ec8802c8b6e28601004628d5a39690504 0xeeae4c124e2f8f88f57dc3d81dcc29a33fa92270efa595021b77d5dc5a990881f55ac4c0a67f8f83cc5314d1608b04fccd327715da53687621c902de2b6f560feaf4ac358e0a3daa0669bbaa0725c5289ca2dde5b5959328970c505948a0611300c54500f8a6813c620a29aba4008697d84fa936adfaa9ca816d150cd40e0837 0x4609dc870601d87654d32309fb88616a8ed489868058281665e18adb8b9060d58071c5905944c0324aca3e2ba414d0e0f86894f37a54b6794c9c2689eacee1f9ea82f305bc736d1322a7899040050548df9a7abe0e5817fb9cb619734b5218de0724ab2aa2a0b7d84a2ca24d6565cb955045ef4cacc2b68a8ac18f2f57654914 0xa2e82e905a49719564ca451ad4034a2285400074a29a8d4a8942f5038333d05d073e28c0a1878660908a55e44b5a2e46a85604eeaad9271e56b5faf6761ad7ca4c28c72653952aeade2808a8707c23ea29864a7b1f6340b322a7814bae1cb1534782a350a0990d22075d0969550596128701651a02612b290c1f148e2a2a49a8 0xe021142010430218505a9cc2f56d929dcb096d75bce82c16f2716625b59427f008e707281c67d7195add72a5aab38f2f5b0d68250c926518cd0add221826a0aadaaa39c1aa49ee681a47a24d56595008a0a19320305aab062927052d30a34055421a0f764381c1b752814121a1ee43361645a16e050c02d040060b51281c0f14 0x8c9896d655abda75c4809a905e2fa366a11fcb9a560c508c68442b792d84b6b2ad1fb5609abc080808c5a0341a659a541eda7814ba90fc25ad5a7504978fcb1a0500de8040789ff9f952dabf089fd85ef10820fc0aa96c020231e755cd68708cbc1086a149c21c3f3c4a3f2841d9ca3647e110069d4aa3000c12dae46d42d0c1 0xca6461a0ea14c717c70007e22fc4816dacc8140b6ad38b48a5f94184b42141322702dcb1c0980ac97948e41eb4eae6eb5fab50b2316a0c0238e32635b5d4aa3f4a5b501fe1e0b4008026a296e526aef4146afd269d4801540c12dad0c1e02114201030b64a772625b5950c050b5d416f14b2f17a1a852100aa94073b429144a0 0x2143accaa5b084094119342db8ab57b96a516350a2509fc6239f886956145ab16a55b256f85bb149328bc331555bc5ad5eaa340236dd44d5ad555454e856a73966959a966c56795a157b948f5a154538fad7ab96a806f642d10ae379250204ef3454abaab42b8ce60b962d7ca71e6aad6abb443854acc8140b82d3ea502cc01))
(n (l 0xe0f5c7d6bd5cb56c8500dc554b5a5514685bc08d9e56856f5513569954e8df2d3cb34acd4b362bdca7a1fa43f0aa010a6d69d5061443281ef407b2a6d51050ea5b1ed5830086c7a2f0e9b5985483c0227fe125db519286804766adbaa7fb954a2516afdab6c8e0a9001f8181f9404040536b4ea830ad91f94401c15a6d47e220 0x1901b41d6a6f54f0b51ad50cd4bc1d404fe0d14184fc2a902826439c201901ae5218751200a0990e70806406b94bc027f2405a8d6a866a5e0ea027f068a0c27e1018e7b7b00edc29dc05bc13da1458e0b9aae8ab1a0ed69897a3ce94a2e2f708ca0982ef9a16dc572d6ac5bce82ca25b6b1396dd509fcff76956a55b254a2f8c 0x15f4a3d4c8140401ce028735ca43166548480b51ad50cd4862cc0d141858900c705be9c428b1c17355d16625ce962f734138c08ef859a16dc5daba214b75282e046efc8e3aeb48ea6a83d8381ac59b96705a3d2786e17e3d17230020283070b156216ab5f94c64d580fb7e1595cdaa0d2059d9d9aa39864f6f3b80905bdc8566 0x25170231354cc5eaa5bfac6adbab3cad0ad6aab22971b527c8f52b539cbf4a9a966b59b140e3dcbe1860140591d200542010f882969003650dd4a0f9660988f602374e0bad204377d28f489e8b45f6b301418a0d83850ce6989407da52a0d205915639b70a210c9dca196dd59b571202de0972176d4cc01438aa56d0fb26f53a 0x5201779da86403de5e911c59932a85aa172c705cd574598973a58bdc2f5d19441c152846db566c7205529645c96ea50c0b3040534b4e2d3aa07f87cf6bcaa03ed5b96a11df0b442d92b6e2f88bb146a558a512d90a7fbb4ab52a945e1987871ceb6754820616d4a9c10cd69423d705112d44c5c214560c6440885599b1a2e7d2 0x4b57283eb3f2cfea21a5ed0b3b69d693520055a860029702030f08600819c9fd4680467fb905755a594285bea28bdf4a20fb4cb43a9547c145a4e92d2ab4d2d30b312e6ea092d0080245d05c80a2c0ea70be002e2ab92be4a2e2ad5a5d6935a514285bcab562d2d1821a94270a8edf2d3cb34acd4b35acd8af72862a1baa78a5 0x6084d9aaddea0a3c1e17c4040524080fa490e0519def9ad12a0facfcb04a88430c8eee2804a1985d7b0d6acff710d0b3ba4d45b5c22e0d10095855a81fb029c12285e80c8cd8840f19110c010a6b20d94b78ad32abaad2ca142df5145c10f9831490203e92421a1c85b050ac22ff028cef7cd68958216095b0c0807877146838 0xac343917c0195750263f8108e0c7caf52b143c3c0a9a1c65ac9423516d0847ed143b2fa8a1b9361585c81d27815d60302005a295ea0974940a5a6a2f2ec5b016ce50a171ad22b4828c8f45ae66b870fb424018160a57281802998295ea0614e65eabe1aa56c94e2de79d0ac52a55dd54d157a840a40030158a2000a0c8e52ab2) (l 0x9a503fdad5a317345ce56f35b8d40ace3cf14a95107cb25031aaa6b540a1408202927195232487d263e6b5d9c218c52c159e143f198f462e201b94d804c6b956c160a56a8781b553438eb59a825ad57ced45b8d4285c8b1728c3b023c667713ef35039c738bd493145e3f56b1468642a6728451a011dfea28b9fef6228c44367 0x4a50426cad6f45791c2a5d8450fc40a4d902806780b25028eb294014938ca919f409131806945c7561a0dca722f826a81946c2ea04c7f0211c18f960a56aa683910d0194062d502dd46c83e0263f86b94b052b542554d14aa7cc32ed45a0e8e5021c5245ba9f40a162ff0f0e3ad66a122845b3aa1084b156b100fa050a19a656 0xaa92752ac10b17ba34a8d69f5bc569a484232c734213cfe35a0e5595680b903c406fea008387588c1fc4aeac44aef0a238285aaa8e794432307f12bab112bbc04814ce96aa8dbef32860f9c0b75179792d8cb512d48b4fa865db2a39c68b6a2926b92e82b0a0a5c07eda02100701e1fe406fa28d0b502e2e0135bf85a9ac6a14 0xe6e278a2a3da833f4aac95e32a31039a0a81de20fbbeb532d4ebc205257a88dfa228bcbd56c951ce375b5d493145c7261b314e2fcaaf4b58841eb4fe0b95280215c05148029f184864f79d4194780b8531f6ee28853398b1006c27c3e869024029b4343901e3874597c3254bdcc531b6eb2f507f9018c9540379ad8ea39c6ab6 0x5e3b59ab24788401c18297a5cc471ce46aeb875371ff48c2a94b02ec6ef17a082f210070d63922e512c732451d76386a9712aa309b954a54c134e866119f10d1edf6c29a0f2f2dc534cba5713c000f6a0cfd2aa3d2d44a996f98c40e682a8560ca1b07d0003f847860a390af0194842ea2f4b996b1eb4683974a00023978282b 0x14bfea01a906b07324f87d15f4ec28ea80c00000abc3051c86850329fe56b363e1d672a8f042da663fe891f778ffa57d2c0a3aa141224cc943079794aab89e092eb779611d548a29832fc9954835839927c3e9ab257170e0385d9330fb424388410ecd9777912acdc032e46044ed7a552aea5bc46154a581763778ffa289ece5 0x51103b0c4184a0310c67fd5b740aa036e1d52c4b864a97f129fe406000306bba98897953954b4a6d45c51693cab56abe673032e5a6700115c2a4e25328ae0e06c012d84c0299d1ba52f14b95b5d48e68ab77a885f2f88f2e0414c1d9fe1845aa16a45a9960251704013407ca9a58654485a915ff5aa55845a954763a0b472cec 0x4d75028f128e4ea45591c3a83b0703b0b4a28143056dc5551eb15c801e7cf9288ea612a687e162299c08c4f5d2971058bdd8b5165558b83adeaa28bb78b4eac0ca2d27a16aa5ac16ae59e17b3b956e0514bc83822dc2b6aaae6da3d6a5c2bdefe35a2eeb7525f93bc00be2a183bfa8761585c55c04a9686f8b0a956a45309546) (l 0xab3dc0e5f8542af2283fb175e0951482a7027b086b145f09bf50a82a30b9fee03e4503d476dad5688e389e219c315ab60e1a1d8c28516c380720d2831c0a33be9f587d61e5f70f92f26fc2c450d56965a516a155ed5a7882883e2cec60db7ab54af0885b52b29641a07602ce0d348a6b2c8a977029643b01606069059041f309 0xf108bea2d27a16ad5a016f45b4f1052e9412fa2502a3141ecf1bacb859b15be596900201119c70fc0a1cc30d69650cb030399463067edfa96ea5faa687e1002011186a0600a19cd0d4647b8d6435713f3b54ca98a5972e0e6dfa96ea5faa687e09950c86b55ab89e0778beaf42dcab882cf4ba92825f17b883f7aa945ef98a2e 0x2fad46b5228474d7952e5cb97ab24a96070017b152fc224f594569d56dd4b856f96b1522d50e0f8098dfa8a661297ea4528e5f8588b4b282c120d406315850280430d732cd6530940c0b8029a1a8c8e2a28a4a1c0266746fd4c252fd7931cbf00d569650c0c528801295f25008c9984a35133e200a19cab14647ecee55b8140e 0xace0c12bc098dfa984a5fa9a2af928e5f8588b4b2d28ab32e2d08773e810e63f527cab2f8c451acfa38b47ea0556e291f4a2f570ff981cc03b66902da7ed26c7010680582c0b238be560a33a62c32140a201f25008e90e2cc653594c2535d40c0b84c814d0d6e55bf96e05a894647e4c3550e00533a086f064c350314c2c5ee 0x462f7a8d6a45a994bac2360f1e5ca972e5cbd60054083805c5462823e9a5c697841ac6dd4b855e565c5248ca7af0ff2030001de2f0affa68d684abf2971aa2df8f4c56254b53557feaf50c5d7957f94b81796bc684a46af1285a4207d3ca2fabd0b582dc0a057a6a825f2f2015e1021ecdba970b3628462f703820fc343b124a 0x2b12a5a9aabff57a862e2fac8ea1a1d87c942b79567b1547605770c5fae95ff055e443cc6dbc2aff2030c02a514688bff7c9432027b1594d8ba571ab8a49f26fd0883064e1899028006c3239cc4eb5e5753500986b72ad44a18ba3484d6fe5b814667dcd4738d1755afe82fb9f2505901410de0cb828c3510fe0308d29853110 0xfc03049861a814b194d7599977ad60b57ad5aa62a818a6d7baeaf563d67956b12581c005ec54bd18a08fa69676410a961e4324bc720683824f594569d50526b814a2f9793b388410a0a8c51bd44a2fd59e15c28bcfe48c6f7553ddea958bddb759b15be5169662a01ac49e151d5018000ef17857fd346b4255f94b8d516fc7a6 0xa7ab95db6a71ea4b42ab10b332b3500c41f9116f2571bcc85031582d5eb4f2825f512b14b2d2865c326288444381b59b14a55624d979921620f0d8fb28d4dc804efa1d218ca2000a69cb222c96b792af2a0f17959401b2e83a68fc24c31140a58ea6c2cccbc164a5ac14c650314e2b02a781384a05c80a5c17ad740b57078eb0) (l 0x60632908a642c95bd5426014ce836fc26bda91022d5343fca6aad2860bf857964abeea042828ea52d3d71e815b82855a9ff57f553602b34048361f05d157b57d0fbae8651cc04288060c8aa3239c401064340560d40ff3555343055e190681a02aa00c1c0408688b81de919388053dc8035360096ddd5098050c7512925aad5f 0xf48704400e00893568a562d41e438949583584c022f6a4408b59cd5c35cc95c45d194ac06c4fd3eeaad094008805004e2492a4c3b073a07031d6943f0193cf215aad82af4bb94d06aabf8a1e26d58e182af1f7504b06a6aaa6860abc7dd42221a22f64abeea050c7501144a2d5e4a33453c09c30e1f6983587037283c5b87fa0 0xd6e70cd682d6bd152c1c46eba9ac9eb332f6592156af71bccc50315a2b959c7ab2d44a3904bc33282cbcb46a8b898e520dbcb01498050fc450078bf2ca00d9741d34c32a38ec6a9bab332f5593d6b5532d40c542b4fa80140b5a50d1df1402a241a619032058a932fad351563164e53294030315028a462f161d5855078be2e 0x7e12670c0286f2d6cbdd6323bf6b5ba860e21c90b332f6525088be70a0990ca0908b0ea9c30e14772dcb4fa6807821c03c5e9bd00e00810d11752969eb8f40adc142ad42000a26c110e8054e34fa00af80905db0d87c17855fd5fb5d0c10546b6254e201c449a22b2699601c92a183ea6b5bac90b332f65107c043f6a03abfc8 0x54bfab00a4417a6f404e7758715fc070a50fda86c2b09fa5684a004402b77419a3409b06cf048fdabf80e00b2a51c312a1c4a4d835261f681e42c55b4593557e5ecef404bf80f101bf6a0161d6f82dc0f1c129a4bd1da48416e5930213d36ac70af1c2fe1382e4ce8b72ac5a01e09400f2283fc80cf04a04e1740b57078a9758 0xc60e060c8ff2e9406d16aa11a920851ddf8ac8ac9ca019a0e67040014d594235c299ea062a55c695b75388020cc4c2a512cc65142f4b01202d4cc59455905339424390a617406e0b69fb49b1c041a0581642b03b1c5f39801126198a2e00a59cac8ab1ea6facccbdd6a25dcb27282093d6b6533540c546a0e187587051ec0f0e 0x51586a0a3f8cf580814191d3346f28b47e01300a12aa440b340112619ea36b808263db3029710563a85b14620ac96d4327848a67a8dc04808cc687854a712930102d05f5d2140ff34b44ccc00ea25e2b28a8209496b95107d6af34140c574b5dadf4b532b24a097d54babaca8b312964c3210c848ad71fe51f891136486a520d 0x79f8498052d153896662460a7e78b082075808906b812aa44335643ce903abfeb082d1500d72adc2862a7100401fe790b55330c5a9f4320292098053d218051863aa48780ff49306d7320d034855401838085f16005450f9a111681d40a67404b16a7109872813312371beb75107cde57e0af202ffa8473c55786f2924afc2d1) (l 0x4501ba70bba0120f020dea41c6fa007e1262280bb6bea814039422120a04a8b7dab26b5c29a2a062a7596574d4520cd67f2096d5158130880c7dd05a306a4709359ed5cb5ce95cc5d396075840224d57257922871bc447b7ac56469646ed517098222c9315e405fc5289ff5ba03f1d34c5afa43008a0374e17740241e0280e3 0x299d0034c06e3900a108974074c1c85d01b87312670c029512bc5191d0351ca8acbaad5f012b5c0a1508590e02582947e42080c321a28258e564142c5a4c104a8b742ad5e7100e4aeb2aad78ac9883e8934b5d694e559997ead7cb5ead74a183e18a69a818aa5412f088c6655a515955145ce2799cdd01f8e9a6354a43bd218 0xef50f9ade87d33c40ca1b1802b8df5c2c6148b2da9eb52e1c5fd8eda4a8aaf2fd55abe34536a8cbf82519fac6610152a790ba533037a8258e56414e21f4ce8732f486014618ea921e01b5d48358de837a81c0115f2d7aa4c7860b4981c69837a8209516e8572bb9975d59554036cd6af7cc41f348a4014f8c2489bc14b143005 0x1815b60474d6f52f7c201700f43ac9bf51d15cc2a8140421980f0040605308fa29fee350cb5b4c41fc88f9ab38b8c2e0ca2e052f33921b556f25c856bf5af96bb57f96c0528bed64347d7ab5e2bf2ac70d450316b2c04af9867b028074159a94035c174d42b3ba7a6c32b18a221ac7d404e7e588d60a5840224d572579228111 0x5bc96c0586b71bdc2a136d51a36c34ef2eaa5602e94a323cb4ce1991c168e4afa688870194145e5e4b87adc6b78ab8df0d66981c107e17588886a136d5b6108eb84e0b40f86c8be1ea53494121a1e3f0c8145a33e642c00200cd2e5c12950a830196b78aa98107cd8080d3159316d7089fb52b02810003f62103c1a4a742810 0x94544298a498f01f434812220626c1533991ab8de2e2636bae10b7c2e22b72ade6b5ead7eafda9aca5178240c5b0ac72045b590d1ef9867b12846f45520612053e3489f0a478164a162d50851c9fc02bf1b6af170a344495fade5d54b4a5d3143077f8ef17a505767f14069184c033dc15da035301de3fc0711faad5eafa10e5 0xa8baa7e78b286a06019555019aa673235ecc41f100c98b6b8441a0163f6a563482c8a963f0d553a94ea0106d85d611d35889b2cca0202cb81f00b277c7b150e224e050320acb800b0303482c86aa9d4a36b966ae0ac40a298fc330216040625308fb29fee3523accd5b4cce646a20f8b29f55c696c1514bca0085736caa118fb 0xa4dd57f536c29360cbc0e234292ee1931003634ef85c456e55bcd6bd5afd5fb53596f2eaa5612e98a323c32bc5a7d07ea59940410ee10e6e3527cab2f8c5cc1f47168fd40aadc523e9484ae1f9cc03b6690dfa0c82b05b4fda4d8e020d00b0581642b03b1c5f2cd4023a438b3554dd53a95b64acdf8cea8641d931659a96bece) (l 0x85c748a88ea4204a08ca5170850c809ecb3562d5855a39458058680d02bb027b0c8c62eccac5add497e4ef1c5f245d428d0284392bf6a67fdf0b60ad84a59282e87d4227c09a1685bfd783607e7e9ca1decb2ae25049f0e4a072c157ed6c253596515107c3075890061ae6c71aae949f26fd1cce2908830642cd532c2aaa5b 0xae3a116aa6605d80c1f65a59408100b8e92571d4f75700781980f1ad2a33e217556d6528c14f38d0c36c64b38d5437a96915be9452fb014c1d869f5999cd71433da146471ce5950a049df2b402b8de41bf9453872ce80cb969022bf554319968f5c382ea0480c0d457556b3511469e869d50a016b2588dd453514433e2b84a66 0x116e3cc1552965171c0808c7b9025ba6570d55abd4308b6cac966d2878b8b1a0bb1343e2b6ead5cafa2991b11468986bab3cda94d3aa011a1162338d53275c17502438d4c22e4abd2b809fc181aeaec2daca51829e69ac00a40292571d4f7570078078d694a519524042aa2ec060fb2d2ca5cf8849b523a88ca6570d55abca4f 0x764669c9442f976b4ca80400baea3029752f10104b0661c37256f22bfe507d70b882c40baa29b5c3d418f38c08764b3955430c94a772403a4d433da94a2297826fc51cdc761296cd3d6a807008d20a6da9b0bc98e6fc21009cb57acb45c957a570687d2a8c226438d4038f0d3575d5d858c85720050ceb8b8eaf477d28c8e09a 0x700236c14e20a72a8c8e226cb32e4532e816115be3118eb5825706aacc5ba00c82b1323fea5daebca011f81dca77a9b4aed2d70b540c2015ea2a19ed4a51c4142bf30872abd4a9e0acaed29aab5c2c04adc2be4a3424552487d29745171be22751b6580afc29d44b00d26c56b541652ca02396a3965921c061b21bc5652aa040 0x4114e0d3cc9ddfcbe616450eaeac7f90d69920457f941c70ea4b5308b57cb8a61c42a20fbaab2f0d303869c02a323f074eac3cb0fafc641e78aed784564d5511bea86a6a19ed8a15f8047397549330dfaae3792412e22810b509d21f5a796a0510c44b5c2b5aaed2a583695f8562afb2c040582d6c5402418cef5158ed2976a5 0x2a0097a03892d56af75565e1a77f2831f022f0c833f0388d066728c0e1a700a831e323c3cb10ac4673ac60a5972328814e45ac7d169246538cdfc3254be045e491c86096b14b92af4ae1a9fc5558657f12c891879888161d5e491c842158a5e867fc359a0e9924651029c8b58fa2d248ca70cff131dd4a15067c0e1aeb81298 0xae00a9628450a97a62b1975dc5443492fe671539d65a2e4abd2b8343e955812d24a99333fcd6aac92907c4103e29672ba8b44a88dfa9e78aed6a8184d4d433db14c3b7ae72a15f82af408a316072305199e8e514854a2055d96a2f356e95c2538ea86c6b54a61950048c3935102c3aa4aa60957661ca1d026bd302533feb251) (l 0x1e5bc942bfd214a558157a07518b8cd4f67038333c042c02b072cea0da9c6572173e265eea2d64997479a8156235895624538e1e5b196e05a856a35a9154320c4cb4c28a5ea41ac1cc80e40eb522b7aafbac46a694c9522beeb11a90607207534f635191f845c4d8511bea86aca15f864921f44f8e3784442610cf6f53ce0ab8 0xac50ea03af94cff04bb0a79a34e215063e16540a519a7022831e323c48b112c4675294af6c4aaba6617563469645ac17e420fcb81600971d6b25102c46b8126494ec6260d04448c912026d63ea19ff333e37615d753cd547122f1004ee3b081f288a57ae96d1575d4833fdf53cf0699a7b1a8c8f5f288a7069f540c9d984d597 0xcc56b14036ad58316945ee1e2040105f16e6415b0c68354a7fb954b3d6cc500c5a4e3782a710df912af6a2a5170ef2dcab5f2c24b04ad9ab65abe619ee0a81c097b3c197015cc5412fc95402d3a0e7722aa256725409102804e2fbe1e6af652966443db257155d4538ea86ccacc2b469004bf2ac9440b11aad4ac928884b03b1 0x503442e04bd9e0cb80a8cdf46294bf446ff2810a65452f9e86fab3c7f14922ec3f147aa718d028ea86cea452715af95cd529763e8e2a9202b2f028cef81563e5b0c08078051e2d5caa021f588b632806efabbca3338e726a92681cd5688571bc435ac25aad7b80f9140e59262656dfa5296e173c365be83e4ab272742900b3d6 0x2ad06c55b0d55bf299e8e56c25054e21be05474a94cb00fe22ac9a1f85cab5b286c7e94a63adf474282871006ad63e58116055b115560bdb0a3eca50cc6471c17a3c095ac5b1562f7b1940377d5de54b07f27f14b2751fe50689607014c3518ab50fe4cf22f7a6567051cce9514bdae53d23d538ce059256a86cea572725af9 0xb22653f11fff7cada838c1639da5115e01ff54500ce47288a5729ae09955017972a84bfbd14a69976448a34103e6b979c026b7ed45cf560857654e3b256e35a9d5ae58a569b5a75775514bf4a571be2f7c117035c9d74958ad412704845f30cf72548f7c6494bce31c42f5569d55044e92b15280412041560a60a3c3b0a6356b 0xea88af00ffaa280676394452b94db04caa82d29e74080fa38de0b2c25fa58e4d5e6b1328e040eb255ead18a08fe6bb5173d58215d9538ec95b8d6a758a569b514bf884bc34ec1500eb0a81da8a7f201063f7dda5a3d754500e5e410aeca9c6b52c95b8d5ae58a569b5a397fac627a75775514bfbe7ace010b1f3d28863402a4b 0x2771d8e5114af5ea8afe538ce19a760af7c64957ab790a0f40911a864a6fa2aef6569d006a8610ba52d1ea0b1dac2830f21641b4e839dc8aa8c59d5502446a1934fbe085e103cd42ca8d4fe513ac4ab842e94a519a703a831e323ff58c4e716206c917058e3ffc2a4bb22653f112893e38de81df2b6a29c60a4c1c6cf9fbb4ae) (l 0x757ac38e19bea0227a5308990ef5af9412a1248042f1258180bb2dc7550180b8ee1294f3040a3e27a8bb01659ad6a1575d76b566973151046aa15a958bde21588d7543c2aa1b44a53bc54be06812fb256a05a896a356c96af59e969c50cf7354cd48ad3ad82b3ca804038a545a56b21a3ca75aa354b0539d032099710af57880 0x659f9452213000f229ee04a70c394f05d436f83010da55447d760f9be6b2a5c4369565e400b87138030a78ceab4aabb05d4e19e2a610a2e4ad627d28b0e00ed0451b1c9ff0a02f0936b95ac58480101452719d558e1c233e44003372ed0a7329caaf32d88b3e2c1ca11b01433b725a530c7a528aeb28083414f957a91c84e0fd 0x71ab04e852380939d55372dfcd35ca0b1b9aaa31985cf079a950b13895e4541dc988b715031d8300fd653fc990c21e6a014b0e2fb2ca22cc830a7d96331d3863d0e35010c139948e2a6f091ea4610e353cd69e3e434d5db5870d3aa23e490fa0bc24d82d828209b956bf19146c1ceb902a46742825c6f3f161057a176a5b096c 0x9867bda8062fa08b66e85208e66f53d5682db0043e619ef4b77ac38a018be812d1b9d4723102875a9f4b69260530c7a52eaeca80834d4b151176b8d1843cd4b154054e81b7f72e9753507a28acc4de369d5a8518c5a03433019ef0ac1acd5ae53a1412cfa962a22ed71a30879a962a80a9d036f834009b96d3ab50a6607a52ea 0x605036a40fa6ce8541a56ad43644ca21b46a71136742a1e22756ad412250804e0a201c4f088a86d8772d50818084b1c82a1e6555a35868b708816ff530285b4a2e16bf9b567456c96825b6d6d8564e6c58bde725c696d753c140317d5d2a49da14005bc561e5638197cc33df15c241541910ce36c0299fadaebf9bc161d5638f 0x5d3752946a84710d2501245112ab38ae96d802041fb6d6da5409498f23811150641b60602d0781ab5b6d440232e501238800826b5a4c0eb8f471a8093e802bd8140accbda107d5a59c2a040f9eea5415a36c02836f888b141f05181b04389159c568d6421829c4d0c800601004c7d8cb382883e7ba8041382a84454190713de3 0x263db35b69769510000ab1c9c1402207cdb0ce1deb55a2396c29ec902e70500802ac726c5713c41f97927e95a128cb949acce25b0b9d713132d9308168359c94987a49c40c0022ce00976b2016c288064c54040b41ae36a72ace4ae2786c68d54c700b3aadb2bb4a802ac700317b80678ade4a2fa87d6db5b71442497cc33df5 0xdb6578e9d5070bd284500d66ada2b5aa59ba03f1d34d62fa43008a0374e17740241e0280e379f849881acccc6d5238c9f0adb0d7581d26cab10fc6b15814bda6d9499f2aba15c35c48822a950cf147e358b392d58a075316fa0321c4350e904369151173c144558a145ad99c048053415cfd46df64c81f3594505ff02d030008))
(n (l 0xca886b756e14f3f14e0eb1260147f53e619daab59a00f605c7d6195b2d6385ad95b7584de5f2c88bf6d54e219de80f0c84380cf80580d0ca11ad55b653499c7f93dabe619efeaf96d54c3532c5cbc15782fa639c9239158a86b24d32184255210f8ea65a8d6c8534f13ae57615049d76638b75aed4a89033df95e2b5fc6aa076 0xf0f92c5aad8abbca0991098da959d953666aa2d56c542fd83808a64acce22a6e1416bfced6735c8546efd157924721985ac51a5321848c94fd5f8d985255270c394f1a9f5d9192e741b7c5f483a9eca197a56a15d9565e0860e313db95a9534d7a22478db15220e181cb0808af5498fa215c6f7cc33e096ef5107e233d2d98b1 0xcf57a576553cd62669a2409540e008af56885263e775070114c8f1b62b59825a952206117d1f2a7b2ab4b3854044503ae3d456a71a8093e802bd8140accbda023e0308d416783631c8916de57c55f25779413221152b44ad4a846a1d2b1c4cb7c941304d9ea990c2235d66713439d95b15713db35c2d4215605448a9b0482b80 0xc420091b61faa15bbe619d66b205680cc28b5adc0c8248838619d10a7b2d66b2052dfdfd4a96ff01c0c9f30ae16adb2d66b2055abdc6f97906cc79352aa9fab4891494434b6b2db0ac1807b0abe867103a0e15624d81b1a853d945f461d42a6daac6b4366d5a955b82d141fc4e1a50956bd5a216cf53085bfa64acce268aa612 0x104c7ca4e2364ada2987a2abe4a0723c56b14bacfca0b04426730aceeb3dab89ef9867c1ad12a3632b5107c1338c5d9fce082795ad15b7500b8df1d28a6b856e56cd540c64364bc95627e81e4a08a101805fe41e3ac3f0fb249801028fea117e3c3cf65bcbe59117edb28c8e091382e47f901805985680780f65465f175a8bf 0xafd433007004512a4c7be619f06b782cecb912883f098a00afcdb24312ade59eebcb222fe1b5b59445f8f0fb654bac03d89682c0a86d6d65c817843fd4a8fb8652c0bb6546c287c58a8a14614068d5b256d17465271556a7f2e788854a8b95e41cbc600c7519ac5588b3346a8ced061f42a265eb3996ccaa436f56b1bd11201c 0x5c0a619c4a4e7b59e56be5a25403a32bbeb51299c3092649f94160884ce6159dd67b500e8aae27a22ed30dc504daa506837044358fa8d9299815968950096ff512ee5978a373024d32b52a7601a550b90a8886b0017eb4c8e1da0a6117e56994442581d8d6287501d68adba804d3a3976550adf134495f2b8be063cd92b66a49 0xa1499a90a102bf36cb6546dfd0b4cb6caab6f5131857cc03b1a9eeb59ac8549350ce895bcbe59117edbaa22e9122552510dadb0a01ec4a6eac5cb03a4d8c0a5ed1feaba15c35c8b9522096a541df5d096785207c401eea03a8beae059ad6d20f47915f35e0c127ab14063f2d23c8b082255e0c1476c945456cc5050c1cf7517d) (l 0x3e8129012029517985112c28b512810cc161a83f0fad5ea7f2df8ab96ac18347bad545e101aa04a4030ce5d55494d46050f29a68e0fd501bea15cc00c2b3502029eca91832f9695025203975292bc8e8101adc581084d408008e210c26fc22abc1863048fd5820cf29d519bca3ab9413e8200cbc87e1ae9b257214c2e80dc399 0xadf0a272a2519beff5108c288a027982d66a6d3a4621e5ebb02e88ae32d6abc6a8c60c51905d716aa6d58476163c0070553ed4528d6eff52a4e13beec2e58a2aa45c1144232256523b6faadfcab9751ab06b30283e8e1585543fd4f955e00c2055ad54084b8a450854c22c9508c302879127aca6a043a060c94d5e4428ba7297 0x2208462a501420232229680202e2e95b09981d95dc15c67aaaa80b7dc023203082118a94050840948090144cb0c2d4cb98186304aaa238409418570a0425952cc6052faf0aa0c3bf2a09380defba802302db4909e00b5c231c0b3c1ab619680212628214336420bfe045a2bbebd8eee2f0618c12fab42d4d3821cca05a667945 0x658616a65cc0c318255511c4b2a598c0a5f5e1542359a830f0428657830c6091a7042f85139982d44b59afd588cb3f9f31066fbfd4422fec6155caad7e7aa10b69cba04a7e2c64061832d6eb5c2d74b54ab92b632d22b4828c896560d57e1408006ec60ca28ac05572ea6560d054e753301f8aa0f9eaaaa2b6816fb80464060b 0x12b9f548b7c10b74adc6ecad54e69544ac268ca093b870c208462a1912cad2aa476d1c2b097d4187d594bae10504ae929bea821432faae6908cf544b465ba5406fbb17035821662df0ad189ccc16a25acd7eac4659fcf988337c74a01ba56c23b2a09bb028ac05572ea6560d054f98141faa8ada05bee01042315204a40480a2 0x35d2b24ffc005ce2ab0312bfd4a9b8597869652ca97829403bc2973e54cc0dbcb2b61ddc1183409b582ab3ca356ce5be95a3139992d48b5eaaa798ad6aae42d6ebc7a9143fd44a105db505c6e71308aa75ab1ba259550de4028ba96f95c115a39616a35d4d473cda2a5ea6d152b1671e1d9556d5c4a0104d54929bda88d35448 0xb2e2e64bc429246257fab529e2589a7a0032125bb9663507500095aeac00271dc018231c0b3c0cb092ca5ddcb31a8c4a63505d694b05ce019042c24a0b5d456553ab583aa4827fe54b88cfba1e43b8a42aab0ad7f6a0754904ffd845542cb4aa182889578400de312bfd5a94f12c4d3d0481092ddcb31a88cf092dfeae131142 0xfeaad0e3025000bbcd4bd2ea34012037810025138c40320d8700b2f2bfaa23068108fcbc2d6bd57f94b9f08e4aa09e6aa4511d51a9cda7421502512821ae17465d256d3b01553cd14b2e13114235d2b2c4d3d0481782a7ef1a2800b9c50520c52e811269696b76ae2ea037da0ad1908af16bf5ccd4ce138c09484146b70d84c4) (l 0xdcf4fb5558b11c1cb052c58b0f2af0619ba358532f654ecb371cf7632a2def52be5aa144e66cb7f2da4b84ab467fae7cb8929874c5269026ee51910c0644bca476d1c2b099141870088db01fe54fc15fd34a1e2d86f534d51184230b5af16bd5ab95ce5a5968653214bca54ed66aa3899154003e81779a973250d0191c02cbca 0xdf0bae0aa0bdc013b46003cd2b18a807802da8a822ddcce17405c51412a9e6ea450e33d01400c001072a4f40bcc3a1e80006a5446f9e8240ba16b4400380087f41ca8394003c0a49789936ac15cd573c1f8b735e195c2730de051e1125cf41d9352af0a840bbd75853f16e6bc3280deef2c1083552e4d52aab2893c0bb4f2023 0x1bcf0066ee218a81a8d06794aadacb812b46a9e72a09e74a450739c5432e85524f245ca952457aad584b52b5dd47a80020e508df47c3dbf4c4f0ad97520c54b52f0619ba116f2c94f083174c2f06185a2086c689aad4ef40066f69f44d5aaf8dc1237b26d3b84b1442a0bec20adb5aab1d17bda1fd1543284aea5ad1290eb9a7 0xb4ffc035e2826aa4238d3d17c0ec8c37915e5521560ce757409e930abc82e3e215060e0606c1913017f8c3119eb0588e205619ba116f24b0a527fe4da791c2a9e91808558339d5d027a4c2af20b8f88541838181b0644c05fe30c467ac162324b4ffe20561530cdd10401699230a5225e11ba95e2f088b56ac513986aa0ca810 0x899061e5093b8190ed3ca0a2884138860b9ab06cf801c80fd5af5c357fc4533ff68a57c496c45ced50a55e07984c4215220a2a25eb82ea44142c04030d4019c0609a10f54115120020e549e81799e80e878960808e74f0289cf28396fad7830c45bd7c0007915e256a9030b176a1152150307248a8ad7830cc656b0588d16f24 0x7821aa7a0ad26ad1e14ab43d4ebbfaf24b6f289cd096a2560ddc5f05d27ac1aeba530c921608fdd86a852a38acf043a2d51e5a996c05df9420468bc8ae12a273415b456b35a497395a855728c29340ec61750982e06425000c1095001052ed0ab1018aa3ae170198599fcb6d5587542fd4304d510892b2a8e7a9b5a42571056c 0x39229b5a80de01c18a410cb1ce8e59e94930a1a92e66a842e86b96a9b4e69d7960a6f800011f38a8c590940050524f50aaaf8bb85d27ac1aebb51d0f42c450004992164c556b58e0a4946580324355aa2e849c956b458826c14475bb273e962e4c5dd1040169912f94bbd177c19cad75001f3a5e11721548bcc551d50c5d0b56 0xad0e0980500df46a9fc3212b00987da0c884477890367d539355000c1b40a7807943157d0ea85a08a225e232b6ca552cd9f54e4d4b82806a7c643b8061e2d04209c284973390db2c345b86c0332280038c42621eba12e96b8faaa8e88af0ab912b2568708d1aa420b41385cc5c624adb283028e182808d96fc5d09592b43c1aa) (l 0x436cb0d16e1b00cc62643425001d401a623293eeb5f84c43d51e5551c034456945ced7855c89431710f3254216a3564ad0e0143560d512821d1aac324e00160a0205d72aa58b7c1e0ba81e48c286df0580803d35255b8a001809445d50c543560d5dfd4b40b821189293806051c305000128d96fc5d09412f10f325a8d798564 0x935afcb8190800098af154002881809443150d58357b003ce811e03f09c0fb483ba4c3f86425601306df1280c4c481b30cf5410f26a097c787a80b2d41440c1b41fc047e561c9a80493a526a9fc241e3065f2e8ac39352e0642500296d95a97e01e50c55f43aa1682288978c7425d2d71f548b190ee01878b4108270a125cce 0x840f03a21f1732b317067315528caa472b7e2e3ea8a2a16a4102868cbcda805ff5b4f61500e0b5010a9e8aae12002e2fb57fd57252750217143f71824eeca8b8bed47e4085c50fdc6093aa8e05112512972a8863428f5829553d1167c524dff54311bace6a86ac1aa25043a354ca5621638484d11b52a9e619270a6542201614 0xd6560e58a3ecc5101081e07c5cc3380c1343b6b7ea96cf4894bab1e100aa06bcaf30031757aaaf293c8744f1a95451165ac51f6628815530840f03e2e619cc594a31812a8fce28a5e094315fe574bd417245cc56005b4f625831553d1942868ea39cfca498080cba4542101ad41294a2881e025080046ad989057549e5660f40 0xa0560c9c15fb06819182af845418f8b31d104c2a9ef2cc586544798782d010818bcac3ac1a73baa28b00ada700a940818d89f4a51445981e02120251f0100dc1868e2955773aa670eac122b09ce26812892aa20a88ac22a0100f1c5ef0edabfea5b04a5d58f01ad0a8c8165b580950c4d6b3aaa9451011ad9495860c88402cb5 0x4282d0f0a2e9ab022c24aa9e98b9ba8e742292602092298cce0aa510c07c7111e207598162958514805a0af3a8c683e078b24206580d51064aa4f02a72cb09aae6b60080f8dd96025841553d295ca083b6247e55ccb30d921b5063ef78fd2769798b2f416fca5cc744fd23d035003f2c10061a580950f54596035b4e0339ae46 0x40f8a207808419382bf85563c410b980b65d80656013f22508954601c32b9702ad86a8ca943ec132380de04b4042078d29412250635241e95d150a00f8150de0327057f0aaa188f1042e6008da02a8c11445a2a086f231e0b40420789201f287cc9d798582161556c85a16c0101916f0a8cbe38a518856a744955478196d3da1 0xcc0f9668b032da6aa3a34a252df5bb57105a094431a14badd80656013f2255cb20102ac10a5b10c0f000fb8147c128d2894065e4796814a3108083826032e93a9bc61d1eea64000f1176628656eb92ea621800860201912d151e0b40420780f9152c2aac60080f81916f0a8cbebeb14aad4ee71b40c6a483d2ba2ab40280de05) (l 0x83245c8d41999b381d75b5d716531f0de0a08cd5424ee00073c53b47a961f5b40a22cc0f05a02103c342af81d0ae1234b210696e68f44d6ada2a1c2c10a743225bb0f0ac0aa50f846a509e4eca1f00ae2a506460abe155147caad9445a2ad6a8aab73516a069410a7407e5912dd87856055287d58046f4a93c0f9152c2aa28f8 0x1243ca130197499520547552f5ced77f5d0975c5cc155474655d2c5e6bab98ae7ca1435451ce8b524c038654042a7a9a986a2b438c60b540a56a4d0d00241310eaab03f848048242a18bb109440074985576367d08f75f01f03221e16aa968200a21044cd38250aa78abe0290e8082abe1731f1ac2e58b315f10017305d3c6be 0xd4826deada1343045a9dce472a3827704f1f050dd50e704411288148f014874221fa254ab98ab783752ad614c72aa12770003ae6a22eae98478a148741ad7ae1646559cb4042078d45433d5042b171d5a97128d9064478a1098bac92a29150558dd520f5dc9155f2e63a2066e2a8c109e56c2e463c0423665a20c5287f635a9c 0x148e2026210120912862f44003fb3055dc23bd43392f32d4a3ac98844d23a7448de0a0630d22b40a528838800fca04962d22a680eac1243ca291b14842cc6be8b449223e5d418d5cc3782802a6c6d0ae85510ad0c6040f1a801fda0528a22b84592ea848048244a18bc7883d462f8356d3ea962df1e0b4042078049d00c011df 0xb20894a00441f9b40a4887d68078d454335c2ea8740421301243ca90aa3cb46a894d7d2482d116489043ca4fa82529400a3c0f9196822d8da15d0aa215a18c081f0f293e94a3881a801f89048940004c0997d257bc1973f8eb26c51fc6213b45294d09ff14884048244a682c14ba241920e86f02a318b40a51c400084551e294 0x7d430a0cfd6f2d5c12063c3db808ff572857fabd6b8561137011f6e91033b158b64a8ac3ae15e9174691cd897e233cf0ad6b80676652b992d98bbd2cc8a4ffcdeaa1e22a89e7aaf32dcabed7612b06d49202fadf55caa459eae7aca103957f0bc9e55b916766f0a8f2c3ca25043a7963951c13b8278a5037543944af04a61157 0x597065f300a142724d5c5570289cceaf4add0b51cd0b58a833f746ae05b8d7d95501c4818f0fab823fc11b0d5b84f4b3cad87332cecb51c532b5df577b57a16e75cd16e20cfd6fad5c6e0564c787d72857fac16b95088eab9712f469b8158f684e91033b35af23a8272a5df16cd5ded665544f3e579d6e6550f125b4ed8a2f20 0xa8c5cf56c3561815221508fb40ca6b04319320913034708c317698616595a3371e1528117a54a97d65d18a160764f32f949726196da959f40ea842ea052ade54c142f7121e0cff2f530c4677880d0c27fe0400d58bb827028416bd64d6b1dad34d4f8a04722566c242deda84bf20048398612a9cb5915584a030143703717529) (l 0x9c7bd757524f523b2051d322ffc5d40fa41559ab196014cd4c308110ac40b0eaf4c82c46595a706be618287006b2cd504ea7c50424ff85004c4e4daba728bcd9d73b5d2148a0c2b8e50ce84137d7a16faa2550917371ee6ad88ae6a834775c1e1028073c2c210b7d53150bdc1c5dc22830ae354220984013999b6d6f94e62a5c 0xc002b59594d8afb0157ff0d5952aabc190515ec65f2069ebbd492f680ea2a3ceb8c80062408cc0cfbb845013ed144e264a01f46e840d2cc319647c2d515ab2e042175090dddc0a13420a262bc724c5c0b72299a93657c96e1505082ab416e254e16d2829be09d326abccd47b385800bb0b049876c2d60b5faf38bd7adbcb2928 0xb7bde082a56b16b9ad4031f19a574a5ad70576a32eba51f17015b76c6f301a7892f04c140192f2d2cba9a00bc514a41689ffea13b0b8921236ded558390666c1a9b02345b084a0893a740b3800f782f4eba22eaaa2f36e5d0974f55a9c0304fb55139d90c5e7259d14b20bdc0bad340b82b5a1075178015b315af532a5e53f9 0x5c178418b787f0000260dae2758a1624583560a2f0d78247c170adfbe853c0da02dec30b2e0d5e952a5e003a946b1c04f0a3ba2a9c066a7222a00bc520b54d3a75d1149ffd5548a744bdaa89cecad4f812445dd14d20d5891400250449d9001db1456ed2f283eaee20a81c7aca7963e334ae94b5ae0aed465a3c82832aa59406 0xb7c5bdbb4aeb2fd83f808a83d47c0180d7c0d6c32aaf14dc065d1e6c7072069e24bfa8506a77156a4249dd52630c2128166003a305a9f7f4917aaace6bd42e8aa2f2d6464a01862fd1ac50a248c50a2b8685978b59816a3c84e8a010ff6593ba5edeba1aea0bb72e84a21f84006f089d6245071eb380035735e89a3547554954 0xf56ba42bf2a0f18949ca2b8e4e00160d4c1ca4a1be2fc5bd95f7526877aa7d51865876949a1de952740141e8000988a57ec1fc04541eade0b7b19547c0180d7c0d6c32aaf14dc3dbc1974b1092f230ea93088f1167d428353b8ab52124eea93084a059c57e003a3c83953eb5da8cb5c00311dda0eb2c092b20c806756bae1708 0xd6b838261aabb4b8b80c415029b08523c828c8003f4e07da49836bf4095ae6f500bb0b10f50848d8e43b8a60ac492b5b186100944819dfca003de8b5d2df0b672f4cbdca89c4dd4935a9e3e334ae94b5ae0e0986aaed2e2e0a6c02c52cb20a00c04cc4ba9a07eb38a29482d534d856ce5e997b951384993ff64afe56bf251ac2 0x555bc7856f75d216767accf56c353591628d000141e588135534a9e24ed498ecbe38eaacd02f94946409ba807e030020f18a48f6d2831481e25004b4df7f2800e9e24ed498ecbe38eaacd06590500631481e25004dfca003ea681f1452905aa6964aa6ea4ffac739a80c2f931888b07d6f0415038a8953815cb6f08f8cd2ba52) (l 0x3052ba617972a84bf47f624ccbc3804b8b22a95cf196fe53045cfd791527fe4d554ad4f3d2a27e573c2ea6a0d6c615ce2e90aaa39145a1ccddb31efe2e86b7cadf6b012cfab77aefab78af92a29796fe07173baae92bab2da7c3a804aa004c7e5c5ab152c5eb6f0554f12ea4be17129aac94b622d72857ff5981a93fe3400151 0xc2605a81796cca905b0ee64f4a8e3f04a61c5cb182a64615ce2867e0aa8793a80df7ba88c9e5567510bf18ead03a8a250fab0819520c990214d39dbac5ab172b648c178015d7093714ce312d08234c2f206c610b69cbf2a84bf12665e12e2c8ab822e72b9faf22a4ffc9aa61c5ca8714393a80df51f58984320429dbac5aad92 0x32a62d144849d819f91941b389ef5012ea95db13beb53f2ccedc5cb162c56b182e08b26ab70ab95ca15ff3f58b9543c9d406fb897905551fed5081f83559d59cb5ea10c68578a6068a8b440eaead035f144a1f5a45465456a419320429dbac5ab61c5cb1829b8b4d24d5eb974b528920696a50ead22b482d1eb6181083d43ea8 0x4160c308117ac5ca50a87961c5e456605a89e94d20dbca3fa27a95178232f82a6d3c75f077baf1801bd233dacf2bba2886917a42eb6a98aad0e250c24fc0dac32a62d144849d819f91955f40d9c4f7dbc501762151e5d59717845fcb8b962c58ad6305a6926afac8b95b855cae50aff9fac5caa18b9f93a80de250c24fc0dac 0x6aadbaa102071c2c124c3b956765d3d58645900b38dcc81c1459015e715e31740b00fabb80e04a5aa5530d7aa003a702bbe41bedb50501638274c9aaf33505ef73a829b00bb0b30cf372aea7eb38a57ab7da93fe30a22849f38be0aa82b75aec8ab5fda2a0dbca3ff52a1025f5ef144e09473f8b662828b6550748c1e05a9550 0x6906c13070d522b508c4a7bd64fea0fa4155b6a09b59f7dabf8a01080272d157f16cc504a2406fea548310eb6524776201e4eca26a7714b81641abb5c5c01af44d1aa1702cbb8b4f14450a9c954bc3f841896bf071bc3e300172a974bb80e01ac997bad44c047a9536bef144e09473f8b662e20bb22d7aa29078c4a4e5028079 0x5b789d233cb0819a2a7da807f91697000452bd3aae63e1e254e99600620e93a4e098475cba5a832e18ba30dd1443b591c2ad4e0a2d9541d230a954540588bd62950812fac2093a18668a9f6a0cff12bc15ee56d600df302cc0f213d2806853b758b540940416c0f84e9a1adf2b3eaf2ea2978bc54e3055a1e2e5e456255010e9 0xb8aad92af0ac2084c45ea41a14edd5d83168af581b5855510f9a793a80df6f3ed5081f835e1156b49d2bd466ed98fd0d6f85be562c59f56ef58c1452f1a021d6ca4d0424b404c1b58953420be35b0b99387895674a0fa74659c5425c00117af4ea7f04a9b7f5f626e778aef21057caae64e1e2559d32ce18bd4aa6baea5b2686) (l 0xee92944ab96602e709df7a245590d64155c01ca24363fa5a840201857cc3fac7d6ac74e816706e695971d526a952e003d9082ff88ba797b059954fd798166652bdee614a8b4aadc7562e351fd2d4201280a093f34b7eae6ab84aa74aaaa8d4eb52e356a557588df782e80ad1806b16fb3cee101ac08b792f94b642df0bb62f7a 0xbff543b2ebd429498ab3c1cee15cdd70b5d095a3b2d40550e2e1894aaa0dfcca24558316894022ef29c65eab032d9ca16ec57fc0bdc013c88a57ec0ddc57dc277ae5d3cb02a06f6283c1bba4a512ae5980b9c277de89156435905570072890d807e0301b9a565c7549ab116003d58b8d7124418fcba2760b32ac0a81bd8a0f06 0xa56cba5544afa767ee9b2cb07a945b755c6684bf560648ba043e6259d9f42895b68abcaac04b80aa87c52e5ab7aa810a5da844ce53aab75840fd5000bcd42300dacb68a827ae50cc28f0553e54ed6cd5c357395c6562852b971aee2b34aa5a9945e4a318707c14065cf1524431200830b32896160d52c1633f6581db92c0601 0x2c3e1256845161b4b5ae04a50e49e632c70563280e1baacb0b892707062c26545d717695025c2808919fe1c26800c1d1cd04b392875a800788b9b96bf4ee228d3b58c6faa9fcbb25f156fe016ae27ecabaca0d3ed45c0d49afd316f7b9bf4be92c4ab4e00fbabf4258df8ad7c80360238365c16b6fab8c8e16f758296f95f454 0x5f8b286bf63a57fdff5e7943bd8253c58ed4d65e0bc42a43b07de17512d600565c010a0cae549652cf241c074328850ee228d2548216ca54b540343adaea31fa6feabf0a7f2ed540e5eb91623295e6b386500028296851a1c500c5c18ca96b5fd4229a5417f896716ea5a2504a1d6a395387e003cb47716f0067c6ad33d69473 0x822a58cc518189b5410507065c025dc25ec25cc000d1739a068a520eeb08533ff526a681f14a69032e2058bc7bb897f4b2a132030e768258c58ad4d0a3fca836ff4a8b9be2abcfd4a12fe81825ec0e0cb804bb84b98001a2e40cb5204cb8a512a50512de0d3f9a3d00b16355c03f030ebbd53406fe9483bac214cff2c4ee952a 0x8194ec24fe4ba7aff2a4ea2c6e8b56d85b32a8169f51cea74f2b0e866506aec131683bf892df5eabf441001ca3f4d6e7505df93530dc647ab1e2c7cb202867e8af2709a93ef17394550f375c2579f5d1d753583170b501bef25e817b8424b46adfeb80afb2a297947665b4f975e8cf2092ea40b8256d2d2a8ab6020a5558ba72 0xee2c9ea70592dfcacdaba72b15c708f550a01fb2d480ffa9041e0d4e3cc7f2b1c23d5d18e9f8eb19800ec20b238b21a3d52c7e2c762cc65506aa85419761d52098b412a8353082ce22c00728fd358ed417759917af5e81f55fa33b71eab15c45cd8a2c381f345c719ca2c78b202e12ba9ac26b062e16a4fbcbab73ab8cc1d523))
(n (l 0xa0b0003838f354ec10387075f7ca8d59869421306717ef351cf6c5a2544c1b4f78224bc2c038b7628b21c194428011062d9cae1a711271e0e1dd56216c161aa36c9e21ac130e00da7eb502872beb90cfe51a8113b5a7cae27d66a8a8409bd68b518fd33f9772a037f98bb9dfc8055fc5b6d7855d657d953ffd6a4d8b4d34f50e 0x4429fac7ca6b2f35e2d499f001c127ef17b95fab20ce0008b397504b4de0d67865ed8b852bb88da70001914949bbe14066f89a12961c1942603810a004418b6728c6a2294b80ae14a31fa618ba54811038b3c4a0d06cc080a2e2dcac2c2a0a96a7cb2c870651722a608500220c5b3941475c867f28d4b4a295a2bfa711383ee1 0x5001cda72680dfdbe0b2d8f24ca02385185ae2eb70ac18b672844b2b850786975b537170ae86ac92fbd684ab15844067b70e29c604c382afe21ad2839769ea3324fd63e535979af16a4cf80de1004e5c2b062db8a0becca0b29a1a5b9d4cfd83937deb42558ac22033f8a40cb880987055f63a57ff5a596d6767088097385d3d 0x3e85103001fe28c4b88692b4d022f1200bc40191da839b2a7f8cae8abe02f16a1aff98d85166b03eac140d8cf82c7eba7ac46b012c06a69ac01316bf829130599cca30858295b55197a54a97804a598caefc76a0e6ca9f86bf05aab11da839b2a7e26302035309cc2d4cff2cbe0a860d3fa740b3b70928786a84abe7eca8276c 0x91d78d550d4da754954859196485ee97a450380a2824eff2f70da17995c0d7db544f4ca09630e82d82980f821ecf7a9349ebc5d63e52e059dcfea81731b589840ce06f0fe02730b500170a8088316dc5b397881a74d34f58f96f352ce6d851de81f40aa06c67c163f5d3d6235809603534d607d4a1057f04e474131eca966f02 0x80129060608496c8039c3391334d5b619714c559051ac0cd140c265ce2b90a80de263c39befaa00380723af1aaa1aefca0714050514da7f055704b5896b2543b9002b04cbdd41404095853910e84a9022071654d51c37c820000f29753ab280b0702e654c031806f0f6a022d05510eca2cf68a1c101ad82c0080a9a860b8f0c3 0xc76b073e0cbdc4f1314260cc0637970262981316d8467e1cc80c02808039c713dbc54814b54942f7d5d6c15582e8506c5107722d0652164459215000a4ac16fc0d95aab8be18bba620030200fbd7535c8960a149582df81b2b55717c2f7dbd43db96055a362c6a654d354101b2e76494555910c0a3581f9149bf16055aa967f0 0x154298be72862f88aec6ab0073cb9b4adc5200b1d304098268ab2ee28305c7808bf64b901c4802f00a90a97000490bdca89932b0eb0b00fe2aabb25c80e24017c40a015301f003f11ee5815b0580ac04c5b61d601873f9d92e4071200bc03812ab4a7a20e0290486fc3815aab04717c901d00c01e5c09bcaa142d4c56d018bb9) (l 0xf5197a350f52bc0a81c10ef0a1105d4801d0d556be4f2a8e954039c06001a70b02b759a94706cbda976f58597055f7544fd8e4fe62e06b24af28a0b2b72aab164470b7aac0a87e40aaaa8018a62fe4004e2a701300f6a022d058ad134968ab29345597714e1f860bc8011584c0009215615812ab0560262f58601cfe72024073 0x9b4f1c00f5ad84bcbe42c30580f9804ab223a559902a167724a8145356b647429550c0401ce66ea2e154fd414a3ce9674501bdbb5aa56f755a80c002612b852dccb0d2da6b1dad385015c28305a8252bdd4b353154ad48b55280649530e4a5e554da750f705049e5d592161758617045dad6d3e717065f7978050cf335771452 0xb0560a0d9d0a13d168b2a7ec42530dc24554000c7de50cd605119cee401138552d649592d7be5fab20e5749ea05d6cd17794b51bc40c3575501be21a5011ab2b788800313168728803fe3d1063b034a9c68c1007ba990677860285c366b85000c13d59a2cae96a5d834957255899966a506ce6b7c1b9b1d4a6aaa8fa829475c2 0x56a086a55b006f254539ce30aa789496054e9575545238b0156a9660c3c98aa189976babecaee6b69c9abcc280df25ac34b0dae0ebb72e12bd18a5e111481c1cae7e15e7d54950696a755281f09e56cd394bc4fabb5ad614814d4bdd85a92579028c3f29aeaab901da2d48e95100c8d71403f5394185080b20f654d979059296 0x268280985320302a2bacadd82000c4c36f964287e9c6d5806625875580304c315b439c06009aed58ae380c54a13c0f805730a8323055e893b9c81547aba828c80937262da628f8cc52d7535b60b00a3261134989430166e735052003315059f94195980f560c5611c98b53a55d55148e2c055aa59858e6d7d63ac5061efa5ab1 0xc5832e14b84aca4cd4ae285813159987d9a9ed6fa5d6d5a328091a0c58c13ba16ed5249040105c4be2afb0a2701e504ff4a61446624b4a2e2ca014f94a2c2cb872a0d658584947ae1eb0f2924071410e651c0b5953959357935267e3a0c4664c4a6e1827b4a58ec026836ee91f600408d4e593164e5f054833694862cc0615f4 0xe636a290cc2251336e78267c5a4cb1bfa82915f8b84ae1aa66a57d42c186263045bad50612458c5c46b01c98c30b1598402d1e22fe3658cd51679f946c724a09cfca697165a61403e42fb6a2704210a924bbd4fc4c6272150ebcfa93519c803812d26a4901c5043995342820d596e3568fa450cc1f5133e1336f51cf0a45d018 0x723aca62331b5a754a2fa81426584d44d58b0169f1678eae36b0fae3cb20aa04069092e84b7168a1ad11ff582d5c9f9676004b4d88bfc717b15134e1198cad36b0f2e3aaa1e92b88ab2e91640e8c042405f51046a268caf2300066d26a58e965629098df1762e42aa40b4bb0452ba9248fa2d7ed169411957cc033f0222104c4) (l 0x8ecd508b8e2d3cb81ae72bb22adaaaf2846b915e5d76c51c175a80df08a8349216ed556d4ae4e0baf2b461984ebed0b079086a429c45a00ba327158084b0b0276a518f2872c03252aa7dda8274b5a75406f8817515c7171e5c7d6a15a7d79855c2cf0b342834ff114a972e916c47df3878183284df16c58d5084d822b9762b4 0x8e4f22b3ae16785e7560c135e00662d5e8985aad3d2f4002f6b22e0eb1184bf3ba98819d57ce80160c38c563b58e54675ba226003300273c82d4e2e3c17da7752a5c1bface53c19ceae813d2b857913c2988e69358b8e47e2f7028fa1088e2c8be72fc2b83ac46e27986005c1634ad88620bbd61822d46707c15de08a71788af 0x10987381366f8b2d6ea6d6435a2ab5ca2263016726b252eb6ae2f99cb7c032a01be1413e82ce4ab02ababf1aec0a572ef5ced5a3eb943318f04a14a8c475011a6201c217506bc2d4c31d9622b8a2e24bd9aa157925ce96ee5d955a35b955c52b9c528078150a166752d667709b29e9687531033ac5135c87040bac86b435419f 0xe3d3158952fd14fcfa257515a8d42c58b150294284e00461512264c85aec26dcf20d6080b62aae8a3ca7cb4b9380fc55f2a160b6e3b23597c20a9015d011c294377c849e2034309ff922e04a814c40cea745121e0cfd027e0c21b12ed0bdd2867c2a8d593fe217092c2aa0d2a45ec856a160c3959657594d6435a2a80573faa3 0x1a2a7932d50b0fae05827425e282778275be646b3808e95a0726c396760528e2edc6daa2987961d5c0b049fbe11c69403ce04b7834f26bbcd0c6b2153aa570650eba9d7005fe17d657c8643052d7e0b01012857b2adaabc2b009880588716f5530dc009bb1acc5153ac764e01e2025fa8b0752dd044813c6542d586d6fe7eab7 0x92b10acc6aa98261188fb2a31c0d7fb52c03ea84905810bd6061cc4b2d2aa6e96391f050a14e2c16088961257f04e520bac2825e2c3a65de96d3ee15c5fe356aa5369c33501bc035ab14926140f18b1d6c1f0be1d57b50896f9596d449792c434aea901674b8e4d0254ca96200266c11d8110ca0ccde08b02062a67fa47b86d4 0xd05d50a8329665c2448c2013732b8be2befa740b3862e952be66d3a507518ea8c49d011a1b8020c7efe2ca61858ae011ac6956c58fae3aa17bd7008d2d8b1a5c7d71d50b061e2ca926c1ad687c6576362099c260d0c3c5942c035c34b0eaab6e09680ac717da55c9420520bf6a84484e40280445ab7eaf2ab77ae3aa210ce058 0xaa09000c20b745b0c8932c533945ab7eae64b302892a9e2898000011f009a14d654582225aad400098b424afe09cd194133e2885ed4b7e2cb8ac204c16619830e19ab8bfe6a0f379d775aff16a6588950652cebc296ac20279af251d2351efc444b3f284d7145be70f009ac4df8255552ff6a19a915ec9ec5826b0a4b82c022f) (l 0x9fd977a55a9f30568a629304bd2f3c1d04e2d0b31060042579941e401ca96aa50ad2eabe729b8c01767514cb63948050a17ac39548050a272c271c33fa0de377d3c5d54dc41013860cbc921a4cbd56bf0680b04e026c954fb8bbcaf5ea1b284eac4ac417215de15314982e78c418c4bc2acea0a07404cbb32e20b4c04d986e54 0x247ef1950ad6235b54ae6d6b8aae66bbe28109554534085804d3b2e5cc56b35a6164058c296c0a5e901fbac95410702164a98814c142109b040d0ae6d4ad1cb2b8a2ca6517a5e84665ab57adf6b3f0102f6a98a1d09823437cf09c4c402b40984fcf5139e58f2b55d96ab537180aed0a336c9300f0aa48eeeb5e2d41358fbaac 0xe4d0222759a8052f492ec587c2bbf2d68a05a82448384858126834e6217e5fd9cf2000e90047fdf5988fd980a1afc44624af97f2a828fd862044040074e0bd6daa2703a505fd835111cf2000e90047fdf5988fd922ac05388f892be5888136e0bd0f082c570033b8397285c46377db8d4e67501817bc42a0d013ccd7e05df540 0x308528bc02091195e2e5eb9bad72a2128a68da960a317375ce96bc5a0d40818c14db040d1a398944666cb5c2945f8529ceba32be6bb5ce562319add7d38b549602870001f6980053441e370b67906f7cbc614140041299a4db6b7c065cdd7815a60371bd45b2c38acd9413c7d772eae50eb89d50046e22859a16995621e52c58 0x6cb6fa3f4a13d427881d98e172914d014c4e088a17fc94ecd563851670b5c283404d7c52db6138e41bd27d9ac9bd40003af4842dae1db6e123e16d3062ea404b5d3019f018a404e582f40bfcaaa4922486938c51b1da2e78a09cc77e5217709a0756147fda7228695182e40a8b247163c5a357835ce973b5af573557c148aa57 0x3436e4275dea13c40ecdcf10a45bbc52224cd07aa940602ee01250bfa801d13988a94078d062c609b1084f3b511d76e4275d5b37afd242a8b758b738f0fe78852721552a0318c5bc2afca232d52a274c49ecd1da1281238e946004b4078d8604d401851672b5caafaa0d013c3d5130599f28428c036a98940324840edc5b8c94 0xc578b9a2fc66320c426a1300002395ae24a898863f5bd6a118856c34b2376a8bd56b342144c02b2ca19400494cf172b5c496bc52480e2019043995a72ef4a5178340582c3bb5e3d741504dc5f9cfdea00b44e123bac887cb2f38bfa2f22a242842a4a7688e95cf10945bcc0eec38a13a63477da2048e4291d2962d29dc947e9 0x2aef596f757c8fd4f00c156c659442988318ac7b109083b6e055708632781888fd40aa182659442954fa56696a43bd06056e55ab540615cc397505df1582500fb958c541a61aba12cfc0416162949c5af093de68a84a4291d284ef84ed84d42600000588426f1e78b5e2e56b892e8ea336d3324d0940eec74a6a8c529801517) (l 0xa0d0322701368c066febfcaf2cb96ac4626ab8bf9cae6eac0a95cc4d75358f973a1bd43aa1b6c9ae363c0f79130e590ead8ce59f32b8026d8bbc8616fb0cae278cb62780015cc2a41bee751b23e066f255b6ddf6326b780b0afbcbae5798cb092f08d4d0e69d2a825844b99518c1362109b2ce68c8adcca030ae622ba8aefab 0x90a72cbe0afc2ae032b50097071a3f8bae34b9c28dc84e3650ebd79e1123e2e069e1f42195ff04eea003a943166b1c0596a3ba310ca0c672ea0d6272835e60aea1880c400109846b1756a9176a8e521509e714413d6310630c6516ad572fa8cbf2a2e2ea59b5481858bb54729882dfe6ab2154c2a279c92264019807e21629a3 0x10f8574c51cbd1d6cf5c9173250ebc6940e6b652cddaca8c2d9ca6d388c14bdc227cdcba813deb55835b4fd95d25406f80f85d96be3af36bd42c75f245454a56a46a15b88d88f2b65cdd32881c784df82549329b8c0269509e346c0199ba259e9b104eb90558b5367d0a00606f64840efc27bc95ec0620c81ad91e4dc839578 0x3f346330817c990007ed166d1e656ea0323e505dc245b354931da834d25553717ca6401b18be2a82603b44e062fd6a99fe512ca24006f3aa1ceedc6a740a80c083f3254ad1c5c84b20a83976058cc92dd83ed1b5d43922e54a07364e554b061659aad12b8f826cd9eba3afdcba6acaea0224e546122e810f2b114ab9148b2199 0x6b841aac5349ac188c62b1e00268596d5aac534eab2042801f80c05df56035db8d4e81501817b885c76b1f283404ffb501da270245717ecd518970b09fb2d6ba9ad4177a8e4062c6cd5208c76329fcfe1373ec25db25815cc003d082874f1880b9088074e6bd05ea125001e3182220c5d315d5d6d6ef5ba109f7034b46c65862 0xd6805a055884dcbf1ac58e4c124813fa5717d130c7ecd5b3164e5ef944fd96b5d41a6a827a9a9f13c0cf94b879d40c408d0dcdf18828359ac661416e8e870168a8eeb9a04486304d8842601fac42221269fc0005bf6500b40a8009a15aae9d564085003f3101721116e02c098074e6bd05eb53e1d7f60886a9d304c502b342cb 0xe3d77a2e501ed2976132c0091a13fe3c17e0b702725757e3504bb992b80bc12a5f40ab3aa716b62866425065d435c914d9f2cc0f6bc0d4813248d09ff1e0bf05b8f8d412ee64af31c05e0952fa0559d538b35800302c332129b3e85324500fc06147a4a848a0bb81cd2c03ea078683d13412b8e877a429ab000200842e41590 0x30035c20f12e644cf80c20f425d397eb51c2fa907937d8bad470be051ba07b65c5d7e2b85e41404fb596c7590d7d350d4725da96c5bbd4020734fe6d4bec02ebe24227cef01e1a125a529ec2c1f60fe41cb7f4616e0f450a05d0f81e50a738a97135acaadb82281320ac86ac426e58b1c98249020b044dc5f00e425f4e845258) (l 0xa9f16bf3aa04a1162e0008b9a92a154096e04e5392d02a1afbc401851f84a2c282ef3f2525a555c21444c91dcffd055b2108744bcb5f0141a7873c8a25f5d2aa620c62b1ed1f12b412888139098e9881ebaa27200cfebc4a832f7321116e02c05eb53e25402c810a007e41e86ba7a89c90541a0262b2dc6a3a3f063ea6b07746 0x418c563c2e9a4b49ffd7aac1bd0545403faf86310854e2f445587ef820019cbae3cbb02f18ad1e6caa9834b5574f505809ea6be12faeac92faaa01b7a351697235c7d75f5d4037073a92944f4b2f34af83a32354cf1f5e2d6965e683a1e05dca3946b10f44cfa5fb1c54263704c0e483d197525138098b2a513807f422db8001 0x8263a70426a4e508c72512a12abb5594485003fd91595b2683ae83a216875a3164c5089a09b6585aa54b8d85c72b573ebaa2eacbabadb2a01015bd3a8bcbcd2be53eb302e4ea99e46bb1aa049e55694ab3dd5140eba95064852865a2575c5040d7218918ce4568ade251177aab8414066f9586a381324e134655f2fa4f0a614c 0x1173cad1b8be080ae64ab93adb8bee2a866b33b5c9d5e4328e39358a7a32aa380ae64ab9eab2804fb7dae040a97b4a54b8b8b081ac289eaa5e11c3af3cac72ec7c25068e2ff76a103305cad4daf20c03ee9ca18fd7cbab28262735a5f254615083bb1a840dcfd798447ed9c5018572cac43bc16c25051c8ae76b6d2be736aad0 0x8641ea2bdc2f7aa18fda7f4a801e79025464509dab4aab8813a05fc968f518960975759518d79f52e5627deae02db2e4e3c3c1e38b91a7e6b0a3128c4b410cebe25af9212d51744599175457c14c8a87fa6662306053b2b0e169c38344505fed055a94986fa060c2e3e13feb359091886515f1085f6af445587ef834cf559e56 0x2c496ad951c05cbc287c68a58010dc2495258e8262905a456925139207b5a96512f40973ac5c001daad483822e5b2b56aa04b014fcb46a86be112bc7dba9650a007f2f2f9cb35a98c1c153ae5cb8037c38408c501b335b35470185e800ad00fda156614ae650bb52b4669068a9827e6299ffe2ab8bfd6a80cf21603b47bda458 0xa391036b57006cea99a35435fbd55e89a853820646c95175255ab9bac0bfc012215ff675b3d441f382bcc70148a9ac001816999494d9f4299a2807e0b37b559797ce5f454a325a1c0a92c68b482d22bf9a83cb1a76128b96caa0434b668f999f6ca8e0409b2acfcb46a86be4a22c098edf3fd69700083317333e5ecc2874b096 0xcd78a2c68ca8a43805039842ac13deebd524b40aa0c9945602640adaa1400fc944412c04a6df3fabd4ad5d2aeb4b6facbcbe72927bd5021bd6aad5e29ee14067f7d5924031b812c0910aff382de4283c166d20b2f2ca75d5f314cff8b8813ac5fcd46654829ac08d65e585949d754cff4bd38be996cae7a8f4eb292d22be9ece) (l 0xa0f9f808082b43ad5f7828a0b580a3d69250ce68a0b3799557fc6652f2f40bf8aeb4baea887e6550c4cb9f3e9d411ef58af356408528f5a497ca12493e4bcb57aebab6fae66a4900858205178871701245cedf3284747ad20b47285c8b9b849b8a67189684059612ffa955a518c1c15f29a6812a75e6d7655e857f35fc549ff1 0x952b476fae046509430815cab55985e294545c4d1ab9728000c7d8401edd655120262735d5f314cff65556af033bdc280cf7928a0f3206e1732ef5aa8490d227c10db876a857fb0d141e383a952e7ed49202facc402cb2b0ea07b70bbd6dc42c44bdb2d138b8b4a409f9ad20a394bd0d3b2b9cb0128894dbe7edc3b542bfd868 0x17e6508e8f5a396925d19c52929b7cff8f5abd7a55d6975c5b7d47a5039e13110227bf131a2a6ca002915a35435f1516af5d6949ed8dce9b2c68a5c2000073d3f297432041a1dc5f02f6dc220f51556d5f30c7e5e5f394ee5d55757599d72e5718842cbd62ac7057c319532a108ea6a8507e4f5068e2f847572820e294ae650b 0x5c7fdec8a530697e550ebce94c3a4169250c82cd0082543e257f15d6975c5b7d6f557a244d2568276ce04a159ea20f2e8efc1832b89e8138845ceb17841a73b3a15fcd42356454d6520a41826a02b7515f15431f9797ce508f70bdeac75ad5fc52d1eb572887ed01e7886f1a52d0995538193458166502bb2247938c8b84a295 0xa5434882a1bc0f801fba01c8001a7555d1d5824340f3ad18a1a0f60340590c28b0fdd405ed46cca87404bad1ad32a5d2c61d84948520a0f2c0f4dd0adceb57016dcf4a490d227c078e9794d2d9a3fc4aeb4baeaa876faf04a042ea2a218e583cf10dfc8a1a52f4a1a4882ebd7889b67079ef68cba14265e9434af25e95652516 0xc63904c37418f444b2964008db16d0898175305c79900e850f850d804f3890a174c48d4db50db176e82a09f3007fcc0d3d8adb13d5748093ba8e4a5557b5f015af501fac10e83666d3974f0008ebfe16165a751bec199412f0091c7480112366559a5a6169a5017a0337d95eb57ba5fad595502d7d0503809ecd49a3aca3a76c 0x45f0a8f43af5a355b364fe85e601bb44ad8ae559aae483a053f96729788c60c0aad75a5d50043dc006056132fc56814fe3ac9b148f2cc0a4b996d03809024001b40a898d0ac3a6ad44833ea00026061e041c1306bfadd08f34787317f2b892a4c09993a8e41b86a0636157df5a6549a4e88ad530268d429757202907fa554d43 0xeeaf72a362ab6ed1a83d74a84786f02a07c61d5d4b5baa1948a8b290c53abf4286442e80511a3c00c1c84b130f3a0180b26b6a1a3333d80d08e3a4008fb2164fca8c0c6f6aa89f72a362a25e0b05878abefaf66be02da7f8a822beb281ca7d7e956914523989945006085251aa19ee7059505829210a0deba3558d52a0b046f1) (l 0x96bc2820fe83610e346ed02a6dab38a8209cb1f03ea94c60138a110c1580264adb249b2041b6af46a300baf8c345fa0407f2695240289cedfb26ed3e85e6818b2e323a952dfe2350b5754fa0323fc175b2a9f8fac5ea4ff807d3aae5dd8a795ad45e231832060698b572f58b4a2ebab2996c02023052f088a72b2b36bb0afaab 0xc01853200c135035bdbaaa84c3c039971e00f6925a65098dcadd6ad226c5d7158259c17e95d81404176bd528f6bfa05fe480bf50403603e69c438289c530f2cb95063ef78fd276979a30e95a960972e8e5a4551552d88600353aa264fffbaa086fd55a954f66461a06c5369d9ac3804c049ee28f50685daf54a3da3b89aaad93 0x424d710a2b2a4eed18689a47406ae34848792496bf6cd6126182483ead3c1b7cc60c83cd215f4148e16feac2059eda816d6e95c5f34b68d5a4500152a817d681401e81cefd4715118f82b8958d4c02ee9200ee527581bf01bb350217c0748f0bb182a07c5d10e442d34ebdca6a1dc201031a16a981669bd493004306a6a09604 0x2029b653700df5d2546d5a81ddaad4124ba0217c0d204801002f4a2ac017e80493a574ab5aa3aa8602d0743b451d163a5ecd7645d551e0248120735300daaf484910624014760187fad555244250a330a2f1346a8d9a938b731c8852130318a3700493a40221208b712612048501028cc6010945d9c28bc4d1aa098009274b0c 0xafc8bf1ab5cae1aad5ed6ad5ca08341f502ba03340e2a5bd54c50e84c11a1be784e20ad011d147e4c5260931f6f179e0e80504e2d0b3106008458a141a776adb283c81ed814051b259a3a9a8ccd7f05d516aa5f4b29512bb0501ead1d5b54f1b18a3d27402808137a80298b8fa60373c65579f5acc3ee9446718c1a7c2a0103a 0x5f87a89603e3778b4b51e10c0c05476a01f76c532f604042e2b500932ae1ca5dbc0d06407fb2c9c1d6f7cbfd253119b82fc8a2fec6afc85431c9824040065c51e815a848830096924a594f1b95370690bb59137ead432ffcd52a529503df02825901016694a2d6d8f50482a153010116e542ad9b837903ad74801216475da7ff 0x2e88e80601c816359250109026514296c665a0f03c60df5ba1e6321642465bfa4099458cc296bc6290c5326cdba1e6c98086495620e4bcdd009c9ac548c9ff00eb05fe95b55239518a4e71dc15d20047d90b23aed3005a49f94a897a0563b92fccab57fdca3ea80cfeb2844a07182b72bc176d5dc167f55b9486bb6a810090b 0x9c7bd2002401f0e8512a3902c6ef4bd5ab24a02122ac01bee885905bf84c00eb056d1412fd05fcdcf541fc527dc14c24c20f8f3201d0a1f0a1b004e8f0d3dc268e803ab0a3e182ff56a1011d03489f14726d8aa0ab24b402deebfcadfcaf322607822c9019346eb32ce2da81a580375f7498d41503e7729a81c5b92a36ba1689))
(n (l 0xa4ff32ad7e7fa300a813350a2c31b8ac2424c5591c6cd5c951b5eaf50680b3e75717c640c773f484b0260a3b00c00c63419402ac7b8ac244cc939116f15db977153a80181584c9116f15db977153a8512eb00da36b83405bb88282c717c240082ddd540cc053be32832edaa966b05281fb28d848c43f2d76c59f15925a014b66 0xa25a8140968250c2260b3e75717ffa475b58b69802dbdd4466e4bf32ad5ffead60bfd2847c05079bb98e4ed10e463429037da01451b8025b8ac2434babd53324c1c5312f15db97715a014720e2989222edcb402a48abc25490b2a10ac122253c5ddde505159527768c3491769798b2e0f4c5dcd4ca6b14925982904974690240 0x940203402ba0af7c85717f745fa17d852dffd356b97e05ac16b25ff15b751fd5c6760ed8a18f80cf69804d5abc1212281c6881584cc454038828c81894a81ef81412c809a6a8e5b24b50aaa60202d6810a01463dc175d53096c29512bb0501ead3566a324a156c08500a6f2dc15d2004858897b2004cb7fdb14b266629dc6042 0x88d1e0060e42589878602c9b72c55e667b08e3a400951a25e3982cc757e95057a0636a25717c04001defd50959956842c856158a8c800b6caca28e4a0950231ee4ae900242c44bf6279c149e2015d8481dfaefeb412977b0a4f3d8aec77ebe702998ea0a4b16287019aaa566d385ca8418a958046291d58a98c3cc64005bc56d 0x3a8606913f2b04db977c5eb559458ab3416f456c5114cd508f6aeb15d19418a9147002db508a5dfc2bfd42b2a11007c378153c3500fec75600c12d8646392b850d1999ecb1577a5598380cd576158a87ca117ab51c18502a786a01faac3a8298fa80a6ab6e396d32f0a3697a1ab68bf80533db78adb2d2ca86562a15a8ccb602 0xb58a8866f2b0d141fd5acfc041852d803792a2bad5b01862aa2aa35c8c9d41a31d55580535c5fa894042c8599d9ad4e9bc5545238061ec0485b65e24a3207f52dffe95ac97fc5ac5543f09443b62863ee33d08a1f02a562ac0002942b78adb2f56b9cacfc04067ad6c5604d023261562b6c072516a15aa980f801f805cb53a16 0x204fd6cf51f8298e087c0700495a2b6eada2b02a1c2e61d5998e8982c161f52b8be021dc16c0a8e2590a88601d894cf2382270881475009352c346482d15f52dffd95fcd7c75198126c337ceb40d4ee54a36bd5c67fc5775586035a805dfa548053ffec75f514255e716455025a01038d9f3543e61aa4ba1911a409002064624 0x50e0369cc41d802db0c26b552b6dd6c65717eb15009332c10a1a324168afaeeabf4a96fe198cc7ceb40d4ee54a31ad402eb5ea402acff21611a6aab456d152f51183627e020fe95c08e51d23f3cbc38f5f2f06401792be94f04d42ad5a354268e8130bdb50c027a581518b3fa91c0c803a1c9b7ae40bd72fa0acaabb82d9512a) (l 0x56a156ac268e813083009ea8c59fd48e0e4dbd7205eb97d056554f740d2a89510179b0e02987a12f5e9d40ff1d83812f53a8b315b7b196b15ad15b458ab2f2e238c0ad4639e3ca89782cfa940aeb8be020016f80a85297933d8a414dabb5a82c4303ce38c2015d811b603ffc05a0d68957b135aaec780a303ce1d42f1e2f162c 0x2665ac017171ad0abbaa90ca0c6ce8160552a161574dca868b562d72a05f48551f029cdcae82b48471b92b30b8b2d0ca2d1646eca01dc17ff504906a89009bbafd6ba129d03733d52f3e74d499f0b0dfab6aa8e2b55051ae02e28a102de5077a2d164008bd22a6733afd4aadb813d20546863eb9d2d2e8102d0a7051eb1c2b1 0x996c020230a65ff0303a45088600c5dd7add2a097987d9af256c05afd50e392ae028858a6012765719c1a104b7fffd7d35f8178153ffcb3ecafcab69811d0c57f550393930918a1d2906d2379567d5d75a35403682482b201a6faa452f58a02768c55b90e0c6d51c166d43bd4294c27a808b00175add6bb521d403ad97bd4d42 0x430164af5459402377b544bc42cf7558aaa0a8606b4064ce82da12c88e0906ce0d52791e8a1914c5819fa83e70317756b74ae75919b711452718d980e1730eaccc7c8c346663b1130582c3f65abd46a38be6199c3214731d6ddad76a021c672f4622fd53208302a1161a283c2bfa04704001160498a8e01f1b1e5181b62efab2 0x410ce99452abb12e32f179c24d0a472b0e0377fc0b8ebd412f181d2022050ce295f8aae1d0886051866c05afd5c9570d5c05009392ad1e092dfcaa570d46f511c61189f27e4c7fd160404470ecae32a397582b48c1940468845274030304a2d7ba5ded5a15a1913c8a6778ead6ae52994540d69d056c9601d02f4e13ff0a51c5 0x21cb149d00c047202516bdd2fb8a38286544a94c279756bde2e3ab976c588d71b56622ac4af88e3a0a8d12fac141f384558d77cad43402c1abfd95c5f24b71d6670c853f1c8cdcc586458051b65e2ebd82181030f4628077b56856ae51709daa6c8702ac48b028673c551f051b86a298fa802021d56debb554eaf50104128c4b 0x90df294048cda700c5272f564fd612eae41eacbc268e75f76897581caca7d0d24846117035ffd7d450714c454942002419b80a332d65ca9e429463d2898f0e6e033d88ac35090c1010df294048cb771b1fdaf08bfc29fff612808d10c23d5aca8a790380876a21a2814d23d51390a81edb055cb50b175281fd0903e2d8536abd 0x7e96b3960f341de80cf49e98bad2d14b59817d00920a1207c0088486906042cba42f0852a914acc8324361fc296fe673c8528f285c896d658486906042cba42f08ce0a7c85548a5651990648599b0009a4859606abc20714c45494200240930e014381784a914ae165422a2507d6bb141871453666199c688a48974490fa1a40) (l 0xe4280c948001300c67004150e13d2801e5d2ee038d115c6f4a985af1ebc4a84ad138513c28dfd42be97b31307513228c4c3d6288235107804a02281aa007f2cae3a8e810d5d4572167c459a2f5e7804d6ea052b99679914626a008d0dc049422406a84ad138897b1018c1a4feb3d2820d2978f5e2562fffa57dd504d53035a33 0x6a6d7d60256d26a31ac8069c1acf4a0834a5f7562ff16b070a027a59914720c418fba2b7e7bab8ce513900a00282927a05e611ce9e0512ce5beb5e0c3116f7a03a000f5f0c57be28528815bb8cf0ba108a452635cd22c495ee0b47b9aae3ab88be6a95ce597c2568e4e5d8a801390a0d0c27fb28001d6a18ce00709fd67a59a0 0xae7ab9aa8f4045663152e360b62a836dd357c2504e8b52455c75029313c9516b070a027a59914720c418fba2b7e7bab8ce513d0828c4e0409b54b8588a4228cc2e8e22ae6253445471272019002550e42adeba0ad3552a646a980e0758095bdc27a53dd77f50afae33aa807d67214f8426036b852d9aa6a2a4b0720dc350d9ba 0xeaed8f516fa5f654481a1f47ad6ab4c282add454955ef968e83e13c0392168900ae99c51ca5d33a5071a3a9ee836148e8553d4111d3576500cb288a09433745b631e418009c58e5231724ae339e4a207cf1612c7a6eca971b25b1d41c6e9cbe22fc0a09d1aba7aa5424d75831aa972b9506fbe1a924b7b2a15581b126551899c 0xbd0c7cbe19dbf2f7ed90eca9a02f76af56d2297cc8aa5c1e90649d650a8113da568c03fe155a2c384e65edc1a3333d80b0580d5e3ca1fcd10fb8bfe3afc4a10b6b6584d12083505003c0eeea4bcaa94717ff060277dd5fa96933576467820d039ba8afc6a09d20b4ca82bd148c496575d036a815530e87a8beca8059c0703407 0x4ce4a54a65182797a8a942da5ce50cb458683d80b05834689041a82b8be311d4565bee979514a3a07faa00a3639f08505c85d5239e297eaafa8a298c997a6aab7a261cb2675b18f30657481150e3d42ff5b107c317c7120d68187d8c401ad25159309e2c4089ed2807ed30037394423713340152955855ce592175836ab5ea83 0x75800743d452650a42e80e028672ba52d4c06d77ca201c24a23664c4bad030f0e19c3be59395068481a1e29bd1332a502a8259ca11f7680041641b285544f2aa51ea4ba9aa547395a60060775c6708dc4580ea26a51887d2cd829ac733bd5100912f7ea8016058c99d75a061e6c2898f132a006e728928425ba0a16aea371331 0x48030f75d22c1250e4399aca80a9ef43728c0a67204a5309e5eb28900e0b1aa54a1a01638bfc32f0ea7727c51a8748fc1f67c8a7900344bdd051303112b1b9bda8b07815cc56dd45366283ddd89431f238e22c269904002f7df5fb17525f956b8504c5ff4981fdd4d413019e9b505ba3903dbaa2d24a412614094c92a5cf2149) (l 0xe82895ef6a261b751083ddd894b270ea17f431fd5578654a8772128e91f80047d802f7df5fb1412897dc40f9aea26c51887d2cd9e57500403a8189596fba5e54529821f090151093e0219ee2801f7d3d654dd4165c4158ea26c51882b25b5420193c380a4049d60663a4ae7abbcb711d41f4ae40a6b5403a1eb2e4c03d0d4400 0xa04a30ebc53c9bdaa05b6aa083525f2542bec1cae14a30815981fdd8962ff3887409950017c1745cc381d0a98ce3d7557bfd65148092cc573d5cc57797eb5a981c01b59c24e541a343e8c5a0bb60363e8089d0bf54539814742b091b130537a8a01c832007b8494406e74d480e5450b3061f666061c10b4480480a40c3cf2006 0x8068010ae000d40002ac81b8052800e9801ad0878b11142a834717ea3289f56544bc1af93504d53049a418c071942afb4bc5af1ab4eaecaa6aec8cf049a297820d51694508e938bfc067d91410e96fe09f2d4a24d2dacb050746c6b6d19c0b09f40a77215ba6a018bd6a74efafa2afa053b9295a4f915289dd0542b4b823af72 0x6b071cfa9b5ff02680004c050e271db5672e10a32025e866a755561280c8544d500ee63fa771146a8b576d7f02680004c09c3a9f9f556102bd19bcd0f3810a21357bdc67289f5654a8293a25faaaf26a917f9a8274a2f12a187534dd849c25aea0128347a03a00052297ff5e817cc568f865b395d75739452db5b5131d606e2c 0x82fd339e9a80412541ac83c897155e4d44e528a513ac828c2076ea9ea95d5581056c2c662d4159418378812d9a1fbb17da5e3148e5a6969b5e6969d5d9558acc944b6ddb4010019e08a5c217ff5851d02f98ad1f0cb672eaca18fb9ca0138d5c5569d500ca40b00032d556b4c031ac83811900215c128011355055bc14012db1 0x29ece118a0c0b797d05e357227505394941a0001900bf41def2cb2988ce457135069466fc5541fe84fd20100c2f950aa7b3b100bd7e076b11099ac206325c5b754b9f711d52ee8427dc0d2d1b196188fcd18cc217f282db6a6d176e12648f3d6448fb2004f94508fbf22f0601d04a0d0000c809da0bb41d683ed65552e1074ea 0x18f00e295c19bc1a0042cd14078cf04d40189015404c0514ae0cde01849df997e15755400030d079bfba807d48c5270e5622f125ba17955e59442c53f84ffc61561506941c502962c204c49413422834025419500c145083a1277e650000c341e68daa293944f17f840d190eea83ef050d74b021bf22fe2a1144bf925c516174 0x8bff16575141f99ab4c72acd60a2f00616005cddbebe8af1eac96656c5cfcc940812ca4504a53aab0a90ea9c0fb40c04a3c6780439a86aa80c481521d35098aa08c52b83378061277e65f855d550000c341e6807d149d775229742f2cb8c2ac2a532145522c431815687fd97e15755400030d079a293944fc62864dbc8340087) (l 0x6022a102e20a11299020a8c155c655d65d617975a614a27079b17f807935c554fff000323e250a3a10b418e83dd60c20e8678f50204208a2c2a230575231426006eaa800190143418683cd081a11149ef2d100e60a0dafe466f10bdf57fa16c585446024a09aec6a13003fd9424efccbf0aaa6293800190143418683cd081a11 0x4bc03095bf3abacb4c2eb4a2938bca21cd0019291300c61c28855a3e14426af7e32bf3abacbcba8274c2eb4a513f1aa19741398ab641c5001466ffad4f20101d52b8337a25eb72e3d7915a854630495b209a84c040eaad64a05301b8dea06853200951ad5e59a018930262a80554ae0cde91baca897807fba84ad54f585149c0 0xa0237195eb127cb3140256416020056985ba579751a3c1a7e7f25fdd72d58bfc0adf39aa827d20c23150663903f731407fb190975ad1418108709252e05f497905a7969f5ee150a88c21566800c948980630e1442ad1e13026428be92bdeeaafe2a9c0fb47808854e50300780128954c07fa018901263a8a1315410aa57066f4 0x3358b050a138192df8be2289ca097843dfe541e6800ee9604b7f35719c66f369d35dfc601ad59adb085a03f422c1ee8879451bd49f5149f185073a01c59452587f449a886a152554565719c975077ab53ec6be8297cb1aaf8caf5681d4512d515dad98b06a547c654832641602a616e95e5d72d5a79468fa7d78d50cba212806 0xfb7885bf144e001d719c66fe616995097754a89caebad640a63ea86252060aaa418bad1543f0965c5a1956af5751afb3b0220675211e2c3ad464e194661a869a20f3c9d51a0260d742750f16f15a137d54ad15891840e8c5f3d892d1aa4b0a55816146c631996dea1d7baa83ea19f772c2357cfe25065a0fb61603cd07de0b94 0x2e34b8cadc40f518bad1543f0965c5717e865097754a89caebad640a63ea862eed2903055521a471bc440ceb7448478bc4d710570ca330d274b4464ea8d02750f16b8046b8655b1716bc4af0aac4363069098580b1432d12aadb868bb1fe0d055c4f0814235fcd7134490b01e6801e09680a0897f0b81853d087aef2840065a0 0xc10b95671170aa20b7527916ca5196ab5fa2d145318b3542b2c952e162b0b22c14332bd4bef8ae5c9d15aa5f6c562c302ad4beb8aa5a1054a8048a8550053aac82997e452957e45291560146a5f4c50ab328a05b30502a2e8ac48c245903a3010295724bb7aefaa1d619f42659d81d2876a89884b8bad32b0e2199c166f2ebcc 0x14f9a5dd2c2b7251df798246fc15e826f1c29e7cafbd4400a410949aafc5ad871059b52ae29f34bbadc97305851ee859cb04de3709c494f62f02a998f3bb4d96b612f06bc22e8613b427e85dde294106b908c75cad4c65007a62a83e8c4514e630d7ff530979a460af3830160845fa97e317cb0922f561045e289c2ed4e8174a) (l 0xaf62c25c0bb6ac44dc147a2e486e732926fbdf9536db358ae8903d81516b28a627b0811a82a2d49ab6601fc00afc5b09702edab113735dc147a2e486e78a0d1488a8718bf502fc602a83d5638170d4523cea0af7f9504de30c3f305e6000aa814a69ec4e76514c4350900a4a151f28d21103befc51e879102c9150ebb94bf397 0x7c45e8943aefa57408f39007c0754045409b1bf81a4a87ed2c8d23ba508fa5fbc44ed1a005fc4ba28a0b31507f6603c4007ad0cb779041b5b2a300593f8a303e4a9602b7540b365c806d1a5d74642879e5fad4b0131ac2c994ce1754f18c7ebe0fc3448351108ba4416d40a5420350dbb651c464c1a8481ed4a0ac60a48d9df8 0xaa20b4396e8412e824d0e9b791992a7ad2ebab6010a664664172eb2a282d602f85bed79d512ba00b41c700858a2d34116ec6be2285ad08f2208f44d5b5b5095271b2c9358c729d105fcc33292ca0c3ca9356d2db2a983840dea560250692332eb2a396433aa6087437e8b3df0d5935e12fe2a5bb904a1ff71208b42ce894dae9 0x14266a0a11016f286fdacaf4b4d501942360e1c53fdda411c0590cadc169c043d8f15e6af2ad7575c5d7d4755003dd0720b4170151001bf53a5b12d801e1701513dc5c0eaa082815ecca03383ff00fe0fec5d7d35423ee083abc7deaac2acf58bdcb277cba53980a8f0504a95795073ba52865d0cb751a2608760a5097a333ec 0x179aaa61936f2295cdb7e92be17a329ffe9f183f1562ffa0ec052d76a57810d33d40ef009a1737c65f1d74a5073bc71e542a6dc835f5acf62510109a6a04b2b842a5c42ed39d83ab0a3f012b36147052a0508c2152e8f04b072054635770bba4100c2a4d012df54c1c3e73ea0ffc03f84af0e29adea113dc37e867ad5d2575f5 0xb2c0fbb5c5ba95a3c9a2154865fd1403d22b8cf117a3153e27557a8286b0731ad1e0877c555abe9ad6ad13fe955f7021762a74b50c9a9ffe19296004925d8453f84ff1a17bd50104c50806ee17b42ff665120c89604030a93404b7d530707be2fee13bca5402f4664f98e5e34a17779f5165d0a001f5ea947b2c0f22f8c85302 0x18043ae883d085a1475830e7ba904da898d9bfd1619459ffb468807675300e215fa45154eafd6fd50b945b6d35ebca512321206b535ba97f45f6b0081fb1803117e0ea5a9786afd5d7575f5bb142f6d868c13a5a810c203b5455ad14490342a8cd47dd4bfa2804bff88bf9592d4811d82bbbf575d5d95274b50b3af5961d7c9 0x2e95c6aa809f2acb170051bf4c02b8907a856e606cfa015597947d270fc0468aab720101a6b7b48f8020013d86497d4c098308a5fd18171813014301e132624c4c19c5ff801c351f40b214e70171b2d021e817d04ba102c0c3fa7c80406ee717bdf830160586131a196e0b5669265ee908fb7201fd980f57fc0a6e6ebfdae8ea) (l 0x14be8c1b982fa21142f12b59814be9822f37442abc513814461b9a9833182f210acd24cbc6d718f55e443056087a05f412e865b82d42058187748aab2a5a75b304e21bc0fdc5ef50063572f0c7780eb42870caf56ea4bf277832783ad0589f3fa58bfcc118d67f80607c59f808d08fb7201fd980f185f931cdf4256a7eae1936 0xc15632459feb2a39a1cd062e21348c0ab71a0a19f8bc089a0635f397acc004da333860d10c1deda8e15428043d0a5a01e90a41b26010ebac1874dd8827de093bc80d5bc98157283bf03c370491a57aaef091780d0ab34582989f020684586ed101bfd2808d5e9432dc5fe088c60fcb2a307631143582ca100a44077e8a627c98 0xb6418f42957aa74659c4918d1509fc22128a320b7fd55752ca1468a96fe9dec2001fbabd53a5bcfd97c85abd47210142402eaab57aa743096659ca1468a96fe0c78d0fd42a30b8babd77451301032e56c828fb7a01bc426cb4178113777544f2f598009b60e4327864d0e1a48ba30308e84577450a8110c21862c8051576c8b 0x4436866d0e5a1332f5e4171be09d2de65cb370504a165bd532817225bfdfca80208191abd53a1a60a1075d42a300b1ba2ddaa100a05c882841d750a8c37450b0102ed50008c00620ea704c2153bfd43ee81ad8aff745cb943171416eea89c1c8b7750e0621745e044d04dacb7a3001883a9c12a77fa87dd035b15fee8a000b35 0x257f4133315710e17093828734b0a845450ee0f808a005118dae11f414e80626f43172217315157e050bfa711383ee1a0b0003de0a00031fec10275e0a357f018f68f8e047d053a6ced53d2d466fe016220e7c19796efd7219fec35af94232d033e873dc0c446826d0f7a41b26190f1ac1877de482ad765426a4f022000209 0x3113a09f7815049c446868d0e9a89918156e351433fd3148364c421e75830f1bd14f801057a0e1c614cbfa711383ee1a0b01d38286a8e004dd8a345738e610b8f204426213508198ada752e10bf60bfe4b3ebe4613da62d45167f022bb297e78c9645ac2a11411f414ec50e6e020004f05c797dae10a21fdd562a37e0e62f350 0x1c3ca2aa8ccb7f0d55063cae71cefd7095c0be9546ef2c9e22bd4b09f27a4292bbb5107a865518112cc4c040ab62d6c0d554cdc0aed2dfc2bf4a1365a22574166948902a3d69a858186c817d450d8f19233dc3b6ed28c2ba1d587970956d15f2b2524b3cb054aab908161a8a818bc15553b09752c40ae0cdfbca87cd70ff72f0 0xef64166ebaa2aec0ff41676e8226d8802689e95ffda56f2b36024d850ba6246a6da876e84f4dc7c2aa112320137930a9732b86f84ae0aab110a17e800108bc6203560550c3640b8ac3730d802b0d917aeac648b3f07fa123415699ef72a864c49d6aa9c65321b80802bb4d552dfc0268a3f0e805032a92cc4dc40f9bd2a8dbf2) (l 0x2af2a24004d093a077415e80631f98630b8ef50ac9a80a5d30be277c1f383202c36460399a80de27b61845801df983c12ccd4435033a007c068a3051fec672a51897d05dc52586ac41531cd6c4206c584082c016049d057a11b422c3a6806e2f985b028dd3543cea7c6cc41eb87e290c6b281df07280412c987dd14a261eb444 0xcd14e654483d4136d46097413edacbe3289fd4eb4006c6c0a01ebbd6c0204f6ba20c99180e66a21295c0995804481cd04c6012e89d000c5504b072261e333819d051a01e9aa1e753e083d003c4f6e92bc9b1a82a774bb85dca6a0d220f885a7400315412c1c8987b101cd084a2b1d099a5849d03ba0af43ac03521c563873421 0x2b05c3ca935732dcaa59f8b8bf5742497ab281aa07a8477ea9841454305b00369fffbc2fc6bcf2ea6b09fa2b6ba88bd39815f7c75141a09f4cffdb94aae085b996ba6840a5c31467504c70519bd82c207905f21d403a8290601827da8c146daebe3a8a0d117b8188cd0f9a293b061ef7d20bb41209b493dd9456e850b330904b 0x741d10f2bc026b9f15740a94265cca3908e1ca019a0ec006bf86942209ad18dc0f6824667d49483ee54e2860b65ccbb42ec41153fdd8007c011bf2af40baaac27e9a92598752524fc7533dce6059d051bbc282452f60e2ffb657c95145a0a7417e87dd0dba1e77f20c3432c16103c82fd4609f414edb0be428a1d24b2c86eba8 0x632c6ac04e9867441f742a342abd8eaababaec4a23743ae870d289e195ffaca77252cf5ea2a9d652e0ab842b05872a11840f20be307752501fa1a37d15f497d35d556da5b6d77051a946c50882872bec82638afa9da2ea4a41806c18a4fd0288dda8c14682ad19bfa3d02827872825d74869422200013a9d64b35a6a60234965 0xa835d0dda1eb5830fda002831d1cc02090421027472855001c3ab1c222429783eb1b5f20d8dd0bdca8042271d6145c112a0a3613f954046825f5d39000013d64003900d9e5b997685d8822a7fbb0004b399512125055a4981ed0f818bc34a11046efaea26b404680ce357bdaef4b872825d7486950441109e01ed22542203780 0x1bcc07c5ee1eef6c5073a3190cf560df569bc1779adfdd06faa2def16a57b970e03a9e0882d01141ae887d45d6943aee6423e9061743218a1788a75b82e6592cbbe52d9732dfc892cff786d410004103a31ddaa61ac03f83331bca077861b215f615715048d716b2a90d204bb90801323a9099a1161eb4015065a4531e192a7b 0xb11b5b5e95dcae23d8481ce9afe7601fd891ba8cd85a8502e377ea2b3db8ad87b2288c21064a073ab57d06bb8ae22bdfa9f8aab07e40e35c67060398b5c5ee2b2ccf7841321df0ba628320bc453ab8c965dfa891b87140274409ed4ca7506058498a31c8d85f40a328c829d6265740fddd1027be570da881b03006fa39deaa6)))
open T8 in private def ad1 : T8 := (n
(n (l 0x4f55a299e022cfc5699dbf6290ba0a8c53c0403f807f14c9504beddbf765cde2a9ff9c1161e52c971e0ca1a3d80f2b6e50f5a1db48670082c109a032837d18e08a164db6aec8bc2a090099c99a861d107a02a836d0f3bbfa8d58a75f55752a4dc95b444ead654d7d8202d9313bf5082edc56ff4967f44d503035f5b8aa434801 0xab0ada0e34d2e2ff07ba1db4416e0625f443e855d0c9a01c2eb0b2c58bc5a945f7a29877326a492275008e107403414f62583904911282aa103f21db4416e0625f443e8070baa61f15ae2ea41886d308a4e1e744fd8e4e1162074085073a0ef47320899df494203801b8eaf08366a3c9d5adae0abb52b1430e615a601fd3cdbb 0x2cbdad752f6756683c2b2106cbf39b7b67d0f014a6ac93e958471a84ff83ac26a437804a0c6c213675d99707552959715140aeaf8a58b7c4a41860bc217b26e0200a3d88941839c1c9d5c26a01283abec0526e098d8687156cea0105356df08518c44be7393710120dbec9ad3c6ab0ad463049112c2e815508059830fc528b01 0x54c3db675ab5478564026e6c02f82540d057dc1d5e55b82ee6b619fef1028946015f2670742a6338045a71a81dfc62e0ca00ac40a5930850fd418c692bcef2a6cbdc170750d9dc09d4ab03c6ad1f690f9ab5782433f910da61063f5e5af57b201a8a4a05c529b7b08366a3eb3a97b3ab341e01574326c50fec182f085e2d4b77 0x3432144a0042c8897984605aeaad5ed3a83ff5807485904388171556cb0694233fdf7659a916601ac9b9b1e1b3abe2b825c957b5a0682c6b05de4b83ae10bb82eeab61a4e98a1bc0057c0403fe0cb0fada02a85dad67d15b8f7051e0213085c1d408218d7543c69ffe21ed8ac50c3f856b807f4f76bfbfa00057785c1d5035d7 0x49103beea82601887d02541d68a8338407ee49d5f2ac324020498e4c511c43ea0c232017df55408084d18511437143eef8098a154c1951c7a2b0fa8f01085daedaa642878d308c08b77099496027d00ad7301e1ea629832e0ebb6afaaa04084114ef13141e10c002fa1bf7d453a813a834ecd6538bfc467b0a12f4b7f4711028 0xc40e827f02fb8bafaf85ebca0f34fff8994201661eb443688ad08b10ba06283dd408e661109adc0507b7e5ab8105c621c620c967a90c5141e98e6540fc1e58e6581fe322c7ed2bb8a82dbaa8104c877df8a0f1c490d260626b4456816a79079bb9afbebee288aa21afbca0fb77b520d83111a052f182bd41b7947f34d41e68e6 0xa6f284ed1ab68bf93684a58c4788a731163994817b0f03137a22f69ae82cdad6871a3c4456e1daa15fec34507cfc04025a801e25283478c138189bd117b17fad5fbea80641846372900a4da3776d188c6ad762528d140b8f0c4411e6d5c6f8110daa3ea80eb17fc460183fd85029390ea03a8dea1188ce05199762514bc435a9) (l 0x949c5eb14449d527952388e04b57015da1efd1b06bd407ccb4a039bef2fc0a627c51783cdc0c4de88bd143b4d74166d73193abbc5e89ee28a9f170bc601c6eeaadc342748819d95e788ecc8c4d9adf312e331d82996c5a15b628902db40d604bb52c46ae02bbdd17de5033cb85ecd4b953126e8d62abee2919e2f2039bf02ec8 0x95a994c2e2adb9402145f87a9a40a52dfefb518c03192c3cb8f2fc62a23b051ace24a04052f11ba07a840d163a298b5e6679b8d44ec0c62a203941fe9c4586bfca2a23b041a4ef6a393490622f40d507db11da977f52e178c7b5974a2f23146543c0230a103af1fc0a45ac10381413d894687dd16c310cde527d5c6704f625dd 0xc9fad6856d90344ea04f635dc16d823bdbd4c538f0fe4bc25420e86dd107b79b8bc64188fd05ba76281de66384588ad8bdf6f59c8bcbdaefb514ef2b6188611622b473113a042ad4ee94fb645f800b8bae34a087423a4ec8a69e044241c0c506890d44b81e08a842d54deaa6201c50082979c6b281806f21075022cb45380171 0x2807592fc2b5aa855ddce2b5dfd442100b3083a23f43fe88bdc0c506890d448b3d017611622b6015061c42698045447610330da7145008ab0430c9a6d1ecea4188fd449feff2a892a85053bda800a21113a27aec8a23f703141a24351267be34b49167b00a8b1e242892a2f2d85673c9a2856bd5ec1b2f795c1d4551820398b4 0x5a8b804dbb528467fb9e055829c04a2d356ac2fe86ed60c486824a10f5220434066811ddcc4aa4e2e274a5171012d5889bd0084609da545447637f530da7145ab155608619ac96b55dfd413e161077e153ffef6531079b08c8803102907902fb2a29863e23f5122cf405d84588ad8054a2f0a9a21f4d3a58192d36b4fae40a0f 0xa101db13a93ca11975ed8a2e2029ac113ba11051422ea90a000511051b0183437eb062474135089ab9027a037783a5a93aa095214000a21ea362a9518dd80640d554886200d5d86f5ee6050d2fc2500d20d82d091806a2a242060b9b4457752ff802899a8914025a8ab578b804da177422c45e802b0a228bc03020082ea52d1b 0x84c0a5f5c1179ba2155e2f9c120140c7a0df422e862d0e3ac1893d0554236e9aa03f419eedaa2e202ba27b45c06593d56011cd52ec0021203b5efd014b151ba8f4088a00240d0fda951a6678640017009ee130c9c9d3141235686bc081d94000a088ab15c474956d6500b55bb03c0318a604b79205a8277754699956dc0f5298 0xad3c060574b5754b09db16288dd437cb7710a3408f7151cd9205f4a35e08b880ce8a2d289c085f8837d029a04f7515031a3914fa19b43aeb0625f4195095ae98c94121580e09faf05704e8c006697500a0245f551c0e91e8758240ac460a12f416508fa043408eed8a091cd63218b880c0b6b46295281443e0ae09c1800cd10) (l 0x6258a05762c51b5f3670c171019fa9a00b08015070eb0486b44209b2bfcb6d40a70c191c120dbeab1c80fc8b176f52d7c32ff1d62e4b39456f9a03b07203f0aa0452c58cb801e0a4200900a24490c5c0dbfe131568cb801e0a4200900a047c23c17d408bc1d210156a758240ac065a03b03c1b7a885f232fdfa3cb8109124317 0x5e5f51fa8ac0b09720748015316668156a7589dac80a09060040b43b03c013b443465dd80a424080a21975f040cec5ffb174d62a3522487162946a05750c401aaa49086900a030dc94c578b41e003140a502d4326845892d8b14a3548cb7f0b3caa0e6c902fab53841b35dc5c02dd6800e2ce516b56d40c502d6da0140480e1d 0xa5af83a8ea2e47201fa0516c5d7895b0d7c4e1c082d5c1015432504ed5ab02fb78ac00bc95c6f8c54b26e4a01946a05773632451f05160fd306b284662c008101e0245e4a5a37251508406b504a52853a9d57d209a822318b70240a024a39c1a5f50b683a5e90056b64eb0ac276a662c66b15284ed1b5f285e18103c03c08404 0x522b5b6d4022ac721e90d02acd0c20c1778c596f1504d792c6b5f00343a015c60088978a8b68050127068dd42daf4802b5b20d024057180211c8ad63358a946d7c5d7bf462ec53002e1c080414639b083521c58a51a8461374b570c9a11624b59205f5c67acc125e2571750fd634bb81e5af88a62d0ee1c08558041c80fc02f 0x7c8a2becaa7caa0f6d7c5ba2c16a62fdc02e62a3c05aa59c74a05617b413059f7154289d21c4333fdaa3478a9d00d4371bdf226741b505d412133454db895c6571750d7a0b2839d151a0d284bd02b0087bf03331e8a42f94eaea62ca0900c5083e210f51a978017928148c562b5f402539b430242014a1821510c22ddffc5e2a 0x54727805716b9b48bdc97dbb7e1516ac45e88639b643e490c6d7745b0cb4010348210975aaaaa2ab5622f4431cdb231f833e2e6f375f71c0286ea4f20a5f8a4b6c3e023d0f831a545648020ac142a58cac30dd4b6007d07c8b7565e16ac6872ab16fd60a0802a0047947501d599ad5b6445eb52e250286ad5e098c8e3d659078 0x9630b8caf14bc5ab06398267fb991b4282475e3dcd444b817e84fd193dcac7adb20eb454e88fd02b00d4305bc17efc8a550782f8b3141baf08a322020216120433807dc900b6e35958340dec5079da85cda4e8de0842210c88d3502b3b817b7705a03a83220756662b9c3c2eac0ae287115a4f06342b9c69a938a22b6fc5ca15 0xc52d9192c5eb162c7cae9137a0f3455e827b82847c7a8241d584832a190084edf9d60d58b94b0459319506141de844556838a1374025937458f02bec13f955a2de382d4f3e014b300feaad4a825f6edf854e0145cd98c366ebee38a5378593185f954346e8b05ad8cb1a52210a6dd2a18dc178544e286eace016418c6d77450f) (l 0x14c376842d0a1a39c044f683fd15da243413dcd423e49442102c841c518851d07ae2388f37550f8c00de6468f05207cc8f2e50c3e540680e16d0021509e3a0048dd613272f913ba0fb456efe6a09ee4a11f22a1907d6320da8a60f5a8c1214343e68e99c3c4422b3771508f9050883ca13f62226287cc8c346fc149710264a72 0x64b18ac8ea157447689ad1df61e0de0bc0f991da0048daf8eaad0187c0452a823f49e033f8f2b25c76a11098d884091632318e830032c1a323119266b8f1d942ca61d56e84848719a83d70aaa6f0444a80d0f1d461191d47a517f88fd0a91da844177a31b93c09361a31a429ab98b1e5139a0cbf46a010cb0614f5c67fa96105 0x1d081a0ea8e42a68e70915fa27f42150a5a69a9648c9631514d42604cbe92bdf18a9002c103882558ca98580a97ca3e0a4140860de07cc8ed019cfcf28c6b825d48f882214086019791e29442104ab1930033bcde07cc8c2a5a0178b53e5ea0918755bac8921832f414ba241920e815322512119a862e187dd583869113e94a4 0x17341c3e2aea8f126519781287c18d13282a45bf7510442433055203d2b11478a1104e1832f348596033c20dca9783ef0448b163c5829029b064a83edd2b08fc509fceacc6782b6e46b1a2b3e8540d9f22ab89e0e022478a632c19793e9acf8c142a0dce0981db0dfa10f428e93cbe06d0b3dd1652e3781000847c9a8b1d1489 0x46f03e388f1e287408991931b191466aaba1601bf421e851dc8d4b479505d7ba2ca42a0a808766cbc64a2b291cd616523c50882f35237480118304f7459481db0dfa10f428e93c8c96335c8d4a2f0891e298d3065e3d20a903fc5ff1a28900495b2860802035dd68292495982826da07004f74594857b0540893cc7964456cc6 0x9b0847c928a0784fadd820293949e6e008814b663cd551259070c9758ad016e9289157105001a11864be32e22befaf6ca813cd4ce496d05c02cd029a02a4c1e818af8aa79001a11007a1131ae30e00a59c054a3812927cf520803d1c811d18833d14863d10863d0cf72a11ee5413dca80682022073e0cbeb950d02204476c9a4 0xb9217ba54cc4e6958c514ded8aeb03ee91465f35570c15508093250540b16ba1b2f92b019e4925950830b69669dbafb028166aba960c0c5fa882d123ac18b3dee5533cd1502c5a686abe42f28a9944f24a5810ad3eae55028f924987e182ee419de2e017e831d05db23ae24a293454626a2a34065f1d522690c94148d75b1102 0x19b2980b9169c03a41fa5f5029751c31be2a8191107a280030d758241d324aab4ce15495dd724284626b65c52ffc532b08d390007851601fba54cf14537b62bac0fba451c75f5074a8e270070220f4500011030d3c19c1d609025124a807d8334cd9752ff6531b66d5c18effea20f4496b062d3580f2d1caabb00476ed6a4aee) (l 0x964230d179150e551a720a012fa515da7024494ca722bc928af74aab94aeec929500a7a42bcd03fde8a11aa0c3bbc6c0788430bfbde2f7ca213449e8b5d14362db437554c9cb9d72952cb15de9657b653017fa5d15412097de28f0f619b2cb2a639c37798e332ee0c77ff5179ec33653014947684ff771065402c78770a502f6 0x5189409c4ff61b739c568137c8b140fe0fae4ab0f2c995307f6b24c5299c27e02f82ad157bc3c59ea824c55371e3d24b52cb18b97d74c5003bb978dae38b9e28add163a8162f3422507145deb65625bb87aa162a04f259600379f5e495526184849a66c10977caae3ea1228ce9155563cd270ca2c2f12a6feeb32eb08c646845 0x1654592d42f50615b2b5383000934af25e8c20b820990efbfd259e1eed8248c2a2de30380536b793af4abcc284eb6fa9a4848e238061154931060058ba25fcb275119cea82bbd317f95262804040c15abd6e5210322ef44468458b3d0bd5c338c5fe182899d179a33b41c5c0d4c298385ca18af47bf51ab14b85805e2cefd6ee 0xc76ba55219f23519d230aac7b8610fd7e26810bbb05b6596cf0f07146fe868a63bc0fa899d179a33b4c2753f56a24a8a88ec0240308fd5cc40caa410ff2a423860ca85ea2ef44468458b3d07141f51bfa1a29c50ff78b05c6fe17aa5b0c4654280cde98a4224b56ad18eb65cac727d507fb372ec506406cbd6a84cd44571b5d3 0x9ac98bfc396e08a31805f7442c41110938b49a4cc67e8b4d64b8af93a823bcbd417570c30584c3256ca1ffd628a8ad953b0f82b411d815108c135a87be38ba6ac9aa6a043d180bb1c1a1aa84585aa2d343250694f2987862a17a9a4b7f008bcd40b17ba1f2846a0eab857289e75446744d31540dc98b7f200814fca87feabd02 0xab86182c26192f3ca107c1185aa0c1a317baf484669ab26ac64ca17a1505775eaf56a63cdfca8463f2558c029080611901379aec4e8e44bd32f56a4b229d16c259652a53ad887fbcaca1a2e38a27b8c86280f8c53ab8c965fca96c259652a53ad887fbc2ebac5959426e868b8e2832e162f39a6a8c0d2b93565348e32087a316 0x857a8000d0574e5325401e8bfd19ba0f28073e540b17da1fae3ca2cf439efa4ab974a858291940411ccc7ec3c25c9d435500beba95c5760bcf97c450483d24c518b98174d5005b8e2e3ab9ea8aed165bd10607462b2d56119569bc5678ba54282c789a5fcaff2ab51c67ead7ae530d49a41ba8c895944f70e5a26b727504760b 0x95083370afdb1509082505fdc794586942e4f1382e424bac04811a8f00086761417f962a4c9a0e0a6c57dae47687d903bd075a23744e6b062fb425504874d250245cd4b80df450676880a2a31f5169b29a805e2c94e00b5c1922814148de164c7d81c0088122d5e2209f43d20194c7b84052d2bb58542781107a49ab27285bb9) (l 0x7542bfc8e793c58859cbcb1e022062d0b7609d0d460e8d1d04f42540b185a21ae42a2cf722516fad958b86121f099431ae096d048594d58cb15029b411200251a8a8c1d5884f02a084b01d6ba28272966a92838b1541890dfe05082aeca8a2e0cb50884cac18bfd2eb1519028b5dd05512d1063f03181a343441504f1f5163af 0xdb642c90116704a86ea3d02414941b133453044775e46a2d76804acb17faa58afb0041c0a87592c2caea093245173aad094465e26ea3d02228015870121be531121b30653f5644a2d34544aab2b28b082c51212f2824c8d45c6caeb11ed94a80a86f03e074c8e5c50d123af60e82630cedc88e555ae921824008a40b143e77c9 0x20cdd31ad4e2998c0237258595d4e6024085b2ca9a0a687dc8083a10347215a8465d62a3255175bc9022f9063cde068ed948e95752a26310c3a0c748513965f59656ca0901b819bd91126850a84f16206a8b36cc5205eb45040530a8440cba16ec6a6e8aa81663fcda39bfbc9545d6f2408bc5f2033e0631746ae88ca09e48a2 0xae41c2b4aff02ee8705ca25e190b945404cd717f367241c868d0b9a293275173b9428bddc55221e31223310c5c6be8c8d12541308944120184ce5c38aa1480028a0d3dc9945c6824920184ba6633527c55142ccc81847504c032968eb5d1414d4b30b5a0e15757f816b43854c44bd421eadc4bc956c47d2028116c28519715c5 0x6a32b412652a2fb43a28736280ed1e96ecdc1a52a90b11048f65519f08f29517da3d2db8192007e0e8a193e89e6ecdc0673c14ba2419237800fc016b10792c287450f766e0713e32b53d741014caa151620441e9a62eb2a6a28d8d04cb2110480749540b193a252d0622e91e94c8a297c150220f4961758534d65b50483702ee 0xda2d5e2335ec090148803700545881ab435e899d151ac18cadca945e69a44219088a8cad4606cbea4a012262be6535100b18d498421242141253d40b070f9b320e888122f84a81b0263453eb063275b3117b17ff7c83e0909795ec1281481ab7295177b4990d300c1602c655d54623a328051c2c0c603064122c442425202186 0xda19a8c4422a32d5185b30a8641237344e500b1cce6c38a1775ea1d8084d4a38e26b454eb0632f72380a34e412e480505c294b141d301193d260479628c1d0c9423ed65775ea0245f09250681b00164ca930841c4fc8c020ebc280474296cca55c9e31215468e0d9277b0525197ad9d255ef10c3e190b3eeb985702036472d8e 0x1b492ce12b42669dce13743331a8a472890d548249cbd46268ded1416e21fa011670b34902cf7a43005603741c2853c7653c0a42201455a15872041aa60731c57a882caa8d6209c456af9a56801f81200932d517fa5d73a28a8cb9461e868a29989494084266849d097a12b42237744f5408e6d341c0d5a02e46e52e44802417) (l 0x2408c28a184adb820acb8de21344ee8acd60c6768264a22ffc8c622a2334918fc6fee5ca303772e4043c59736106b92128070022161768ce01c283c76b111312cd4b30ad00759218900487e35a2105b55fe23415be7201c0444061423094500c9af16ca662a003a4d8464704e3301341fe35097b9728c0d713ce231141d8474 0xd1c5ee051080260000583c6ca6aa2a292e27f241710d782ab405c985a00b078c99854fc090048d003c21080dfe45076021382096d917027745668ced191cd0710fce5f7d7a347d064b5c06f44127600530b4fba0a115872041aa60730121a1e1a2a22e62402408a18bd219450b649af28344265603743ba9e00e1180521400fc 0xe4120f2615009f8048643d58a8a005126464d070846a017248610b85356284063232783b7090dc054124d4a26f422c5449c0f1693090adf0f55752868d240b3c2c2c862881ea1b33e5444241064adf3214ec11f4192d701bd36bf9b2da6c6ec0247bea8cf8d871bc4ee8acd60c6768c4545251c7c5041202809cc9300221fbeb 0xf452514825d049a33b65381a498ea5b28aaa010400528a2a21a0e0463513d7aa51a5a2a28a0a1990b0c8f7500b3e9400e887dc0c6968e2d13d42205f78c32580798a8d1d14d683898cd84745e4c2b449073518bb4f2963baa01139412c963236740f4d85468e8079828d0d149673810ab70b074598176053226135403dd628ad 0xc56802c3c3e27a8a901c38df862b40161e1f129007070ed6679a545268b3d60c5c437742a6bc5890a7826a51b5c5af1d538542ae894a19a892a25ab0436508e66040f2542bf98ea414f14d4626b6d6af031cda35746b68aeb51b0e0743392e1480532940f68040b50081fb4ddd974a6928caad135546a68d5d5a9da3048aca32 0x88bd71bc420f21750f49956665d6bd994645e3d403199c665cd54b972cc607f8e6d0b80081af6423a5995431082aa92421a41700c035ea34c315c4f2d0107c421ea2d5e293459eb06252e3aa24ab8de01e6aa70a855d19ba242896ac11194365145a11741063e7150b8e5752105d14e403866545250d7a0533a04c7480466570 0x78c3368bed047a0974136974a5c2990a2929f2a160fc50780374323c23ed70c5068eeb916f99171e6a0a02045c39f4a0079f4a63afac071eaaad5fc6043f9951a50512dad6138299e9f2c0f682fb009a98036070c714ea528be1438ce06f78f564b00e2f7081028009a9800230c8fb500b050102eb800f62df0600f043129f32 0xf2389b963203032364ad4840eaa2309a41162cf583199a09371e5c757cb5a0b8de07f69e3c4a490180049956665d997a6500f8f5049b8ea8a4fe2aa34a95a9fca06f7a25e9941e71800fad5e3d4126e3aa513e38a0e0665eb55275b0c46346a07f49b4f509a48d29d4ae33b462cf553081603ff325178b5824d5abc0233f466f) (l 0xfcd051ab493ad2158648040931cb9748e26e506030a2103aaf78b9742c4c00b51c5e4b37a8c01bd40201fdd5008f71c5719f1d5e994126825d04da23335508b199a69f8aa59f96a29ee6379a08a5fa9199e715081c7a878bde262800b4600ecb7928f086f5c717542389bd40203f34146ad24eb485619201024c72629d3288c 0x580bd01bb7162600de80611eb55275b0c463d4269136811e824d4ad735503fa8d2974a69a8ccb9aa82000e462ffcd5412013a962f7719da3167aa9f32b9998ea6925178cfd009a29008493a65a7809b5e2510b0c8fb500b007b16f83007821894f99445ec5efe5a8a7b99545d40f21e97971bc2042c4d332b25eb5ecca322806 0x7ec93b5d93b2db4f53d03c83453ea8e3d1eda202865ffcb4028dce07b4006f2a3a09218fb2c9280317ad6304e1431284d4c2ae39d10488743b1f886411ec98e38cd7d52f50a09f4136cf2b0a0126e6483c9f4e7abe90082dd00e56a29cb1442054c1912ba11323e04fd8a01e8941269fca19e99402e838079c631c5c754026be 0x569603f530752b90ae50bfaab2481409af668745076bd8008683c3f978c0dad58d53761919e814e82fb9eb7891818a40a358540a1cafab562503cb8e018d473c2c026b39f1420734abd7c191404c438901be1400bd1c9a3df4415ad504773a9e08a7f39128e18bb2e155892d3ebaa59a13a2cf5c60ea5413e85ab626b8a283b3 0xa45c73fb5cd008740fe8009d561558620199a3a053aaa50c08782800e10aecb94b16b0ed6c408dbec00f0fe534d10e8f825580c501487c428554eaae6a9cd4e49700e800018fb549fd72a579610ade9458b9f2e523282a7e71569603f5300c670373ea57aa5c857285cb97f55209aa9faf5ac64501310a38f3329b90280d55d1 0x3f932154c8532567e5375420114c8549203783c375414174a5baa50629000e4a000114135022d019fa7562514880d69251cfc8d7b020ce8c12bd6012f4472e37ac60980dd1cda3e74435189879221dc967422c7d9902efba950226045a043c046d3e226760834b22c6dd923062aba1b84fd5a9fea7550009418a40161509a8 0xceea00128015f54af1013685837d4faa0bec15ecfca1039c501bc591a147ec5604df17a2012800f2960d1f2fae5dd054fb7432469a829813d54904484d195e46000cda4d5be0ce49404f507764253543a5502aa5a9803198620c40af44c0002e54586bca05493d93890948523a509df09db02bd130000b75e4f215715c8a022d 0x8a3a073e8fad11143968a48261009400f08da0158c1300d4d3c1e88e4591b145b71135c6c78001084e043a261aa4eeb40acd0085506a03074028021064ea97145cc880a7490b273c4b8b0b06fa9f552d40bec15ecfca1039c5021064ea97145115255e64009e299487c429dd40068892800ce19fc1f2a4426b05db21f54b8a2))
(n (l 0x4a107d019c756886680640673aa3b7678592818b914ad54286205ca9a5d0aa46ed517001782948ba85fc008b5a332d42b436341a023d4cccb50ad0d8d715c1276580304e7b2454195aa9d0a6a9fd4140400484270009e15e04d008569d54060428766aa48067069d7a8a60534224e33af580ed0af7beac94f88c62ff09f6393d 0x5e03b473ef655470fb60fbf3ab3c2b0ab8e460057a09367ae73512fb3329b9758a1c2b1899e19ea6f4aa7822d30eb3080160420000768e7dad510431f2290a07d6888a2930804b17b812d535656a0f267939acfea652828081952eb15cd539a9c92e00005f38b176e6d50c9398c4cf0d2e825a495fd79d94215452f5283203b6 0xd02158595b245cad675508500ed90e785000687ef85eb67841019f7d50e179f4a323cfb2557b18873e8fad1114c229553cd3443a3e0956a0290f7d5e21758bd72e48b29194153f5f19e05cdad1620b18511d66c7fb273e962f7d4fa20850b1b7648c18c2a76b10464ad5a2d0c9870b9a25f4a44e13b0ab8e1051cf9d946eda9 0xbd828a404826368650114e3f92ddc26296a2a03d68b0a25af3cbf901bc03dd5774598e7759d14620120987b15beaf5eac125014a9fc39148ba859f17ab5c8d3a49be41fa8580856165637d4fcb39282fb059a0d3af514c22470a823dc915062f5b3c191a4171be7f5081ceaa0c089648bd7a88ab234910c97932fead43f5418 0x208060b2f4d0add26a027285000aa3904031301c09a1533d0d2642602a80eaa9bd1ea0a21e9942994b785a40472d886e81300751b7fb351e1a2374065341d63025a3af4e21144801e3fb45b5409649219f8fe7b0668078007402ea27f62a67bb2825d2882404508a05540000182cbdc8202952004f847245a91410ba3d340407 0x84e04da0027c55514428340183a1ba4d45491141e1a237679518c53550032c427281e7688c0214b0c42a954122a2ccd17fa267fa9f14144492cec80f1ac4190d780004ac4c08618f80478688dda196724001cd53e2933b855654a88532665c003074025ce280a483290760b697942e5ebfe28f0d11ba032aa7eb5b8dae001547 0x2654271a80c1625ad5a8e34898c0a71113a3df4084193af5c654455993224532361034d110c7d14d524450874a0234d1f0419d82e50bfe2f60cd00f1537e812267fa3612ac96301956b74ab55064dc8e27c51fba003d75193a3335cacb34bd492500e50b483f85078472d886e8643ac03c8260ccd0476c65436d935c6c780290 0xae892d108d1d209c401502d552042a2563461c25edd402120930a1dbad069d45d110cbd437cf45401354905123b7534047a197a0036a54e5035fbc01a07e99c2a45dba8b1b2a82102405071bc545119a007f00a3f0465ffa824625105444508ed0ba628e1d0cef8a690014f2a101d473ffac15d1c166e020651d43cf2a821024) (l 0x93ee4001e38eb96a9f094966807843a568021d100c045fe69a0e176aa007553f3d069270b3b1f3ae8c07e31cc1611f8a111f0d8b0846049e55922c341ca85401f7a64ed496226c5e57d9000fb4aad6f510635109443511545551594054a1a18e5aa89880a6cec55f85998a6549048488b49a8a8d35471680ea187a0507fdf547 0x195c67488fd058521f02a8988c8d5596abaa8405458e3af00e3204d6880600ca2b4b3917ba88a6341c235576ab96a801d6e15fa68680738ca185b5dbd446dffebb7283c0f5a12374d51c5a016ee010071d481eaa6e730fc4862f2bec8a81a1e237402dca48f46c0cd175664fc170d44038d980e12374d51c5a027446dedebffa 0xa8e2d1676ff94a0001e85a38d695e06022ad6e483c61c2865f709451d82fb15da241b391140352af00e528c001d166e1496a4544ad4aa166c6cfa38026d05629292aa032b88e55042010832768b8f2e6429932a3cba3822a3d068aed1498666a644531ca0e5e1a1c5fc7944eda25e646d5446eed2a296007d5ca2c6c531f8190 0xe74a28a8d39471e80023114884b00d562032810ab5f85c130256b921e80b744cdbe491566951617715a156885a496825008a51203a80aa022ae58d4150ca597442d1c0315412c1c898787c03964c03d0d4401722813dd354716a61e003e9442d4daa14224000d7b06c20c771300544326210b4319470b3f07c1881ca935151a6 0x818a9959ff5ad420746214ce99a062b6500176d8d4f80baaa42cb94016ec0cd00f003554dc066fe6ae028d88bff03016e8cc5a500052212d3206280ca003808dfc173853c208934223501e8322980266c7d732670a7841128a5a4d11a80b183233cb1c5fbd4ca7a1b750f62c7c847ad3fc9743005e8b0a09690465fb2e7685e4 0x62816a59920167e1686003ba3a02ce317c5455d907c167638d140241dcad2402d40e5063e92772a173c61b4097ba328cbe0113774b28a8d41472e9e405fb48066774a7e01e6e60a21a904048e54259755770a6aa45821111447e8a76b518e5ea81d819a01e006a20aec6a2eae50cb9553fa1811050d862aca7e6a292b341b139 0x4007a1977557c939bd83610a626776b422a087c2282c5815f09feab216148649ca824fc50cbb3ad2007dbdd2e50cc944551986902556b70314065267c8206492a96ca6402ece6b52a14aec9ca0acb91954108122a211e992e339a07e9a1a19d4465165448e8e412c486daa26ee975151a8a8e6decc02690408905a202aa85220 0x4c3ea6a3a34a203ab84e2092a84622bace8a210241f8a112acbbb51c845705dea80ca683815f09fe6aa3e0654d10b87cb38cf992806d1a1447512946352080e308df44acdaa291e65148505c1226097dea8060d518876d3d146136335890148f328a4282e091304bef54d07899018fca084034585221272b61805d14da269025) (l 0x10f7ca06ab65c6700822ac11bbea20b6a31a296f60d6a2c2720983713e4dd97745a1d6965b48240524dca2ea810a04a81aa062861fd9ff6a01b663889b726e517568a5a5d4fc08cbbb2d0eaf90484dcb460722c28d2a494d809a294036878108b10c1c5e010ab5fff0a362900cc07fa70ec02062822ac171bc820840e56c9a1e 0xf5446510d1edead01eeb349cc2877ca3631d5c9159d50df83ed58807a898a6232b6168e6352988cab9c370f815176407a5d164c03d000e3900cde94e6026ee995150d16e7d22006d84181d058aaad9c484c9fba54003900cde94e602b2e3aa4720cee687c80db72ed1469cb3241c1a8a492966e5a882da8c430744ce1539a8cc 0xcff76a16ec5213c160e888d98445c818ab5b9ae9ec6e05881312677ca4a048706a6504742c0c051c242301b42e50ccd553fdd14caf81e6ecc194a280f4056f70054278b10b37c87561d0006eca3d28d5a1d7d2c796d1ea11296514869031409503546e7127a40b4044dca3d2261b0b030892092966e518f78a226f83515d528e 0xcbe0a94ca1907ff1e83889b0e60900e3a1cf402e9a1e06ed49435744ae946a9282ee0275e2e33d22a090ac782a6ba241244e484a039e8062e203055498f1f9452872d1714695ebd412b908be40a570b246150090fd00996307c02d689028052d99411d194075e1210540bfeae4bbaa0fa8383615100383f2603e77c97542bfcd 0xdd4f803c70b9402d2ca9a9940116f486022063c95a45ee560ac768078e2787ea9d5150410e20b086051205ab9580dd070a14fa496430481cb40300a26028e38d4a2ea873d0ebbd82d16ac10c824220b2816a09282aad11d11e83889b048782a55028006dd2101e84a48009677ab93a8b0ad98f4b3828bea4c20e7a010c1e244e 0xb51855d312db13132fbf500da58dea46b737504140f7e48ce2a6782a0234d25492a847c0665cdd4e22f8a9300a0b0b0b4b2a6a74ffa8ef18a2221f28cb58825c93c05a586d2328332fa8c5086232ce86150081db8616c1ee7ca0846209514e499baaccf4ea8a80addf25100a0006de8c030e5a016cc5fe01a8b88a07e0c07a4c 0x8dea39a884022907d6320918f843e1ed2fb6a2bddb928d80f10aef00c7000d003a9929b5a69776005d00da01f4126feb6917243d102c1f6f00b3d2ee6ab19443321079417518d04420114c440211a81421682ea2924bc136ca4328328e433c52aa4223eb4123eb402711f450a8605261466c118e69084056505b5761640af607 0xc5fe0f21e86001441b232eed1d40a4daa4e51973028848a4720e7914075425571bc426109942271248846071e7b1112bd3201a8844b791e80928152c84aa093498482ac0430100855f4fa80420032a7908858a7147217b830a0970804a0465bcd67c94a8053d215e681ff3e51b562ffe01450d8f440b1aba29e80bc0acf6a372) (l 0x8869853cb44e89048a46219b4e449329188241f5008b4f0177033d1e99c2ce80813a28e440a01a4d414c1be81ad169e1e9a82267753a9c8874197b69c8eff06ba983cf5d1d74e53912600814a0878d836d2e3c1450914aa6e063428d8568aa51fdb1119fc7de9caee2f833d0810f41b9bb9e8ea54aa0c2394934b521c730914 0x1599c5cac1edae2c78d9f0d391dffa5ac67424450021274cf537234d20cf4d74b503fb19d094de88a005be465fc14a9642a558cb28b39d8e8e0c3acc220914dc443a19894482223864e22038e4084193d15ced5d25717990df4e5680a9bd03407b6164e1b7a2983ad5492380 0 0 0 0 0 0) z z z z)
z
z
z
z
z
z)
open T8 in private def allData : T8 := n ad0 ad1 z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 27 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 64 27 (BR.at allData 14 377) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 64 91 (BR.at allData 23 278) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 155 (BR.at allData 24 214) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 64 219 (BR.at allData 25 162) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 64 283 (BR.at allData 26 102) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 64 347 (BR.at allData 27 79) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7_ok : checkRange allData 64 411 (BR.at allData 28 19) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8_ok : checkRange allData 64 475 (BR.at allData 28 987) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9_ok : checkRange allData 26 539 (BR.at allData 29 956) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c10_ok : checkRange allData 19 565 (BR.at allData 43 323) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c11_ok : checkRange allData 16 584 (BR.at allData 55 353) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c12_ok : checkRange allData 15 600 (BR.at allData 67 948) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c13_ok : checkRange allData 15 615 (BR.at allData 82 544) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c14_ok : checkRange allData 17 630 (BR.at allData 96 304) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c15_ok : checkRange allData 15 647 (BR.at allData 109 922) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c16_ok : checkRange allData 50 662 (BR.at allData 123 420) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c17_ok : checkRange allData 17 712 (BR.at allData 135 138) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c18_ok : checkRange allData 39 729 (BR.at allData 149 613) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c19_ok : checkRange allData 15 768 (BR.at allData 164 34) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c20_ok : checkRange allData 35 783 (BR.at allData 176 267) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c21_ok : checkRange allData 36 818 (BR.at allData 190 50) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c22_ok : checkRange allData 30 854 (BR.at allData 204 409) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c23_ok : checkRange allData 25 884 (BR.at allData 218 839) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c24_ok : checkRange allData 5 909 (BR.at allData 233 142) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c25_ok : checkRange allData 13 914 (BR.at allData 245 695) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c26_ok : checkRange allData 15 927 (BR.at allData 255 129) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c27_ok : checkRange allData 17 942 (BR.at allData 267 613) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c28_ok : checkRange allData 11 959 (BR.at allData 282 345) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c29_ok : checkRange allData 14 970 (BR.at allData 293 544) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c30_ok : checkRange allData 18 984 (BR.at allData 306 417) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c31_ok : checkRange allData 13 1002 (BR.at allData 320 969) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c32_ok : checkRange allData 24 1015 (BR.at allData 335 437) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c33_ok : checkRange allData 25 1039 (BR.at allData 349 831) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c34_ok : checkRange allData 14 1064 (BR.at allData 364 162) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c35_ok : checkRange allData 13 1078 (BR.at allData 378 1012) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c36_ok : checkRange allData 28 1091 (BR.at allData 392 902) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c37_ok : checkRange allData 33 1119 (BR.at allData 405 346) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c38_ok : checkRange allData 16 1152 (BR.at allData 418 524) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c39_ok : checkRange allData 17 1168 (BR.at allData 428 876) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c40_ok : checkRange allData 23 1185 (BR.at allData 443 711) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c41_ok : checkRange allData 12 1208 (BR.at allData 458 457) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c42_ok : checkRange allData 7 1220 (BR.at allData 471 58) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c43_ok : checkRange allData 50 1227 (BR.at allData 483 530) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c44_ok : checkRange allData 16 1277 (BR.at allData 497 532) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c45_ok : checkRange allData 17 1293 (BR.at allData 512 519) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c46_ok : checkRange allData 28 1310 (BR.at allData 527 364) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c47_ok : checkRange allData 23 1338 (BR.at allData 541 828) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c48_ok : checkRange allData 23 1361 (BR.at allData 556 168) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c49_ok : checkRange allData 13 1384 (BR.at allData 570 546) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c50_ok : checkRange allData 18 1397 (BR.at allData 583 889) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c51_ok : checkRange allData 13 1415 (BR.at allData 598 418) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 27 0 0 0 h c0_ok
  have h := step 64 27 14 377 h c1_ok
  have h := step 64 91 23 278 h c2_ok
  have h := step 64 155 24 214 h c3_ok
  have h := step 64 219 25 162 h c4_ok
  have h := step 64 283 26 102 h c5_ok
  have h := step 64 347 27 79 h c6_ok
  have h := step 64 411 28 19 h c7_ok
  have h := step 64 475 28 987 h c8_ok
  have h := step 26 539 29 956 h c9_ok
  have h := step 19 565 43 323 h c10_ok
  have h := step 16 584 55 353 h c11_ok
  have h := step 15 600 67 948 h c12_ok
  have h := step 15 615 82 544 h c13_ok
  have h := step 17 630 96 304 h c14_ok
  have h := step 15 647 109 922 h c15_ok
  have h := step 50 662 123 420 h c16_ok
  have h := step 17 712 135 138 h c17_ok
  have h := step 39 729 149 613 h c18_ok
  have h := step 15 768 164 34 h c19_ok
  have h := step 35 783 176 267 h c20_ok
  have h := step 36 818 190 50 h c21_ok
  have h := step 30 854 204 409 h c22_ok
  have h := step 25 884 218 839 h c23_ok
  have h := step 5 909 233 142 h c24_ok
  have h := step 13 914 245 695 h c25_ok
  have h := step 15 927 255 129 h c26_ok
  have h := step 17 942 267 613 h c27_ok
  have h := step 11 959 282 345 h c28_ok
  have h := step 14 970 293 544 h c29_ok
  have h := step 18 984 306 417 h c30_ok
  have h := step 13 1002 320 969 h c31_ok
  have h := step 24 1015 335 437 h c32_ok
  have h := step 25 1039 349 831 h c33_ok
  have h := step 14 1064 364 162 h c34_ok
  have h := step 13 1078 378 1012 h c35_ok
  have h := step 28 1091 392 902 h c36_ok
  have h := step 33 1119 405 346 h c37_ok
  have h := step 16 1152 418 524 h c38_ok
  have h := step 17 1168 428 876 h c39_ok
  have h := step 23 1185 443 711 h c40_ok
  have h := step 12 1208 458 457 h c41_ok
  have h := step 7 1220 471 58 h c42_ok
  have h := step 50 1227 483 530 h c43_ok
  have h := step 16 1277 497 532 h c44_ok
  have h := step 17 1293 512 519 h c45_ok
  have h := step 28 1310 527 364 h c46_ok
  have h := step 23 1338 541 828 h c47_ok
  have h := step 23 1361 556 168 h c48_ok
  have h := step 13 1384 570 546 h c49_ok
  have h := step 18 1397 583 889 h c50_ok
  have h := step 13 1415 598 418 h c51_ok
  have hlast := h 1427 (by omega)
  have hzero : multiLits.get 9 1427 = 0 := by decide +kernel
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

end OMA.E107H1R1H3R1H1R1H2

open OMA.E107H1R1H3R1H1R1H2 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H1_R1.H2]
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

