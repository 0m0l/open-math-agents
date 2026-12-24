import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step h1h2_r1h4_r1h2.
-/

namespace OMA.E107H1R1H2R1H4R1H2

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
  g 6 7 8 = false ∧ g 7 8 9 = false ∧ g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = false ∧ g 5 6 8 = true ∧ g 7 9 10 = true ∧ g 4 5 7 = false ∧ g 8 10 11 = true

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
(n (l 0x9b65ef036cdef0048da55c798b67b36ae6f9ade828c49812369e864c91d192657824c49812369c0da6b793a694889d8d15273645864c91919235781d848c369cde8e5915d07132441c8c520761254a5195c0123ef864c95c369def41cd84917362545cd892063124 0xe6b7be0a31241a6af78369bcd45c99153a694508da77812369d9bb66ac12369f066b7be2a34694188c521962370da73bc39abde005b378679cde85d891469cdef0da6b7d28374500f37bd8fadce86a48d89abdefa7b2af63c6459824c49d06132463ab2f5073624 0x575e62e07612445cd914013def9ba6b3413cdef63ab6f21a32460da6bbd5d7abc63ebb3401236f9b726ae3c67ab571ea2c39acde8ea515c67cdef4eda92013abde531a96c013cde8ea59e14a695882a449a093124575e62a6ec7ad571e6ac678ade0e737be9feacd 0x52da5600126ef85d88d55c798a8f99e742369ef004da680124790048f7d3c7a4b9ba6af63dc9ab464915d4b6a5808eb3782369ae9b25eac3479ce08db378347ade57672ad0736148e591600369de04da77a1a3369026b7bc03abde0dab3781236ef825849e3e679c 0xd9eb794a69570d1a77801236e04e6b796b9a78026b378236def005b7bc12369a818c4960a336908eb7bc03adef86a48dc01269f1a6b7be9fcade52da9e15d7a8b4608d1436abde532696e6e97bd82584dd5e9cad01a6af03457ad8f1916a1763455b269e23a9458 0x9b65e2867abcda7f2f793c9a4ba7f6b3869bdef04eb7bd4c695ba7eb3783acdef9b662f0369bde0a6b7beafcbde04da6b0369ace04eb3792c6a5b63f7af12a495800e6b7d4d9a5b41c98501369ad00da6b42369ad1a6af350716241a6b37a3c648a004dbbc34579c 0x49b38036cde9b71e2839abcd82448da3ed9ab4f5e12d9fcdbe004b7bc0125790048e681236cf00da6b21a326900eb378239adf08da6be092147004da702369ce82588dc01269e420491518274567f3af4123cde08da6b26e97ad575f22a3c645b0d15a70239ade 0xd2b7bc123def868c9266fcbde82a48d80369af26b37bc369acf04da6b80369ae8b24de9afcebd4248d5c34acde4244d5d2d6a5b004e6b16d9a7b048e6b023abde0a6b37801269c8e991603469ce0d1e6f23c64ab0d16af0369acd8f196ac34569e81d8d15162345) (l 0xda73a093246529e5626d97ab008da78349cde0da6af00236ce4a8e5223c679b19e33783678ad4a9a560136cde0d1e2b41239ad048db3a2e659d41c59163c64574e9a5603456ac81d84d46789de4f1a92c019ade06737bc01369d02737be6f9cde4f1e12c1236cd 0x8f5922a3d679c008e6bc023def5fa7630349bcd0049a6802369a8284da4369cdf008e6b53d6a5ba3e6f798e9dbc0dab7bd3c694b575e6f15d7cab05b37be2c936a8fb2af62e369d0d1a6b1091457465195d4d695c6366af16c9a7b535a56c013cef099eaf0267ade 0x8db3bc269abc9bf9e763c648b5f6722d6d9b78008f3790613250d26b7a3c647904da73801369e04db3bc3479df009b3782678ad8a4d15c347bcd52da55d5d9c8a00da7341369cd08da7365d6abc8b8de743479de4a9a520039ade57a2af40169ce066b378019def 0x8f37bd4c785b828c5262a336900da7bdafcdbe52e69613c674b00491a4069def00da73c1369cfa7aaf353c794b0048eb12b3a788b0da6a2c349a8b0d1a80139ae04e6b7d2c4a7b8ffaaf54d785ca3a6f340239ae048e6ba3ba67863a6b3507134519e2b7c0123cf 0x8718ead0a13240d16b78167ade575e6ac3457bd4f5b115172345048e77a6ec9ad019e2b4346cde048db783457ce4a8e51434569d19e2f361c63595b6b1e26c978a19eb3797d9c8a6bf7af22936780066b7c0169de009b7bc0126de57a762c136def8fb5a723fdace 0x8ffab343678bd00eaf363feabc870c9a93b67458f299ee1a236908d9e263c99ab08e6af22c346900e6af26fe7ad04daaf19fcead004eaf12a37488b196293d694c8aa59e2196238049b378367abc8b18de43469bc0d1ab7a0931468f2516e2e36ad8ffa6ac3469ef 0x5fa76f01239af004e6bc1369af0048e7a6e98bd828c9197e9d8b0048f358facde4b0e9e039bdef8b4da6e0961234f5a56c2369cf870c9197eacbd46518957e9a8d4204c913b7a4804da7bc19abde4a8e560039cde08e737834abde4b5e92e29347804e6b362c369b 0x4a4d91d2936780d26af03469df5f26a2c3459bc8f1a6ae3c658a059e2b66c978b08e6f340136ce099e7783456ce099e2b03678cd9b65e316d9c780d15e761c34694f1e96e1a923857a2b353d784c8b58d653c594b8b596713c894b8b4de721d625900db7bc69acef) (l 0x4a6b13d7a4b0a6af780267895ba71f4139abc059eaf0067abc0e6af382379ce4f5b120169abc8b18d661c62598f996b60761454f5a56829abcd81d89150a24154188c540123ce4a9195d1936245fa72b469abce04da6f01379ce4e9e514679cef535e56d2d795a 0x8e77be1a936882a4da20a91360eaf7be0a91274f5e96d2d3a7801b37bd4d6c578ae8da60ba36941cd9140139ce0067378139cde00a73797e9c8d0d2af3519235846899614c6a780eaf3792c6a580d9ef7a3fe9ad4a91961092457424495d4d675b008e6b0239cef 0x4f2292c01236d4f6292d2c7a4b049b7bd5e9dab4b1e5680136cd048e7361d249a008e7362d349b0ab37be2ca3690048eb51b49274ada5612a394786e8da67f9bde824c4941236bc8f251ed2c6a7b42450963dc69a830c49a0ca36902b37bc0126ad5ba76b16e9d7c 0x19e7781269de0d167799fcdab0d162b01269cd0d1eb343456de19e2b343678ac63eb6f22934560049a762d34790e6afbc346acd874c9e4349acd0066b359fdead4ede9600169cd048de261c92364f5a914678def048da261c32694f1a91429cdef4eda9601369df 0x8fb26b51a26579b65e2c67abde4b126ac346cef04de6f11a37244f6ad163e645c9bf9ef43459df8b0d1e61c32794b5e56d193627531e5680139de576722c269ade4b119666fe9ab41c99155dac8b9ba5e34239acd008e7789abcde4acd5213a69574ad1d614a6978 0x5b3bc169adf01a6b7c347adf0d9eb7c267adf08da6f22c63ab4288c502379bc4689d223e67ad8b196ad3d594b469a4d52d594a575e630069cde8b18e290813458718e280169df049a77c0136df04d9e24236abc8fd9f395e7cad4a8dd143457bc469195e193457 0xda2f350913240d1ab7e1c329a04926b23dc45b004b3be1c249a08e6b3823abcd4f1a12c0129ae8f2916c239aef8f299e02abcde8ae99e17d9a8b63a6af402acde8a8d9e23ba45882484da2dc9ab00a6af01267898ff26b402369c0d1eaf001236c0e6b3be6ca78b 0x460dc901678bc0d1eb38345adf4ada9e1061345858c916063245864d1621936784b5a1721932680d1a3792b4a784b5a570123cef41c9056073125535a96d2c4a784ad2560349bde828c924367cde5319d6d4c685b00e6b362934584b1a16d8faebd0d9e2ba2e368d) (l 0xa3e73793c9a458f652f12d497a8f651ec234569575ea3002adef82a448d6d9a7ca7eaf780123af02af7bd3b69484a9a4d52a69378fd9e7001239c0d1e73d3d7c5a8fdb37a0c61238318de426cdef8718de57facde02af37a3ba4694e9e56108361267f3aad081624 0xd166f4012379006b7be0a34698b8d2683478bc4ad25e21a34694244c952c695b535e9723ca69b19ef7bc0136cf004daf13d6b9a4688d5e2a3457828d15e9feabd0049ab22c349b008f3bc369bce004e6f012469c1a337be3c669a830c9190924158f71a6d2d6c78 0x48deb63b9458a7faaf01236ad04e77bd2d784b8f596280126cd8b58e250823148758a252c795b8f5967069abef9bf277a6ec9ab57f36fa6fd7be57a72ac1246ad048eb7d4d9a788f691e21d246a8b4de312d4a7804e6f363ed6ac5feb7381249ad4ad255e2d349a 0x8f996763fe6cd0d5a7780269df8b4dab22d346a9ba5e316ead7b5b671ea1d326a5b6b1ec349adf9bb5e2e3d945c532296e1a9247571a62d3d6c5a9bb5e715f8ade0066af13d8a4c4f5a52d1a693719e27bd5e89bd86a4d615d698b4f5e9223d94589be63793c695b 0x4a1159e6c99ab008dbbd5fcebd8b0de2a3fe69d41cd8556fde9d8fb5a691a392587188e41379de08de7790736254a4d9603469ad4e9e5223e67cd4b0da243458ad8ee515e3d65bc975a2f23d645b8b4de280123de059e7783679de9bb1e740678ac059e2b13c697a 0x8b99eb52a79484f5652a6dc7ab8b18d693a6978575a6ac19abcd026af352a69788718a253c794a8b19e2a3c678a8f591695d89ab19e277c237ade0d15aba6ec78d00d15e57d9cab8b0d2ae2c36ab4648d190a1425870d2ae3dc45746918962e34694b119e4036cef 0x91a6b23ba478824915d3b9a454f59d2e192457a3aaf34123ade099e2f20a24698b299e23ca4788f291ee1c237a004b3790612458588d1606234508d15e423457a8f719e03456ab0d1aaf0359abc46498dc67acef4b15e2d7fcead19eaf38167adf019eb7d3dab48 0x8724de809abde04a737a0912474b125e92b4a58468e4923944574ada9621c327a63eb2f4367bcd4648d1c367ace8fb19f52d695b8e519e01246ae04e6bbc013aef0d9e2f00367890daaf34345bde8a4d1a14d685c0049a266e98cd0049ab83678de41c5095174625) (l 0x49a73d8f9cde8ff2b78678acf048e73c6789cf87188dd2d3c5a83188e436acef531a95d7faecd0d15eba3ca48b8fb1a683459aeabfaf360ba12319ef3780123ae63a72f61c627a41c588e1c625a4b5692d2d8a4b4b1256e3fe79d536296e3c678b9b71e2c3478bd 0x535b1e01246ac8f29a692d3c784e9a51e3d96788f651e8039def0d277bc0129ad5ba75e23d9abc05a77bd3d795b86a49a001239f8fe6b78029def8b68ded3c7b4852de9602abdef531a5612b39788ee59e20a31278ff6b7a3da69b8fda7793c695a4b5e96d1a6923 0x6af37801abde535ed710923584ada95d2c6a785366d620932478b8deb63d6abc8f9aaf61ba2469b2de6d8fbcde870cda439abcf8fa6b352c3a7b63e7af66e97bc5fa6af20a3129828d9e12b4a574ada91d092315870d2694d6c7a00491b12b9a58830c9a63dc478 0x8768de00139ad53269e003acef8bb5ab0039bcd4188d140245798b4da703459cd4b2696e1ca36906b37be3ca4698f291616d9c7b8b699e012adef52e69e23ca457048eb3e3eaacd868c8e63fe69a63e6b360a31460491e243478ae006b37a0a23690091a6a3da45c 0x8f251691a2648575b22e2a94578b58dea2d63ac08db37c346cdf00db37d4c795b8ff5b7a3f67cd4b51a28346def08de7362e65ad8b18de92c894b4b1652e1d638a460dc963d64599bfa6b51a372557a722c1239bc4f5ade66cb9ab04de734136cdf8bb4eb12b3a45 0x4a9a5150a1936535e16d4c7a5b4b2292c01cdef009a7361a93455762af21c927a9ba5f353c9a5b4f6692e061235469a4e15d6cab4f1e56d5e79bd0066bbd3c8a5b005a7bc1678de4208d150b4a588708da61a92484b1e12d2d784c04a6b793d6c5883248d802369f 0x4b5a9622c96784a925e2073124824d9e12d4c7a830c4912a49570d337bc0129af08e6b3d5e6abd63f36f839acdf830c5a60c34694f6b2683458bd5ff36f97e9dab5fa76b15e9dac004da7e6ed7ac4f5a5151a69278f596b13c798a9be5eb95e7abd04e6b3a0c3249 0x59e27406789d5be75e14c5a8b0d22f362d348a9bf9f340269de059e3340678cd099e3343457dea7f6af19fdeab0d166b43467890d15e252c7a5b8fd9e740369df531ea2c267acd08de2b66ed78c08da77c02369d0048e7402cdef8b719e00678bc004a77a2d937a) (l 0xd5e77e1c36ab8ffa7362e347908dab795ebcad04deb780239df8fb5a752c465a535e569193645424d85119364747125683456df531e6295f9bbd4f671163c658b05a6b78069ade4b0de2a2c648a5b6b2695d7c894b0de2d1a352857672266dc7890d9e27426789d 0x424d91d1a472800dab7d0a3628428d8496dab7a08dab7d3d694853566ae2c73598b99f341379df08d6b795d698a4ade1155d89bc8b18e252c79388718e252d894a4f625293d8c4a460dd151a27458b19eac067ade5ff3af4357ade5beb5e16fae788f71160359ade 0x4abbe2ea67d4f59d30029ade099eb3a19236809a33782678ae099ef7812acde5fe6af023458a099e2f4234789536695c237abc04deaf23ec6ad8e9915c12457a4e9e55e0762355bab1f56dab788719ead5eac8d4249850026cef45c98d4269adf57f3ab50a4712 0xd16f343459ac0d162f03457cd0d15eb034579f0d15e7834569f0d15a6813abcd04d15e4124579048d5e4123456008d158016789004915801235652d9d60368cde8ffa6b0023ade535a16e3da45b0d9e278039aef0d9e33a1a3258864d1e12d9a5b8bb19f402abcd 0x63e6b797e9abd5f66af17d9a8c5f66a296ecd78575e2ad4b9a5752da95d3b7a454eda9153b68454a8e5e107461241c8d150712452af37bc67adef19e77bc679cdf19e2f78678ace19e27386789cd0d9eb343479cd0d1e2b03469cf0d1a7343469bd0d1a6bc3469ae 0x9be5eb66f97ac9be5e2a6e97ac9ba5e2a6d9abc9b65eb26ca9ab9b1e6ae3edabc8f711ea3da6788f691ee3d678a8f591723c947a8f2515a3ba4578ea51e23a94568e919e23964788b8de2a2a93788aa4da22a34788a5915e1a967886a4de21a927882a59e2091457 0x424d8912c465b8fb1b360963459bf9eae3b645882588e13b78458b0de2c0136ac52de560679bde04a73bc036ace468a4d8137ace8724daa3954578e5d15d2d47588fb11f52b3a588f719ee0631450d9eb3c345cde8b0d1e94d7a5b004eb79091356abf6f3a9edabc 0x4b4e96e3f6ade005a73d5d7aab9bf1e723974584b5f16a0c6127821c4952d3c8a420dc4a0c678a83184e52c368b5726a2c0146ae5febaf61932484b0ea2e3eabcd4b0ede16c9b78abb6f363ea69a424588e2a345887188e92a37588718a292d594b4f6b12d2c498a) (l 0x5fa76294d6c9b535a95e0c346a42518954d6a788feb37834589f832848d3d697a428a49a2d936a09a77bc678bce4ada1162d937b4b4e9ed3b9a694b529ee2c33ab4b4ede23fabde4b5a9ed2d395b4b0d52d3d7a5c4f1a5150a69274209cd50a69254b0e92d3d7aac 0x4db796fdeab8fa6af54d697c531ad620ba1390daf7bd2c4b5846ce49034bdef06af7bc0236cf008daf0129abc8b8def23fe69e828c48c347bce4b269ed3c9a699fe6f3834579b009a7bd4c697b8b8da692b69575366de001246a830c518367def870ce697e9a8b 0x8728dee1a2469004ab7a2da45c00aaf7a2ba37804aaf361ba3784ace9201249ae5362d714d9a5c4ace9192b3a47535ad70036bdf8b8de3439bcde0d9e37d7ebc8d531a9612c6a575f26a262e34bd8ff2af40139ef46d15611a395885cc9141269ce4f1a6ae6feabd 0x8b4de2d4c9b585fa6a303abcef936aaf21da37b006af34023adf0049268039bcf8ee51e22b3469048ef363fe48c828c9a62ca3785fa6b362ec69d5766a2e0c339a8b0ce680139cd8b0d62e3ed6ab8f71a722e378c8b28dec0146ac870d26c1269ae8728de012469a 0x63e6b3a3fd69a0d737bc013acd828491e2da378048e6fa2ed69c8bb4e6c0269ad824d15e2d339a4b1e16e1a32780d1e336294678874ca694d6a9c824c9214b69785326de11926478fb59e21ca2690dab37d4c9a58532695e1d349a874c9294d6a9b53669ee1d349b 0x428dd210826144f5692e3e69ab8b1916c69abdf8f99eb21d627a8f59e261d623987589e53e9d7c4b1e52d2c374b8b5962a196258875896dbfcede4ea25156ecd9a5bf3a6a6fc9ad4f1e5695dbc8a8f59eb15f9bde9bf1e6d3d7b45048def15e9cbd08eb3bc13acef 0x4a9a4e11a6928469a4963ed9ac57ab22e0c926a4b5b1613d6c7b83244992c6a4800a6b362d67ac57a76323d648c4f1612d0926484fa72ae2d639c4688d215c89ab82584a12c894a008db352c468b9bb5e6e2c379b8218492096124008e6f22d638a8b59e280379cd 0x4f5a1716e9d7a87648e13e7a5b63eb6f93d6c788f2562e6f97de9be5e341238adabf6f7812379d4eda5695f69de4f5a16d6e9a8d8b4d1603679cd04a6b7c36789c04b37be2c99ab8fa56f41239ef8764da8137acda3eaf792b9a374f5ed314d78bc864c9596d9a78) (l 0x469a490019cdf575e2f13d684c4f5e5693c785b4f5a9612b7a48575f22e1c96788f2515c12369b4f5a12d6f9a8d5b66a2e1c635b4f5f16c1237ce571a6ad4d8a564f5e16e5d7abc4f66a2d3d9a5b4fa29753d78454f5e2ad3b9a58048e37a3d95ab048deb23d94ab 0x4f5a9313c895a8f6515d5c7aab4f1a9615c6a8b4f1a96c139acf8764dee9fdade5ba76321d39ac41c4c950a13238304da61dc37a8718da412469d87251e8136adf535e9601247ac8724dec1378de04de2b00239bf63e6f7a9dcabc83048da1c69ab87719e01359cd 0x41d1896193258874d1ea1d327a0d1e338013456868d15e1a3247004eb7d8fcebd0066b392c578a4b1162a6ed7ab008db7d3d6b4557eb37a0c91364b165292c598b8f996726fe7ac87649e93d6a789bf1f7a091136468e49d2d7a5c4b569312d7a4c579a6f52d8a4c 0x8f259e20c9678004e73c0126df4ee695e0931474a9e560249def8ff67796e9d7b9be633a0931564648d591924564fb36692d6c5a4b11a28039acf4f669141236ae5b66ab03456ad0d1a3356ead8b830c5251a4927529e55d4d6c79535b1694d695a535a5ea1c3249 0x59e2a06134582484993d6a4b019eb363c659b0049e752c794a4f225280269ce8f59a7104131283084da072135420d09c01237c4f6716a2dc37a8308da4012cdf5b66dea2c336983259ea1c967aa7fb3793b794808de73e9feade4fa6aae3d647900da6f23d647a 0x4ada9154d8a5c8b8e6b62c937b00a737d3d7b48428a4d95e6a8d08dabbc2378ae00496262d94568a98de02378ac08d16250a3946531a9ee0a91248f6516c0125698f25e2a3fa9ab00e6b380378ac4b4e568237acd4f1692d4c698b531e62e3d969c8748dea2ed9ab 0x13d5a4c4f5e9323f679e4b0e96e3f6acd4b0e56a3f69cd979aaf40678bd 0))
z
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x39ad379c78ad589a57acabdf578b58ac58adabde58bc36ac0136569a4bcd036939ab245b349a234b9abd478b57ad012445ab136757bd9abc8abd36799ade58bd5bcd69ac57bcbcde69ab39ac246a1369abcd69ad12348acd123669cd0234acde2348039a0134579a0123369cadef2367239a8bcd139a245823699acd369a57ab 0x79ceacdf236c59cd67ac48ad478c78bc6abc3acd029a79adcdef245623795adf234579ab5acd469c457a9ace9cdfbcef036a89de7bcd8ade9adf7abc247a345978bd267958ab5abd9def48ab04583abd367a1458458b79bd89ad89cd9cdeacef345878ac45797acd124579cd2469345a36cd369d5abc02362479236a6acd2478 0x5abe379b57be59ce679b3aef8bcf578a79bc136a678d689c69bc168901699cef1379267b39ae3678234634793579479a137a578c7adf156a356901458adf3469458a579b568b8abf89bd59df69de89df123a369b024649ad69ce12698abc257956ab469a69ae25673abc379a578d0126237a7abd567a256a2467678b24578cde 0x678c257a25691467247b357a369ebcdf57cd37ab12796abd026a89bc9bde39af457b9abe7bdebdef127836ab2368135637ac467b245c03793cef23ac78ab789d2578145b2678046767ad147a458c4acd56ac146a567945ad245a4abd69df79ac9bdf379d235716790679578f39deabcf679d5bdf45bd134579df013919ad6def 0x8ace124739cf68ac7bce01250569abef378a378936bc02691359abce468b0346134623ce8abe89ac789f789e789c578e45783689347a1578013539ce0359149a589b78ce67ce57af678e8aef127a6cde289a8acf7ade67ab68cd679c478d579d378d57de19ac378b045a129a38ab249a236e26cd5ade23de269a89ce15793ade 0x8bde13cd59de59bd358a23786ade234c134939bc24bc35ab169a679e569d38ad8bdf358d024548bd48bc47891478358b38ac125806892689258b6cdf5ace356c246b456b1246045b569c89be2459479b159b37bd2acd3ace3478378c23cd123c4689156956bd1358135a6bcd78cd9bcd345b0349013a02398bce346a47bd79de 0x356e39ef01299aef29cd29de126d579c267c039c036c347c456968df9acf567c156734ac 0) z z z z z z z)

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

private def initPktList : List Nat := [0x3457, 0x3567, 0x4567, 0x678a, 0x89ab, 0x3456]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 6 7 8) false) fun s =>
  bindOpt (addLit s (tri 7 8 9) false) fun s =>
  bindOpt (addLit s (tri 5 6 7) true) fun s =>
  bindOpt (addLit s (tri 8 9 10) true) fun s =>
  bindOpt (addLit s (tri 3 4 5) false) fun s =>
  bindOpt (addLit s (tri 10 11 12) false) fun s =>
  bindOpt (addLit s (tri 5 6 8) true) fun s =>
  bindOpt (addLit s (tri 7 9 10) true) fun s =>
  bindOpt (addLit s (tri 4 5 7) false) fun s =>
  bindOpt (addLit s (tri 8 10 11) true) fun s =>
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
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 5 6 8 (by decide) (by decide)).trans ha.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 9 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 5 7 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 10 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n
(n (l 0xa7 0x6f 0x138 0x2092d9 0x118155c2a5b26e0a08d3 0x118209b88 0x3890cc0506729528c03866133 0x8c11021f42b) (l 0x8b51021d38b26ae25498cf 0x22043e712b5a22934 0xe24a20330cca4629805 0x23044087c519c4c28 0x11822042a28ce25b98ce52a33045003 0x71233c13a95 0x2ab04e0945a834 0x42a71233d6cb7d1a00c81806c01209954859) (l 0x11822042a28ce2467ad921e2d1bea93 0x1b16786111ce3c1d9df 0x8c11021f146 0x71eaa5078df 0x1330cc050070da 0x11822043e 0x132a91bce3d0f9de 0x8c1100132a9) (l 0x23044004ce3c6f18f01a03ca3835 0x66e3c6f00d6d651c6d9df 0x8c110013033 0x1c586c6d603d5380357f10cefb70 0x8c1100130ce 0x46087e099c583219e3795388e 0x1266d63455fac0 0x8c1100130de) (l 0x23044004c23c8c2c1 0xc8688b021610c8c2c071e49e1d03a 0x688b0168d94121b324e00c17039 0x5806cdc783800e40c02ac9 0x46019e841609b5 0x118220026 0x71209c67aa9 0x6f38f57a8311c98f) (l 0x118153869 0x118153867 0x2302c11bc63d06147 0x5800946736b0280bc6d808 0x220027580e2c6f0350cc36c04803 0x230440 0x22093326ae3d55aa50cc1a03506c6d683cef827 0x460580a9cef88e) (l 0x44126aaac6808f 0x460580a9c130da 0x1181602a7 0x4605805053a9b2 0x580050072a20cc0d467146 0x2302c0 0x118093015 0x1baff10d0ac0488e15d237) (l 0x1180359800d851d6bb8f 0x4601fa1b555193 0xe2ca20b51fa1b5c7809 0x6882d436ad871e8dc1221a 0x11809306b 0x8c00c05e94102418412227576098dc168 0x1180191410c2175c7a2726aadc478df2d20080783b 0x8c01a8191410c2e3c9aa2156e638c908f04caaca10b21606b564802))
(n (l 0x8c05056b9b9 0x8c01b4dc0090068e541ad9 0x11803506d0be6016b8090762600d1d7006e355b18e 0x4600d41b42f980168b5cf70070760380d08f 0x1180368dd07603d552d9 0x64067 0x4485e 0x65069) (l 0x13015 0x2c027 0x30059 0x2c83a 0x35858 0x45860 0x6606b 0x46884) (l 0x87904 0x678bc 0x688ce 0x6d8bc 0x91904 0x698ce 0x6706d 0x6d0cf) (l 0x67097 0xa08da 0x10d1ad 0x5288e 0x6e8c6 0x6f8dc 0xc6932 0xd7932) (l 0x6f0d3 0x9311b 0xc818f 0xc9181 0xc918f 0x1001ef 0x1001fd 0x142281) (l 0x19031d 0x938de 0xa28de 0x9a8ec 0xc7934 0xd8934 0xd898e 0xc8982) (l 0xc9982 0x14aa92 0x1109f0 0x109a10 0x14ba94 0x199b30 0x1f4be6 0xda992) (l 0x111a00 0x112a22 0x153a84 0xda1a3 0xdc1a3 0xdc1b5 0x1111b5 0x11b223))
(n (l 0x112213 0x154297 0x15e2a9 0x1ae359 0x1131b9 0x11d1b9 0x16bac0 0x16cac0) (l 0x16cad6 0x1c00a 0x2f016 0x1d00c 0x30018 0xc905c 0x14205c 0x1d00e) (l 0x3001a 0xc1038 0xc905e 0x10005e 0xc103a 0xc9060 0x142060 0x11c192) (l 0x15e192 0x1ac192 0x169200 0x1b7200 0x1c3284 0x2401821 0x9c07803 0x3482b) (l 0xa807 0x6f811 0x36831 0x504dc8b1 0x112867 0x154867 0x51cdc8c9 0x6e56c93b) (l 0xa809 0x37c04821 0x37c07827 0x3582f 0x6f813 0x36833 0x504dc8b3 0xb64d68fb) (l 0x112869 0x154869 0x51cdc8cb 0x6e56c93d 0x6f815 0x36835 0xd48b9b3 0x5045a9b9) (l 0xb64d68fd 0x11286b 0x15486b 0x6e466947 0x6e49fad9 0xa38d3 0x1078d3 0x1498d3))
(n (l 0x1978d3 0x1f28d3 0x1088df 0x14a8df 0x1988df 0x1f38df 0x111927 0x11b981) (l 0x1689ef 0x4d447a25 0x23d1c98f 0x89c63945 0x8ec6399f 0x5a56ca33 0x5a5c6ab7 0x51d138d1) (l 0xaaca38d1 0xd1ca38d1 0x51dfe8d1 0x8ec689a1 0xafc689a1 0xb5468a0f 0x34507c27 0xe25498d1) (l 0x1128a5 0x1548a5 0x8ecd18dd 0x3756aa11 0x2f4dc943 0x11286d 0x15486d 0x1a286d) (l 0x1b4c9a39 0x1b55e993 0xda86d 0x1b56ba23 0x33ca39b9 0x45d6c9b3 0x504dcad9 0xb64d6b8f) (l 0x16aa13 0x1b8a13 0x16ba25 0x1b9a25 0x220aa9 0xb64c9a39 0xe34c9abd 0xe3d6aa11) (l 0x11156aa11 0x117d08b71 0x1185c4a95 0x16c9b5 0xb04dab8d 0xb5dc7a23 0x1185c5aa7 0x6e4a3ad9) (l 0x6e5c7ad9 0x1185c7ad9 0x826023 0x1a01182a 0x14803023 0x1a81182c 0xc26836 0x14804025))
(n (l 0x1a81282e 0x1b012832 0x1840d838 0x1b013834 0x5005a0a1 0x518508cc 0x518878ce 0x518670a3) (l 0x878da 0x5a44b190 0x6c88b169 0x6d091169 0x6e0a0169 0x460d9181 0x508dc181 0x379081b1) (l 0xb04d8a84 0x6e0a3193 0x68142abe 0xb5107285 0xc85c72ce 0x898c9a39 0x154aaa 0xaa8c9abd) (l 0xaa969a01 0xaa96ca37 0xaa5082d4 0xe35a32bb 0xaa96ca39 0xaf5c6b46 0xe3da32d3 0x1185c3bfc) (l 0x37c118aa 0x3393a 0x982e 0x1a004821 0x9c3400f 0x9868 0x37c57025 0x37c128b2) (l 0x4f05084d 0x28c9e051 0x3493c 0xa86a 0x2d06f827 0x2d01d899 0x358b4 0x37c138cc) (l 0x3f02c8a5 0x358fc 0xd49f097 0x14c9f0a3 0x3593e 0x894509c4 0x771128a1 0xaa450a48) (l 0xd1450ae4 0x6f8ce 0x3b46708f 0x528ce 0x36904 0x23c9a916 0x8d940 0x93940))
(n (l 0x50047935 0x52940 0x36940 0xc09ac 0x23cd618f 0x64cd60a5 0x1b4c99ac 0xf79de) (l 0x31cef20d 0x43cef21f 0x5a5199de 0x414ef1af 0x77851a25 0x504dc9de 0xf1a08 0x88d04125) (l 0x5a50d233 0x869008a5 0x8dd0d17f 0x1b500a1a 0x75d66a62 0x989548a3 0xaed4f17f 0x1b542a9e) (l 0x5a55bac8 0xa9c92ac8 0x1b542ac8 0xdd4d6b7c 0x6e4a39f0 0x112a0e 0x64d1ca0e 0xdaa0e) (l 0x6e4a3a0e 0x6e4a3a20 0x154a92 0x64d5ea92 0xa4969a01 0xa496ba23 0xb65491b3 0x154ace) (l 0xb04daace 0x1a2b2e 0xe1d97285 0xcb911b73 0xe2d53b2e 0xda942b87 0x1fdbe4 0xf9111c29) (l 0x1105f22a7 0xe20dcb75 0x11022fb75 0xda1756b8df71ed1e228fb 0x11a0da1756b9b807603d132d871e5a4c9347 0x1180a09805ae60ca32d8 0xda3ed552d9 0x11803685d300b5cc18fb) (l 0x8c01a8369805ae034079831a23e80d2d8 0x1b56cb8f 0x8c04683685d3002d012ad7 0x11809306d 0x11803622744264c6f85f0c20c80d005436e14a0b8d 0x38f5a464c6fabd 0x1419e0381a884 0xb04c018371a0988b32e))
(n (l 0x46024cb58c98df 0x46024cb58c98cf 0x582338132ce 0x8c03396b026 0x46002914c17aab59e3406514471ead55e8de0ccb59188275fc778a0002 0x1180178035ac83c8a0df04cdc88b8320600681dab4 0x18cf0d851c7eb47 0x71eb64a38d1) (l 0xc6799304ce3c522d9 0x64dc7ad828ed1cd60df 0xe3ca39b9280b580788a01ab4108ac1 0xe3ca386137250007461714844472c1 0x38f8c223cd813444ab4108b8a 0xe3e3088f36050112aab68eb415ea11 0x38f359184479b9 0x8c2e2c04a25) (l 0x8c2e2d120ce 0x8c2e2d6ca33 0x1185c58cf012e39608034645046fa36326600909a1 0x8c233c01b8e5aa37cc99471681855fb8d 0xa382634063ce200e 0x8c2e2c01aa046caec0784c 0x230b8b0068d8c01a1 0x1185c580346c6014f009) (l 0x1185c580346c6014f0de 0x230b8b0068c8b28cd7184e835168 0x1185c580346c6014f1b9 0x23630064a308df 0x1b0464dd56cc613728e404835 0x1b0464dd56cc613728e42c802 0x46c60230a39 0x6e29492d9) (l 0x46100623cebb8f0d8024c1ad7 0x461012aa214387 0x46144e51d4286c01209867b8b 0x1185139b83beb615fac901c23ce218f 0x1185139470d833d5580e 0x230a2728e33c0798e 0x3cc78df44e36419059 0x8c233c0798f1bee3d13a0f3680c85203b) (l 0x20f004341c7aa81be6e230a27 0x71e375009415ae03c19059 0xd900f31e0ec0288f 0x437cd919304c03c0698f4761841d832 0x581be51cc7b8d71e184190d0 0xdf71ab04d6803340dd11c141 0x6fb8d006e3cc69831f0b05074590d41b0471805ae8dd6aaba 0xdf71a00dba23819a3e230146) (l 0xcf88ab5d1c993 0x1bee34018f88c0ae91bad7 0x38d44e1b030a720be504c9c60 0x38d44f18467947 0x71ab58309413271849a8df 0x71a1b0a0c61 0x71237d6885f0c21608c8f81f5134048d0 0x46071a64c2c9ad) (l 0x23038d0b21b0a397204cb64d0831 0x1181c69930b251c7e23a 0x46028e33d5e0bb3581b05202656cb34fd00c 0x8c0164c994747633d6c826 0x64ca38cf05cb64eb033 0x8c064ca38cf0d829013b8e 0x23019328e33dc7ad9 0xa38cf71e1b11baba0c2b5c0681b))
(n (l 0x14719ee3d6c06c04c64e301ac 0x51c67b8f5b01b013002300185a338d 0x14719ee3c130028c06496ba1b 0x28e33dc78260051816ba1a 0x28e33d6c0d071aaf07d00f 0x141582e34c9c61 0x51c67ad871a64d1c059 0x14719eb61c6abc4703e8c0002) (l 0x14719eb61c6abc 0xa38cf71aaf436227 0x14719eb61c68fb 0x19e51d6c38d 0x51c67a27 0x51c67b8f32400c078f8 0x51c67c60 0x51c679930d8164d6200) (l 0xa38cf3261b0d6027 0x14719e64c36059 0x33c6fabf33cb647c2460744645d0d0 0xa38cf7180c01918f5b28d87d0f801e03441061 0x51c67b8c060b651b0fa1f0280300d1 0x6fc61168305bea49 0x51c67993 0x28e33d4f831) (l 0x28e33d6a8ba4660ec010fa 0x51c679ad 0xa38cf2d0e2c9f80805ca782ba85 0x28237c30968076aac19002 0x28e33cb4003 0x28e33cb42ab 0x51c67a33 0xa38cf) (l 0x51db946104c7795488f 0xa3c5f04c7781990e 0x28e0262fc6104c77c06833 0x51c013728c203cef832 0x51c04b728c2e280708322c0ccef133 0x51c13460 0x51c0145f 0x139164c4e282908f) (l 0xa3802 0xa3c60 0x14701077960b8f 0x28e038ef239318b544735c 0x28e0216a8e911e87829a11 0x2d04c447aa910201826260 0x28e0206dac0 0x28e7781300e) (l 0x147 0x472608c2a483500819a2b56aa315b0b5c41a27 0x4746110a0200183519a819121b43c460160a2371e8080d02f 0x471338c22141680806acb96aa0840c890da1802344980d2d6 0x230803300e2d4f236 0x11856bb8f 0x4615a889111a0e 0x1833004f5c52d9) (l 0x2d76e617447b8a8c289d239b8 0xa08ce 0x8d145 0x67034 0x6803a 0xdc0cc 0xdc0ce 0x67226)))
open T8 in private def ml1 : T8 := (n
(n (l 0x672aa 0x681b8 0x682aa 0x691b8 0x692aa 0x69346 0x24650fd 0x6c858ca) (l 0x4bc3b8ca 0x4346501f 0x48c66053 0x4c46607d 0x22c9a8cc 0x508cc 0x6710f 0x4cc67085) (l 0x4d46708d 0x518ce 0x68127 0x23c9a8d0 0xc99b8 0x113201 0x60d1ba26 0x155285) (l 0x60d552bb 0x27817c218df1a234c66aab320e2c5dc410d4b35c3941 0x13c5b217cc0043370e2e20a328c01a836236 0x9e2cb04603942002 0x24c4f16c9b8 0x24c4f16c80219e8e149b74 0x1c5460 0x9313c5b20086fb8a) (l 0x4989e2d900437d4900e 0x802008 0x80202e 0x24428358c06e53fabc 0x483528118153280524cb912022 0x802006 0x5180118ce2ba3296a08f 0x40101ac60) (l 0x900e0d6308cf280b5442b8f 0x80241ac61556a48a02c170c1456c93c 0x131846738b 0x43899022 0x1b944edcd18297 0x98c2339498270564354b08f 0x802035 0xaae309403e2b51a39b95ace29c608f) (l 0x1c5284 0x34168e2847827 0x20342828dd6b86c 0xd155140 0x1004 0x11408c0b60103e46888808b00e 0x2b8f068b5c9d033 0x1405b260c1338f) (l 0x55b20d09d033 0x4aaca0460 0x131841a98004c338c1b89 0x450230835462a49f20ab324b5d6795d 0x146106a315c7239462dd067027 0x836461068e3c3088e 0x55565023083401e8e56ba92 0x955940))
(n (l 0x691807e027 0x14144860d1398057acb9b738d 0x12ab 0x2 0x230aaa 0x11db8e44a4bd6783a 0x1415ae8dcdc00f 0x118555941) (l 0x11856c1b8 0x6606a8456a809 0x11856c2d6 0x11856c00f 0x230ad819e15d69b8b 0x5011223301c20d46834 0x230ad81062381280819aa955386a 0x57829aa9) (l 0xc6084 0x230ad8 0x11846780f 0x461 0x440 0x2c0 0x38a 0x2a9) (l 0x412 0x388 0x17ab58079b8 0x19e03cdc941 0x38f012b581d8cd364af4c032e448504b4983 0x5b0b5c079b8 0x33d6c009 0x400f) (l 0x5b04981a95f11c069f2233116d1110114 0x2d85ae4981a8cd2be2389d18e 0x67ad8 0x67809 0x67941 0x679b8 0x33dc3825 0xcf) (l 0xdf 0x141 0xa3 0x1b8 0x127 0x34 0x10f 0x43e) (l 0x6b 0x15 0x2d8 0x38f 0x1b1 0x2ca 0x67 0x24) (l 0x2c 0x8e 0x9 0x1cc 0 0 0 0))
z
z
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
(n (l 0xdd5ecaf55ef056daf81dd38cf617080a2bfa5090928e0180180128c2fc82028028cd019c1c98a1ba0ec8d2304f70a576170808200004086102f449f055da78240680ce0e40989d13404c1d502c211892f3431109ec0689c28a048f697920a80f3100e883e3004d9443935f89a17d591fb4bc50d58443209278dc17c026f0577a 0xf88d2086f842d022c480486f07778f8be40b8a30c1a3e00b00400050021840060680ce0e419bc7b4c126050ec8227c44e84cfb045f50d1f91e301cb85110b93c2818b16af3403a0400343cc243008720401680978ec1e9084745240802d2960e810009380010c04040a594a29202c1bbd06f1e55202409e07841113a595fc0b 0xc2201f681e3c210697c98a4bc0200583fa089f328c165be3d5c3c8707e0101f4c7001be50bc618dd0422d21a09001b66b05a086d2e983c5a0aec22180fe98543f23b9c7600db35802ec48308b4bfa03ea013608b8440ab60d7cc8583a0161a82e94618458a14004403d926a4b9a033833792004a7460991fb876b850a578d018 0x7d0007088e132442c38bf98c2a1fd3f58f0acac8246907402c36be8c08d94552c82c66708df2c636170809370fd1200043080020da4486f040ac78000026a0901b054dcba53801191092370a689e0804680ce274c80be0781a4d2f1e5f6afa4c323f83d62022218498f61d30c8060e45f861321c020f0880491c00402c8401c8 0xac015feafe56d7ed3201861310807b240494e8e20a0204279016c40874cb3f26423ec03040cd2dc100015b1d12fcbf502409d92421910a832f201246001f17e290ec5afa82cf8669e0840356b219d7c1449e300620e217e06639019f5afc531307e43b290048bf17664208458b10371bca262c16841a629312a902d7ec42c98 0x21c5e5441d85d21a112848530170c30f87e0ca9f702254082b8606d016133ec5020025ef1986a1e0eb2821040dba450f4c842a7eb5bb208226924d220d0f363d030c500b140207064c72c150344e1822169091c61e62414420c63543000a8649781a2212c5e50278503162d5e457f618c5e18afb08882063c8ce3716046f0258 0xc1862cc11713865c00fc631e807eca2e2c7e403b67b0ee70376c9a008b4080097d18518110c33cb033605ecd202c88c8c585ac296580984d645a649065bc090a602e0f80258c40c14ad9140b0180b85003e224b423e2a424e6d0b3081061e4eadf2d6ac72c997840793490e0fc0203e98e0a24523ce1298e40d1386109440b48 0xb24e28624210843d3c81fc0db71637882661023b708dd17e65436b04a845c1ac2188304846661a10f4d3240afd8000520229c0408891410853404363c1974a814e298720130161e54a22573c3d0b852b0ab610cb2c3901fb2390f46550bc235664fc8243e832898f40a0017c355a5978008a9a901f57e810d042d2f9801243c8) (l 0x1c9143121c59088cff8030e6b316445aa380617e4033154010d41208004003367fca91fe06df52b8898a2073f135892c4511e886468171111994b4fb7801114328287120da0056ad037cc16294429190e2c84467fd102cc3421e9945f8c14306081902bf60007214e072b9c44cd07d719ad7e021974a814e298c50070162805c 0x367967ccf02f10e29026121594825d0f4cc844260b7308333a006842c964cea67112a8025299ac78b4302e18410c728157797fa2431206bfc6044d7ac88670360012511861184bbab428a300318113a403a01619c18d20a3800a03003093449224554800001006f0100c0338c19b4a192863081c44340cd20eb71bf1841978ba 0x208ce000b890009060951803225928467112aa53358f16012170c210c10c0ab121180240e84119c0a27bcb84b2517e822089dd5c86cfa30cd22f5f86e3782c639532aa1471c0de028c651b0365c05441c871b2a838844f93220c419f48009e26c60cce04c5eb648cde6d6210882826539c6380a00446e1b7f29891fd0a991224 0x82184338f42f9521ce215a8c3608161902100401021e5852861cc65d0d202c88c63e188412d0a018001a044d263803a1d001a945f06192aa535086b0c00b86104310c634982d0e29026121594825d0f422139841885042d2cfce99c0d810dec179f33c0bc5208565209748310a259e0a6c13d825b1e85f1cc328814518527cd8 0x3c49278e0017489b100274240130326d651ce97d6417c818c7105cd091c003a013a39c4d98da2411d1003a4049b04f844188487919860aecdac9221098111c93498e2c5ba0378093704e228c1817c378be2a439c00821c86440d80084f82cec061369bc46848cdc00582dcc20c428216967e743b9c001169a044d2430c70dc55 0x4128e159a4933cc84183548de2f86a556405b78f22504f26a1014b12da75a4212d32695690250d2268d56064c0950127522802503cd100631d50a0a0224d18f9b641c0ea9107b83eb710c113436606344684279038b8b8504ea280301b84866df85412bc2bab98163daa21881803c4067030d12d081721adc4038360c406ad80 0x202d1a650a088540791e04ac3221d291179170a31a140c857bc4099562f6c8835885dd824d369101880b450a088540791e04ac339562e6c635a34c2e621d291179163aa4d1016e050102405b1021d206e37be5e347100bef23c81635919ff2182db4f0cca059d13a13e98026ca217d6481000b7b16b6d5a8c88dea031f429098 0x88b10f088186b9e508c210c42993a62bd38121be66030c16044631e8a53265952639c3ee4a45c11a8380e4080bf228467ec0c75b01820de301b81b00084909e13ee01c9192a0102960006203028947c37889603a4f89e0880c4331171e288394cab278ad792224beb469819ffa35cd5f7d28d6a90f2359124d0056f9310c1206) (l 0xca84a51b143a0e2c1170476111c26246e8bf2a07dcca8421b042fefc3348d7a11bcc305833384029d1085ab418e90eac52318905186d0a643d0a62946ccc32e81001644639020470d40091ae51b0d831098cba0404004909e3004f861840a78198b2e6cb8c466f061cdad72aff8e6c252a639f198021852228d0342a09c21814 0x85871713153f2a5330822291e3b1046ac1d00181c9b84dba528be1c6764b82b035023ee10322d04398a6d9660b1e294068c911636ab2f45726d53241700d1b448b10e15a8ac46132e5aa05c156b2d41e7b206cd0c6e552179962cad434ca965285445434b418d92c603975c16ac18dea4890818f581a9c6f2a50ec611120d37c 0xc6c12de68aba3647604440cfa1146e9500841628240340491ec2c128488b76b5a0a6ba0bca8844a18d43228dd2a01088cd381e61102466681152015378a999709084400f954a1a4e63a1ba4820d778488200f412074372b3258d7156a43c2c289c1050900f5ac019d95ea62120834c52625310b261f41e1407121142103ba66b 0x85823d99ba5091104d4383f0080fa37ab1c4244100778bc868242980b8d69f80f857450c8a6a48a8396a31c47fc83b022364f2c7a14caf00a24280d01245823d9113118e01350e0fc0203e8dea185c5e1088686973112059a71854a2356a46c8ec0895d05c37889c52133610c3ab00f364592a619aa8702e1861f8040da28600 0x6c5ac144320246b83cc025221e025823b0220b4900440322130c2002c88c11f199f0ae335cc7632834c22060aa0e12403100ca00278c0033189ec508c1ae81108a5403009c0862180903a022c1120113e848022141b89e6996596a9bf4610fc6b82d10c831001f9149be57165565f22e270cb9980f601db64d293ec121009206 0x9c140deda2d73048243700b20583b19837cd8091ba47ab879182be1b4ce5324200b4088c72be568660519728de1100804909e3004f861840a78198b2ec70dc39c04891c60af86d0a402c98e2475f0da5442e12a42dd035b0553983b9f3ad9616c9ae4147ebc4299c270104800b042248022019a0cd32cb30c201a405911f8602 0x110ba419158480d27871a09b46e3404990119fa02102c010e2ac90001c44311d000e940224562358cdf9f27386a002174cf56c444d4c501b00074021c55920006789c455523e0c47402b1b7fced1369bc46848cdc265ce0080080425482c199d1ac8344e30033ee108a710e33ce9386b42cbc4820026f232c881265da2e9384 0xe0017300861ca031e4333e6782fd21c5204c242b610e6042ce2cd778eb6580144c481768127d0917c8bd4b9e859789c351994828bc1643028c2209ad099d30b98cfe6f02220830c886c82e93849c15e9a1068b24c424b2d053c580485c218218cea20c034b9ec8058519bc25123589030c1289806b42474c2e633f91024fd342) (l 0x1a183007d10571b3ca44a121238c218798481d1510b845ba70168eb4645fa90b18970aa216e952675b8e87602cee3248c3868a8766889be6c0d380b241fc60d835b658321cc14690608594ab60150291180311ae064188103cfa0c476090d0d37c431a70164860c01883e801fa0aff1b8c218100bb46bfba45a004ab0a100446 0xa26e9362004379a8242186a938abd3934aa4434cb481449a3558193025445b94b6602e9ca2b5b63ee4a0483c4f0c1c6406902c279a6a30e32c92f06569885a025ea98e406f7216958b480832818549e968035296363ae611d0e64097718612d291e612074182b49460292b851a425ce3305d6445a005d25405a14ab60090301f 0x90a82571e13c0c3ba79880338c9b336a3940584f15acc3b01b40c5448100040048e90c44532067e320c72c2c669016786333ea08a44c65d092698c871d21c29031cb0b1d780512140082c1d8ea0d30cd9a05019bc203a4d880ca0cfdc2031ec10de6a09080c230d527156493e9e814106cd0280e86c948cb0cb0162148c8517 0x35d8428ee752ce0ca4e9ad554b5ba481e5621d1464a741174091aa2a8cbe6a69d603a80e464231d39e9ce55e2407ccd59f10c640e23cbdb8113524e6ad6b26bb084100e6642044731225cb406202d0c7b69d03818b69106d2c7a8a6a5018816d9429236009f462a553cc556036830441bc73fd352f6c14081a4e4a00ff22dca4 0xdb04e4dc6f4d06db944e998459064d7610527960e23196ac0d5e9300e40196b10484d617c424ce261f47b3c934d0cc2a9660d25633721a2b6e124e4f478268a6cbb18ec27696509272772ec2c819c83268200eae9d7467a33948c759338073666ad8990e5d1aaf70198b564eaa7511c4b1865ad58462380cf07202caf0796419 0xf0810840851ae9a3388017000992811681b50926dc930eb26700e6daacba6c0b703bc8cf5afad794943597bcd75064721c06280b08c55e1d60483255882e8801d248c01e4e8a7580ea32118eb6a0cde07290ddd4ee2d71340928561db40da08108468f5b4801d61aa81edeb4b595ba248204449dda5631021a881f42b7bb281d 0x2568153c2060264131561bea4a12699d8b88c927c4a037090d581bcab03c2b483c0b6446ea0953c0031f76128d7800fec682e03c24c1cf98b8e87144fa76246e20284a1de0880911b695403c34a6c24d02aa79b482344615655c7712900e000028ef0d3b8c933cf642240da198c11dc1b28d85b0a5501129403324e3bea1aca2 0xe402328111be5a25fb52da56d0b7c6c5b8ae72226bb08a92ebbcb5cbd400e022491e7400a804a00286464c2c2349516824c0181a1bd3780528d65641343cc8036736748df954d991c682a3ca9e44e22482042a9b2a57014278d04e8e244165726ae2328bccd5fb0a018c385206b5bbc4a0326bb08a1049244505d6610057f270) (l 0x2ef52f02f02c42c7acf2c1fd818b0d6052c35812b057056bd6066c64d80aa05ee4a7c0468170b00a614a2616437c1c4923d28bacc8f00d429526254700030162d21fc0c80521a0c984e8c84ac7609a0e46da8ca5c9805143d0a5448c0303402c6fc408191933a16d89a212c39d1cc8d34631f3049c095a054f89be80c6d68e54 0xca8b0a2ba8aca2aa8a8a2928a4a28a89ea27a89aa26a898a25a892a24a88eab9ae6b9c87218dbb8cc9ac6cda25a25ae5ae5ae5fa61ba8e586ca3961aa843b0d146bd8d5b083634eddac07dc25c259d59d59d5f8661986346c27592b099732c255ccb09179308d7930896eae2ac15d9a59a58d58d58cfb96b94b19b711c478d63 0xd68e144e2c5026d47644d2ff4e1939c8884b2f0a89554e9c22e0d704b4c702b804c82948f42dfd7e8df96fa87b5be22896f6b7a5bcaf68a03784e2320304ddd01cabc5401dd7e20eca6b2da8532db8e6a6e1028bee0dcac0a1b577640d229d6ea8c65ba2dcd6e49b748532a0c4ac121857663d49ab5b8adc16deb6e42da8b4a2 0xb49040b43e8e7ae851bcbd02e7d58c335494e7962835d79d5ce23397368d35fd9cd2f715a1347328cf5219cc2e5d3b8b965caae510069ba46228e86d9184bc9a3054203c08c052e83b3307248bc5225722a1a720b8f4422529c72c584e25f1c6a00971885c716b1e5842a578a45428ee8a75e257108294dc1e95193875a837c3 0x95ef09d4bf11f5ee133c8de7d8c608d2f6ebb64e5aed51b4bb45d9aec9224bd8a3453a69d4469aec175ebf23649095730c2106090861641de4652eb91243fd7ad47f2a00279d62749d5a3e57aa4690167528f5561d1e8ad9a3cd59b4792eac3c57a84782f4e8cb4772f4c8ed5e9562079d53c089d2239d7a34732f448e552813 0xcab449cb19947a5dc8f20a00c8a11ec9eeba91814b6512d50a5dc8af003e1a789f9a6c553c934254f65d0de49e52194195920500aa132a5702a40f02e0a601259e127b53d8a6acb03dcb6ac8bf3754545c498c2eb229de23da9ec45509857cabc14d76af03e0af0177ebbe5dea4ad5ac4c43bc443aeed24cade26e8922f74bb 0x2146ba1bb6f8a08b6710ff54cdc02a6802c944055a06d41ccc341176e1c2a934f849a1aa9caa74a9c28b3e01f0458517550553654fe511029b600da93eb3157852a992a110c8a76b3820b5824a06a9f2a862918bb9c8942a28abb285957c13483b108c1f0007834a4fa844b6a0460f83ad04e8ea431bde85d746dc9d538ce94 0xf4accfc5000732dc01c55129056367bb1e0128788051363b8d292900e1f8a150262ac551a22dc1da8e65b40004615655c7712900e038e06000f361c23db187c51b482247ea8dfb36dce45be11844653aa4dc572eb7a92e6f924e9403ff0d0454f89caad4e5ca89ca86aec5894ef7a175fe208baa83614a0199271df4ee0d9421) (l 0x1800031dbacc61eca1183c0989b2234e1554f3dd45ad385019cbac8a71c3603f930b3d7d98c5a7c54bde601ca0e79f4bc20ef51e1f34852c74df08c0606cc0b103854c000867200a5b414cf04070984ac9494f1eb5641342281802102b477ad11e2a3b5788a3c5b40a8462262b00307723ed58c049b4297421d0bcf66034a327 0x6a874be42013c98533d7c7509fbe49b8f321c027aa3d1093e460f34a07aacab8ad0df40f2946a7921183e0f14d2000738cc86845950a54c8ff807ff825f4416a35bc22050530c8c6a070a652ad4af534ed80c41c52817433938155e0a6050b02bc259397cca0507141d518944a12a960260722c80c69d2a36fe32597c25ddc62 0x5a0b04d453260303422ca8d6aee00e5ac3f1444506ef05ac0e5073c1357d970c10142a5142507d2005cf940379f0805f2ab3dd12ea4628aca6dff929f65c302a5142507ca01bcf8402fe667ba3d9067e74097523145653f1444506ef05ac13503946ef1c77b9653284db4e54b8f32d4c07108faa3594a2539148d54f8a979268 0xd1b501947d5429509540d442a18a6a8929bcb29868a880ea0743cc183c6b60c63d2806a000431c55e805cbcc4013cb49bf9e0ae2045b001e52dcc06172018011417b803ebec4460040b9406001f74720c6f3ed6ec468162da5bc38e441e08c84ac450099abe31079578e2ef038396db9f0e15a60d8ab018a054a26a8c0419402 0x339d48d8092583d40f142f4ce0026078c606fda0184638e644e31c53026a01778d01629fa9f9400002078a3123e33074033f8268379b0bf9a2b447de80a8a3aafe5e83f48fd4dc7bf280000401bc3c51891f1983a019fe1209a37e25033c42933f12a1e13ec42c8170280c2ef5b0639ece257e10bafe72185fcd43638b0e1100 0x43f50b14d33617330492c1ea05e99c058b8136143253187ca0c3845866810f0f143f565069d500c07509a7a6a587a4bd14457824ea46c0492c1ea05e99c058b8136143253187ca0c3820a1e282ffe82051c1641d50e4818003e7a0c53f88026043041629b0a0daaa603782abf9075094e4048a85cb0978e225ba99ea71293ca8 0xbc3d51891f1983a019fd1bf37036f8648a3060292fa88d0facd06fe2021640b80898c3f50a360779dea0c3b8401fc1b507d416500c4a3fcb900c01314b8537d47953054d053815c5f1714bf542d50a5411452a18a8a8d60144d43255504a05ca1901009ac428be933f12a1e1e28940b9598314067f4328cea060960fea90b065 0x348d00e40cb339fc067f88c0296678010a3ee918c314ffae2b050a403d53a84d0304b0067c4157a8feaa4b1017941a61107149a024ea550f59003f890014305118cd5460e361d4048f525805e83d51d36a90026278c606fda0184638e644e31c53126a0177001634467d540103d51891f1983a019fc4677a02aa8eca00280401) (l 0x4c02e034a20bd43d03c54494f358091fc833f35145653c140754314ba55eb03fc76d8e6e633927d1a2aa3aedbad1973854d951b3fa26d0d8554c647b08b3fd89b42f9078a1d2a24a019bca65aa2aa782a18a6ca990e0cf8050d50254030ed592530d8502140154709340600612489155200000401bfd744a18c07aa02018075b 0xfffc09fe83fd1c01806204400aff80102bf010de22472c2ad21c1787fa4012884494aad185e0c04ba214efdc403f97ab92c48f2f91dce7528c6332a058bae6c2991e41982a2b29e0a76280ea8329b2a8d68aabe65d2b8ae29a9ac0cd43a5f6d28405002237000b98043043228f00c3c5f6908de8c2f2c2ad21c179eca3fd2904 0x8a2f99b0641ec178092825166884f358e3085f649f1a82140e8115ad103422f933e2f048535dc545b9097a876b0321b1fe24bfaf85586102984a2baa2ca872ea436941f53f147a6c624224b470060186f1022e0802bfe004061cde54097c0a054ac3df51a038324806342bde44922455480000e7c88f752028dc36ffd1e503b 0x350b4ae19c44f5fa5388e2729aeb73104467f8eaa2fa912b062381f4282d535958adf0420300e510924ed71f947b532d4060c8a8d0fb41722b1462084445e03390637a28017687a978a05a9a2a412b260037289afce8485179f3203544958297ca8ec7e185a228d644151f221df6a0a8a1e5a2e190428290bc1254485219e074 0x17b000781c028d6a233c4551e7645adb00bfc78d88ea156ccb5380572114f7013191610450f9640f51ab189c7759ab00940358a8b47b8580aaf7398344fa9c1e8ae05ebcc1a273f5c18780c03500007003f62fad418a0e41aafa919ef73029504dc03411a9e82a34bc4ff019731ec06888a54151a5e0bf84c01145950d946058 0x2e2ac0dbe0128789681ba298822946a31095502525d46550d907841973ce7122082e1643dee15487b802b921b5f85106c83c20cb9e488e70f81607e4bf1467aa37ff82fbd008b09a683c825e687da9fca610b76166e12460243dc3351eb105ce4086f72dab22ffee43d6cc216ec2cda04a60243dc335fb5008a15eee00000181 0xca0a1403f64021aa168a87ec98d5faa4290a83fd69c41d21286cf0454155511f928ff44a4a89be8420f12d0375211eb105c9b50814925161718b90c242d6442a08523b9001ecaa0490ba12d4037d3884af8d365970c32ac0dbe01aa1083c4b40dd14c4154a4507d4fc523d49c5c44753d14665fcd32c81420ebe300144152f1 0x62c27e31643ab85d15a36e396a629fee2378e2a70298cf498b00ad488540f124f29aaa3228b0a24a80c86d0041296ea5d0e808e0a30516b6066a011604e302176eb31306da81aa05a818a07abe4bccc9537d4095121406436802092b49ba9743a0010f8c125fe90d8e86a1b7e1a4847c268e002052818a2c2f3fcafe17ee90c5) (l 0xf890a6bbb50fed41ee8e11e02aa0000401c698b107f51a9400008ba9740785470482944e21896a14071521168ad1b719bd1814c8580aa8504f563357dc4b564b071ff00247e118a8e2e82c40081c287943a87ddd8006540634c1f8032ea23812949f74395c4d0ca31f3687b801e25a8500556b61b6a3b2920a83bac821561c4a 0xec2465f062c0adf20728f154410480405600038394000c0d1104f905442c2b02c0387fe90f5ff22a00828a276a78aa3031bcb151020b17fd42a2807e252c3e9e347027aa0df39898ff1236a15a848a242892a0da84aa172a3c598350ca194b499cca0b2b45a93e2cab8c590782a1e8a8274a1529e6120a652a9498f871298b09 0xfc0b50d141c83b489a0c8009c163a644c8ee2488954489682bde3f26202612ab540dd5d31f817ecbff04548352b02d280234468a8020e91760f3e888929788c3122a0ac001f001b07281a2440a3df244482c56411304a54801a03a4f022152f0be3e44490489804701009ea01bf3580171d5e004d10a001e978002d132ec2228 0x9b3e67a8baae99661d0626ea9aea4fb86406068835489a8a901eb12230b0c838118399c69312429de5f2803b065b46fcd051e06d2a259b3e293714d6574cce51717e29207c0fdb006e00661a007a9fc3116294002e29180c02114289d06befa08050c77d4115413296aa00bc192802b061b4515c00e575303540001c01882219 0x8b1067b548090af42ba91c7d80964d0135575c2550b141006600ae242350d941550204da960a38a89868b527c6151c9bca6c2ba62f2804c2cd053c0002824a1926544550fd4bf50a943a56a83f0622ea9aca6ea9aea0130b1c17325faad48ad07a84af42b0080303a4002803f0789174260ca094b814590658a6bf98260a2a25 0xd42c80c2832ab5382593823f09ff021332641c8a732842a53292aa4baba6612b8587ca61a8043458a2e4ce0122328155d88b2a61291c5a8fb012c50513d40213ae6403502012a82ea0d2d049d52c9473513031a8c0a6166929f8a52ab5874c330700908924e053694343c04804705850d0f012011c15d44e55a8602e862d48c2 0xe4010c770202ca8046552a56b20d28eca18a850a502810d48aaa28ace63205458cd1a00d0360b2744e4a90f34232419a05dc6950096323cb37138260d451916a20ca8eaa1c2862a5428689a03604e00470aea1f200828a824e58ac62849f15963040322f41ea05fc285008a2a2728a2a090a142b515d412f6b000784ca651660 0x4ca52597a21f12acb20c6193eb3ed4c751354c2548b36ddac13aaaf285ee7b2c6a98ff3b57926b2b86e35aac7e13080021614575009ebb09baf64b224c14c688d5f0fd0245a506d5c4f16563040322f41ea05fc2b5148a8a5916a764080aea50a836a093820008d6a1e2838b612d94775199422e1601a259b3e156877ba6b503))
(n (l 0x1970cd4030a943d507941c507d42052894b751e1783b19aea6dfc6ea13309522d0d51d14d6519bc5005083a5e0071440448aa34809f33562e710907c1796e220a00fb30a978e03ca0fa840b69289478507d5a05c450074bc00e28cc2a56f0070b1b29a91007327fc40448aa34809f33562e7140ab09150a8192860a2cbddc30d 0xc8818eaa332866a0d024005b012e15287aa51296eb1da247c3050a86925580fadc450105874475474835f0fd064a48a954b1738ffb30d6ee744ca52c83187c31d49d50c8a0a26ad45dc5200a01794c352c9d13e94c7518fb24d15200570bcb1721090053025915f1ca247d1d41fa0cc3a238806118c0e3848da515cbc07c16d4 0x52140723e445f80df2100d60091f287508cac03181150a40b11e2b7870b87092057100647a80accf5003c0e198a643869b50d039884215f554fde3249413698b01623903915643e025950551f5513d6122d6e3e811100c2894c358f1080a019c186d145d504ff12964818aa8fa06d41c500c67cfd05500be47913ee795b021a7 0x50a900aa9eb5813ec500418ae5e89b0172934a22a148162de070920468acc43c24aba2cfe771bc03d72e200c78d244d323d4302b1436d5c8142ab21f008c803f9615687cc754cb020b19dea5028fea91a489007b1b0a2903c1ccb704c2de425d506534d58c242ada1fc3900010644da80810ce40077271e0038073006f0a4355 0x2648480a1b883649c786bb9052468b40a477800004580c50914c45eab4e5eaac35f1109323e94bc52a143c14601601060522de41105babbc08d4db417002035a34a842976a5a004380a50b8010b473c9012c6f1fa147c0e190a67a86672a8a878495760bd0040024d848c8c521d5c672557a2cfe778c134912c4720b21f0144a 0x3a49d0080282180444160d783e79c809555e0a60aa85c00823a011e915168149cd12146da89581c00968e7920258de3f428f839e1132d43b518ac8768b11f0138a356313966a75282654a87828c2e5471222ba921a000020434f049792020940406c938f909246880d9b88b40a40201aec464b180010b4c28d5532e94db72096 0x54a857a88c16d53ac12ce31cc6002619a8769d8190e208c286db1e15c33f5423dcac4a9009724496b5505ce150b1c00e159190384a50148e1f4a113ea193b20e6c9ad03212b1d8108a720fe04ea50a9302c0132a3406545056882f2bd84a0d30049a32003220200221800e8828244400be83a80de07122543d51402643a864b1 0xd1406712571435020a8daa3e0325a812100c7906313ac82d902e457c9296b50cbcdd51f03424854d06777916a07c5bc60a529e614aa202a35e06004f827428aab9e28a95c12110598c0c923a46840ed147382996f3619c80064d2b4a1ac028549d578c2320146ac6270f54261269faa66790b308b90b44bc04da8ad11f195cdc) (l 0x48024b35419c237e10baeb4b825385489434f015e2ad62ef44d51b70dd4fb52b1438d88ce9da86ae02ac687d05b580df729952a9573602304545a5aab1ad4f400a768019fd1000423b8806172858a17a874bc163106003a84a0baa81112770cff54094d3520f6a52a72a1aa958a028da0067fb897830d49a1d4bc9e81a94b950 0xb38daa19ed5c0e6a9d633a87ca1e2bac2d9da2481e83800cf8a6a7d66c28045b536148049aa2b70dd4fb52b1438da37e1915c0e0a5b13453d096a24bc6d52ab4314022da9b0a4024d515ba5885f53d07006d53c126292d344e02ec5f7f0584418457e4569ca9c4678426c731b5444512964a43e005bad43c801871da6940059a 0xc40e15e3181460278ad19fc4b97800d010d42c1c2a1907c090ad43184bd25c812f1cc3f5118d967112d4087f64e3790633726a42e50d14bac8a7e0094a0b0f3032064484031c0601c08c318399c7692563b00cd43050b150452b9d93890d8a1c2818019db0061af6073b93d76c9390d8a0302f5ecb4ebece266ac05f885d966c 0x37045fa8315ef5de65ea98ca13a8c03bd51b536fcb5505547e4a4922cd7500002aba00204302d49150282198aa2001a52d0cd2514610d5c830fd406589ef08d100851f365c7e389e140bf52d553c125e1e0a3001c90140a30a8c0aa0ff5011d703bccbc5941429e6828c4a010e94f1521548238675ab46b21f011cba901009a 0xed4fe52bd5f826493140a07154c13f0129350067c7551cd49a594d232e7ba13553348228782b54f554f04978b4a50a8c4a30a8968de5391412010ed4b257e098201a6019e1c55f826493149827e02526a00cf80454c06f04869c7411bc9a594d232e436d2151b9ca85721143fa5630b9a2a7729b8b19abbe411c305d373fb61 0x1930382e280ef08617007588adca88040e2a039c071e226a0d5208867facb1ed7bac5c501c601be0b909c4cb2410c1489d9381ed5c6f0180114178a17781c57ba144acf1f47504552d84d1111b579c06d887d95ce02028d81de8aa015770063cb2594c5f57c0b211cf2dd46350bd431537147e076806b91351521314cc3e1763 0xd90ae21f8fcab8aa92ab5f847a91cd41050614803303a87a22bfd4ad6e391185a28043c037a7002164cc083906744055701a0cb1d61d6c85718c039592d7e040c03fd39a841c146f5955710489407d86670ab6096b8aa92a251b77221419f0d143751807928caa03dd9d64c036d904a513bb050552b50b12a03201801e62c1d9 0x299c77999fe3d0b9524d49522152c53204c045511951cf1a0c1811b0040501b2900429418506068012510088286ca08299cecb1d551001176e729950b01828239011306ca852ee7927658044d54ae84e4063b600cbd8062da0019c4654b15a480e5ad16795538663391bb9eb0e16564983c689457569c8a5221403233645ec3a) (l 0x4d0bffacbbcd2a52caac805a071409ba1df5d954173b142c40e0af502665d954170b189580119c8025e025664e5b52d214b24b060049c847821b41fc61545059845c85892a5428b598c449c322500980b7cb292a5c00091ac0018e6b00fc3bd91dbb48047c516e1ad04a11f6a412835826552df03301ea81496108c1294730b8 0x9a80a3a5e4050c1a22e95054697b8df372b2d6807ca3d14250b12a03201891d0389312ea38d45e50b8252922a516298e6130135a01eaef0895c8f5bccf1524d715e8d4953ed48253204c009fad00bcbcc1a2701827ba66ae9813b1dcba988461525951bf0301624c165c56925380ca853f81700a4b084a5098661280a6718e7 0x71a9e793701b4a4ba9e40080a00b1a4c4bc883341372704c28402260172b1894023dcc8dcc71bcac55d552f506b31949650d1435574c6150dd43231a84c24d4d5761015f015b1c0e60d1381575a098129ce054d0186aa1309353140209aa5f469fe065d420002516b40fd52114335029e02961a096a8eab7c03f51e819282402 0x90530100501320e70226652934b7304d4f70ae730689e0f5163c07a98caa890084ca830fa91e96e606a8e01a08d4f067c3850e9404597d1a7fb125946452414c05199426126a82817b017749802e602de02d6989024351318f6a019c13904d53a9c3cdaf6a0db8c8a32a84c24c722eeaa7aa581e54c8526147b533d069e69816 0xa73a92c0a91ffe581f04012a94b0502540e1daa7b2af8a8f2b481414e2038f71cc897f5687c0a05c14d5e13aa7628caa7528ac5514c602627a2b5542021a419824930388d6a8df806533a1465518d4b209906960cc527142d5688713c00110c3b5349a46a546fe531917621e28264da8d0a2b152598d017f4dc0502002c55787 0x1105500c59ee162a570180c8a496742a6ca18acca82bf991300ad0f82687a980a4f297ce3329daa75a87aa2118e634061d3701408091809338791ee01833253753b542209afaa41a585adc2f51a940e502143c54f94d3c8ed85947b9082287c2e26ea322b04a16b8269329c2ae40ff733949e5145c3f54a14562aaa570aa0c6 0x5835073ca35ac000b9f2b8961eec0c9b1a21ee3b2978bcd1284516632a0ea5baa4ea8a05c53cd4ed58bdc0c78474fd26644a07551d979a26e8f353dd532d11b2d142688a2d0752dd5275061cd6882982ab57ad085142a8f6f318372ac02b9ce06852c14d0bff2f56134d07a0ca67b85ee1709f570ceb5330298261828144d95b 0x88a602994a9b297fe33fa7ca0946dc2277a82651ab8635a96aa27a2cd40a05fe11690512a74a0133029826790d398c0cb8121989aac3355394e24e0678398b2a352f8427721554d59c8c512c0aca4128a44150fd4425389c8a68a804a1504c3e53c876912714f546e528d64ad8354e3e035ca064543aac8895820288e8f753dd) (l 0x43abdc2154e0066810f7b035aa48a38a84cd8ca45d78390c908a811c908a9d2147c0672e15623141c94a751c882a4c05acf750cb64cc0f8ed100882a082ac4024168886233a16a640980e43571b164b4dcf968a5b2970a8c2a728ea474a1411d4afa1fca9c2097e4847ba8f84a9c42d34a00079f0a7e2968a340981907603ca8 0x18824e1ca82caaf1600842a94ac503028acd08aa4ce9fd7bf1c2051fea800006006a1ba8c55e006cc10ca57035704e66226a6229f8af60e02d0b6b579cb851b152651c9412133632956de058029535b7c0182929dafb9f85925e4e282de011e817ea5828c4108f1ac008d37504cdc5998892986b05a4554c654954f653cd6114 0x3d545970e94bc5000000b371c9543c145250336031bf353df80613b40c1122e0463c461cc070718001cda2104e222ea6429f0a416867ccc4514c552b8f61685b5abce93a8e6a1336323f625f972a36a8c6a29804132994e229ea55a95aa3990ea2f2b867006d549d4735099b18c6a2980413299412f449c22e014e5b282ea800 0x6e338000387daa5402806ac62a81a7156b195e15c6f03901034631553a428fbf824765a090d9c3f191d540cf8464b1bca5275988beaed10e568d62000ef81a624883dd980a97a99cb17f8050352f158a3c6b01c802664a9aea53a95aa21012b014f52ad40451cc0c4d0852599d3fae550f05ea8032bad4850702e2a4ca7c2814 0xa76819d6c0615901acb35b70aa14d5385c3357782206455394df52cdc005b8ac8aa033539803381c7987b29f2a7f281b756c0602b15e54e94c054bd5a62c417d45970707ca81b30a411822a148162de07092047ca8784957459fce12bdc468cad500fcab5a08bea06bd7f03153bd7ac15cb493bd6a33922157850d5e72572a0 0x117aeb9a50a67b28eaa0ba950a16a35bc715b4d3c56215c674bd2a8a7d29eca3aa8e2a7115254bd0383ed52acac508828a572b80047cd8571bc12500dceb504c121af8ac5814d053654a951b94bb53c940e1d88460f83ffc001c6940a85791698269da804f753651b080dd95448c158c32abcb2806615cb271c0023e7ca9fca1 0xd7a5818951bf00c2768182245c0d17858918340321cc3f965a47621f00379c71329a93442c874a79a8002c80028a18eb80bc506037a925ad1e97204bd1a532d588579169a78a630fb50fb67c2958a0928faef9a558441453f94f242307c1e29a4000e7180de340b655ca34de112bac4c87958bea0504751d958d50bdcfa56356 0xc06f524b3cd43c5688013c0452966e5928914a0039f6af98eca114694cb56214c602413be0070c66298e624790121a834c8d59c93812c0bca452820a780d251049c3d57cc22e2f878a79a8dea06fcb3f9448a501d4e0345eaaa894b3623dbd3353887628247df5add1853255c6fb2830a8dea000a20939f2a79a87abb903a59a) (l 0xab038e0b0190fb403128150a3dbb10b12fa65cad022429aab30a1a07f28cfe4a6c93d882e496c27dca5920e099cc3e940676b09e2b1aa17bf95b1ab08b801e09433cbf540d4617ecbef74c7453154b371d94f651d547153d94f36700c4a8f4b0b01937e0184ed030448b81a2f918c98d03987f28066a4d109607aa001ec178a0 0x68242cca82bf6214a8504cfa563542f7f2b635611720c51f22966b49613942300ef80eda7401d7198f36a3c90f823d40e993c45b2ae40e7af85a4260641d84b5a2ce242a3450558852a142d46b7da609ad03e951c73c020132817b0242ef0357c0e5bd2cd00809309972b40890a64132e56811214d55468b958930b817c07d7a 0xe25a872a932720f0b3814c258678398c0a4628c6a6daa3ea3d2864fac4c528824ab504d2246a833b1296720eeaa612c0bea45adc014500c008a814e298fcc775129412718d2853d14da524804aa504c79508ca880f38d3f9811d5ea99b8078c2011350a65220d6a12b95a044854cd542913c53480105b29985cef0895c981904 0xdc1113e810021a13140f581427a8f24dc0082004c51dd4839c50f0aa9ce08524b70534e37a58678722833e902ad7e3ca83cb38a3f7c4c59d82000829c58c5619aaaa7804127d626aa6ca59431c132b14223da8847656713821492dc14d38ded568c28b50241d956e0f8a2922576a6b91cb3191eb37a0d3cd39b91e4dc0772831 0xcf03f615101f736de07cd1779faa8328581e1d30fe7640c8f007809692a019e5726212679aab5e9fa33bcee25a810f38d3ae494c72865fd72255bd07bf30b20948351357c3d7096dfc43edba65fb81ef1adeff13c54f97e462c9a534d4ab56a8497804330342f82e44983ba8f2a89aa8aad96672aa8e66a9641ac1275b03eaa 0x38c132154af52517d275a5054e87f8fd13c45f2984b39607043a08880000e78143554ae5b4d4151095aa2982623a99902037341e080aa0aa070d851cc02322cf003fe0d54133b01e5d4c3557f0a021e1790fe098a63780c00820008180aa814e2c6a6056744033f82a2be9896832858e983c3b2784324b6897da00a3c04b4950 0x59a15cf4a8007a0aa17b9d6a745f44314c154e1065fa5e4ac88de5c040dcc47f83e28fca6164a2aa8e71a5014ccc6f41efce654654d250b51ade5829abf69ad7e1fecf7700b5314421aba4aa28ba7e8cef2015026c2a88a09a72a58a92472852c8c81c4f07f0282cd0ae7a54003d035be93a10a54e117ea6b2a84a9fa33bd375 0x404234e256460875042e3dbc1098b86a611ad445b70e97be2869082a5f514615b9733552ac005342ffc780142214001600c838efd2041ed4cb8074a11ad3846be74131b337ea2d424507cec02062aac62b0c150c96004169d0030005505008141668573c7809692a001e82a85ef7d0cd77e8081c43a940e2180c001541402050) (l 0xd02230089d13aa834f4d14e68534140e1541bc007038b72724837986a33fcd88f6f6eb363c434b609c021f226a3180c001404250330921720861fa8a2aff07c51f9451510f5300011a81c010a1a420a97d451850003c3be775a32a8d7cec02062aaa0538b18ac3494b0533552ad54f149543484152fa8a30bdf3bac10d84308d 0x2b173fa6004c150e94655471ce34a0398a66611a53846bf7a0f7e6ea9cca582ad84ed6004aefcdaaa31416fa022b74c1510043a50c83c1933f8722f20d00b80d6a52a6e8781700c825fa16021d4885425422089cdeb8059e6a742856e34a8e629ef41efcdd53995f44582ad84ed4b4513d56e0889f40005b9dc2a221d6418713 0x328b8e4dee76482fad8bccc2d3e536d53c53594e452d14c25140d432da38e80a935b6b1cff508823f170988a22047625902ab8e75411a028220b00a6660132c92499dd05a04a122429505504966a9212829c20825394113a5023720ca8528d004669d03c13745c10950c81c2c091242d7b21cc019c2c204a1901179931513f41 0x938c7302b1fd440da48499310267a53551076e27a48a6aaa0cad182609003d4643e09a54d9348001c0a2788533f15242e47f83ca986a632990a07150088d7800fae4008000484890b5073c127812584ff140000fd52c80501238fff0ef6642a9c1583f14543c063a705f79d2a3e2fa53552fd41ad6bf398090c1a7da609a8ea8 0xe4a4096c21ed444fe096326890320380b034a86632b8257021e71a16a3dba4aa8906c55010253246ea3a3f54ee085b07023062600fa93d218d255461cfd5140a3a1854ee038119803ea4f4a294b80aad345419e7943309cd820e2aa629678402f8d8a59b8009900724e0103215635302b02c0649dd326b80960d042548c0d8a1 0xf54504fa8bf59900402e2c62b14543e2a48a6aaa30f3973ea3f5442d85c188a2a448051274222e32cde6401003891d2830d52554914d5541bd722849fa141e36282674a01590cc6b93da25889043dcf2810f0ce780650b51076d7044da9088bfc093e2c007701c0263025f35c5214a01590cc6b93c27b4a222588908b71c96aa 0x3255f40101f1532d2753615c2f3c0e00664f467864a8101f1532cff504a92851f507d260cc9393518d532d54c212aaa7ce46a8398d8a37aa4ea6c2825e5bada609a94a694194520527e4222e31b96201ccb31826b1e404869932b37a0d3d9c130ad57b811853722ca9bf3804253e14b550cae45406600a24e8445c60c3ae03 0x7701f950159fd27a8144dc3c82000408caa525c829a83e418143c949dddc6093a5840554a43f2be83c000032a5240547e57003327a33c7f7d264e46a8398dca38a825e0079d2aaa381c93889272d0b5281ed304d4c536d4b95449e50851c81c04998aa80132e1507518804cb50380014642307c1c6921fe389e2152529ce7fa8) (l 0x10e8c40dc6233ba02ab812332d4080fca99694a9b4ae17b65ad813540a774111718e2bde3b8196a0407e54cb40554b42328e64d28e2b3fa0509ea3c809bc0204655250a3eb908314cf250284feee327b65c7824e96002a0f824e954a54da52cdf42c9171993518f51c54000455029c53080a88ca3f2a96bbc0e64d28e2a223ba 0xda8cffa98045284aa0ea4140a452a536d4132e95364d214642307c1c6921fe001e0510e514c680d8ab9126190a66a8273088148489722849fa0b9ec992c0c8056922620589dd280b026007f077123f1594a06b83328149305540e00373980012a5003c565281ae0cca0524c1550aea80438a9d2a097d24a50b800e49c44150b5 0x802a462a85c531206a283aa0cea28a3b803000fee809eda1bfbe4daa06a2804b5301435f9900415029c58d4c0acfcc825f893aba926d4d4770678fa16e7c402136a19a043e7442921114e6853421a4ed413b8a0d9d2e51a0dfba0c0713544b541151f470aa50a6caad6e86381c22d56e4e4906f5b08128fea42a998a672806a9 0x253d160a2aaa9c8d67d5a9a8145be2caf515949150ab461c13dfb5980ed98f6aaca9dca6caa42be01375161536519d4120929381602b296aa9928bea1fa886a2928cca01475503514015231542e2989035140a3a19d4461dc003e804718a60a1d3e20506c010b299004012b18ac20956c75414500c00826aa06a09fcdb7a06a2 0xa2ca0d81e0b85298482561fe04ff02100401099a98a632a058bae3fa8eeaaa29ceaada9e0a9c28d2a190536052e81fc14992cf6a00a3c41d0a9514fc132498a0504caa11232eb198ea367ae84cd03ea0a099463ab6005141a319569f20e8242c2800b37aa0a9aea6296a20afb5980ed9a44be013853555375471468508898a54 0x1b982a30862918d235f6b301c80537952654f145d54ed553f1614ae53b9c81501bc935e1449520955e53cd61f7f00a7ab663d2aaea7528d8a3151810a95aa35a8a41851600a7d8206e148367c665d703214431ea78a886aaf29faa9d29e63c2aaaa742d0ca2e7e5b1eaba0cc74795b35794fd51e155553a155f715946a51098e 0x635814ff512950891973bbd333bd4a251a1550419a99b108af08e089f01c036036a4e05820622ab8de3733e4b4cf08705b5a21475948243ffad3c53fd5ad7cc8b33ae8117650ee2c0c816945c527555557286bf8840408632a950851553929e94d4373c27f5b6293077286bf90df5c0407d5d0ebe2c04168a5aa994a2da870a6 0x8404086342a3c00902b89842aa30a60f45c14128f22ff31099944aa9aa76ab029feb44a019c585d0c4452b955e53cd4ee705562e54361382f550c50ca59dcbf45a2954a0a9c35aa70aa9aa1d06c2d149c7e03e0c313b5267c9d50d93e09c1f06182a0640d9f8205952ed46e2a09524a3a8245e5a153f064555145303e56a1001) (l 0x503bbcbf528b60acc1b000db3584483558146e28580de0abc0955555154f54f55019373e582ac4a80a8f8aaca9d8a37290451515034a8d0a19d88457a3c08804a256a13e03806c06d49c0b040c4551255c6fc103733e4b4cf08705b5a21475948243ffad3c53fd5ad7cc8b33ae81177160640b4a7e2543c5c527555557286bf8 0x5816c33c55b34cf260dc50b8bfc5a5ae10f0f329145a45aa93ea2966028c5cb12e21c40151685259f9aa06a51b5558527d415b87370e04c2f25891e422a3cd0c46541dcc4518b9625c438802a2d0a4b3f06a51b555850e13e029d906a7af25891e422a3cd0c465065e8a4a3fe08011718baa662aa8890401004608ff027f875b 0x55e94173b5c0b8817192e065b872b14ad5228012d5416f8540daa562a5c28d416d816b92e705a6181416781659c37191720382aa92e3241b54ac5058e2cd1afe0b0caaa40d133e51ef06788057e4b8562a5c82578816938c217cd7f033cb5564d49f514b3000aec2ea88db16d51c8bf5a352a6836335908a83f98800368f13e5 0xb42a541040279842f8c567b06851b3d96140aab245856a5102e2a76a4cbd702c90bab1318e1c1f800dc1798fc18811f6bf782005de7cd63522927ea93af47b19b2a6ea22ff526503bfc0aceb54ad3c60b79b429554614c1e85e28657355ed55254f95b34094b15293624f8faaad29daa37a9240211a9885185307a02eb512972 0x72530830302ff070290487b2ca93aa82ab2aa08a3faab8a77a8e2a5907546c507965c13816081892a26aa3c00aa6422ac4a7ba9e6ad98c4a2e28e0a5105f6a88a2196140aab22b528817153b53b5c6b55f94605175150a2f2be6999e4a2e28a8e385f0f67480686b01340bdd4826ed1aee5caa06845fb90502b7e8b540f2a3d6 0xaca82000fd1e0c472422914ab52ac2ab42970a84a9e8ad99faaa328eca8138f801c54645019373e8f053a189aa3aa9e41215ca5b234d418787055d1c1fcb5d0663aaea942ad0a83a904aafa9e4a2154c8855994fb53dd5b31d14e2ab26400c2c0c1cd5289ff84157455aa2c28d4b95a450a5abaa7828642238a8dc1b94f556cc 0x97063e1d57c200c0080c6c6aa8b08b3eb81d66878782f06aa8eaaba14450b54485599cac5309048a2c1b006ca514f8f8c3838cfc70825405e45628b5d26800204bc24fca49263e3707251eb105c6450e0afa8b02816ac20fe246c18b81898bc005575297623f824eba22c0c4ba18d0a27a89cbd201a1a6a8162eba24aa2a9dce 0x88040a2ad705a9c655148e8a7ca8c8a06a017d5ff04bd0cf4c01d6370a6336a0929146a2b600485b23554d0fa6baf8392a858dc2bd5302b08193a9941d65301227a80c9b9f3e55eac6cf3bbd530000c8d4c23bfe974d812c50d86a29780e0536d9143aaa88b4b2ff8003c65268062048ee784a55524931f0d83715751d143ac9))
(n (l 0x3816595ea1c0c0033f020811f66d69a40cec7e047dafdf833ce151b2f5559445152424ecc47066ef314d2f280814550fff08001b05bd300dc108c4b5c0467f2053ed2f508cc55f39833cc794d698415845ea95eaaca2285960022f54c232055d0f2b84158457aa2c066635fc7251d5446f065e0656f2063aa600d8371524332a 0x302a7e37042392aa42bd70a0b682261196315dc80ccfc20a601b9c18caa2fa3157c818eb850220d0ccb27e105300dc3080d7a96363955b1d1c74519545f462a8dbe4cbc24853f96cdaae857def303500bed1aaaa3128c8a013e54520929d46558b0cdaae82bd5520b6b0a044c232c62bb90192a773f0829806e706392cf866d4 0x164a0106d681831a88ea43a838834f0cc240c8a018479453a9ea03670363758590f5702042506be4800d6c4700ac4c53281a2022401f569b4582962a5129c4497be408c1ab9533b025a90aa5aa3080d4cdf21adcec536b0815ea082013cb050e1f1b36be63ce794069ec28592f8032b0696068e2f567e286aca2280814553155 0xc424c9580c2c7c8487898eae931d5c3131b20dfcd1441324b14c106f65c83772c6204a950a652289409e4e26930964a39192413209707880dcdc107751554f851c830a1f05453dd51f5295503518f5811951953d14a2547d27ca8d29dea810fff7c82128951c506541550cc08a89542aa040900dd81fef5394036f53e90efa79 0x19d0b5222c94e05a91162a6fa8740726071e36940374401d0df53694b1529955a4d91c57a8d166a97acf0805f35941c58cd526140237aab460b65c292aa32ab511a558d5c6194bd5b38a128a56454554e04f32030150ab55254f347aa8c5093e0f08c00de0e1c0e0ac509926c558d01dc4e41c1a632425281242612c64904453 0x694f6500936a2983c2dd6a5459aee594eaa3a895b0f828023435a878a590344d03a56b2270b851095ac3c400f29d4cf526543e194072e5983f04052a17d01b8a1d00238ad4695a262b497ba0b3f0f80918159f598b081dd2f1b38b32a2eb17b9581bd61349d51b52fd46d5713d4051dd479518d1a54715775511582d11c962a0 0xaa22b321760283383028200109e52d54db520c70080a1f07c5521d7a53c54f4527556a546d51bf4d16a544f28a02c85b28dca3d28f8a318d81c0be2ee5adea603a2ca317b1afaaab280675aab4a4e29f0a59a954a912844a5524db050500e6c3ca247d760c0a0800810c9c5a992e0abf2aa8aac290674a9b2a380b152a152052 0xa88603074e13072a96ea562ab49b20eaaad034290b3407c5715c6140e8caea8add194560abd9aaa4d073547509c1b01832e586799b8a59ad0673a93aa7ca978a5a2956a91a96aa532c2601acc32ac28f2a4d0605571268a6dabf8a802368bef073e56d0080286a2886c0a824e36a93cae987c1e147b51f146d502009523c02a3) (l 0x9aea5613054797a4a08e3789c18d7a42d86ca8faa5616bf229ca3529147a5268270ea7202b36d6a8604cba59ecadaa986a612a8eaa2a9846b528f787696522013eb5d6582966a99806a740ebc312acbae91bf5f14a0544990966248a0eac813ba0810f2f952952b16421b3e932a4ea9aaba5c295ab54a5aab98892f4690d1e3a 0x46f077641fc6457118b2d0410e8483ab8defe1b426caf313650788155d4b85798915ed492f9712f2a3f01e538812f48dac076e1a55b758bdde24e17914a34aaf6a3f1e6245aacaa42a82eab2bcc34aa8ec0a9c46e540bb488134a4b5459fa4bd08cafa1191ca2540950650766423c22f333e9021e99a72a115655134f141870c 0xc4c152e9403d8d3153c555d51a102aa0a4081b0140cad124af211bd6b7079e5885030548653f9067e8dfab88a65323ccf719d06807961383606a0a8a2aab89ec22d0c95f5041c6e7199385e89a78aa0fc5feaa794aa0f1c62a83c368540f31d548553153b534a07bc59488096a93ff590cc597195095e9ba8703f941e2241df8 0x983654c15215522174a1406a1dca2a28aaa39aac0a3343520d8f1159449d9abe0f6d54a509d2a60a904a99ace6c2aaa5627607f582826ee5e7a82c8266c8152f852283d77283654745215487520941e986c0501c0c6ab08a34a143d5f4337b88e742995d50976561544bdaa5635964128e058948a01b00ab6a8c288151f94702 0xa886aa42fa6f12aa7eb52bc8a57ec86536546b5340429104e0681a94001fd9c3707ee07e613360fbc40a95db36546b4522abe87452094694287b88e9d29d0a62295bb13b633a4b3c4e5261a06a1dca34207d68290215f43f28d686140f9c522ab88a652094574e239a2a0f8dd569cb820e0f7d0ef90aa360280e04ed4ab50e50 0x1632daf51b9d7d55a952261c3a14c4504841323031bd624237ac687851e9430276a55aa58ba2556b0c3c4b0d840f1d2b54a081650ce6b1305430554833f1e9682262a101c910e855910256343c28601c0a958908dee96c22b84e7c2840335ea373a78a31cb8362507db7518d03ff5e40acc151d54342c284e174a3606a0a8a2a 0x3ea2ac556a38918ea6228427190aa62a9aa6c2a06b3084621548751ed4280604ed642107dea020d92cf13f634a143f0e1d0a6228048751ed4280601c09da956b56221d6841b2a74a982bea122174a762f20128f1f40d904fd84170d2850f3a1682262a270635e90b61b4a3f29585afc7b5229c8750a018070148ab1041d3c535 0x1807058809dc66fb08c6dfa93cb000221dde7928fcab108565afc035e15795143658ed8256ab22a1948a306094c1558908de5e2e1c1e947c521536c0c019912a110a0180701acabfaad8aa0b8cde3ea51fec3d1820e52a94ea542b076b2d24ffc269daa667d2b72aaa7b62a09195095e291287e2c0c9d255ab246c14f956e167) (l 0xd88c8f57a190e9a10b3a5991005814c022550673dd4fd52b144a1dcab16c8593094eb530d4c152f157f554ce66b2b049d75c8a3b4f9672a0bd043241aa45222c687c51083dafac2214629e2842f2caa86164e2107b5f584429dcb5722cb6cbf8dce35a36d5227a06c8bfac70367c7d52254c35505cc152f54bc5c383d2b6c0a0 0x9eeb57a2cbc6420e8f80bc1f9454050eb42d8921f86021f9d210ecf42843f59eaa02212829691b729694baab28ac8aa90e6128c6a7da9f8ae9f58b42d8921fd9d083c5552d117aad3a48004371afeb0298044ab22a83395aaa99cd87560ad6ff20f0f1e547c508664cbdd2d7275a986a60af4619ba6cb410eb5e2b4cd60c167b 0x8150a113c64a844b6c540fb313d2ad45516554309d75316b44bc112118f6a210c95acd14ea3eaafea4fb9baa111db131fcca553954f5225522f32c3aedb0280600cd3d54e96b33ccc5628c373e4159203feaa4e17b7ca5e2a8eab12b13a6b15b10f3f0c2d4b5852035fcee5c706b05e1eeb58235d5d35821785a6c2219d2b100 0x12f6c5a8b2a2d28681b0593a2046b04672ca8a850d0363a24d08c91ecbc184eb7499a932ec22908a42a8c64d04c1bca62a986a612fd44e17ca432952a4128463045f56c8ed5a89195ac811941543c2874311422d833f261422b8f6f22160a0aeab54ed67bbadea1961d653ad42a06408c8a64a1161986008a61b042a8e022942 0x4789c6254ad564ad68dbf1a84ef820e6d28cc9c2f9a0452972a260b5d84773daa8c7a24239a0e1a6057c138d49a194a642869b13861a8fca1a06a2cc131561428ed7355154654257860505c032b14ae523948b55f166a36c1b014070066337aa9e31309042378641f4a552150592b6422f15d83d2b5ea1ef840e1fd5097c532b 0x956b7199385eb9a865f3712097a492fbcb8742bc05077c505583b1a0036a5ad1b7f8706a003b10acaabc06d4a0a915d005ad1b7e00ed221d823d488514990a622986a4eb920ab5bd8809dcad526843a9b8a51189532bf488ce7ba910a71a90ea5615273d1565519d0685b115aa0aa1a140808f623d589532b119c7f55adeb840 0x1fe121cb0b986a0ca367d3c553952e7881692da9c07a3529aa834120d210e07dac25d245023fbd2037958b96562bd21e7ea8f215ca1a920aa1b0605970c309c487d62d0bd2487f67420f8554b445c582d6a296cf7771be02d43980482a0ce792844a65800432ce6c72b1eaf13294c8508b2d17d2d13e47e9287d9850cdd4552c 0x7b5553f27030a9a8a1b18156094ae5351452564af0acf8211b168bff2b947e509369e8262849740ee67291caa8a8d80a019a82ab1b49aeb5da04ca402c91d3211a92de87c53ed5d24500209980cc2968a833b1eaf13254f253294c8510986a01a06a9d284932d2e7d2acaab32848f2dcaba52d0fe48dfd46f109163b1c03ac90) (l 0x4fe25023c0a4caaa5284d57927682015eaaf10285c1194a1f212bc62e8212aa4b2b0ea833966ae96a158c55e554175adc038e06cf99c3c14b152c94b45180892be5665788c528f0ac1831f6b09ff1b137cae32f048352151317baa9e2938a46533995a3599dea01960a59a926a9a2dc78236583d8b0aa8929c88ed548b54d7d3 0xb152d148352149f744b38ad12f056b70509aa329570447aa80a7da9cea0ded52f096674c3e11aa12bc12ac43291054bd644392d4c405094575c23c09475529426ab5f2a0818a094e050201100e8bc908012aa4828e4ac7ae8c050400251b92112a4aaee6af231bcb3541d49652db62378928bef0c11c0a833ba5520a246049f0 0x97e71bd8b510af447011e06e251dd0a5001aa24e9aaae0097652048aa84a59ab50ac7af1592aa36a82826ec6a54c97140a0ca5a8c955f8b0ea59a84b70287fd08615fc14819f125558f5119cd3ae1011e4ebba40338149452594b2560d0673856bc4472fc4142e08ca52cd4080d4191532d8c55e5420da95e592a82e02a3c14 0x887d2043d105519496030aa6257d5d2f1806a87ff6568537903ce08da15812000d4dbf09a61b9225f58110545554655a141e1bc9584046e48aa84cf04cb005b60cca514c9d74a5495520d485649662c2070888de0900c945249fe2411a35a9ce0525966a7e619419c7e360a091bea1b2ba4131c130c20014116a4d2cb42d128a 0x21ea8eaac5a40a119b2a4968f2ba06dfd305601531578d6f54fd612c5288880ee6bf401a825fec0644410e8432f968809444795105f8846b57806296cf7745951152654328aa924eb3aad4b582c4021e69b07bd65bed45500d4207c09469aa9cc8185319426b95f5561534574bc40351a1d5b5c11465788af2acca0962949552 0xbe4137c200142368bef56d07c2356354e1b904a04162a4789850150657cb16ac7a966a93282832957620ca4128c0882546dc082dea48aae7c2482ad41303020f9095eb909b61a8e27b0ea84a964a4cb9e0a01962a5a2f0483521512b62a00a4fbad6a7400a2b0b01168148b1fa2eab42b50a4cab18da0932073daa4abac3c97a 0x4e34f41494d455506dae7063ad829da5f8e1028f98eb660805355559578846b57a5aa3c2b44aaea8a62578954562f7110a32abea136df252fbc425829d2d92595355bcab6ac82981e6baab8af9515402f1165555d5c26eaa4ca28018556155f52c8a32dacf807ff87c245412f10634d14585579566564155c5c0be50d51f9402 0x850df7e90d450c8c68eaf13813dc9c7c182d847a90a9b60d80c0198cde13cc6bff6681aad5e6aaab2b99a66ac2966e1a833e5baad6e36268b78ae5a884b952d949150f1410f0ba6752c1a8fe500d0352dd4b6078aa8744aa586a2cf2d16c25430277b1309d68396190695450096ca5aa84e71d4add66c7df8f8bc7840a3e63a8) (l 0xc22d591574b4315c576514f8505695861222508aec4484a8c8d5013ed4210f526d5b7f62d45417ca5c2ce6c33488de86ab34b493ccd451d56a25fa862ab6472af0c5691a0a7f29a8a5c288465160c136a46a918a3bab6c0a018066f59d2cc880627eb0ec2441505f2d04a2334b49b0cf3351673a0951e4ce59250ff67ffd6a8b 0x5eb51b0180701e6337948b62ac985cefd4050304ff2d48b8dd066a2ab0a8629aaaacae6699825e2713c55155005830db1c3d136dcb3067e62c20700d05526d59a170a0119451dd58c52e149a510c0200808a6488806bd283040d4235abcf55f4bd041d50a5128620745d91143e18c4e9d48c1645f12e95a6568d5545f90787c3 0xaca699acd8286d07530142ad187acf55a72e493cbc5d354560c07c00851b4100a2e23905132e494572f12a5e12ec02c020082dd4187049eabe92b0772918a4928601c151c4850f022ac262364450ec90285b0363202148ffc303f22eb7ac2a33980c28388e523955a2c2a4aad86e2b8c29d32f1985268772b24a462b04925251 0x14bcd64299829792e285988649642701dc65177852b450f99aed0b8ac6405a91fe80aa06d288bea8f214721a90f491350d8ceacc0b0d86799aeaada9b0aae2e6699984be944966394014ba50a4ea001a0414148d0715e5138b0a48836a14f6761781aa85c561ab4a32a12bcb318930acb292aa5da89dbb1d259e147ca8a6a057 0xfd409571bcdb557d7334ccb30114c05067d6b714978a5ea97ea510f106832964a0085ea93ea5112326149b52f94bc53e94bb508c29da064083a56c94cd00432aa219040153e5429bbc42a692e260c18b9a701ef432ea84aa16a452f27c2b29716d4e03aaaac44711905ded920a830547ac457a8a06d24ca88de88ae0cf1084a9 0x2942a4e2b6c1b014070066337a6eae1bf06a0150cadb968a5eecbcd863b2dd6004b81f155ff108a9b301e7ac2ad187c0e640a7e1a153e90ef8284100302160411ea4fa942a360280cde9929b4ac30f25ba8b080050aa0ce4ba898199385e71bca840e5689c0050214a155885019bec33cd5e5019c4a44e13756eb465ddacf775 0xabd37513112ca9ca824be525d43c14645709f240827ea37a97ca0913147057fd3950bdc9c5521d3755fd409571bcfb500d4aa50a9e53d21abf16552ad5a28ab578b4aca545251fd4e4152cd6f854764c4c3d0e5fab2d94b45431454d980f003361dea01cf58f8a1150e04c5519d09c0d03516c45f29b4a192c159a515d120a50 0x52cc0453015055451576500d0b5067d3650aa6b354d8b31276a9e280810cb80deb020b293b5011d82f44d8525db1548d53453c97cae1a07c9eca80a01623781048cea5008cd0a15188fd765a4e953b50101c0a2644be51bd4ec551170c08310042a5b62bc1932e3d24d94a0548d462c02c02427c98200413f5008468a2907415) (l 0x4c2aea4dad4402bb2a16aa439f6a01adc512cd2a451150891aa45112862c2052bcc5570fda05bc9e66d281e94381fc800a5f2a96a76a94466940e531bc6a3e65e0daa7a289c275c5077c5e149a00155d8700751a800ec9b518565e0982687a2bc6222709d7b0c8053695b556d8097932a4c2938ac6a8e019bcdb557d7334cd5e 0x4a942b1af2ad648bb82a402b08a10ecc8737504a9e06ec9100f042100811519dd29567556953f5371e402918a08aad5e0200327d465a05008432b066cb924ee62855f2d6e0952d0d89d45fcc330214f4424f9a6b17bcfca6a044b334a20305055b084883c8454b9125e7e2a22b0952d40211abd98200413f510cbe5010c928c4 0x47e2d6e7aa3cd281f6700a2d463155a03c4a956c55a953d57f57e2002da51b51804f2da5a657115e0694dd812a250050a955d55e45d14b3f00856f36dea0aad8ab4a9e6bf1b4ad8ae12d9c8c6f2115754300e85e6c1b30a6df856b011f81aac0ace047d8854ed567550cf3523141152fddc155abd6d5078ba26b95a85455446f 0x149e570b008942a46af0ad207fa857b0e095c04a80c70aee0b80f23a0daf71659499f5d91706d0c52abca643afaa8ba8469baec6bda9b7e062b40ab5788dec1810a493a0ea15cc2e25bd23ca41082346b538c88bed970a2808a8caeda36c206ecc294ea8faa46a922a047443479aaa7ca01bcfe50cd830215120979e8849f34d 0x917b02507409958052bbeac02c182bfa00502fd62ed04b62dfc2d0290e833aa92ab60a8eab3ca643af45b552b5078972dc7e2a1a934abba419c3c10444b47a1d9e81304548a771bd76404aab8ac8e090ff27156d550941e0146cc115363fe2002b08a37a9d8aa22e18106200854b6d17834996e20169628040209d2147ca3548 0xc163dcf0055f602909400653aa3ea7fa814108667b20cfd12bba419c826d840dc085a2ba2a402c582c3bd80a42500194ea8fa9fea210ccf6419fa25774833904db081ba90e17fa74ac128780314b4571bc174dcfda59956754431bd0b2bb024ca5c00406c020da0714da2fc49e500b50d402270a94a948a922a6eae189e8ff51 0xd52c5b495653a55e142cfbd8059b0a42507401fdc02a27fa4aa7400a2b0b01168148b1fa4aa17faf4f8ac5a56aa1a9dcad190468d69f0315ae56a15885420a979dea972a2576571bd6d50781713f5bc85970dae9dab30be1700a932efd69ca8c4b35285cd8b3127ca9fa81001091a74a90a946a76a89889954f16d14a43a2164 0x97510959ab0d62556554153114c353d9406758d7334ccf259b36a4ca9ccab5a93eecfaad4b71acdcd538800aa1294ab17baccaa22d67e2015b541e07c50946656794d55f8800b6946d5a650254b836856008a8e286e4d72b50a6df88debb20b56233c2d3ad34168cbc2545ce3438243fc704ae08970250145f956c55d1568528) (l 0x25379472732ad6ab1adc73305f75981aae37a66016fb33c85b7259e61a988a012ac6092a91e51a928ad9ab36aaca926a30a9d8a599c541527dea2095b95794db783c5a15de2876c0e45078b42adcb692354125303c2339956b55abcd655a16d2722bb4b30599ccab5a8b3e8f208fd2184a6f2da882d9ab446908c2d7812543fc 0x4e53756f05ac8739e86ba9cea0252cfeee2deab92da56b7459026a7bfb3cb79b8d66072846bea97fb13d4ec5998d02ad6a643d642a1aaa16ed6aa04d46575b558d54f956a70054e4527fc945eb052294cab3aa84aa2aa9eb61fc806a019494a0a14f2916e33319f55a958c54f56a2b7283c35967a167dd0e271a800a643ad88c 0xc15335029400254a037818b0a08cfc6887bdae8c0db64b296483824e953030ccd8558d54f5059420700d462290a79a878208cd6b168f43b3d0260b2914ee37ad4e06ab66ad6aad6e3f0324606e472abcae2b771b25011422d8036530a21f4bd53150b7e02140155194a755e075281ca1187403d40340fe66229d4a342b40a331 0xb3457ae00c40d7030cd63553d42e3803500554854b94a954a5552482906505946570b86afd02ca43788a82a02de49a1497f0032b152456755035549b4adea9d0bf8bd36821aa12f4b17331d06d7cced01497f09e53a0233a85059204cd4165579d2a5bcd7651bbc9f55dd5085b415b4ad956c2231032925e47f8a42794e82f44 0x38921907e9a01b4a2020bc6140ba2a8b68556b544989258bda5e91dc0bbe0bb65e12d6a51285d75a6942d6d551562df0ad1cc82a05d31b2a173c6c2da48e5443270d3f50255a255dd512f39d40aa7bb85cb183b07dd745c8967e0129154755494035fccdb70454231c911ebb078c9e01b1b40e293c54f540002408246792857 0xaf09b40e298355d156d52a142a4784c563a0daf994fd57148e2981fd1a590e4bc64ec9e17e00800c4b54a454a14c14da3834715825265d3c5049d2a325840ebba85e708c4b54102e2ad12950a98a814b6ea81144ff000462dc56da0cbc06fc0c24d8666c2ac6a952a9ea202198a8ade03816365352200e67bb8a05d55a155ad7 0x4a83a82ab6f20d3cb9581831231d430408ab1ea05285ef17fed618a568d6a35a9c3a208a52a954a781465521549554d4fb50254045cc990a63298aa010c88547500d467548142a74506528891ab3aaa940d4da50a8bdaa7912c7f0d7044da9097a445f85eb3e683cdc0aa0dbd47c2051f258bda5e94f02cc2b41623bd336a15b 0x41b89ecd2b44ad3aa84ac5288cea9b82ab5a80de4e197571bcca532140f532d42229048c67c0bc81a0a412210afb0d458390100aca350d06516670663a882ae14142b81084adf447034194713cc4d946a29ec2f9a021aa90750594d453554d35b593ba85574214e1532540a568d5ac314b519d830f6bc046730b6787f6651282) (l 0x52082910b54a542ff90370181ab960a8e200181810495466f0536246cbc118b6d065f1c281881aac6a62ec68f0bf6401ee248df9d0ae22ddc3c0010bc37cb1ca247e3a41af96689d06a2bd45c6e9b656855a5568d501570fc0304d4aa52b1506703546254cd4f6560c8205f7174a61a367d0d483f9783a14ca2387ca26a59a27 0xf4a5628980c1e1ed4c952f00c20cbc30586df3096004b821d7b2aff8bc8f20729a0a50ac8897a1eea0103c5d40c0e6685198ea59a27418cdf21a000032da56ca23fcc8d98fb14858280828557a07866899a9476ba3dd4c6d9cae9b281ca06ab7cbad60cf98ea59a2741da68162eb838e457e103019307471595d8e94873415b3 0x8410038cb04d4aa52b159156fd50674194c9531d54256295924cf99ebd00580f4a562a30f4ba80c3628b425430b84c566eaa832aafbbe7b3c13417a00b054884a82ea0b2974a5da9e80cc3a40c1891041e541352a94ac550958a50c26419d0653255a2d49fa4d1353794d55598080e85328dfa933f0d2423d1c18eae27b44580 0x81a0a04bf44c250f0c30a2554ffb20ca830e18ed72298c31b99a1a80486986335c69627a9d212a842823e50a960abd0e75bf818bcaf3ba836818ac5cae80199888a366b19bc582a4425416505d4f40661d16c503d04840d56329d4667068798486010e4065548f0406f28627065f6f20d3c311833f2e94bb522b0c3e81831282 0x5a589a2d2e9b000010a8ea1b12f55a5ca319bcf550ca62f0b5a80de6f29c8a562aa0aacaacaae1a062c0ef52b147d567156e4193c192c0778647210ae44019ceae7201fcc9ddc696279086cfabca0e2057c1dd89ee6f2af443d4587d54184197cb800d0950c242d2148ee50ba3cc2670dd0643063f2dc90c4b629aee6129848a 0xaada9c0714bbb0199c6106370cc6b90c81077f0865f22c0cb6a10872a18ad5283448d2156714cf5beb150d1325597552d782237f640e534148f5e30724772955d81734e0380c0217a296065724736105568a7ea64aa1c9065a65142ad8036172a92033e5198eacba808aa5a8cde081bf53e96ac20fe2c2ec832a0c39a0a0000d 0x39130c2a8641650480482090cde0cbcfb5ecccadf840f534540001cb4b13552b1402410308743254c850554b344e8319be76482faa6e12ad8a082998a1908c02311cf98f39e530a2e69c07c18d2afa6b94862de878b56bd100a2ea8ca8a5b60a51182a19ac6129501617c7a5630b942bd17d5436032a0c3ad2e7c392abac288b 0xb1534950673454ce520b14ac828a4cf524984d2337836a9328c433fa0d53a9433d814738d41a2a8ab4a964ccd882ae04d720e1d832f6096542838a2121cd067721aa71299cac4a8a4230614321132d462494394a317171572a4254ca5248680ce6a813ec0480f6d0c53616020744216fc1c0a53a9aea040ca2cc84cca5325442))
(n (l 0xe4b026007f077123fb2d5d684e46828aa8060650d568c0852c0d16a48a92833e51a46760343ac404eed70c941a0c63a157cee5ba9221e6e2acaa110d16fa48047010220b01677a9b8a21328b31c4f0cc3a21ea86a9a0a092e94147c04bf17423ffd1055d839a4c173ab990661d03219672a95caab2887836314997a8dac52c94 0x56eb5752443d565f31e73ca0b6ac84e03d948ec069723ca080065445040a42fa20a4516b508965802a72a82ca69299ea09840a4579a2bf91cdc4832f0e0d62ae6a01f82aa6ba84600280ab0fa4582fa44141a0256b568d4541aca682b20bf911bc0200a824349a60164adf2fe50670094524934868e402c768205247c347bc60 0x655ed4d251d143e21ea0cb8201305629e2bb1379408102a6506a2cc84c02e279a0a118cde01a50a8fab14a0934d4b2793882aa003f80cff7625d83ca443d245008502842a893ea60801054941a51c94062758f8a9201d51301f0ab5d48107f8352137055c4f0e859aa689b92b41ae6a68299eac4a8068f2804d25289a4e20100 0x39a39d410224a6f29e2a39aaacab5a904a0229b2a09034d8c350812ece50b7a2cbba50248097423ffd455495576706af231bcd253457ea2600cb11bd1251cd5ceae65490330197625d892aa8aa692c5684e4872a1eb72a0e801345432c03f39d4de55594a1503d4225449c082a6a39aa4c079412c3e210bba0c071e54332bd5a 0x71291ec58615826c2af29b6f2f1585556555b5bb8c22b6cac0a9e0059418501557f550c62b108c26a2900f46110ca54a11dc845df504bcca014814a15228da2806abb2ed450a869f74888d28bf76174570fec540d0a80bc975505d403f4955ae501945f53101d5161840013204356ec240a112b87e0d3831506c29a4a00a88de 0x57555f56e958556cc2d5363c20506940956394db7b7106a304de4e29baa6e29bca110cb98a037a7c9c65208c56a711bc3a166d128ac4db56e54f0010ac9d1076ab680602a56409951030d575401ab44b35e536dec0aa86c11c904424fa80cb6130aa5baa86a0f2dbaa18513fc00118c0d7751809f2b92a395c824524615655c7 0x8f803203517119543906af206e602a34b51938a6ea9b6a6e29bca030e852714a25f0b86d492f665144a15a279350889f04b16a5d285468928ca08a814aaa29dead512a325840f67231bc424cfba73417ff81a2880c5645e94355b421d0180c728a49ff31558c0845516e0e608462d4e1708c353a88054049e2a77ab543754c05 0xc56a77096f6100ed17720f5095e1d201927244127a0e77db1195095d021adca2bbe68d2ab5f5197ead8a80800d175390606ea9b6a6e29bca990237755995469511536d5da56e140853bd4a850b54c0f280d51ba562d40950d66069592c20763949ff36dcbf56c54024e4181baa6da9b8a9902377559950080decfaa50a99a894) (l 0xa4d361ab09154c4e0e2b80a1025985d6554d8056c9f08f15b305529fea042846c7a80ca02bfe66daaf6b5d628a4695d210a800d0033fdec0d86e308fa86bf09290374405b19672016a063008510030d769c9b6a6f2a6408dbb5775599500afeacfabc872552854f938ca037994b7111a574938a6f2b72a110cafeae6280dea18 0x5abcaa6fa9c0a7129c6a0fa1ccfb5070c7ab7aa3316c5089440a59fbb6990506d012a1023ed64ae2154e3c423ea81f510a862a2b7814a6bab5504287368062283858d58f56f958950d8e027c1e568c46f03541c370ac7a94caa0a8c619ad4a300dbf27fc226920ad4e1938bc4c2012d85ba91c6509012052ab7914101fea95ab 0x53ed4aa1a8a2150c5456f3886921cda0206a5c28386f1587558558f56f956d503141e50354a03c2a6927fda354b15033376236d0e57a947a6c80f2c20210369932f2d94b150d9e143ee14622b2848095aa4b750c1a42a902a44a70a8240d960a3db257a8b45af890a89440503caea1981888a358d4c45dcca24cbb7aa19940af 0xa42a401941e88d80912257d8772c1c6c85ba96c659f46167ef9e27b9945c5704061a9dea802f14060eb132046176d9d538d50c795093ef22c4c0b55e006291c57090ad0c048912bec3b960e364c4d59f7589900d52d85baee65144bcb85585436b91550794db7e0db554dd4e05265c3300deb57954df53894e35459062b781e6 0x824c4750f41006c94a237ea010496c2e148e32848090a9447cc63040802b8ae24a2fbf8a3ac4c811b3ab6a2c4e754bc1323c688e026c620435103ea2150c549ef3ed52152d85c2ac0ab0ab7aad6115507940d536dce150db60490122a1fffa30b3f48548019db6507a23611c57090aa30b433b416c2e159673b96020248a87ff 0xb6ca70aa6ab1732e06fb2e49457008012a3101ce15321c9259265ea2bdac1800b60329b6f5947d6f27029c6a67ec4adc180dee02555a0188794264ba2b38b510656b554b5635590562d55e509541f508540e53d15e256a8e8ab34a712493fe1d0b34bd402613cbe43798377837583738d40240dc6485436f88e105825bec2688 0xa7229cea111c86533510a65231934976be81941e4a92aa4caf4a866f7a9cca0908ad2a96a804331148a08a5620c170a842ac8ac6a810a8c2842a082844e55009c5a003841d591563140f578d59b504804f2813608ca0087129a1b4d54ae84e4063b600cbd85c2da0897c09dae49457000132decd0033f970a01006f575456fb9 0x651492e11888403f76544af04dc5e2490bdc325449c325100bf4ae910be6ae10ca35b443e51cbfae0fa8c43151490483b510858a1906142217a824ee500ab42b0fba0dfe2d948e24000a4ca7328243cd6d07a02f14f42baa2b77d81f11c5dd0603806b75b9806f82ad4a72a9e4997701410184a82aafea972824c051c819bd4) (l 0xab7c3115ca574b60845a391882aee28d1e50fb8aee6a84aaea0101f035158d551953152cb24a23e78a8a4824cfba6a112d5c838d838b88007134e7d203878ae41c2d11274ad4e1c0c00200688ba44143839fe4251b773d80d0be0703065ee6ab055df085532220ac6a834150d823c54f751cb60ad152bc822379a3b603d3815 0x74a3900b32a4715c250b433b416c32155df34d5943a85992ce998f2017720e91d864013a848b39ba4a7baa78a39195d7c4132ad285d49a2a2c08b4559f040882a643082ca2b9284aa428941753200994245750080d456354f754583168ad4e98ab88a12aa041014444153c54c8f4140550d44a4382c91f804d5748a1e0a52f81 0x21c3055a90c6420125dd1608422090f5c657248041a6c4322a0b229049cf2010a1c285449f8a416c88a1c391838f911424290be172af8b585da8af40d0a8336a81948a56870896403fd4a70a410482cf1110820d4a042f708819e423c84324900a247271115d3a51c92432083904228a2b1ca510c939f0904806395014126cfa 0xbe20c9875828462015 0 0 0 0) z z z z z)
z
z
z
z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 32 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 21 32 (BR.at allData 12 843) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 64 53 (BR.at allData 25 288) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 117 (BR.at allData 33 480) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 64 181 (BR.at allData 34 393) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 64 245 (BR.at allData 35 289) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 64 309 (BR.at allData 36 275) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7_ok : checkRange allData 19 373 (BR.at allData 37 606) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8_ok : checkRange allData 26 392 (BR.at allData 51 913) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9_ok : checkRange allData 21 418 (BR.at allData 66 406) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c10_ok : checkRange allData 21 439 (BR.at allData 78 80) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c11_ok : checkRange allData 10 460 (BR.at allData 91 299) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c12_ok : checkRange allData 13 470 (BR.at allData 102 269) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c13_ok : checkRange allData 20 483 (BR.at allData 116 692) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c14_ok : checkRange allData 48 503 (BR.at allData 131 399) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c15_ok : checkRange allData 13 551 (BR.at allData 143 120) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c16_ok : checkRange allData 11 564 (BR.at allData 152 262) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c17_ok : checkRange allData 8 575 (BR.at allData 164 812) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c18_ok : checkRange allData 10 583 (BR.at allData 178 429) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c19_ok : checkRange allData 19 593 (BR.at allData 191 818) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c20_ok : checkRange allData 25 612 (BR.at allData 206 364) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 32 0 0 0 h c0_ok
  have h := step 21 32 12 843 h c1_ok
  have h := step 64 53 25 288 h c2_ok
  have h := step 64 117 33 480 h c3_ok
  have h := step 64 181 34 393 h c4_ok
  have h := step 64 245 35 289 h c5_ok
  have h := step 64 309 36 275 h c6_ok
  have h := step 19 373 37 606 h c7_ok
  have h := step 26 392 51 913 h c8_ok
  have h := step 21 418 66 406 h c9_ok
  have h := step 21 439 78 80 h c10_ok
  have h := step 10 460 91 299 h c11_ok
  have h := step 13 470 102 269 h c12_ok
  have h := step 20 483 116 692 h c13_ok
  have h := step 48 503 131 399 h c14_ok
  have h := step 13 551 143 120 h c15_ok
  have h := step 11 564 152 262 h c16_ok
  have h := step 8 575 164 812 h c17_ok
  have h := step 10 583 178 429 h c18_ok
  have h := step 19 593 191 818 h c19_ok
  have h := step 25 612 206 364 h c20_ok
  have hlast := h 636 (by omega)
  have hzero : multiLits.get 9 636 = 0 := by decide +kernel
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

end OMA.E107H1R1H2R1H4R1H2

open OMA.E107H1R1H2R1H4R1H2 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H4_R1.H2]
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

