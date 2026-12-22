import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step h1h2_r1h1.
-/

namespace OMA.E107H1R1H2R1H1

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
  g 6 7 8 = false ∧ g 7 8 9 = false ∧ g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = false ∧ g 5 6 8 = false ∧ g 7 9 10 = false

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
(n (l 0x16b37bc05acde9315e6812adef006b7bc25adef97aa6f65da9bc00496b22a5346a7eaf794c5a7800496bd4b6a7800496b85abcde00497bc15adef45d589117562315ab37a06512341d58493b5a486366af29eabcd63a6af616523463a6b3527563481944914b5a78 0x869491a0ba12582944924e569d52d65e001235f0056bbe3c579a8a54de056abcd4ad69e00125ad048d6be0a2135004966a3a54790096bbc579aef9b29e2d4b69784ada5213b5a780d5a6ba9facde9b69e313b69480048d794b5a6953169ec01235a9395e6a6ca79b 0x4a51ce25ca68b4ad69214c6a7b97b1e6a3e56ad4a4dd2013adef02b37be5eabcd4f5a52c579adf0048d163e569d00d6bbe1a52798a94de51927484f1a52d2b693806b37be4f5ade535a5ee5da6bc4ed652001245f8a94da40125ce8e551e001245e048d7bc05adef 0x4ab3794b5a688ae95a13b5a695b62df14c5a8b9b69e2c579ace82848d65fc6ae15aaf78012abc8ee95a13b5a4793d5ab96c9b78531a5ee4e56ad08d17bc0569ae055a6b82569ae00977bc02adef97eb37835adef86948d14d5a78829449a1a2369535a5f0125aef 0x15e6b796d9b7c08d5a24126aef97a9a6c23469a8a951e51756349b71e6d3c5a484f169e22c579a8a54d212c694b8b151ea6da79c0097378679ace6bf3af54c697897eaf7801acde531a9e14b5a79004973e4d578b4ada9e0356aef97b1a750756140048d70056aef 0x9769a2e2953680495a242569be4eda9211927388b15e6e5ca69b048d7393b5a7915a737a2954789395b363c547a8f95e681235ae97ea7794d5a7b048d73c35acde4f5a5f22e569d4f5a5323a5678829448e3a546853165e025acde81944d22a534986491a23a5469 0x9315e6d2b6a484b169e129347897f9a6c3479ae97f9ab412345e8f95b34235cde19e6f340125de9355a725fdace87689a65fa7de86e89666ea78d4eda9e25fcade4b5a52c256aef9396b365ecabd5356a322e579d4f169ee6ea7bd004ab3401239a97a9a3067bcde 0x4f5a5ed4d5a6b4f569ee5fa9ce00497353c6a4b00573bc3479ac4ad68dc57abde97a9a762a54694ed69a26d978c095a2f62ca56853169a02568bc8a8d5a0012aef46491e0236aef004ab7a1a235902af37a3f56ae8ee91a26ea79b08d166a2a34694f11a6a3c549a) (l 0x8b951f4246aef08d16260a23594b26d590523140d16bbe3da56b8e551a023479a4b11a692c369a8f951f50756234b169213946784b1a4ed4d6a8b15a6f3619524897f9a71afdebcabfaf362e579aa7eaf3823adef53569a03acdef048d6b21ca26986e89a52b4a37 0x4f16d225ca79b4b5a4ee5fd6ae9771aae3e545d9395e74156aef056b37a4f56ce97a9a362954685b66de001245c4f525f22e549d096af793d794c4eda5e107561397aa6f12b59788e951e00156898f96b3405abde015a2f53c5a4b63a6af23ca56881484d001245a 0x91e6b82369ae93566f03679ae8b152263e547a8b1526a5ea79a08d177a3d579a97b5e6a4f56de8b5526a1ca23587689a056cdef0056b34035def0496b793d5a788ae91a42abcde82e84a62ca369828c49401279a0eaf3783568bd0d5a6b0125abc4f5a5e20a5136 0x97aab352b594715a6f794d6a7c015a7792b69780048d740569ac5b631ec2568cd8688da22ea58c8b6962c02568982e88e4123abc814c4900356894a4d9e13c9b568a4d9e21a5269048d26812345f0096b7867abcd464d0a23c579b049ab7a2e547a97fab354d6b8c 0x539b2365fa6ce531ade22ba3469729e2d3b4a788654de20a2159096b3bc01236a4f169a25ea9cd5b671ee0a35680d6af7a0a51284f1a5e13c5a7946499212c5b789ba9e752b6a474ed69254c6a8b4ada8e02345cf9bb1e68035cef004977e1c579a4b5e52c56acef 0x83284962d569c15a73bc2acdef535aa323f579a8f55a726ed79c091e6b41269ad116b7bc56bdef4ad65213d4a7b86549a20ba15986e88d53b59784ed651c12378986948d92d697c868c9e43568bc868c9e21ca259055a2f4025acd004d1694e6a8c539aa352d798c 0x15a6fa29346804d5a24235aef0d5a6fa0512349395e6c1569be868c9a5051324048ebbd2d478b5ff7aad19372800573792c468b15e6f3a3c548b63e6b352b5a464b1e4e02345ae63e6af41269ae8f152264c578a0d17378579bcd9b71e6a6da79b9355e6a2d579a 0x19e6b364f56cd0d1abbd2d794c004d17e3e579d4b5e4f21a53798694de26ec79d19e6b3d6dbc780d173be2a547853569f001249a004917401246a0166f780568cd015ab7801258900ab37823acde095a2fa0a234504aaf3802abce095af3a2da56b00d6b780135ef) (l 0xeb3796e9c7d8ae8da403abde9769e2e5da78c00aaf7a3c569b9b65e2d2a35790d5ab7d3d5a489ba9e70035acd4f5a5225dc68b8b95ab53c6a788b151ed2c6a784f1a5ee1a54794ad69e64d56ac9b69ef22c536a00973beafebce4f51e2d2a46798f5522e2c539a 0x91e6b03479af86e88e63ba4690d1a6b00159ac4b5a5ee195278055a77a1a53469356af13c497b46d689c13acde86e89a02369ac4ad64e12b5a384ade4e12d69389315a696e9c788ae8de12c5b489355e312b4a7882884da3ca58b8688de40abcef8b2962d4c597b 0x48d77a2da58c9355a6d4d6a7897b5e713d469a5356a2c0259af015a6be6d879a83284a65fc69a4f6715a3ba47897e9b780135af531a1ec03adef53161ee3da58c8f6962d3d9b56055a7366ed79b5fb36ae3d547a00966b41235df055a6b42679ad048d6b63da569 0x48de6812369a8f95e6d2d478c9395a6c12345a04966f9051234004ebbe2a36788b54da93c478b8f152281245ef8714dea5dc79b15a6f382345ce4f1a5202379ae049e6ba6ea79a00d66b8579acd53d79aa2c538997f9ab25dc79a97f9aae5dc69b86548e00159ae 0x8b695a23ca67b8ee99e14d698c86895a13c594841d58d02346898688d160a2469096af38236789095ab7c2569ce095a77a1a24584f51e322e579b005166802abcd004a6f93c9b57004a778023ade8b655ac123ade0491a6a19326804eaf341239be048d66a5ea69c 0x4b525f23e549d049173d3b6a4757ab1a129463886949663d5489095a6b12c3a7846499e1192638091ab7a4d57894ad691d3d794b4a4d9224d57bc52da9e50923144e919e42345ac055a6b2afcbde4ad24de5ea6bc8a58de25ea79d4ad64d8056bde016af366ea7bc 0x82944a65ed6ad4b12a2c015ade8b28d181345ac4f51a322e546d53169e40569bc015a2f21a2346095ab351823458b28e2e2ca56b008da6a6ea7cd8648da25da68c4b165e03569de5316da22ba34508eaf792c5a7b9ba9eae0761234b165225ca79a8e591e05abcef 0x5356a6d6e9d78828c56508124582851620ba1398f295ad2d694c4f165e01246ac535a1f0123689055a33415abcd4b5e5226dc78b93967353c4a794ed29e413abde4b5a0f12d693c099e6b21ca26886889a61ca28b08d17365ea6bd9ba9e2d4c5b7815af3794d6978) (l 0x8f291ec0569cd8f69a723d546c8fd6b792d5a788a8d1e22ca47b8f691a23ca4685bef73a1da28b8f55eb23f56de4b4da6a3d547c4b11e2e5ed68c048d7365ed9bc04926b43479ad9b69e680159ad4b1a520569def8284d661da26b4b1ace20ca3590056af20a1249 0x16af37c1279ad8b55e714d5a9c8b551f12d469a4b5711c1279afa3e73795dac7897b5e302369ad8b68da42569bd8b695b0012ace8b68e2d3c8b474b6715a0ca13983288e60ca1594b66d5a1ba45897f1e693d5c4604d1a683469af19ef7be095128464d9e00159af 0x4926b83469ae4fd79a8579cde19e6b783459ae9bf9e6a6fe7ab00966ba5e679a099e6b8578abc15e6af03457890d15a252d4a7b4b56d202569cd4b56d1c2abcef5baf1e00259ce8ba96712d4a788688d242469af08d177c126acd0d177bc045def08d16b54d5978 0x4e6f802459a4f26d9e3e549b4a4d1214e5a9b4e51d202679be04d6bbe1a52498b951f17fceab8b14e28679bde4b0da2d3c467a8f552326fe78c4649ca26fe78b04de6ba6feacd97f9b353b5a4697f9af65feabd08d1ab82469ae008d17a3d549c0091aba3d549b 0x8694da51923488f566f22e539b535e6322e579c19e2b7805acef4b0e9ee2c956b004a73a192458008da2423abce4a0d158259bde82495a0029cde8b255a02568ce096737a1a24688ae91a025abcd8b951ee2e549b08d66f91923680d5a33823abcd8ea51a53c9b47 0x4f6692c1345ef8694d6456acdf535ea2e2e57ad8f551724d579b464dd20345acd97b1a681379ac9bb1ef52c467a4f5ee252c4a7b5316a6e5ea7ab97a9ef4678cde97b5a753d5a7c4ad25e13d6b7c0049a680568be4ad25a25ea68b4f5ad323e578c97a9e312b3978 0x8dab7a5fa68c02af37e5fc68c8e591a23c56ab8f15a6aaecbcd4ad69261a52780491778125cef5faf2682579ae8f95ef63c547b15aaf3a2a535997e9aba4e57cd5fab2765dc78b4ada9263f56ce5bab1e4246cef9771a6a5dc68901173782469ac86951e12c4a78 0x8d16bc1abdef06af37815abde055a6bc1568bc04aaf781269af049a6b012479a0491624123489048d17412345c02af7bc0569ad01173bc045aef0116b7801abde006af340124894b0ea2c235abc4f5a1f12b3a788f96af22c578b4ede5222c569b016af39193648) (l 0x82895a20a15688284d160a12596bf36f98f9ade63e6b398f9abe5baf5e16ebc7d5ba75f16e9d7b5ba35f16e8d7b5b671e1294678464d8a0abcdef19e6b7c5abdef15e6b3c56adef15a37bc3abdef0d5a6bc3569ad0aaf7bc2569af095a6b42479af08da6bc234789 0x4f62d9e0a2239095a37a3a5458abf6f3a6ea78c97f5a6a5fa79a97b6af25ed7ab97b5ab25ed69c97b5a6a5da79a9769a725da69b93d5e6a4e5abd8f695a22a53788a4d5a229345887696ae1da56887295a21ba568868d5a21a3268868c9161a256983295a20ba568 0x4b62cdd4c596b8b28da023578987289ad2d6b3800d17bd4b596804d16bc2379ac82e89655c9b68464d1e12c3a9b4eda9e57d9b8c004de686789cd004d22401345c015a37801345e0d16b792c5b464b1a9215fdeab4b16d1e3a6478095a2fc2569bc4f62d1e2ba359 0x4f16d193e5aab53169ac123589049e6b26ca79a97a9ab60a14698f655ac1239de0055a696e8b7c5396a2e1522344f12a2d3c4a78531a9e61ba569055a378156adf8694d263c679a4b1692d2a355604967794d596b099e2f60a22598b299ee2ca3784b5a0ed0a1278 0x4aaf353b59464ad65a22da4698ee95a53d5b475766da0568bcd82851e413479a460d15a0a12798b69a6c125acf4f56de23da67857671a26d97ab53169a53d59474b1a4e0125ace46d649c359bde0d5a2fa0a32590d5a6f12d8b474f16d1d3c5b7853a6e36395458 0x4f1652d2d3a78868c91a0a32458a4d1e012458a8fa95a23c956b8f255a21a2239048e7343569cd864d5a23da56c4b22d1d2c8b460091626051123055a2723974688e5d5a067abce8f5526a3f56cd9b29e265ed68b0091ab4578bcd97f673a6c97ab0d1a6b40359ad 0x4f1592d3c8b46004d66a2a336882891623ca57b8ee95e21ca2394f571e13d5c484f5711e2ba678099e6be1934584b4ea6d2d3a8b4b4e9e52d3a7b0d677bd2d597b4b569e62a347900eaf363da46900567353d5b488654d2001abcf049166a1a325900566f61a5248 0x19e6bbc568cde4b569201259ac08d26b12d5c4653571a12d5c4853571e22ca345531662c59cdef15a33be6c879a4b6716025689f9b61e2c0359af97f9e68678def166f7bd2d5b78abfaf792d597882884952d5c789729a265fd78b19e6f396dac7b095a2716fcdbe) (l 0x8a591e14d5b780056b7c1246af9be9e6a1ba34587689152c493804d177e1da2599765a2d2c683b4b22cdd3fcd4553569a66d979a97b5eb13d4a785bb35e0156acd81948d13d4a8b4b1a5ee5da79c57ab5e25ed69b049737d3c478a4ad24e01249ac9b71ead6fac89 0x5ff3a692d4a8b9396af14e5a8c5b66e313c687b0096af21da3694b565220a112597eab797fcd9a15a737c2379af531e62d3b49788a50de22a5348091a6b62d539a424904c57abcd8b551e9075624051e6b61a2479055a6f62da5ab8a991e4579def86889662da478 0x12746344ad64dc02469a8688de16ecd7c 0 0 0 0 0) z z)
z
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x26792379568c79bc235e69cd347b7bcd67ab56ae356a25682359245e235c678b68de69aeacde69bd056a68bd68bc68cd79de256734795abc2478679b256a125a5aefacef345a89ac79ae379b36793567127978bc568b345e78bd356912344789234879ac8bcd01232347479a89bc235a34785ade89adcdef01255acd6acdadef 0x3467135a59bc59ac89bd478c59cd368915ac245d68aeabcd1379245a89cd679d5cef056923674679acdf468c478b79ad78cd23694678278a236a159a245c246a9bde5ace6abcbdef5abe379a2569378c12452479235d48bc3acd578d26782acd369a378b4bcd5def3789245969ad479b468b2346123523782345279b015a025a 0x6acf458989ab45670124145a059a478a136a36ad68be569c69ac679c5bcd59bd2469789c38bc1268279a678c69de045a234a2368568d478d48bdbcde235b05676abeabce389b7abc458a23891479259a234b367bbcef67bd59ae359a123a469b369b69bc35ae2789bcdf469c345d35ad1acd1abc3abc035a48cd0347346a3459 0x68ad789dabde59ad489b56ac34572abc8bcf247b239a013a3579689c345c24684578567d569d345b3ade278b689b378d38de378e456a347c56ad358a6abd689d678d5abd59af4abd46893abd3568348926891abd156a124825ac234c269a367a124735de145c7abd578b79ab9bcd9bef9bcf59ef259e69ab79be359b56ef789b 0x246736788cde7cdf79cf79af5adf2349458c459c79cd24ad49ad2abd59de259d257967ac68ac 0 0 0) z z z z z z z)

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

private def initPktList : List Nat := [0x5678, 0x5789, 0x579a, 0x589a, 0x6789, 0x679a, 0x689a, 0x789a, 0x5689, 0x568a]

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
  bindOpt (addLit s (tri 5 6 8) false) fun s =>
  bindOpt (addLit s (tri 7 9 10) false) fun s =>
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
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 9 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n
(n (l 0x47 0x65 0x6f 0x22 0x24 0x26 0x182 0x1f0) (l 0x1b9 0x1b7 0x2c0 0x35c 0x1a5 0xe6 0xe8 0xea) (l 0xd1d559a2 0x347360050c9a00 0x1a39b0344038c6809 0x8bc8ed521a3 0x68f14404052 0xd1e289a2 0x11822f01934650c5da3b 0x23045a3680257a23a) (l 0x11822f45a 0x804205d80f 0x116c0100919a34486b3f 0x4608bcd6d1d002 0x8c1179ada3a 0x4608b68ec0184307a6407b238 0xf65a486803045 0x4608bd1700181a) (l 0x8c08e02023b218051c783f 0x238006100861b25e8e3c1f2948b6e351b809 0x1180d1297 0x8c08e00d803476430d0014 0x460470064018c22ea8ec861a001050dc700f 0x191844382d2d35a2e2c07292 0x8c08e00d803476430d038e 0x11819fc50) (l 0x23023803600d1d81571e0397b33f 0x8c08e00d803476055c7b3e 0xdc780f43eae91bad7 0x43e8dcbe00371e03c2d2ba 0xdc785801e1695da27 0x10f97c006e3c52aba 0xdce3045a 0x46056aaf5adb412f916db9a21) (l 0x1f1b231a05001916 0xd062d8ce3646340a003 0x460080420860c446ea516b9b25780088a05b 0x4606825f22d850 0x3418b66c804815 0x2288401b4009c7abf3a489c6e013 0x1181a0c5b1443680180800c4596c014 0xd062d803148b642d38f) (l 0x2f84380185846ee3d008a5 0x23045a0062012c12401062c8b270 0x4608a21b22d003 0x2304518bed0db584044e0846e1d41b442001009 0x1181a097c 0x1a0843 0x11816b9b3 0x11817b0ba1044311b01414a7b48c38f))
(n (l 0x8c0d0401040 0x230341 0xe2c0183e19cb4c8b809 0x11802d8140060f8210ce 0x8c000c6784c214af0c9b8e 0x23000319e1305210a 0x23000332633c86843 0x11800181b2180511c1a0) (l 0x11806119267c3100421e354258d02bc 0x8c000c6781b 0x8303f 0xd00f 0x84041 0x14d1a9 0x8790a 0x35842) (l 0x45043 0x85043 0x66095 0x6c0a1 0x8790c 0x5e085 0x36844 0x46045) (l 0x67045 0x86045 0x67097 0xa00db 0x14f1ad 0x52099 0x68099 0x6e0a5) (l 0xa10dd 0xa1125 0x1501af 0xc7974 0xc8974 0xfe9e2 0x140a66 0x113a1e) (l 0x1febf4 0x10f1b1 0x1511b1 0x19f1b1 0xc9990 0x142a82 0x149a82 0x152a92) (l 0x1a3b40 0x1521b3 0x1a01b3 0x113213 0x155297 0x1c00a 0x1d00c 0x1e010) (l 0x1d00e 0x1e012 0x1e014 0xa10bc 0x1c1266 0x16c23a 0x1ba23a 0x1c62be))
(n (l 0x22e35a 0xc0790f 0xc079d7 0xc07a5b 0xdd680f 0xc07883 0xc0d8c3 0xc7b9ab) (l 0x20817 0xb64799a9 0xe34799a9 0x21819 0xe347a9ab 0x2281d 0xe2d5190f 0x116d9f90f) (l 0x117db49d7 0xfd699ff 0x11383f 0x15583f 0xe254983f 0xe34839b1 0xe3d6c9a7 0xe34d3c61) (l 0x240a90f 0x24eb815 0x240aa5b 0x240abad 0x240a885 0x84048c5 0x33c04835 0x36c04853) (l 0x4780f 0xec6880f 0x37407859 0x2181b 0x89c178cd 0xbc66bfd 0xe34d58f7 0x2281f) (l 0x3ecd6ad9 0x64420a39 0x113841 0x1fe841 0xe34d8909 0xe3d6c9a9 0xe36309a9 0x550f90f) (l 0x55fa90f 0x55b49d7 0x5628af7 0x2640a83d 0x3440a83d 0x2942d815 0x22821 0x33c1abfd) (l 0x1646ebfd 0x113843 0x155843 0x1fe843 0xe36309ab 0x116d9f90f 0x113845 0x155845))
(n (l 0x1fe845 0x1185c69ad 0xa0e30b87 0xb64d0a3b 0xe34d0abf 0xb5dc7a21 0xe2e30aa5 0x16ba27) (l 0x214a27 0x220aab 0x22db47 0xe3cd8ad9 0x117cd8b75 0xe34d8c61 0x220aab 0xe3e30ad9) (l 0x80d011 0x340f004 0x181000b 0xc1f04d 0xf802851 0xf829807 0x10004853 0x10007859) (l 0x1002d813 0x3301707b 0x130408d8 0x3383b832 0x1082d815 0x33841834 0x3381a0a1 0x1f46803a) (l 0x2846803a 0x28c6803c 0x68100a3a 0xaf168990 0xaed691fe 0x68142abe 0x83942ad4 0xd5d41386) (l 0xdb541386 0xd5dc4292 0xe214936d 0x8d1ba385 0xc85c62b8 0xaa96ca39 0xd19baa39 0xd19c6abd) (l 0xd19c7ad3 0xff22eb59 0xff22fb6f 0xff230b87 0x11756b444 0x580a807 0x6002813 0xc0781c) (l 0x64618f2 0x44878f2 0x1f8f2 0x1f8f4 0x6441f9a6 0x7fc1fa14 0x25c198ae 0x2c817895))
(n (l 0x3000487d 0x30007883 0x3d80990f 0x33c198f6 0x208f6 0x208f6 0x3c7d10f 0x3e817895) (l 0x3e8178cd 0x208fa 0x420178cd 0x4206c84d 0x644209a8 0x7fc20a16 0x10541a9a 0x6c484a9a) (l 0x478b4 0x2d01d899 0x218b4 0x3080a885 0x3081a897 0x308298a3 0x3081d899 0x30852859) (l 0x218fc 0x33c85035 0x428298a3 0x36c85053 0x4281d8d1 0x42852859 0x4282c8dd 0x10cc89aa) (l 0x20ce9213 0x364e9227 0x10cffa18 0x10d41a9c 0x2646203d 0x2946205b 0x16c670a5 0x4301e8d1) (l 0x4302d8a5 0x4302d8dd 0x6b022991 0x36cea227 0x868229ff 0x1154f283 0x89ceb0dd 0x9686eaab) (l 0xe357b1af 0x375d63fd 0x8791c991 0x8791d9a1 0x113a1e 0xaf551191 0xa89699ff 0xafd511a1) (l 0xa896aa0f 0xb4d51201 0x155aa2 0xafd661a1 0x155acc 0xe1d9f283 0xe2549b3e 0xe2549b68))
(n (l 0xe35b41b1 0x1a3b80 0xdc507b80 0xdcd10b80 0xdab80 0xdd4d8b80 0x1febf4 0x1fec36) (l 0x880c9a39 0x8811d9a3 0xa90c9abd 0xa9169a01 0xa915f9a3 0xa916aa11 0xa916ca37 0x155ace) (l 0xd0100b6f 0xd0142b87 0xd01c4a95 0xdab40 0xd011bb75 0xd015db8d 0xd01c7ad1 0xe3614461) (l 0x11022fb75 0x1180018cf 0x19c10cc8aba1ec8780238f 0x118001843 0x11800190e3242942c0a2 0x8c000c1f05b 0x23000301064c5280f 0x460006020c8814) (l 0x23000301064c5238f 0x8c000c02193 0x118001b8f14a0541f0a121428e28a93 0xd00c938f1ba054850a370ee34c680e 0x324e3c1f991 0x118001804 0x8c000d5e8a4 0x1c5803036af452993) (l 0x8c000d5eaa5 0x230003 0x19114a3416c21e 0x460010e3cc8abc 0x71a06ccf8c3 0x230008 0x11819f81a 0x2302a41481006c38e) (l 0x11819f845 0x46067eb60201081b0e345200f 0x11819f993 0x23010e02cb451c1b014616829035 0x23033f 0x1181c7015 0x8c0e387d83a 0x8c0e381d990) (l 0x8c0e3836006 0x1181c7041 0x1180222d8 0x460 0xb491c18a 0x1b716b48661b06e6848c587d 0xb037539b890423100485b 0x14290e7f8b5c68b8f))
(n (l 0x5ea1466b8d 0x3215440545138c3448d0bf809 0x520021286454900f 0x2922d81905e64549083012215c62a2 0x1b548e2c419b032636d1c2a3 0x522a4012215c6993042149512d9 0x17a857f8b5c66b8f 0x5200268c250c8a92) (l 0x1091b2107183c95102133c21007859 0x520021285d549ad9326e2d080cd 0x5200208464549ad9360e2c663fc 0xa40040516cb8b 0x4051b9aab1b88e0c9a10 0x88068db9c5f 0x5004aab 0x68c26020b8f) (l 0x50048da 0x12ff05989908a99cd438d 0x9554505c73fc1663ec4c9906d811533ad9 0x28025c7041 0x28025c72d8 0x14548e391c0a501e07d07108 0x5c6099f 0x28025c7002) (l 0x548ae86e38c 0x5004b8e 0x7a0256c38d578869fe190 0x5004abc 0x1a677f810c57b8d 0x14 0x20 0x8f) (l 0xc7 0x45 0x6d 0x1c 0x1e 0x1c7843 0xe3c52ad2 0x1c7ad3) (l 0x71eb5c04002 0x38f 0x2d6 0x227 0x372 0x213 0x2d4 0x9078148a0a21) (l 0x242c2223261686c2a3 0x410804858444291498d8 0x360bc04bfc324a88ff2bc 0x80d80907c2f0528d9 0x7859 0x807809 0x360bc1a8532ae7146ea82 0x201ea90840a4) (l 0x10e7010d852993 0x2205448ec52993 0xd82f0a655d41aaa534294c90cd 0x100f 0x4e194e01a 0x10a5 0x129c 0x2))
(n (l 0x9 0x34 0x2ab 0x38a 0x2a5 0x45a 0x1b3 0x211) (l 0x221 0x20e1ba0391bbfd 0x1070dd01c6c041bfd 0x8be8386e80e360b4cff1fa 0x41c3095038619c40826237 0x2c90a 0x3f6a885290e 0x45f) (l 0x370 0x16887843 0x2956990f 0x1b4fe635c6883 0x14a8000ca3831a645c603b 0x10cc8238 0x52a00 0xa5) (l 0x99 0x3b 0x59 0xe 0xdc 0x3ad 0x10f 0x2a1) (l 0x3fd 0x52 0x2d8 0x2a2 0x107 0x103 0x38c 0) z z z))
open T8 in private def multiLits : T8 := n ml0 z z z z z z z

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
(n (l 0x34ac88e0160806a911924b30801e0241086d004013eb108203035829003f3606a3b3078b10d40a43c08d013101c208231128b10f304030a5800c2b00a41811ac0c8a85800c06a0240886c0d4001f580d60a4e0957004700048d40d8001f5605f40c0d60a400feaa1a8188a443f561908825544a9a188a4421908fc5825524a8a 0xbe395b0664d80842cc008040ef7488d704a028068b2004059e332ad9c720f7e301d15c48f1ac71405832ae20203c31cc2819170c56d0c6954f54a46217ac05b3f2d5a430256544eeac26ccd80a4289a48279821e28755d1a8358ab2555124b20d2b40280205a0dc24085036212126d99b02c8b10181ac40c42286511c8c491e2 0x257c4980206a431a195013e7900e130878db2167201b10dc001ebc0846c00216a1bc1ad5746e0b128590e0582c2a1a2c0a52d06703835292b17d55457d1470c1682d7e4300e1e44902b21636c068da3900a2eaf2128b1018012e01ff08ae034a881d203863426c8ad6aea1280a01a2c819d0106c004f8ce802108488020037fe 0x6c9c31695e9f34849603981742101106e2c6003960d688409c8cebe0a2ed80427284980206d55e16c2c006001fc2c138316d0262bc0a4a2c4e0c5b60346d0683d80040b1c30000b4274c4a2c050c4210c5a0818d2851fae004bace953038b32e492d6070f21341310b1b63682190e02401c2e0b2a1b136c8800ebac88842c684 0x55e264183c048d4088044ac05b2aa44691003e240640375b1001b089e800121a58b090c0703a6251b02dc5800c0987205c05e2c2108c0c3a444210110f40dc00014243b081d39424c147c6e49100dd43108da2be0b46e826012044af02d16b495052b001848601fd845a90e05b80c128024220007a25edb00403440eb80dae21 0x92e23438d1c02ce78201aa1b014811389e5224134a39e00ec1a0285c5568e90040714b82e88b31ae0e092e2344700b39e0806a80140cb2084588a19040616312037885036212126090685f0a31086d1260084689711c2cce800b39e0806a86e1204281b109093471c025880101006f4b7a041ce041f5b92da89c4c5884841919 0x36801208292cc007f620042ec009120754900dc240071c324e04200610647d983c048d41b3ae1550d80a4b3091003e140d884849aea97443a2488020020285cd0e6a2a450598d7323ecd741385cc1e024899d43a6594ad098008384f8c82030700b30be1658e481a00894c18024b200ced9ae4ac8718001dbe2e4e288f1ac0e0 0xd8d91f31b86d00627830b0c8701362fc1796709e764ec00d0be2c58dae3717c2f4e49b069d0794e3003798d7a175b785e5270010bc1c82f0962cc026c5e03ca1e12d04d0701c619ee9922c0dbe4980cf6606c013e018b870cf03c61168b04e23baeb9d60764e23aa4d5aee942b928cb2d7640d01a17cb18de12024c010207884) (l 0x8e41aeb84125f55ac5ab0d3c8149e03200c5f917093185e72d82100863008fe87e4a00e04463ea2c899012be2390c00200f8aca44c4c139f642800d1b82f6943175c820e4301dc1f30609b3b62f0ec029a7c33fca0390388117100720100603daec1da072114b50c1a7406b33dcc02f4ad21463d2b40d8004278018190e01e44 0x630693a77414d3e3049a210fb88500701c33c0f1a26d95c99ee732e07787116f2dc308110c0a5001004e000b68610201483e03378c0720e60b42801d1e00a24647cc140244d9db3be0a69f0c333fc03f1b004b8049300c5c06542c9589e6830196c18047b0824053bc4603984996643271042aeb0bfaee842200b6e517e44983 0x121a1ec321ed2880786d0223e69b3be0d828c042f4b3067faf81885300cf60d3a47406b5d84e1d411c9c80c0078511f360c1226ced8bc3be506032361ec22d0145087d3c411a9d21188623a08e0c2accd3c064018bf22e0c2f396c10805e10a228422d46c8d17128322939c0187b00a2848d044a22110ea302b7ec22a4c2ace 0x6e1027f431709f0033c0f18c422f15ca458a51a2442746cb240a2848d044a22110ea3027468ab7e7b1d00188b8a98b814d3e006ed0904a96080c3d9742e61f4760e90e81889089a0e02f0b91a1c803f0c4a3a0c1203088c422289a0e03ac0081202c0e71009e1c423047a600a318751f23c0049cc534f80e7807b5d0472ec8e4 0xfb2293013884e0182382c19044da8e1e33ca790f38f10fa3b854c9a44ca740c7a5287f18e4f018d4c6262d00c0280703af0331de82d34130ae83c0760c31de5d425d0f4ea40063b8038062ec4f59f83104b2f31e53c81f4b987b1d25d403063bf8c54c9548dbc8484ee403ae4a24e8196e323a0359759959269781249c32450a 0xa938502620e60702041d00a0186a60918a030390080004986208003c0189286c2f0566e9a9854ba7c45260500e1eca8d9640519552319457700c00c70dc6fba04fa780ec1d230c781e922e0c87400164d188279134921e814800c9180701345709bb4249386e11e9c641883980809d42619244aaf29e43ce1f477109bb45e063 0x9ed0a24f30c209c2857b09297b3d6566b964f25c028088521a24d0a790451844b46811a5cb0bd0aa15233e8017088392564a844cff7bc8cf26753388ccf410cda180cd263052014184948b4051f04849ac41e700ca221d25b8cfd9aa0d4d787188a9fa874c04da98a0b5c80cea0250066bd00311c040344b3285366129c628cb 0x953508a343b1a75ed0a24f23d834ca4a5ec5cb14b07bda555d3e0034f78422500660988d7c2a00276019644378df018025611bd9ee01a004023608007db1c240d2218cdac12250e4020000699488dac0c00c171a9845c6f7cc035eb2d8518b1c06d83c01764525e0980400910b1802c0d30300318c420048110602a1a3451a21) (l 0x406f8163e604864037abe8750000b034c0c00c1089108820c38dec31582c34dac4c16201aa7c84c849b642bf7a01139414c010bd1d3297cd7acb61c62c7988372600b0ae8f4144264079570223e6d5a7a801048066910c622a7ea1d30c94c28c040457a015b88e32f42ce184f88b41e44448a59c558d521b8d4a7903c0020242 0x61b240101215091a074bc071fd4470d8a00819b23132202e194b608120f4acc3c32421121998b803205cbf0b41324d49a1330322689003b05800029d14c84635ebe87c090039946d72145d7005c08c460747b93205400020d92c1ac84714b2986d631807318cba42b76b51488d362b0300329ac93188a9817bf500217a3849e4 0x4140060853f07dc09fd381078843403836123800160c58e66365039270144421b18a6540033c0f1aa422210802d0000141086d0b384e520a7ee290560db2bf93701607c0000519036a8aa4f905ac0dd9668d1b441d1f015291c445e34144bd0380ba66c2346cd25c599151732cb0080903a5e0470460844c894be633319b1f 0xdb847173a00edb8ae832c388db75d2193171516a31005046c7708cd7fe3042b5a5ce880b2761d41b1fb0ab551a0e041d7fd9fd0e26048bff00316593b1318e49c02f194144421b18a6540038ccc45a02c601fc1bc1400688506010c1d0e61d400500210050bb3f61c4b0834c08500602144313a0087e8f0061ac60efce4fc86d 0x388c96b6f115c8b80489d0a1d65846796877858e050ea0b88c8a3100505c5f1c00415a7e82787182c590201800f8a260349cdbc2dc0609c0c3048082b50143a8f62aad6220032dda410dd2dccac4e00015120144505cdae00080425c66b4a1823a2372a761d5d44d8f59071ffc44bf1307887012750069132732c80c0c3001 0x138168050ac40027004e0163187d0dfa2c10d5da559f3a800a10955e0c9e159317c5c0a65400364c1220007871d8f13438ca0ec21098b84f8c080302f80d1665644b929b7c93058662710085a09c0fa1d40d595e80e148c085010a2189d0b1a36ecb2bad385a87303a014200003c1a0c02e07563ea0c9f5b981d00a138005bd4 0x385b23c92718816abb32d14785500f0c600c24807ed02cb351114de8585c27a9a06b37051701009f1482b0bf81e26e02c0f969b00c4d26b2b57b808f23103886e0024010124e41e959ab00f0c903e00ce085920e8210627bc9904208c175e2732037a0791d0ea682510a0710021182c502c080c01000bc651b1b45e270294016 0xe71f002086c71461d886cc0177194549b00108c68406f2ab5cd74138078d40120c5e14360b900546a1030e9f33043e43585916bb20022c20290b64264389dcd66a3697b001a01075001441025d0400800d3807b1657840526087c86b0b6404a3810a9cd81a8b8b305708310e11071538882e12442b70d38483a16ea580e58dc5) (l 0x43dc8a738d642601c8349c8a1964568410186e601f8c59d82e55a84e1319b0e840007fc1f72581045e0e414ca8200651380038c82e363167d65b55a8763ccda6f3a99b0e12d0010ea1133a63d8b295a130059ee02120d0b27c641018646b2e428a03a0144e71f0025c201938eac436601b808b4b518002708cd72c130170ba64 0xc9ce7c2e410002052870ec206b5bba81b5f2330c1e0242c80c222021c00c43a02c6b08f38a4ec3a8360eac784f42e94780288905a00c4401000c7e42808500e2d7e073f21404288db95a81601090ff0e9391cb49130023c94b9485a01c7253780685f103dcc6d794f0e1b4c315712600810003a04cb401c058bb17600e85a080 0xa0d616cc28d99a6320123880108c064061183880428f0121d41d43cb08f928600246e00209c145e43868b9440000a354edacd7700021080e3781c98cb94d97832780148601444201d10ad0e1d85afe722640250400312e18c1382c8080091f0dc11e84e085744e6c61030b1c0e0d87b001a4891f0f279409182fbc2b738d7402 0x2138f42897887177834fb0591a316b061991b1c604a4208390537392b4198541380bc3b0e6a420018b810b758e07c9899768054da05216cc28d9a2672d5716380860cc6110b3c33b1e24030103100146e1c1a2473100c0582e1021200271dc582c1b0756ca0d45640692997c0100104b75d90c2002a7c81d0bb5f30045311486 0x21f2f806a6f9e1a3c9d83630e5d5b464f1380bcc31319d865006a7513a68be00884216c7494e62c7368c1c4e675201bf265030201881601462b3481c428b500b4500a4604658050d208ed69f5b0060207f028085246234f8a0120d1c31c1fa016080e21193eb7453a084e1682f104073d1c8f0d1a73c0f19c8080c004002c590 0x1e005839c06b01ff42029021f0c88593b1e878389c8f65badf216c44ce47217e8be4dc1d6407002120b25fd0a80065944824e3b8b28a3c0e93b0ea17a83a17a8b26c39d810e101085b30a367398b1c1608068ffa1702c82c048e0568761620d9e57208e67528d79047550c58e49833186089659830f4e07a241bb55ac0420290 0x89301d60dc09007ac50270517038a20a375d3ac0301000012420464323c0e014c40c1e0f23498b5b970510518b871bf930812e1ee13c6304e19a48c7d0792180205c1809ee0b41cb0391e486008018218b88bbc2cfdcd0f7008451d43981d00a003f089e0089998c42307123c7c48bf6e3d0af1314d0e0242a076100007d98c4 0x2e3e04a0612ff891f0512fd8b8dec987eeeda3055f5824c582995000ee304e64005dc89cb685a01409404891c48288288a0d712e3b48ea2083cee66c3808e4d2201aa2a4d800846006ffb0b993868c5afc30e8941d94380e378dd8569de5cb8278c609c3343c90c011312603ac1b81214414607ac50270517e4f730b1c0e02c9) (l 0xefa424f20b45a85a0605b41100a04a18890473816869e25ae408008132024813dcfcc2b7790f8098e70ac77020c102e090d0e7be82600a00c70b717d13c4c0370598172803348f180f82b0eea5c0e56260c340519c3b88aa0228062260a1521e5a0c08c12da1c220fb10ac62385fa4e8f70d90020041075828410830832208f0 0xd49300528215441844128078e0905e09a5a81731e25448b3156c450f1808d6c9915f8c07c158738b80324a8028ce0aa0229ea05cee0418c448f6242fe380f0b52800e018022014186810c4581691807e030020a0c6235bc299a0a8c68aa09e03c2882f1b2f525c2a464d2300dc0e086e33bc09043a589c77d00522070202d8f0 0x8914e4a502200b1063e82a8356698147911106401006a338c6b575f180f82b0e70bc014670550144f502e0d0088427a47180f82b0e70bc014670550144f501005c1a011284338c6b1a80805a3c68064b9088320081b1e09afe050b044f08477890409682a00a1545500f17aeb61101a8c800a5042a883382d9be340536633200 0xc18509081093e004a35dc5a026300b40e0128810a602c9503263d64538242b80588107441e30d00e504435381e0b64dd24e02e8a40e0128810164a81ba2b03c80aaa184190be03193228e379f5bb5f055df84f160a654003b8c32957f9e8fc64c29c1a8f32790f2a290250164a804e02a86a64420c85f34c43c582995000ee30 0x260f80308122d01305d1682903804a2042984528c0644f00d25f812bc45f329380031c6f2f00016c1f00b834022508188e9909ea83531eb215f0300d7e26478a654003b8c72c9f840654d064a2b0060063ce8c853506e17821899dc6318ca8001146413a8e60328c74620e83c43e8ed303ec98c8b14ac28a5bc399432dc64420 0x329056ef4286108f342de5b8f8843e29631002500d485f0c800048c979228e0388e67e69974626a4d09989a2400641600007610c079645bf0998192563d591c7c8183800305179501913c0349c67a400eaccc1c4416e90e817878b14b80c2e0d0a38130220c40884ae2208360c217f094401b4aefd107a164435fc12086b3081 0x2e65aca14606e64cfce90265e58ca9770060f5b8debf1fa0d0618e2b9d03e10185c089420624a00cdd3213d50525ea7c990c1b810232d650019c181cc98bf00a00690518619f983a932d7c3c59d00b90188820f337cbf08511833980e20292201f40300e510a18e2bd1c9100301f59200a01c04819f91450e6178560050c2124 0x60d6c11534b70b02d75348c19db060c6c06574e62c05505f6022c27a1cc6c9604282db009415d97580cb59878acd2a0240c80c21807092026c3028ed6100f8025e959014e078049f02f121a1cf270c2245ca453063b8c4575d401481c02510214c27845008004127e1e6178298a617c18ef351330294981c3313f85f13400e23) (l 0xcd3e487a4f8a1315ce4981296f63e0af07b07bd098af7212d5ed4252db8065082b721ec41fabd6a501d0188f520d548c07cbef03d59901e2c800ed43350c943150c143b50c943750d943550d143350c945370efac2650876132dc6256106c1fde066d60fa83db07d6430776f17957e9aa6a9839b05d4a328d0303d41bd81ca95 0x15e88d501107a23549c114a5a2229530034061122580248d046af5822d478507283541888253010401705420b434282902cbe90d20950421d96075032a1919205438ac08a0345ba80940293a4009341308da0dc9ff45527f90c6afea7f10c2afda2a53f48835dd1f942dabf09f74bd1f6442a7d50b4a3fa1f91029f44262da07 0x1327c87a04f22c4451da2d09a03717c24c30d62b5de22a4652c528c458a144ea264502d444abae448a234602c4489b46209750c0b15185162a422335442a2050fa87943aa1c56f0b15909da21b4542c34a1950c20180524601c85d42c8aa54e5e154512c288a2584d140b0922816115332ee13aa7b09b53811021045d22416da 0xb8219f2a716f100a5c66bac26ed112544555df17d4c7533d63b45424314ce4872b104394a0486a98a9075c58ce23a5c3007483aa40e10270f20801691ca8e146ea3647c2c6aa34519a6407aaa0c7a93506443128c9034a3151823312fc3092e02f117a8b91cabc103a45aa440e03983025228030510c8b84fa780942b61a0a7d 0x5281e999a4aa403551900aa918a48a984bc9b898e90e5357c00531fce4314908000234622941d03e85e29246c08901800d1cf0855d0618ec0cd462242298ca981e86116fd34594c7701971b27721881aeb2f1d38f12a04395125520620e83cc3e87b2ec4bc44550e5719e13215f2a0c8311e90fe4887804f2e0eee7a033900cc 0x5e51aa8406fc465a491b2e25b000bc8250306924514d1410a46fc6258fd230a9cb988e61286be8c29e0f419a0b62c32e25b02094fb50911f4a60a984afd68b283aee83424fa9f4a11299e802f05543572cd49048a288de46a8f4e321833e963e46201947407ad0e5353fd0050a5429aea642800ac200651eb27dd1852e5ea38f 0xfecbb846fe5e220a6bf8a4a85575cd3487f922948f24d2a3e2fa8c2a3ba91ea64a94ca28a8065529b2a602984a09118d182ea20a84686cff182625a4f5cf8343e42467f938b4a16bfa5064396aaee11bfe882ab20a8e804f85aa68a085054b202d093ea23291a914518bc22528d542037e0d2d248d841281823556bfccb33d00 0x32046509141f5007f300bfe0b2fa43f9c10a94285cb821858a550fb57f87168178863f856ac50bc412a119424500001a50b5fd28321d483349110a3e12a11942450906a21097320a1e00b9842590cfea90f3760fef55821cc02ff82cab3f9f8319400664143c1851095562a43c80464024b300bfe0b290be0fa91ca49ac86a06) (l 0xbeb5b9254870bd47396831143c43500966a2134956a2b280657a9bca260d6467f942a442aa4355237e112914a6da954a2aa8065729baa290c9e0b0002759a02659d62528f434d4885b4904b454300009a5271484230abd79b8bb9109b2a2028641271a856a16a85ca39629280655a9b4a1401851097320a1f911180723194254 0x6880d773d545b5288269b7f35d1a6b5169f5c8b4a010ac51e18900540451b546e51783129f0b0184916a5602248a80151200109e501bc7c046a1ea912a060545440f91c148f59f0873a18adf1a33d148c234a89a97ae00a808a1705a5cd8873ae4f4568cf757b823243439c0451b545e0c4a7c29eca8db9a0e512960a5105d2b 0x734400ceb1e85428aaa51a9b297200aa23a9b085c5551a566303f540b01144d50b0120ae5078442020e7aa83ed44753183d10a04c8c2c27599050f3cd4ae52697300bfe26a96ea0f0b25ebe050c0dcb5712cf3e564648c2c10edfb96aa00033a168ea90de01612a8f2e5e28a3e5a29c4ac515d4032c14df50cc5261942a29af8 0x1582294305240c30a35559412d25cac442e0d0098113381a882c07eb4b25a016a182e74ce0480c2146b4b2d2192226d243bc915249400116a6ca1554a3511d5722a836103c17174ac881f2b012d5405501142c09aa000c60059acba168ea90de8164138ec80b18bd23187c095141c945589668a850881aa123a257298ca39269 0x8065a29c6a592491aa13ae243c122a6ca8bab8834238a8aeb112e9a102c082a032954a6303c48ea226842d502ce9d68905c50b001332202882a3828f0551112b5458500cc2503949b50c54b1538141e0c46f5370010025029055e3728d037136489df404e55247a8860140ea59fce2228273e6780a13046dbfd33c1c7c67436d 0x16556bf00851a80df310b834026044008093f1390d54c83f418cb957ccdd43d320078c88900080605955afd926c4a250486aaff28204472548b259c51544c4fe07a904833594cc531548470457e21a283ce06a994a4f2bac0093004459883c1440e4a0f05e1fab31241556188a07a98aa290dd4ca52795c67147c3261960a2da 0x64b954a82204f50f0550355245493536d48224a870a66a9849d50ccc87288043657206879f5bb5a32aaf3962a2e28065aa9c8a5509050d54722429241c140e52b14115f8868a1e092536942204c1a051a9aca4103d5fe06aa012414920e0a1aae7c0a16789210f82b0472ac699e46f3e99e0ec11b6f31fc0e52b1722ef048018 0x528a8a2aa872a0128242201079d5df0c944a693394f25b2968a2fa8065c29cea13ad10218a41455180a0dc092b91a44abd7b65a44a9679641e350151468492886f6c913b9bc9bf7f580f7847b541cb852d5422082942a00a9c40209308065ba9ccad41b2d2154a9cde4dfba18709b851991a40abd783c145482d922779280f7b) (l 0x2e378a8a411d899fb425d64b4e178903f049a928a6f2ae58bcf016317a4630fe8c21bc1ef37053003f9292f5e57295ea0eb988aef34610de57a81004d4c25c025d90de3a2924cb1057ee032c8bf281433045402504845fe128a09807830e541df0f01c2876b250c7f2594de50b17c04751e0311d945e202b510936ff014026a2 0x8c0f58a04e0a2fb98580782f10150095125155626408065850e3a282aa262826907f939211e21813e69ac4d05281433719d560f011d413574956a8028baa5eac04a2000480040302ea9ba87a640d8a37e3c05223aa6726a107d22c967155552c9002c4801811d7621e093520bcc87208a2fa3086f04fa32623abdfad2650b3d6 0x48df858a0a252455a9be94e0baa49a800d6b279cb22aa8c8a4a2894aa935164e7a452558a041280cb88829804f9a0a50286601ffa6783870a4a29ccb960025be1056cd08a70505a3d603dea8fca28b44a09d27ff8c8b27a09fce1511029289424800d18437bc83ffc9c449a928a6f28a8a342f206a84ee09acc4980eb0242882 0xfe3b28eea1201050b042383be65a970a28f9b6a43a84aa422816a19818ec12d9461500c121d2974a74a98ca2c363b92b173e6780a16741f0560e144929b68ab520bce07fa9c09d2142bb130558236df5180c2e04c088122534277858510642992a4238045186b22ad458124a210b141ef1d141550cb208a2e492ad50852494d5 0xf504140d53716584cf2d20aaa66146c27d84db079383e15263fdf85201156566e4ad53f85614a1c4b8261acae9f9f36921de190294000760eaa619908b3f2114c8f28140ac00062a3ea940a40a83ca0ffc066025e240a6bfb8c18bcb35213c5ae564367800d203da804155ce92aa95119ce70a25140c2d7f9c084580e841a 0x80607d50bd064a1911408ab2dadcfd0465cad55ade221e065521965a416239158402cc05642c44d290cbe11956aae22b10308802e4f73100fc19544b50b50f06f9e10b14b297af2b5479507d420540d45f5a88fca5fa9aff1981ea0629b8a71a6afc847648e6272930888cca32ab7c0ad225e25a95aa3ca840a3f05f5a88fca0 0xb2fa1054e641f28189796986788a0a25d8b0d14dd5975112a7f05c52d543048978f2b7507a70614d25a8c9441afabae602a241f92113546751e03d2cf4f8a0aa09281ca1129ca8eaf18ece1b885053754104b2bee4d3d280ffbc4083c3d504b44b8531fc3c571bdc60c5f2e20c3cc318d4032f14eb50c942acf0335221448580 0x35285450512167a5a48852715e3f89d2834f470dc7850a199fc2856634932a16e6eaa280cd604425e4c4995067ca0142624a50e848a26141a2de41754eb0294ff73f873a1e9e7a5c4fe4c087a70294280bc1bd59ef5203c27a0f4a112a0ab372fe0580a0890125379429d99fe33a908e3ba890a0b7f0669ad5e5c299aa28f87a))
(n (l 0x30e4466541a7974a71a6afcc8f38b0c51d68a25bc9800d1412505d53328943358090969e0cf73a9064b8e649d52794000f01354ea43d28fc08950552014c150905d282aa0135fca059910f2e14a05d450f1d85c28eeb8736aec6425c228299ea5d28a2e6479baa44a84ea43281aa19818e24a87aae2f87ea2184ea7f03302947 0x86480359a518c84b55601fa8d5f06212a2aa6ea9a2a1146de8818fee2b9c0a462994948f2ed4665321c130552a3e38a9aca018c4725300092fd4ee515d7f8465c25d28caa0197ca76a8a66afaa4d0885705542acbd53b14023ca96abe70c7f1714c00bc99d4cc85c52d54785248532b8970a64ac7411bc7756082eacf3824b63 0x8e50c94404982a7829de8ee41a26480960129da8975b4865007545d4595288f12f1467500cc050015435ebc820050956c9dea2d28645851185d28a2d7eac00219a1c9a906bf0995a2350001d887cfc8892a9afe02aca67261aea8a28e37ea4097c2753b124aa3e7ea046fc0554554dd534542263b9b8a20285016174e09fe132 0x688ca4d68b752e140a516001461456525920d8a36a82580cb6416e624f1501008a80006bb84ca13a8e47ca86bd784be2da8aaaf704617de2e29c80f158a050e0803759b82a00014ea42a910a12a90ea54a9caa0ffb846c59a9225f496b82da9a6782599f4a03fef9577cb452fd4c01c4a41208852ad6e62a97aa342806211d14 0x542908a79235fc2550dd291f362547ce55d00132c2422e800aca610a40cde1b2160120095d00110994a46a814d42570294b75329ab0b46686685fa86a8d6f9d096790442946309d4e25143c431994a14417e8010c0c04cb095b03505418035dc31544b17fc720b6af92083ee29a830b562dc66989bd01163502751c877a3b90 0x72a062f68228c1813f37233fc0c10cab5fcdc10d54c172af303e50083ca05a9e48d7f1194f347f7b8ce1ba523c8951c83b2d858c1e6ea94420fc12a1af5e4103272298024145286297ea35280661a9e4a51189eaa6d4a0787aa7e2822ac2514f442578a4374a4797ca34a8066129e2aa905551714935989e68fef0dd5e60a800 0x850a156c5651557562d45a7c3c01cb1e254290372810ab734208332b70445021742064a490f643728fc44887b9c0816502d596088a2e28a2ea43c24fff0314b9528821a812e3b2b8de2ea852a8962ff9cea0f2bfc255428088a1f28aea4baa5417940e59201ca8d592488a28099444586b4b0a604bf0314b9525948a5025cf41 0x58051e7e0004e88c779cd0b0a48afc42616724063938a39325443ecfc4630088ea35a8066229e6a041b8012e29297c87817eb54234a1c2097c1651194480d0a0605250e5088a1c2097e71538264815a44bc780a4a4d29940cd443546fc080a6a7a29701f8192a34a37282ca05a9c6897ee5a0fee9073c364052d009bd0b0a2e2) (l 0xc50394121124142f52c99abd13117f20128c62112d46f500cc853dd4be50caa42654a3c90c986a37280663a9eca119dd4ec8995095412511d45353094929b2972f49800a318444951b54033194f552f14123ba0af6322c60239446526145250455ca17ea414d54b97a4ff2318244851b14033154f452ed40246acea81204032f 0x3621cf892416728df820d081c29ec80807485ff9e921ee59f86fe40cd60147828a03a920a99990e25299cb016317978ae2f894a2aa9e877811856912f00050293aa50a97ea0aa9b6a9569ba8a2e672892a25f8c73ca547fb229315470500cc953e149c53a949650ab30a04540c6a7700209a9849e10cfe1f2936a57a9c4ae502 0xc0c91163308e020107c63526d4ee0980407218a1dc1914730fd4417450162962a71a892a0ff888a58a934a041a39f508cfa08cb8e62ea93aa50a813f213911acb3e2117f023a28a2e032846502816af802cf1894f30e540007485ff04072ac0c23d40559ca25e502816af802cf1894f153da1afe82116000541cab03074518d7 0xdc6718c6269448066529f2a0a28c4b4c09232c02031ac0c0ed0cfe4aa91ea02ae4c811941961ee862518d42c5450950ee0c8a1fa8f0e5509b5009c5d5261492167ac0445e4cb150a0ae008142a04f828a28f84671a892ab57808b79f0930a2a2966190a151603b000028bad0320c4a2a29e63983ca043f0c8b4502a2815bd5ca 0xa1982400068a31a9f0832504141b4aef99ca67af84c650054eb52bd43304991e26a8e2a3e382aa31a9843e1078a0227833dc326b83d57a41554ccc872c549253b8f9602a84416539149d52117c263289aa38a980a2919140153ad4af50cc124ea82abf12dac46fa4c045148a89f91abe73299ea26a8e2a198c8a09005485703f 0xf49900202402e51614dd533d7c26328a2e512cfc3ce1ac635a4d06a82589281433136359f9e33e132b3f3d2dc05d70e553ace2411a99ea6aad00846f38e25cfe98236de28f874bb006450b9416530164204b859b2cff5e15829140c11aa26a804eb525d49d50ab391471512942170c820a2124975469c097c325f098ca75a95e 0xc55a18e1406350d174e09fecb039425a866a1929d6a57a86618a99cb4223992283f126ea1d3934a7da4dd478713d42442629f486950ed4c450a56d6069e1eab6052281823549355afcf949d2972f51896a9d29e0e2b2d060728648ce538d47cf0417c26328e2a2529aae118f8a918c2e22aec03d1033fb105f73250100b944b7 0xb0b46a1401f033462578d0066028a11a2d008a36a97ea04ad1483405c8980246c5dab00868a230635a25510a522b2f400aba811bfa1d357ecb063512d4ce5f098ca38a866a63b87284b5d3812fea031fc280000d1423533d7c26328e2a252d0c860f0894335147cfd42ff864b42a33fc3152f547641a783e83254516bfb803ef) (l 0x49ba9b3e0fff241304d410525039950a53285ca54a9958c1e2aa813e4c2c3d4984a2402a020a040a652a54322114f2413cccce51e5435505d4745a8926a4029958c1ee2fee633195f627f270dc92d38735148ac34f37542b7391743083d82d49f34944ad54f18ab812d4b8502050ab46fe0545571ca8516960205424549a5108 0x984a091cc325228caa1678a7920a28260e0b006ea1ca938a4ea825ab8d4835f876a4ca82ea522eb40c1990ca048155a3d20ae572080a00f93fbee37f24133300c2be044bf6466412cca06ca11405107fb20ca06681c1207f0a83e6423bd66bb8101ad4926f594e8903f8071f328023fd06c2582628380cd43452e54f5538168e 0x5f0586c2387706614aa082d20835f0554f2cb009ea5228bc0e949d527944c0202e82b00d53614e5512b553ec330d472fd0ee0d8a47030085e675282a187c47530943612c051465524d4f458cb429cb009ca0e34a2bbe1aa930a1c292ca4ba9eaa4fa8d4b0205b525828036208849540d05e80218090664725155752b5f8beb61 0xc930a2ba90aa923a30f80a28b2bc7108f06d7c2ad0560e0a76a878a7d29986600e0336198eae2b9e604b8844ad54f35d582d49fd0c20f22b0d3ce252c8beb0205012c28816b48a9f9c5628aa2c3714667252c0a8215c7551dd75e12ca118f8b6924f0474528b151f8027f2e86601c534208a0ae963028601402e28b0b0215e47 0x14ce7a4d78490015880821f32541c06c2c01c0821f2b441014e743d3fe635be86107915869e4329b4bd1f8904a697e87707251ad6fc14aa26a89ea1b04e54116cc40d060240011916c31694c7518924a20a2d24a841afe1a0d35ecf848e50a143f48978e6352a2629a8c4a1515809a992a0908c23f104c7051f943a50714795b 0xa84da964bb40885d904a0ca15ca19a1cd42053f542e4350cc038a6841d69ae0ac5101043e58012d5c6a41afc4351f1ca750c17a0561300494907a4ca5541dc573954db50bb69c385bb4c9c82568b5a9c6df419387fd9fcf8483524d3d5423e9848df8f4a71a5d0cca180734b20b3c034aa021e5405e88e6b8d994a2093f3314 0x20d5a2d6a71ed480500ce750bf62379e40cf17553e2a9e76a8248e06015882a187c125f4994a202087cc0526d4b00380f544053f5456024a1529b4212214ca5579c52798e6a39283ee36a962a240c269f8984d3f10200ef94eb4d23cc42d0116092baf07351981028daa167822a1f28d44400e29a6d4543f605328ce70f541f5 0xa231411540d3ea8ac2b50c9402090f93fbe1908145244a8c4f31cd474500146d70c507ca3ea938a2b08751cd42151014fe53300e036078b51844735a796b423856a8640221a884a512840a452843e180a851a151c70c14ea14969c41b038025a2406391585d0f30c36207826a702f85507f8996a002b8ae7da94ebe92114d75) (l 0x9f8916c1c8a84a545cf95a891b3e032a1cf3c19ff03144457929c5584ade52f9ad12fe6b43ff92d07f50b525ea1433f9a6a84217fc454307926b502187c414472826a8338eea21a07ffe23faa4403533970021ffa16900329c4b99ec8201506bbcf067fd07404a814a79888a9c5584adc7451f5475510d03ffb6065f109069e2 0x380c76757a1a88e504552bfa81d1678391c4316881f8262a168ed54601b29dca0909146dfa99357e77a8a2f890085e48eca142a4837802a8bebb6065f109069e8dfb48a79a412c1e816d7524710c42fae888b9ea54262a168460004607629660917d6a447baa8d0b6ba98bbd240ac06947654290dbe142ab5ed8197c4241a785 0x4280a1d78f2a39a6a8b5fffc5abccf5bcb6e7cba543511ca08aa88a4c38eaa23250b549db872c89f2881ff183cb5606cf92b4b3c7655905913e5103c22507d4e3441d2c1e81314006dc0afd0a416799eb3e11cfc7083f9c8a6d2b483c0897a1085ff3e5441409a88890e4db7865b3f9f5353a0295e303162e702d5b8f0256f25 0x806a143d5884bfaad043ec98cde19ec61f355489521540304a844152582f2948a99aa9552aca0bae9a288e942544121e87650e9e9e4f8439c755119372e3b288c9134a16a93921e88a4492e63a0140f4a5d291ca007ee0701c026d29e044bccd5121359e2caa24aa8488a8a0a2a93ceb98e80503d288e942544121e8765001fa 0x558aac12288fc4a72874ec20db51054b15abd298a02f896b92441e0132143609483d4150a351014db512d100a1a6cfb4a7288de5528f0f1815152e5e931914b01caa7d2ac4da51fd43f53e907a84a4150b952a55524d04948378047a5155436082a211716ae4152948b56a423cc752cc79534948050194133714875e09a0a012 0x52c944d48c21857aad5256a5cf94011311f6a6b28d4b798d6a5aaa2e9ca22c82e50007f2948a7734a2bbe23285aa32a8e42d51194c0fe53b84d0b45009c0a52cd41323144948379bea45a8467e2ad6e5aa8661b044509542f53294e85070832896e4d67b29059600e02fa892a272d66858729d4d853dd4236988572a8aa2aab2 0x13904cb0504c5af129ca43796013909a84c436284ea1329359f8aa738b8a6da9bab5da0afc4254ab545451710d44bfb581a7882b5d253944d48c218946c5eab131105d7298ef099438754219570ab747f7d6c835dd6a9840067e28b3e302998ad120dfa80c7f24d4c653e9421f02d4f852d14320991aa702918b698a402c2042 0x10fc0d9100e8e9e0466f046485858a7fa90ae33389e800782b2e017285ea6ca856e4d7d0078547157ab727465c0de054a3e28ecbb9124096a83380cf4e0630b1642c74235f75c45a36a0c1601397659b2a052a9de5b2ad59faa8d2a38402a4812d40071f1519428f8708c809aa2e286db0adcde38819fcfd42ffe4807be0c160) (l 0x297cb60ad80d104043aeec8701207e2300b56c04f966d29c6be164c3b246a518955e3442b94662489201b01b5a780560e11d4920765125756106ee56fa2bf55d75f220154e212a402980c0bba1fdf1103a000f52b47d05ca3e29663aa900bb911e40f79bc0b172c088bc810a8248b250b14de23ab1e03aa0da9981e168074047 0xf7a8824f8c6a18a9eea16796cb4f021502b7f5d52c2051d143007887623058cfff4051afe0e0127d2d86951518bc3252e54422ba89ea372de631a858a14a92ca7d2843e8338845751b96f30b142952e54635b090f8e18a93ca1fa9667ba9f4a15f9b8a72a9f6a5ba8c41338d48f5b4d4e741d4cb52c86648286469508905b26b 0xd400126a3b2838e17a9faa6601c0c66e29caa71a91eb69aa1e282a3282bf13d7bae0c160ecb04044aeec870121121ffe3f00a535d489512d400126a3b2838e2aad908cc038a69b52c75d183cbd1682b82015546624085ff04145040fa9aea8b03058c8b557e5c10204a42bd8a808f15575e006c4469f8541d867386fb0d9b105 0x6cad9287bfb803ef92ea172a4630b8880a9ba1fdf1d0b61fa1c80bd48572e5451708d442538158e05004082285ea220cb534d4815185452037840a119dca296a9a8c5e69288cac20fd5541cc304814a35a8840b53954915b4cde539d492528905d221605a9b0a16292aa41800085642cec5485048dc83f0134e00a535d489512 0x5789f00a845a805064a4785ea4aa8b0b451b2a90a3e00002a116ae2f8a3f682b3d59c8df5ba1fdf46d6b593cf4007424483af215414062a7faa9cf2b17bd0e53304036a0b8a0a0c15798c7010208a62f844a2207650c01e21d88c1633ffc2e516010ab8819fcd95b803ef92ea6afd9aacc565a215442c0c5a399201efb290dbe 0xfdf3814a245a8240e536d466134a0a28a482851d540215067526542753755fd72e5526428a339520440a0b2ad3270c15ca004675495011e9227f7f027e28cee59932a4b02c73918162819aa9812fc8578201f0925235403548d2a8aae79c0a4828065da9448b504b8be4a2985f36925554244414094dd52f16f30d56a32ad466 0x2a25e598ac2d9483507d5023587c036f85ea4e2960a74a0d3c3e106a2b1436aa680670440ccc7018a90afbd1b7f1d16a4125a70e2920c16d441a7a50956511bc4e58ab357c38d9a9f19669fc10de04b02753cd443140873859e33a906a18a8acc718109d43e16aa17aab41983a3743a8e92219fc9a52bd5275073828b69a0d3d 0xca95216d4500d2afeba7cf95014088003c5f50eb34870b520bf525815287c34c0ff2b904039d861eb56fd6ad286beb57966712858e0928246c50c97aa612494032594e30900fd2954902a188b012e5526428a338222a41e8a2820c15284ab288de19aa4a808f8ab357e32cd3fc09f8a33bc102581f01f56b02c02f50ed0cfe4e) (l 0xc14ae41025828069527149e52d54cf5b5d0d2a670f451995212a12c0f94c06956602a27f7d5a40c0c5428544bc3752fd40ff0510d2a1d62dab301513fbe08231fe0607485ff568811ac1fca18a876867f2794b250a1465539145d512d52c495a14d1c0b79d062806950c149c52d54cf5198960ce435dac92c0b6a3312042ff82 0x94ca62a9cea452a8406fee2524349c4a494a0a897a34069256143d7b6d2b2a3cb89695df8384524b95d5999eada9ece6238dea73a914aa101bf4ad0aa853496a2b8281c6fb691c0aada97ee3a2de63aadb28c8f0bd49ad005830222894a34a938a4ea93ca15607bc245d54b10caa45a9c8a732896b6b034fb610a68e05bce830 0x3cd4345e69a43fc2328d51bf0dd4f258e030fa2e8340703410603951114a2542d5065083c55496a2b8282e0498ab7d1a091f5cd221f719c6f54c522abc411ab6f24b95268dba5eb92441e011795164e505249820e04d6802ba01e9edd400fc183594a550c1225e1c2db887d71215025ccb1d16f31d54564aa79dea832a80ee13 0x8266843529543048978980f84cadc496a73cd4420320401f2bec3314d02150955135d875a99fe6803e076afb09950854f351300804350f9622c89500b1855131e5f82c8e024a08292ca6eab89e8dba0cae2b86eb999aca2ca8c813008132467f9baa50287aa13a8c816564813409143a5de0362b8de36aa95a660a28deb70a42 0x657061a40ed780254ea62dc68d0f1b949354151c76e7c6bf0f148957d864a840aaa788587ca41a261ded4d5337c847315cdd5199c6a02ea9aa3ffcd27004a9c0452094a2cd202ea3aa379576132a360d8fa801d6cf073cd410098317c83225468268866f32542250355094a8b91ca352ba58f4a180500eca392d205784161306 0x8bd364b53dca908f06d191e1e6d54f0981102e0d0c686337c2359347d0362a75ee5a0ffbe09a634195cc607c0313743ffd04009e099000ed492500c3c5438691980c68d222545f51e14ae7345a3e48046400574fef994a89283de092820a4b28deaaa2d4cb2bc188202afb91434e412ae684ab7469035293406962e705141550 0x608acfc2356ea5c566faa2c0a542605cc2b1f0427a2647a8eea0ea2954a0519bd065579c8950514605a8c131b549252514965ba52a4b16380aa62a87bb5495c471cd55e0d6b74252b4cd66c323e8c04be680265ce82e7e635b886a99652aa68954f7d810ae262639c112a2fadccb7e0f0a670ae0d8a4d0245719d4ac6f5a6b6 0x545142209108a6921104a16a012a9422e30231d0120d6ac2805ba07c1b149a7461e28228ee5295506544c6f5bbd191f51d45ab6e211a836a91eae2f87c86df0ff6a8f8ac954f2695c67840d17876a0f10e04c0dd4895bb90c3e50a8ae81efbb544ee93a839c1650fb6a4f8d2b762507c1152354a2e5411cbad104a04a0401f29) (l 0xa570525d3070adea8c342828ec1495ead4a068a2c2183ef44280e855a7ef34db78861914806e2c29f8a4b03e12ca652868a5728a0d889521c14a6001e28ae98459505f2b84b10b5bc9225e19149fceb5782cb50100500a0aa832d4482311994554372928a75a9daa202a048425bc515cde02807154dd152a55ade09f3f3054d9 0x7f23fbc76510eb37ea38d42e0b28505000640fb51c95980a89fdf33170c41de88296ca072df8860f0dd6fb418afd484fc335778000cd502058af643aefa57ca3b54ce0a28e452d54021e80cd5de000219cce04cbe1444103f7e0a0a5aa99c0a17ba141cff51c96221c2a1305053d01400016aa1a283eafef8a2b7b23abf780d0 0xd543e03ea099d6a4ca90ce57092d3875abd0752894f04aefe0295e5367c195a8081a8448c504866d25924c25384fef9300b5230b092b857a87e912f26057a854209410548d2b9ee2f83aa39a30a1a0495211e3345150a513fc1e50d143e1d4a0fa82650a830b50102522d4220900930b6120bc780284dc40da1ff7fa8b3d375 0xa4f3ae6037e08960525dd742b6a1e7890afb096535d78c0a3e007ca61da9ca8eaf0b541a52354b052fd6d3308070347fac091ccacc0cf5c3107787e82bf0e941c53a541152e57ea427e9b2439d39473aefc338d00025c29a0b490dd4cd502072286ea582a728ce3400980104d5a48a01ad4d7439efc7f5c0201bb249e500d0b5 0x9f72654081a8a6aaa44123107df4354370380e2d22ad0d9e542810b0045de099a6a6a2e64122108a2442013e54120128d40274a8909acf1d56a87f816938458549f7f8c935339408124a5f15b50adce951d57064d67e0a8d2564a991199ee7728b9e01ba768d208e95e559dc25548874a8909acf1d56a87f84e945400872aac2 0xca91a99ea6d29aca6ca886a6c28fea20aa26a6baaa49221dc8baa3e28caa74ac14d8824fb64081b2a0fb80aa150c351f94f2a144ec6621fae6c46ff08483fe0e9c4708d06500fe632f9aaa6baa08a4a28e4229907021a553d2350a80961f2ec83b519408942150d51ade0e094152a13aee088d50169080a50a84432aa7804d2c 0x566d2ac52a736546241079cdb53614dc52615255345529500964a3c95cf25892906f2714d1525d4d054a1452b182985a22d43442308551650043c5d601478504f10466401c58624048054521f6814ab85243d4855c2534c24547252714080d0a65067544b17fd2652509920dc22f34138a65067549941c210a00110525064792 0x20226c43da42a216c60f20546b710d50a509d4632b94325968aa88ab882521cda5553ed2226b87a443c3150c14d261c89e5328942838109904854124a081510d44554556a3590b150a504c1c15ca9f2553d3d434aa709fdf0ce4510522b127f0d4b33a10b198a2f6911355b1453f193ca040d2c6cfc3103fe89a107687ba21e5) (l 0xd8b0c5250b1d661549654c748d40027e8d7f22161e624a2171814c5534144451610c1e17a904a75ae8d075308e44971592a9e842932a692f458243a8b2846044001d088d541d428644e35a890531140406653b15220ffa3c906f18a81e11a14b1d640036102a3d28ae9fdf38552a5a8d6722882915893e162a10b19824fe4193 0xebf930a2582e932064a8c8a4428e5920a322abc7e5f164462e2a8c7fc51054575c435678322a9472b501205925951dc1c3441bd4d452dd52c5a88e1f88600c14761e582d2032543942f50001a2967960d6a15ac664d29a6a95a8441214a9a482c918547d52094361a0b89a8388a222142a04099e69818548d523948254254d05 0xd259e0e063da98c24f120082f520551818cb09681a902a640425147d1a5541c655209436168aa6785a8225b4f2c16d20fe698b9d3e435fa6a9b6f0c96338781c2850690442866b177918a110e54d228f86eb8ba86bd424bbab7fe32aa82886f12d76c0cbe22a183c4052b14e2aa7970a212f8b628dae618a4624f2a56a6baa5 0x7c792808655679e9808572930a7e28e0b8ea260180b75473fe217a910a4c05d47da95aa0009b532971c46aa868b8da7e9d0c3fbe32ab3c0c9424212a6938c5de3b01368a04c8ff4fc5a20d6a17a864b81f06a2290e1904cd271408a2f8d22cfc6c5c652eaa967a5aa5a29301751f6a56a80043046ac3c6984da8fc1710647055 0x143825ab90a1e9cd951dd43800433031c7a50e06432041a05f5507c89531176e2a9f8fa195c65531d51d530d1304802af932150451614ab5788fc26d41c34c10961e11aa2e22950a1e012414c2d5e130a652824000381ad6023441c14980ba8fb52b549b50003f3d2d76521bcfb510d516194a090000e06b520fd0c048425465 0x333114f3500841e09f6b84a451201a8648a504984a6d29fcb92a57bfd24daa0e8306cc02b215444511543550d80e1445990d55a2648973535fd445b117d4c55af8d17a22b511105531c0a441be468897db8aa788fb11b7530b754094305c89387f298dae39942a972807dac22a13ca6602103804a110a506c1888bb5c94d4f21 0xaa0010fd55e572c595ab4b5d145971d165496bf4ed652b28402fa85aa4e246ea620cb29ae85cd43cf04b042bf5e549e75cd3d469370380e2da6fdf4291295ca77294aa99508dae3728d01150c1ea0a21bcc7511d4b355484642032bc40253222013482da6fdea6206b8994f27436f960b9320c5438170a0140b89e5128f2a1c0 0xe45e49d287051d208a88aa6aa3a29aea4c28052a544947207a966d3592e83b2938a130584307804ce510d6c23928c04de28c867f341510504dd2190e55821145141201812a092f5408500804f444469047a852a5d03c524d7440583788c03f5cb50cfe84acf067fc40550c5ce490e94fe5515435ea125f95bff14976e057e9d2))
(n (l 0x2f24f94d07981e5d08545d478536d44adb1c54b0c893b2e83da942a1314a42934d49c5760a3a52522aa9ca8f0a6da925b676386f2bf04b9505f1614de57e01414a1ffe11a48b71541d165f0b261cc2512080ce97aef441be4228f9e5b7f2c826b29c4de602390a0c702390c64b051b953b514de54843b2886a05a0f543259888 0x372e88090248a952a44aa83880a2328baa9628e64a0f368a1aa852a12bbd106f289c4620378505297163811e60a00574285422882984a05a28572f4147c1c5210900006bb8042ed47a288a3aa9000d085aa10aa1a897bf80972936a96292838984d2a87938a2ea9e686aa14a84a9743094a15dd81202c1bc4603928e2b9720d0 0x5aa581b566295c6c54c4dcf9a4a37a880a50a86830ad7e4ca01fc9350e06837a20df972c311219c6b58b036f964aa6a458d010f51f01305752b146f583811234bd4c46a7a969b9724095288ca91286824b4e1c62163886a4e2936a98ad46b2517f5c12562890441070c258000107a288a400480042b14cf724960e0448d2f52d 0xd552562ac62e28b0b4b078541d516523150d500a2aa6d285498ff08c565cd534c2b542c6ec4485122dc731cd4755515259e130de5133671349861f77e7c9c5cd15f0ccd443e160ad55190cfe8b2a14a1333241478baa6b2890a5138bfbe3daa10a313cc840cf8b016784c34d44852693f0190462c70187cde54e94381a01904 0xaa1a9b8a910594f211a0e84e28130dcc28d7421022494a9549146d51c554941c1095760472934a36a9a01906eaa2ea9e2d840874154cac60750152a52755285381712719ca2702013482aa59b8e662201f3001340191795d83fbd3044628d8a14352cfe7cb88aa9e6227ffa2ea6d2a48a15263fc9c50d0a7241bcd354f553e55 0x2596ea0f4e4f2a36a70aa88a84aa5ca50a9b2aa944832b91dcea47853414b250b03bae72884f000120b250b03ba8688702f2a04185321c1223aa28bb1349e6a28b02629e8ba18aa3e0fb505d532a7a1f08b0fa544945a59599c2d98af0a45cdd1baa27a54b0d83da8f4a3ea8fcb9b242d4024f2a32a94a8b6a8829c2a812a06 0xf00009950a9b40a653214fe54c94cb540b45ee2fbfae5e2982bbe0c2cb45348630800581e550e4dfba08a81611e9013d1701183faa3aa402e7485c4822fb8008d30b5524984a3d14b51f14800688282faaa0e89292844541c754a2406f1354a851f94d28df904a40aec542e13a1eab1388c42070c9c0a0d2d853359e0dcce087 0x54765788aef98fe000c804695a944a1a0da542954452ca7e8d7f54b1fd44fd986834755705e8f404b33a22a276d275cfd36ae32289bb7c9cd352896c073008ed03214128eaa22a13064513d53258282fa900cf904c92241d7984a3d3cac5ef52d494222b9ea35bc84320abd7904e8ea82798044b019e20082433b45aa838e113) (l 0x1e95a60f6a69a96aa33b894a8ba992a0003546b7890ab1984a5ea8e5ef82d547a5289286983d11252d951e5143654aa841c73180621394d2237e61aa98aa1a4b3c2c0faa40063d20410a08904b506d56291b4aa6c2433a948821a052a2a9c2a25a836b6948841ea5362314cd0573c9388074141c072527d4ae5e4c46150a0136 0x28ea6809450e03aa94aa6eaec74281bc8056b753920deb1a8841e5629b8afe07951c8602d96fc52c44948c46a7805a1aba12017c4a550817e4805054d14344580b3c7c5391562d9651b5ef2815480467f07559209eca74a0158dd2322968a712d2c20151821ea8f28bcb01a2aa73aa10be96c92906ea822510007a224a8f2e3c 0x44c554a38e8caa24a39894a28280453947a52001a15289543d437940b05c574b1492d3872f15324d184686cf570a304c51cbf4311464000a602c581b7c9450b3c8e6b8139430094a1a14750e04eac70187cd00eaa52a9baaa1d48051cf4654dc51e543255a9342554645302684aa988a28ec4af2755dc18ff59141cc05141434 0x4120f784be5e3ab9e3d25249009000a1602012f542a0902d94903f856fc6a54e14b241505c2213a884b24163dc929f29449263b972e01d0f045956494472643a37f011cc93a2267940351c859e2878dca190892808d5b2094715e2114615d20950825225048a5b65d402a6a458d0026164020f8271501545d55c5f8d0d060185 0x116a290d015ac6432427a2028904d950ad4026bf9a1e1502b5188055ef800a1a8c4d6f1080550431008aeb090c9a4b3156d 0 0 0) z z z z z z)
z
z
z
z
z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 31 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 29 31 (BR.at allData 11 890) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 13 60 (BR.at allData 24 496) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 73 (BR.at allData 36 436) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 64 137 (BR.at allData 40 710) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 64 201 (BR.at allData 41 678) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 64 265 (BR.at allData 42 722) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7_ok : checkRange allData 32 329 (BR.at allData 43 556) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8_ok : checkRange allData 11 361 (BR.at allData 55 769) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9_ok : checkRange allData 19 372 (BR.at allData 69 363) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c10_ok : checkRange allData 16 391 (BR.at allData 83 539) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c11_ok : checkRange allData 11 407 (BR.at allData 97 9) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c12_ok : checkRange allData 32 418 (BR.at allData 111 920) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c13_ok : checkRange allData 38 450 (BR.at allData 126 295) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 31 0 0 0 h c0_ok
  have h := step 29 31 11 890 h c1_ok
  have h := step 13 60 24 496 h c2_ok
  have h := step 64 73 36 436 h c3_ok
  have h := step 64 137 40 710 h c4_ok
  have h := step 64 201 41 678 h c5_ok
  have h := step 64 265 42 722 h c6_ok
  have h := step 32 329 43 556 h c7_ok
  have h := step 11 361 55 769 h c8_ok
  have h := step 19 372 69 363 h c9_ok
  have h := step 16 391 83 539 h c10_ok
  have h := step 11 407 97 9 h c11_ok
  have h := step 32 418 111 920 h c12_ok
  have h := step 38 450 126 295 h c13_ok
  have hlast := h 487 (by omega)
  have hzero : multiLits.get 9 487 = 0 := by decide +kernel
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

end OMA.E107H1R1H2R1H1

open OMA.E107H1R1H2R1H1 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1]
  intro g hp hno5 _ hno6 hcent hflank hsp1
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
  have hanc : Anchors g := ⟨hcent.1, hcent.2, hflank.1, hflank.2.1, hflank.2.2.1, hflank.2.2.2, hsp1.1, hsp1.2⟩
  exact core_false hp hm5 hm6 hj44 hj53 hanc

