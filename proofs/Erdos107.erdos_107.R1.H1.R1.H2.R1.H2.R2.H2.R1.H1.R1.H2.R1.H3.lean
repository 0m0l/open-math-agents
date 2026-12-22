import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step h1h2_r1h3.
-/

namespace OMA.E107H1R1H2R1H3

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
  g 6 7 8 = false ∧ g 7 8 9 = false ∧ g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = false ∧ g 5 6 8 = false ∧ g 7 9 10 = true ∧ g 8 10 11 = true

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
(n (l 0x16b7bc1235ef00497be5dc9ab00497354b6a788654920019def63eb3793a594885948d059abde63ab2f69ecabd005737aafcbde4ed692059adef86548d801259a86549189acdef8a54d193a597800577bc56cdef4ee691c9abdef8ea51a14b5a78819448d4a5978 0x573bc0acdef16af7be4c569a81944901235de529a5e20a912586949a401359aa3e6f7a9fabdea3e737859acde82544900259de04966b459cdefa7aaf361a92688aa4d180125ce67b36ac5acdef6bf36f9afcebd531a9ee19523452965a015cdefa7f2b7805cdef 0x97b26b619534800567355c9a8b4a4d91e5f98de00496b58fadce02af7be19523882849658e9dbc52d65e001259f4ad60dc01259c004d67c0159ad06737bc01adefa7eb3798eadbc825448c1269ad63ebb364c578b4ed691e3a546900977bc01235a00496b21a9235 0x8aa4da14c597b4ee6918012359026b3799fdeab008e6b25f9cde97662f001235c5b26a2e09213504a737a8e9bcd00566b0019acd04d77be5f9ade00496763c5469a7fab341235ae4ae68de4c578a004a6b40159de52da5e29fdace0048d7e2953484ad691c01235e 0x8f2562a5ed9ab016b3796d8abc9355a6815acde00497780259ac4ada4e25ea9bd06b37bd3a6978166b3bc0125cf9395a764c569b048d67001acde00967352b9a47004d6713b5a78531a5ec0125ae8aa51e21a5246056b7bc01cdef97a62b4129def5b6722d4c5a7b 0x49a6f0129ade97eb37a5ecabda3e6b7a3a947867f3af456bdef026b7bd8fbcde8aa4de13c6a4b4ee695812359a53165e029acde048d67812359f049a6b13b68474a965213a59460048d740129ac048d2261a92468aa51a001259e86948d81235ce00496bd3b5847 0x8b64da23d569c4eda5225f98ac0a6b7bd2a6948825449a09512893d5a694d6a7b87249aa5e9abd4ad69e12b9a569395a6a5e9acd066b3794c6a7893967340129de82448d419adef004977c05abde0049224015aef8b251aa3c546a004d6761953460056b781235ad 0x535aa2d7d9c8b53565ec059def576722a2a536986948d23c548a004d67812adef0e6b7be2c54698f1526859abef5ba762d6d9a8b86a49616e8abd53565e21c928a63a6b362c5369016737a1a536986a48d812359d465189e1c526904966be2c549a004e6b25fcade) (l 0x829449009abde004a7be2c958a63f3af65f9ace4ee695d4b5a6886e89a4259ade0048e6a3c946a81944d23c54794e9651c23468915a73781235af87248d41239ad97fab361a94684ada520129acd5766a2e5fabde8f15a693b594897e6b340129cd09677bc012cde 0x4ada11c1abdef008e6bd2b6a4700ab7be0ba12586a4da219234663f36f94d5c7852e69e12b6a388f1522e4f59de9355a709abcde00673781235df97a63363c578a82444d5294638006af793c5a4b976a6f00135ac535a5ee3e569d63f7af25f98ad67f36f859bdef 0x8e6b402359d0491a680259df83284965fdace4e9a52025cdef9355e2a3c547b53566296eadbc93d73792d683b4f1652e2a5469096b3794c5a7897fa6b54b5a69004a6ba5e96bd53169a001245900566b8025cde8f251a01235cf82848e42359ad86a48e0019ade 0x82944993b9a48829448d8e9dac00b37be5fcbde5b6b22c025cdf531aa2e4e569ca7f2f794c598a8f551a53c497b8f15a6d4d6a7853169ac0259ef8a94d180129ce04a6bbe4e5acd9ba5f34568cde5b229ee3e59cd9b25e2e8e9acd08d16240139de004e6b60a9158 0x4ab793d6a4b0a737bd4d698b97fa7353d697b0d737bc09cdef4f1a9ee4f5ade0166b352c5a4797e62b95d9c8b4f1a52d4c596a4e965a12b5a486366af12c683b9395b362c548a8b151aa0a513697aaf34015acd04eb7bc12369a4b5a0f019abde048d73423469a 0x8aa4d156c9a7b531a1ec359ade004e6ba3d546a8714daa1c5369162b37a4d568a9315a2a5c968b0048de41235ac048dab13b6a78049a7361c529a009673a1ba25987689654d5a680aaf7bc3abdef4ad651c0135cd008e7368f9ace8f651a13b6a484f5a1311a5937 0x4f569a119264782884d403adef97ea7796fdebc82a44d40123898f255ad2a59785beb3780129cf4ed691802359c9765af14d596b53571a14d687c53165ae2c9468006737e5e98bd0a6af78019cef00ab3780239ae824c49402359a97aa734059ade00966ba2a9568 0x4a9651d6eacbd531a62d7e9acd63eb6f01569ae08d5a262c578a87149e401245e8e551a23954780967378239cde00d737919362782544da1ba2355be6b7a0a12350e737bc0159ce00567bd6d9abca3e6f392a693886a49201269de87289652b564757669ac129adf) (l 0x4b22d1c125cde97a9af41269ce87149aa1d526a4b1a92e5ed9ac4b169e21a23594ada51d8f9cde828c49401239d00966f12d5a788f15e2d2c398a4f5a12d4d6a7c4b169225ec9ab4a964e25fe6cd535b22d4e9d8b4a96518025aef4ed651c059cef93d5b3a3c546b 0x831448d2b4a3753169a54d5a7893566b14d5a7b4a964dc239ade8f95a68159ade4b1a4e05abcde4ae69192c58378b151e517562345d5890159cde9b25e280239de00a737823459e9725a2839acde82e84a60a31590d66b360ba1594eda91c159def04977bd2b5938 0x4b5a9221a23694ed65e02acdef004ab343acdef63eb6fa5fc9ad004e734258acd4f67158239def00f37be5d97bc8fd67794d697853229ed2a397897662b00129df8b726ae2c569b8b151e97d9c8a8b551e65fc7de5bab62c59acdf5ba72364d578b9395ab64f56cd 0x4d6f00135df004e73d3d5c484a8d920139ade46d60912c697b04f37bd2b384786a4d213d694c048e7393b9a78048e7be1c52494b5a4e21a5469535a5f14d597c4ada0dd2d8b474ad611c125aef005673d2b6a4883049641259cf87649aa1da26804a6b3c12acde 0x5bebb356eac7d97a5a312b5a4604a73be5e98ac8a54d1c3569ae048e6b93c5a4786948e53c9a4786e896067bcde08eb3794c597a5ae69e23d547949d58d22c5379055a2b0345cde0d67378139cde8b24da22a534782944a61a236800a6b780135ce004e7bd041223 0x63ebaf58e9cad5bf3af401239f8f655ae3d958a4f565ed3c684b5fa762d3a6947a7faaf63e5acd8b7162a2d958a004b7bc12cdef97f26f92d5c465bb362c35acde4f5a9ed2846374b525ed3a49788fd73793b4a785ba75e24d56ac535662e4c568b8b54da5091247 0x8b2962e1ba2398f55e293d698b53669ed1a592797f67392a46380566b352b9a3887549a61ba246871491a1da28b8764a2c1258ac8728a2c56bcde4b1a12c1269af87289a61d529a8ae8d195c9a6b63eb2f53b694708eb7bd1923478b14e693d5a7b0d6b7be5fc9de 0x4b1a52d3b5a6819e33781259ae41448d15b9a689725aae6c97ab41d58482568ac8a551e22953788a4d1a23c947b8f251e0239acd0048da40135cf4b119ee3d546c46d68de0a51468f151e8135cde4f169e23a546804e77bd3c5a7b8694d180359ad4f269ee1c5234) (l 0x8b54d262c53464e919e24e5abd4b125ed4d5c6a9355a6e3d549a4a925e14d9c8b531662c235defa7f6afa4f569c5ba76324f59ac8314490059cdf4f1a5ee9fabcd8708da96eac8d066b37e0a912800d677a2c936a97a6af15e9a8d5ba71f55d9cab00d66b20a2359 0x966b60c129a049a7bc015cdf4f169a13d5a788648d1c259acf8b6962d1b59375316de21a24698b15a6a3f569a8fd6b78025cef8f651a93d694b8f662f23d958b8fa62f401239c0048e7a3d569b8fd673a3e569c82a448d6fadce83244957e9dab5ff36fa2c5349 0x15ab37a1952680048d141234598f55a2a3c956a0d1a27a192468051a2765dc68a15a6af0259bde00aaf780129af4b5a92e0c5136004d2240139df4f26d1d3d5c4753269ec0159af87288e40159bc46964d812369c63eb2fa1c546a0491ab10912379355ef22c538b 0xa6af3a8f9bcd26af37e2e958a8ae55a25ec68a8aa4d2209134508d167d2a5936048e7796d9a7c00eb3781234794f1a1ed2c693b825449d4c69785b269e00345ef08d16ba2ba568095a6ba19234508da6ba1a95680491a260a95684b125e812345e8b15e261c5379 0x8748daa1c235997f5afa2d547a5f672ae2d569c4b56d1a5fc6de8b551b22c546b00496f209514693966b24f59ae5ba6a353c4a7b9395ef66da78c4f5a5f24e59ad4f5a9f24f59ce4a924dc235ade00492716d9a8c93d66b4059acf9355a324f59cd0049a68012469 0x5356a2e2a346946498de3a5478096b7bd4d6b8c5b672282469ac97b1e362e956da3e6b356fcdbea7f2af80123ac8f2562d2835464f5a11e3d56ac4b571e22d54698b55ab22d578a8f95ab23e56ad4b169ee2d946a535aaf12d5a478688d194e6abd4b571222c9345 0x86949265fd9ac08d16b25fa9ce4ad68e015abde00566f54d587b4b268dd2c8b3787249a21d527987689a55d9a8c8770a6a5ea9bc009673c019adf8b291ec125ade4b16520025acd055af78126ade08d1a7412abde4b5a1325fe9ac8f951b65fe6bc08d66b0359acf 0x8f726ac23459c095a2f22d539a08d66b8239aef4f56d1e3d547c00eaf798f9ebc4b5a52d2d697b868c9a53d5c468f552283468ac8f552712d694c4f16d213c5a480056b7d3d9a7b8f2962e0ba2390966b353d5c688714d1a2ca38b87288d53b697887148d92d693b) (l 0x15a6ba2ba3698a551a0569ade82e95a24e57895b26de01abcde82a49623ca568864c9a23ba4680eaf3795c9a689ba6f3619324502af3793c467b8a559e012689c04917bd2c467957f79a001345e8f95b363956788b551aa053124004962434789e8248d140568ac 0x4ad64dd4d5a6b9769af26db78c97a5e352b8a47004b3be3a96780a6b3be2c937b066b3bc09acef53161ee1c928b4ad68d22c956b53565e8029abc57a722d6e9cbd5ba31f65f98ce57671a16d9c7b08de2726dc7898f255a22935688a8d5a12c69484f1651c125689 0x9b69e2d4e8abd4b5711e5f96de63e7b365e97bd8244d20129cdf8b266ae5fe6bd576f1a16fdeab9395a30059aef00d6bbd4c5a8b8f152ae3c549b4b129ed4d5c8a539662a4f569e53571ea0c9568424d04a0a514900d6af12d4a7b4a518de4f569d0166b7e4f5789 0x16af3be0a215997e9b793b5a698b691a42469ad831449919263497e9f7a3d569a4b569213d5a4b15e2b393d564c8ba62b425abcd4f22d1e2c95684f62d1e2e956c8f295ae2c938a97b26f65cb9ab8b14da92d9a479ba5e356d9cab8ee51e0039abc162b7be1c2345 0x4a2b360c119a5766de01258ad04a2b7a2ba468091e270125cef97b1ef55e9b784b5a12e1ca2684b5a5212b697887255a15e9d7887709662d549a42448d21ba26804967be2964780d66b38259ace4ada9e0359aef0966bbe3ca47b5fe6b7a2a534946490de5fa69a 0x566bbd3d5c7b4f2692d3d9c8b97eaf34159acf53671ec1246ae9395e752d793b9395a365fe9ab63ebaf25fd9ae97b5a292c6a3b9719a692b4a388b68d141469ac051a6bd4d6c784286490019acf0562b352c793b0491abc1246ad0491a721dc25857a76321d928a 0x870d1a60c31594a919e13d5a4787549261d549b8714ded1a46274f5b11d09132483145192c794b8f55e725ca78b53a6a354d9a7c048daba9fdabc4f62d5d3b8a5663a72f63da58b005677d3d498b86148d23c957b872562a1d539a008dab61d534904e6b353d4c8a 0x8d173919237808e6af23a95684f519f12c9a568b95a7606523482884a62e546946495183469de63e76b02369df08da274013abc82944e63d547a5ba76f03568de8f952758f9ebd5be7b34235cde4f56d1a3dc469464d8900139af4f26919193647464d09d2c9a4b) (l 0x4ad68dd3c697881484d21923688254d1a4d58bc15e2b782abcde8ee95a013468900d66b823459a0d5a2796fcdab4f125ea0951348b9673425689c4b0da2a2c53899b71e2e4c578997f9aac2359de9771a2e5d968b4a4d5e01235894148c50039cde8b255aa295368 0x9ba5ef56dac7b4b5a8ee5e968d53165a12c58474b62cdd2c5a468ba62f51b28360095a24129abc5b629ed9fceab00d6738019aef57671aa5e96ac4b560de5c97ab8b295a105132404d5a2629367800d5a253c584715e337825689e4f129e2195237048d1a64e58bd 0x8b14ead1a26378b152ae2c547b97f9a794c698a0049a762e546d53a7234059ace015af780569de8b54d713d6c7b8294d192b4a78535722d3b58464b5322a3d546b4b1262801246a015a6f40568cd9765a316d8c7b42049141245890a6af3c09abcf97e6af16dab78 0x8b54de62d536a8b15e2d2a69784a8e51d7eac8d4f6ad202369bc53629f12b3a474f165aa3f56cd0e6af792d5a4b83084a69febcd97e63362d958b8b662f00129bc0a6b37c2359ef095a73429abef8bb66ad3d5c7a83084d62b54694f165162d547c576f1e20c5129 0x8f56af11b29378b55a695dac68095a6f52d5b484248c517facde5fa76f23c568a5fa72352b8a568f662b22d938a8fa62b61c24694ace95a3e98ac8e611a16e8acd46ca11a0a92388fa562a3f59cd830c4960935688fd5a712d5a7b15a2fbe5fc9ab63eaf792d398a 0x49b37c1479cd15e37bc03459c051a2b15e9d8a5faf2361ca26b049aaf21c926b8b1922a1d529b8b1522d2d68478f95a341469ce8f566b0159ace63e72f96facbe8b711a52d6a788fd66b12d5a688b68da53d59788b291a0239acf8294919092413535b26e2d549b 0x82849a6afdbde87289192c9a3b0091ab41469ad87551a814689f876562a5ed8ac0562f341269cf87551e51a5947828491812469da3aaf35092437091e2f14d59688b691a00258ad04963355e9d8b8770a292d6c4887289612b58464b6ace21c52ab57671ae1d526c 0x4244de14e9d8c8f655ed1b58368764da93d6c784244d1d0913278755a711a59344f26d5819abce4248d1e3e98bc048e7341239cf4f1a62d2d693c4b668ed1b9a24009173c678bde16337be1c54694b5ace0146abc00d17794d59bc5356de14b5968051a6f21ca468) (l 0xabfb37a3d578c0d1a7343569cd0d1a2b61a25694b1a1ed3d5c784f56919183526469649012689d4b1a9ed1a59265fa72f412349a46d249c1369bc424508e0c51494f11a2e3b547886a4d1a1a53494b6692c13acde8a8d1a13c5b4797a6f341349de4f5a9e21ca38b 0x966b7c239adf4f569323e59bd0d6af7a5fe7cd5fab2f51a3627008d7343469ac8ed51a60c5139008e6f25cb78b4f529ed1b39270d1a6b423abcd82e84d53d9b465be77396e8dbc0d66b7d2d467b0e6b3bc3568ce8fa51a80139ce870c9a93c9a5683284d60ca139 0x97b5a2c3568bc055a2f012345d864d1a2192478008d739075623008f37a3c59ab0d5a2b25ed6bc4ad6518256bde08eaf7a2ca369004ab7c2346ae0048da92c5b484f269213d9a4b4b6715a0ca1299ba5e322dc59a8fd66ba2e568d00e6b792935468bb66b22da38b 0x15a2f342345de97a9a6a0ba259049a6ba5c978b8a8d1643459ae009167802458982a49a25e96894b0e5e94f5e9c531a5e86789cf9315a263c5789055a27001245c091a2719fcdab9771a694f5e6c4f119e52d798b15aaf7a1c528a45d58d10756139771e2c02345e 0x4ad68d823689f8b2562c258adf8aa4d625ec68d04a6b38029ace4b628dd5d9c780d5a27023469e8b952265c978a8f655a8568ade9ba9f362934785fa6af12c397841d58913c59484f165e02347890d5ab78156cde5bf35e012345a81448d012368986e95a22ba569 0x82a44920c55680049ab12d4c7a4b4f26a3d549b5b6b26d3b467853569a52b58365b66e324d568b015a73405689cabfaf356e8a7d5ae29e12b8a37049167c12459e5baadf4259abc095aaf02569ac56e69e25e96ad9765a2a5d978b5baf1f50a192597a62f22e946a 0x95ab38012cdf87491a61d235982495a11a29375bef3792a69475ff3af57e9cad8b952753d497b8b552725dc7ab4b56d1c568cdf46898e13d467b08d73be4e568a4b129e0059bde015a6f10a341200492685abcdf4ed69263e546c5b671ea4f5ace4b12a2c568bce 0x4b4f1e93c794b8b55e711a26488b95ab5075614536ade11a264782548da2c96ab4e9e5213d794b8b95e752c3a8b8fd5b3a3c57ab4b0e9ee3f569e15eaf7a3d94784b5691a2a546800a77bc2569cf095b37a1d29ab4b1692c23689e8b655ad5ecd6815a33bc2346ac) (l 0x5ba29ee2dc36997f26b93d694819e2b3c0135ad00d1a262d956c8fe62b63d9abc8b70e2a2dc56a4ee291a0c91234b4f15a3f9cde8fe62b23f98ae8fa55a80145894b0e95a3e9acd8f651ee2a53688308d660921234a0d15a3d57ac4f165ea5fd6ac4b561ed2d3c8a 0x8fd52260a223900a6b3e0921364b571a12c59684f6711e0a214583149193c9b488b54e6e0a52368b55a6e2d578b8b56af12935470d66f362ba3454b56de02469af9769ef12d3a7b4ad65e25fd7ce5feb73a5ed7bc5fa76325ed78c8648d222c534a8f966b42468ac 0x962b82469bc049b3bc156ade42848d14c69ababb6f352b9a4887649ac1268ad04d167e1c529b4b66ce15c9b785766da12d6b48049b3792c6b48049ab355e9d68049a2b92c68478ae8de012acdf87695ac12abcd095e2f25fe68b4b519f12b9a364b4e95a3f9ade 0x8724a680245df4b168e001acdf87151ad6ebc8d051a2b412469e4b5a8e20ca25846d691d2c9b380566f362c638b8328565051224877166a1d929a46e69592b6a3783246694d6b788b14e2a1dc26a049a77d4d6c9a04926b60ba25887152694d596a5bef1f58f9abc 0x86888e41569cd4f6719e3d967c8f659ed3d9c8a87148e41238ac048e27c1239df4f2699c12369d0566b7e152234055a3381238ad051a7792d593b97aa2f61ca368055a6f66ca78963e6af54d8abc4b164ee9fabce19e2b785689ef9395ab24d579c97f6af25fd9de 0x8714e693c4a8b0056b3e4f56ad00d67bd4e59bd82455a13d584704e6bbd3c9b574f6691d0913688f55ef13d594b8f295ee1a35694b0d92e1d536c00562b20c12358f7166a3dc56a04da2b51a693886a4de0123abc048dab64f56ae0066b393d9a8c4248de01239ac 0x8e555a23da56c004eb7a3da468868c9643468cd091e2b13d4a78854c8d03569cf00d673e293458004f37e3dc58a468d8a0346acd535a6294e9dac874c9a8013def00e6b363d956c63e76f801469c4f16de23d548b8754e6e1c549b93966f61c54ab048d6f14d5a7c 0x19e273424689d8fa55b60a11394f561ec358acd57e76b11b5826461189e3e956c4f1262e3e96bd82a44e13c6a788f95e293c5a6b4f169191b482682a4520013cef0d5ab38023acd46964a26f97cd15a2f7e1c32454f5b1213d9a589be737919347897f6b78023479))
(n (l 0x4f1a91d7faecd00e73bc3469bc8f95e752d794b0051ab00146cd469249d3d4c7a468e49c023abc576ada12c478b97f5efa0ba14646d689d1b362746d649e2a367800eaf363d547b82a45194e5a8d5ba6b34358ade4f56d220ba13997e5a252d6a7c8f952b65e968b 0x516692c9b568b295ac0129bd0d5a6f0236ade4248c5d2c5b788b966f52b5a498b95a680126aeabfaf780126ad8b552296e9abd87091662d578c8f966b23c568b8f95a323e568a824c4992d3c68535a1ed2b9a3408da2b63d95688fd66b65fe68d4f565325ea7bd 0x8d17be3c56895be72ad7f9c8919e737823689c099e270045cde8f152262c548957f35b06789ce5beb1e067acde4b0e52868acde4fe719c01459d0d1677a0931455be71ec3457890d15a24258cde8b156692c9a589be6f78258ade8b14e6e2c549b4ace51e2ba359 0x8b155a91923684648cd63e546997a5f35092345828c9652c59470d5b3792c6947015b3780235ae97a9f3423479e8f95e243469ae4b125e12c59375b22de15e9acd8724916093245824491402459a82e8d64246cde4b119e93c697a42455e209527846495e1092578 0x66af0015abc0055a240145cd004d62401345f004d17401345c004d168013459004aaf0012789004917c01245d004916a2ec9ab97a5e3009abce4ad58dd4e59bc97b22b4035cef04962f15e9c8a00962b15fcd7804db3799fcdac0d9e2723d54bc8f259e92c5845 0x4eaf34139abc0491e241245ce04917341245af04916b81245ad04916b012459d049167012459a048de2412345f048d17009abcd016af34059abc015ab78056abc015a6bc0569ad015a6b00568bd015a2f00568ad01177bc0345df0091a240245ef008d16401abcd 0x95a6b42568de095a3382568cd095a2f42568ae095a2b425689f095a27424789f091e27423678908d173c2345cd08d16b423459d066af3415abcd0566af0156abc055a7781569bc055a6bc1569ad055a6b01568de055a3341568bd055a2b81568ad055a27c15689d 0x15a6b38569acd15a37bc568bde15a2b3c568ace15a2b3439abcd0d66af0356acd0d5aaf03569de0d5a6f43569af0d5a6b43569ac0d5a3343568bd0d5a2b83568ad0d5a27c35689d0d1a27c34689d0d1a2703459ef0a6af34256ade095ab342569de095a6f02569af) (l 0x46491e11923454608d1509134542449150823454204d150512142af37bc9abcef19f37bc67bdef19eaf34678bcd166af3c59abce166af34578bde15e2f3456adef15ab3bc56abef15aaf34569def15a73bc569cdf15a6f78569bce15a6f34569aef15a6b7c569acf 0x5ba75ed6e9c7b5ba6df56e9b785ba69f56e8d7c5ba35ed6dbc785b6b1e16d9c785b66df16d9b785b669ed6d9a785b631e96d8b7c5b629f15fde7857b35e15d9a7857669a15c9a7852d59e13d9a674ee699d3b8a674ee295d3b8a474e519e12946784a4d9e1293478 0x82855a20a1345824851609145881484920511348144491afdebc63e6b798f9ace63e6b358f9abe63a6af58e9abc5fa6af57e9a8d5f66af17d9a8c5f66a2d7d9a895f26a2d7c9a895bb35ed6ecd785baf5f16ebd785bab5f16ead7b5bab5e16eac7b5bab1e16e9d7c 0x8ea55a63964788b715a22da5688b655aa2ca3458b166ae2c56ab8aa55a62a356987715a21da56887295a21ba24586a49161a3568868c9161a25688688d1619547886551a21953788654da2195278864d5a219256886491621923788648d620ca568828d5a20a2569 0x97a9a765ea68d97a5a2a5dc78a9771aae5dc69b9771a265da69c9769a6e5da69a9769a325da68b9766af25d978c9765ab25d96ab9729a6e5ca69a9729a2e5c99ab971a6ae5c668b9356af24d578993166ae4c57ab9315aae3dc5688f695a23d57898f15aae3ba678 0x9bb1eb66ea7bd9b71eae6dc78a9b69ef26d97bc9b65eae6d978c9b65e2e6d978a9b61ef26ca78b97faaf25fe6ad97f9a6a5fd69a97f1a6a5f96ae97e5ab65f96ac97b6af25ed7ab97b5e2e5ed6ac97b5aae5ed69c97b5a6e5ed69a97b5a325ec6ad97b1a765ec69a 0x4ad24dd2c468b53672295dac7a4b124d94d5c7b15eaf352a463719eaf794d5c694208d5a0c53464b52a6d6e9dab4b5262d2d498a4b52a2d2d4c684b529e0059bce015a3780568be8a50da16e9a7897a5a765e97adabf6f3a9feabca7b6af29daabc9be5f7a6ec7bd 0x95a2be2a934786a4d153c68454f5712d07563497b1aad6eab784f11e2d2d9c46468a5e10a241382549191a26345f6b22e2e547c97b1eb62e54ad539a6313d4a7c4a964d14c568b08d177e5fd68b5bb36ae2d56ab536b1ed4e5c8b4b12a6d2c49ab8fd52716f9c78) (l 0x4f1e92e5fe6ac4f1e52809abef535a22e2d936a9b61e2c2369de4b0e6ad1a29474288c523c94ab08e73bd2d9a378b95eb53d7a4c15aaf7e3e5abd4f165ed3d6a485fa2af40359cd8308d160c21598bb26b65f96cd5b22ded6e8cbd4ae28da1c925a5ba2af28facde 0x8e77e3c96788f259ed2b38568ba4e2a2c938b82491623e9abd4608d180239ef8f719ee0c2239008e738023689008e73e2c358a468a4d61a93588ea51623c95ab87091aa1ea3598bb0d652d397b8fd5a752d398b4b571ea3c556a015a73d2a59458b95e717e9dac 0x4f5b26d2d6c474f169a60ca56900d66bc03abce00aaf34023def8fb55a80145ce004d7795fde8a57b362a0c214553971a95fce8a5beb9ed6fad7b8bb1628258aef8b4d6296f8a7b0d9e2b14d9c7819e2b366e97bc095a7be9feabe8b655a00238ad008e2b22d938b 0x46094d92d9a464b5611824689f46499e036789f82484de0a214600516b22da3688f291a63da67883288e62da3584b4ea6c025abc5fa6a317e9b8c15a6fbc35abcd4b165ec59bcef8b6a6f11b2a378b551ee3dc6788654d1c259bcd82895a22b53464f1a5220c5236 0x91aaf00259bd4b5a2716fab7b049ab7d7d8abc5fe2b781568af83289642468de5ba31ee5ecacd8b2926e1da26b8b6926d2c9b4847a73352d8a3b091f7be9fdade8708a682578bd8ae95e15ecd9a8f95e3109124697f1a262c53598b14da22a53480d1673d3d9a56 0x53159ee9dcabc42454de0c1245051a27814689c56e69a91b5a465726aac14abcd53566ad5e9c784b1ace12c473b531ade15d9a7c0499e265c66ab53629ec1259bc4304894146cdf091a7342469bd86889652d58478b251ee5ea68b5b6b1e96ebc788b252ac236abc 0x8d16f22963788a58da21c226900562f65d868a97e6f3a2d93459765a264c968a162b3bc1249cd0051a260a12584ad1ce209124646d591e1c547982a49194c59ab052af796fab784ae28d25f968e57a6da25f968c006afbd1b9a264b1acdc05acef535b1ec12469f 0x469648e1c258a8ea55e0156acd97a5aac12369e828451446abde86e95a52d593c87289215fdeab868891a1ca24904922f609125808de27c12489c876891a4e578a4b268e20ba14587189e4016cde4ade8e25ec9cd5ba71e24e57ad4b5e8f24d578c46918e12a7938) (l 0x83048e54d6c8a576b26a0c159a83055a11a59384f62d9e3ea6cd048ebbd3d6b7886e88d8159bde4f9aa3456acdf4f66a2d3e8a7d066af3c1238bd8b295ec1239af8f699f23da67b4f66d593d8a4c00d5e2415689e4f5b2695dbc9a87166ae1b956887548e53e9d8b 0x46e68d0138bde4f2695c0345898f655e83569ce87255aa1a53688f695f002345d8a591a13d4a8b87655aa4d57ac04e2f34158adf04e6b7e09123604e6b3c01acef0056b398d9aac04da27c1368ac04da2f013689c870d6681359cd0d166b51dac39870d5a61dc58a 0x4284c921c53ab04daaf13c4a9b4f126ad0a14235ba72b61ca36904d16b25c669b4f532691a4937048d16e1c556897f5e2e1d546c00d66f0568aef04d1a6a0a115982851a53c498a008eb794d6b7c82a48d4138adf0562b781345ef04927393d597a04e6b391b5634 0x4f561a919357887149651a594846965e23c9569870d628356acf0d177be1d524a97f66ac39abef8fb66ae5d97ac86488d6093135049a27d1846234f5262a3ba469008da693d4a9b53975e217523486a55e13d5b7893566f21c539b056af7c136ade04eaf783578bd 0x4acd91d1b3826a7b6af63e548c8f952291b56248fb26b4013cde468d9212d8a4b9355a265cb68b11737be1c32694f569216f9cde4f531a22ca67b9719e281245df5bab22e0953780d1a2f63ed9ac0e6b37c0245ad868c918023adf4b1592c578acd00966bd093578 0x4f525ea1a9234048d22a5daabc8f566f12d697c4b525f12d4a7c4b5a1f21932784f16d192d564c4ae295d1a492600527781245de009177a3d946b4b5592c347bcd4ae699e5f98bd8f552324d58ac46ce158358bcd0d273792d487b464d9216d8b7b4ae2918128ace 0xd1ab7a3ec9ab0e6af38346abc8f95eb65fe69d4b5e9302678bc9719e2c347abc8f951f20c523453971e001345b4acdd226cb78b4f671191a3978535b1e91a6928868c9a039abcf97e6f7a0c32598ee55a25fd69c19eafbd2c7a4b97e5f793d4a6b0051ab51b4627 0xe6bbc039ace00e6b3e0a51284b671a23f5789830ce696dac8a8f252282369ef19e27be3b946808e6f793d9b474f1a11e2b53684f5592d3c8b575ba69f16e8b7c5356af0029adf15a2b7c039adf8f55a2e3d568c4f11a2a2ca4690d66f7a3e547a9395f365ea68c) (l 0x8b951e92c5b474f525f13d5a7c8b952322e548a9769e2e2d548b4b1a9212d9a7b4b5b1e0029aef4ad58d0239ace63e72f53d5c9a08f37be2dc39a63eb6f53d8c4b8b64e70258def8b155a20c3129095ab3c578acf87566b0029acd026b37d3c6a4882484942569df 0x4ace9e23d578b8b54de95dac6a4ae68d60a245886891612c6a394f6712d2c3a788b695ad2d9b56004ab3e3ca4689729a252d3a780d1e27c34789c4b0ea6d4d9b788fa95a00123ae8a4cd214c9b780496af12d3a8b4f62d313c9aab4b1a9e22e578a4f669e12c6a47 0x8b951b16ead8c8b551ac24689e63e77394c5aab4b269192d9b464b16d1a5da6898b696321c23684b66d616e8bcd4b26d1a2ea58b004abbc258acf095af342359af0a6f3be0a51278ee95e0367bde0d1ef78039bde8f29a6c246ade0d9ef3a6eb78d97e9afa5ea69b 0x8708da65ec68b57a76b25ec6bd 0 0 0 0) z z z)
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x47bcacdf29ad59ab2478059a378b2369159a59af59bc59cd346a469c234869ac2367023578bd6acd68bd8ade9ade34789cde126858ac0259acef0134adef01241359129a259a5acd359a239a123469ad59ad68bc235a01258acdcdef7bcd78bc1235bcde59ac9abdabde0159478bacde23479acd8bcd013523590123468b1259 0x569a678a369a69ae1acd68be3acd89de56ce2479035929ac468c23453467369c46ab3567013919cd68de029a78ad69cd9ace2469356959ce19ad123947bd123756bc347b478a48bc68ac68ab2567bcef469a5abd2346478d569e5cde235c6abd5ade9bcd59de69ab9abc346923781269127958ad1246468d78ac368b159c1247 0xabdf69af79bd69bd7abd269c249a2368356869bc24670246abcf568c568a237b349a58bd015a8ace147901296bcd4bcd56cd023423582349059c78cd5abc79ab37bc39ac56acbdefabcd68ad236a29cd125a2379239b259d3479378d89cd59ae0347256968cd39ad139a19ac2acd126a019a269a12492abd259c8bde569c79bc 0x467a79ce79cd9def49ad346867bd4689356a3bcd258a2568359c37bd235d56ae478c056967cd1569689a589e3678389abcdf345968ce489b134947cd1356459a8bcf124a146a38bc36ab59bd5bcd38ac239c789d6abc48ad9cef9bde234a49cd347c47898abd589c78ab89bc46782459235e35898abc239d9acf234b48bd378a 0x39cd69de345e4568579c456c67be237a247a6abe12784acd89bd89ad89ac7abc589d578d568d568b48ab3789345627891abc678b67ab0459abef12675aef1567678c578c345a2456245e489a8acf8abf36893abc368d0237024725cd246b9adf78be8cde268b8adf246a125c13896ace029c238a358a56ad124848cd9cdf47ab 0x245c245a156a156814671245056a02450145479a29bc79ac58ce789e02493457567a578a89cf5def6abf6acf68cf456712ac39ab234c27ab3458467d359d67ac247b15ac358c178b278b6ade59ef4589348b17893abd368f368c468a457c014a15ad5cef014638bd689d1258378c79be019c456959cf025a49ab289a13469aef 0x356b5acf789b3578345b147a79de15cd158c13ac01371378357b19bc2389127a59df268938cd689f9abe89be126c678e12565ace045a035a02392abc145a25ab48ac168919ae056c45ac457a57ad49bc347a37ab0abc4abc26782468abce8abe79ad789c689c689b67bc678d589f578b569f569d467b457b38ab345d345c256a 0x479b56af58ae279a1367379a8def479c368e23ac589a039a6bce7cde136967ad7bde39bc57ab458d2357467c) z z z z z z z)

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

private def initPktList : List Nat := [0x5678, 0x5789, 0x6789, 0x89ab, 0x5689]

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
  bindOpt (addLit s (tri 7 9 10) true) fun s =>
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
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 10 11 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n
(n (l 0x47 0x65 0x6f 0x22 0x24 0x26 0x128 0x182) (l 0x1f0 0x274 0x44444e4ddc7845 0x11c82118631463991 0x1609b971e1b010941 0x2302ab71e4e40e82132431003a25 0x88909a1238f13e29512a39320b5436008 0x38f5aa31c4ca09) (l 0x8c026463a91 0x14681c040e244c803 0x11822e45088910a2022784d092099b471e894352d5 0x38f04287510ad50b4344610be3a46c80180e 0x46071f0a2220c4 0x11a 0x126 0x31404b33) (l 0x71f1111000802a8dd1799014a0ec2c227 0x21179372781a8ff002 0x1c78c502a0756c945 0x38f888b542d0c5 0x31040f84c1fe 0x28e00866b47 0x968e51cd0015 0x1c7a011a2439a32d9) (l 0x46071f1116a85a 0x1c7c445aa7f90633244ee2c4c845 0x1b0598b568e00c4b941 0x5b01037461b33 0x1c7c4441c16d13815 0xe3e222d541889d6b843 0x71f182222d5 0x1181c7c44) (l 0x11800422702a5106185a14ab5106042 0x44e055c68180346409f8af 0x46001089c0a94418a16852ad4 0x46071e89c0a93e0262bd03043 0x1181c780844e05461ad521c2bc21136232e351ca24 0x23038f01089c0a9440b42956aa0c5204f90306a0364ddc632c 0x10632c2884ddc7ad602ab563000806a4f9c68a5 0xcb1c6ad628806c578037c40ed071b270e9c041993) (l 0x71aae9138a427e891b7192 0x32c71ab5852043 0xb00b 0xc00d 0x5f03f 0x8303f 0xd00f 0x2b838) (l 0x44041 0x60041 0x20908 0x10b1a9 0x10015 0x638c2 0x8790a 0xeb9d2))
(n (l 0x35858 0x35842 0x45043 0x61043 0x660c3 0x2190a 0x730a1 0x730d9) (l 0x2283c 0x2283c 0x638c4 0x8790c 0xeb9d4 0x12da58 0x2d83c 0x3683c) (l 0x3685a 0x36844 0x46045 0x4b045 0x62045 0x2290c 0x6208d 0x740a3) (l 0x740db 0xc5930 0xc017f 0x52099 0x52099 0xbf173 0x68099 0x75099) (l 0x750d1 0x750a5 0x750dd 0xc6932 0xc7974 0xc8974 0xfe9e2 0xff9e2) (l 0x140a66 0x141a66 0xa3944 0x1069e2 0x107a0c 0x149a90 0x197b2c 0x1f2be2) (l 0x10f9e2 0x110a1e 0xc9980 0x1009ee 0x140a72 0x142a72 0x14ba90 0x1f4be2) (l 0x10f1b1 0x9c936 0xc9990 0x1009fe 0x142a82 0xda9b2 0x11ba34 0x15dab8))
(n (l 0xa3936 0xa3936 0xd0990 0x1079fe 0xc8936 0xd9990 0x109a10 0xc9938) (l 0xda992 0xdc1a3 0xdc1b5 0x155295 0x11b1b5 0x112213 0x113225 0x154297) (l 0x1552a9 0x11c213 0x11d239 0x15e297 0x15f2bd 0x11c225 0x11c225 0x15e2a9) (l 0x1602a9 0x1602bd 0x1ae359 0x20940f 0x1131b9 0x11d1b9 0x11d227 0x16bac0) (l 0x16cac0 0x16cad6 0x1bab72 0x1c00a 0x1d00c 0x1e010 0x1d00e 0x1e012) (l 0x1e014 0x11a174 0x15c174 0x1aa174 0x1671e2 0x1b51e2 0x1c1266 0x11b180) (l 0x15d180 0x1ab180 0xc0a809 0xc6380f 0xc8780f 0xc079d7 0xc07a5b 0xc07af7) (l 0xc07bad 0x6c0188b 0xc5084d 0xcd58f7 0x31c09805 0x4c0290f 0x4ceb805 0x4c02a5b))
(n (l 0x4c02af7 0x4c02bad 0x7c46805 0xb34059d7 0x20817 0x5cd8909 0x6e45593d 0x3cd6c9a9) (l 0x31c0a807 0x3628af7 0xec4c80d 0x21819 0x4fc569b9 0x461ba5b 0x2281d 0x1185c0a5b) (l 0x4dd1283f 0x4dd5483f 0x6451c83f 0xaf4c883f 0x89ca383f 0x51d5583f 0xd1ca383f 0x51dfe83f) (l 0xd983f 0xe2d5283f 0x514dc8bf 0xb64839b1 0xb64dc93b 0xe3cd3ad9 0x54048c7 0x540490f) (l 0x54049d7 0x5404a5b 0x5404af7 0x5404bad 0x840488d 0xd404897 0x14c048a3 0x4780f) (l 0x31ca280f 0x31d0680f 0x31c07a91 0x31d9680f 0x31c07be3 0x87c0790f 0xa8c0790f 0xcfc0790f) (l 0x3c87bf5 0x3d669d7 0x3cebb69 0xec07899 0x29407859 0x2181b 0x4fc579b9 0xf409899) (l 0x2281f 0x6e459941 0x3ed6c9ad 0x109841 0x14b841 0x1f4841 0x4dc20a25 0x4dd54841))
(n (l 0x4dc20b45 0x6451c841 0xaf420991 0xb4cff841 0x105c3a83 0x89ca3841 0x51d55841 0x51dfe841) (l 0x8ec209a1 0xe2420a93 0x209b3 0x6e460945 0x4256c9b1 0x4f56c9b9 0xe3d6c9a9 0x47815) (l 0x31c0a945 0x31c0aa0d 0x31c0aa91 0x5463b2d 0x31c0abe3 0x555190f 0x559f90f 0x55669d7) (l 0x54ebb69 0x560f9d7 0x55c0a5b 0x541e899 0x542d8a5 0x22821 0x36835 0x6e45a941) (l 0x2942ca97 0x295f4859 0x109843 0x14b843 0x1f4843 0x4dc21a25 0x4dc21aa9 0x4dc21b45) (l 0x10d1c991 0x10d5e991 0x10d699ff 0x10cffb6f 0x10dc3a83 0x89ca3843 0x10ca3aab 0xd1ca3843) (l 0x51c21bfd 0x8ec219a1 0x10dc4a93 0x219b3 0x10d6ba21 0x10dc5aa5 0x30ca29b9 0x4fd6c9b9) (l 0xe3d6c9ab 0x31d96c59 0x84c4c83d 0x2654b83d 0xf44cbe9 0x109845 0x14b845 0x199845))
(n (l 0x1f4845 0x4dc22a25 0x4dc22aa9 0x4dc22b45 0x6451c845 0x1155e991 0x115699ff 0x89c22947) (l 0x114a3aab 0x114a3bfd 0x1155f9a1 0xe2422a93 0x229b3 0x1156ba21 0xe2c22aa5 0x514dc8c5) (l 0x5056c9b9 0xe3d6c9ad 0xb5c9ba25 0x4dd12b73 0x4dd12c29 0x4ddc5aa9 0x8e56c991 0xe34c8abd) (l 0xe3cffad3 0xe1e30a83 0xdc947 0x89d6b947 0x89db9947 0x89ca3c29 0x51dc5aab 0x51e20aab) (l 0xd1ca3c5b 0x8ed6c9a1 0x8edba9a1 0xe355f9a1 0xe3d6aa0f 0x11156aa0f 0x117db8a0f 0x1185c4a93) (l 0x16c9b3 0xe35609b3 0x1175ae9b3 0xe3d6ba21 0x117db9a21 0x1185c5aa5 0x8e56c993 0xe34c9abd) (l 0xe3d00ad3 0x5156c9b9 0x6e4a2b75 0x514dcc2b 0xe3d6c9b1 0x8e56c993 0x16c9b5 0xe3d6ca37) (l 0xe3630abb 0xe3e30ad1 0xe3cdcad9 0x6e62fb75 0xe3e30ad9 0x680100b 0x6808802 0x100f00d))
(n (l 0x181000b 0xc1f04d 0xf828805 0xf829807 0x847876 0x104787a 0x184787c 0x8570c7) (l 0x31c020b2 0x10029809 0x1002c80f 0x1002d813 0x204787c 0x20638b4 0x204f8b4 0x384f8ba) (l 0x1082d815 0x50508bc 0x2841a0ce 0x2846803a 0x14cbe92e 0x164bf92e 0x28c6803c 0x16cbf930) (l 0x60431930 0x36930 0x6e0a006d 0xaa8a006d 0x64c52974 0x644a21b8 0x64ca21b8 0x898ff944) (l 0x89900944 0xa0ca22aa 0xa14a22aa 0xa0d6a20c 0xa156a20c 0xc85c72cc 0xf5e30380 0xc9936) (l 0x64ca31b8 0x4d912237 0x89900946 0x898a3237 0x8051d1a0 0x4d95daa8 0x4d968aa8 0x64168abc) (l 0xb48ff2a7 0xb495d9fe 0xa14a32aa 0x519552bb 0x51968aaa 0xa14d02be 0x68168abe 0xa156a20e) (l 0x8396a2bb 0xa14d92c0 0xb5910285 0xb595da20 0xb6142a34 0x4d9c2b44 0xa09abb86 0xa09b6b86))
(n (l 0xd18a3385 0xc84d035a 0xe15ad1a0 0xdc107357 0xdc1c2a0e 0xa49abb88 0xa49b6b88 0xe15ae1b2) (l 0xdc910321 0xdc910357 0xdc910385 0xc855238a 0xa91abb8a 0xa91b6b8a 0xdd1c2a34 0xc85c62b8) (l 0xdb5c62b8 0xc85c72ce 0xd5dc72ce 0x109a26 0x8991c993 0x14baaa 0x64d552bd 0xaa900ad3) (l 0xaa96ca37 0xa15a3387 0xe35a32bb 0x8e56caaa 0x8e5bab46 0xe35a32bd 0xe3d69b46 0xd65fe45d) (l 0x111569bfc 0xdbe2fbfc 0xe1e30bfc 0x118215b8a 0xc0b00f 0x4c02816 0x5403816 0x600180f) (l 0x6009805 0xc0e00f 0x31c088aa 0x478aa 0x2b06380b 0x43c088f2 0x4dc1f8f2 0x51c1f8f4) (l 0x4dc1f8f8 0x4dc9d03f 0x644d303f 0x7fc1fa14 0x2b863813 0x2b80f88d 0x2b84b833 0x2b851851) (l 0x478ae 0x26457039 0x29457057 0x208ae 0x31c078b2 0xbc4a8b2 0x26459039 0x208b2)))
open T8 in private def ml1 : T8 := (n
(n (l 0xbc60095 0x2846004d 0x3004b833 0x30051851 0x26460039 0x29460057 0x4c878f6 0x4dc208f6) (l 0x3c7d10f 0x4dc208fa 0x4f00790f 0x4dc9e041 0x3cd4169 0x644d4041 0x7fc20a16 0xa0c20a9a) (l 0xa0c20ac4 0xec4c8b4 0x2945a059 0x218b4 0x358b4 0x3081a897 0x308298a3 0xec4c8c2) (l 0x29461059 0x358c2 0x51c218fc 0x4f80a90f 0x4dc9f043 0x4f8a3843 0x10cd5191 0x748d9915) (l 0x4fcdc9d2 0x10d03221 0x550c1d7 0x10cffa18 0x10d452a5 0x10d41a9c 0x10d41ac6 0xf462099) (l 0x16c620a5 0x368c4 0x16c528ce 0x4dca0045 0x114a3940 0x644229ac 0x64c369ac 0x750d9917) (l 0x84cea0a3 0x6e4a09d4 0x88422a08 0x7fc22a1a 0x28d2c297 0x11552a8c 0xa0c22a9e 0xa0c22ac8) (l 0x758d9919 0x295099d6 0x758929b5 0x6e4eb143 0x2952d297 0x9696c9af 0x6451c9e2 0x788a29b9))
(n (l 0x4dd06225 0x6451ca0c 0x1061b3 0x4e506225 0x64d06239 0x6e506145 0x6451ca1e 0x89ca3a1e) (l 0x8ed0f1a1 0x4dd482a9 0xa40c8abd 0xa40ffad3 0xa41609b3 0xa416ba21 0xa40c9abd 0xa4100ad3) (l 0xa416c9b1 0xa88c8abd 0x7fd69aa2 0x51d55aa2 0xa895f9a1 0xb5507aa2 0x14bacc 0x4dd662a9) (l 0xb315e991 0xb30a3aab 0xb315f9a1 0xb31609b3 0x4e5662a9 0xb30c9abd 0xcb09bb45 0xcb1c3a83) (l 0xcb110b73 0xcb1c5aa5 0xa0dc3b3e 0x51da3b3e 0xcf9c4a93 0xa0dc3b68 0x51da3b68 0xda1c4a93) (l 0xda1c5aa5 0xd64c8b80 0x7fdb7b80 0x51da3b80 0xd6cd0b80 0x83db8b80 0xd74d9b80 0x885b9b80) (l 0x64dacb80 0xd74dab80 0xdd4d8b80 0x885f1429 0xf8a20aa5 0x116df1341 0x6c5f142b 0x51dfec1e) (l 0x51dfec36 0x51dfec50 0x1106282a5 0x6c62842b 0x4e507225 0x64d07239 0xdaa0e 0x64d10239))
(n (l 0xa096ca37 0x4e5492a9 0xa48c9abd 0xa4969a01 0xa49609b5 0xa496ca37 0xa916ca37 0x4e5672a9) (l 0xb38c9abd 0xb39609b5 0xcb9c6abb 0xcb9c7ad1 0xe35a02bb 0xda9c5aa7 0xe355db6a 0xe1630be4) (l 0xb64dcaaa 0x6e5bab88 0x6e62c42b 0x117dbac40 0x11162d2d9 0x658e354285a21429001c60 0x30d82e862136 0x180f71c2606203f0286e113239) (l 0x6338e5504ec52944 0x301ee384c03f 0x301e308040a11a2838852a38c28ddc3147 0x4392d461324b04c8899 0x301e6e16ba27 0xc079923708e44c38e 0x186c1843111c190 0x301f184c91b8) (l 0x301e640a20be 0x603dc703b 0x180f3185104b8c2 0x180f8c28e55eaab5b051050a9126e054beb8b 0xc07c611cea4554b89 0x969092d82fa3446738e 0xc07c61324b609c05241ab34c8a93 0x603e30992) (l 0x63402903c 0x23099341ab6142a0e 0x603e30945 0x18c8841d20c 0x182128829092809 0xc07c61 0xc078e771e83512ad5 0xc07944) (l 0x301e6e1c5aab 0x603dc72961a2149c5aa3 0xc07b8e 0xc07b8a 0x7160e8298d0 0xf10429029008 0xc07993 0x603cdc03b) (l 0x603cdc38c 0x180f1ceb5d5e239 0x603cdc2d7 0x603cdc373 0x180f 0xc040c214a0f230144 0xcdc815184758c90d1 0x71b91841689cad9))
(n (l 0x33723082d4610b29ccb21d3 0x66e40a8c2 0x6e40a944248b323085b 0xc619b5 0x1a270d807ca211814810d5593f448aa1c60ac5b074dbd81002e049062cd 0x66e40a924 0x372054361440868323038f18a4651213f 0xc9a88b41909c19a25) (l 0x227086b304c2d80084f04b38e 0x19b902a10d062cc 0x1b946cdc630c58 0x19b911c10c198af46cdcd6cc61 0xa303d15c6489c813 0xf8954236472461b7b8a 0x44e054040c32881090613e71e2949b460 0x689c0a81b0b4831f113e71eb604c461) (l 0x344e054a206a03616856a0c7c4a419613e71eb604c2d5 0xcdc815 0x19b917c310c92c0 0x33722609f460 0x1b98c2514e903510a290c98a1 0xcdc8be0424e55f009 0xcdc93703206e30945 0x8c2e30c9b87) (l 0x11841a8ad524e288bb57 0x33722609f008 0x1b926ee38c883f 0x66e44c13e 0xcdc898 0x1367c4cb09ac605747f96c17e 0x66e40db8d 0x337206c2dc60) (l 0xec4ca0e8c2e3d692bb 0x14810c0b6e390417f 0xd75f129026ab4e2ea25 0x1b926cf89481355a65f9c3282 0xcdc81b 0x19b971e4d5038af 0xcdcb8f 0x33722bd1228b) (l 0x3372b4c3e2a8 0x19b92622bc3e224 0x66e45707c 0x66e498aba 0x10cb917e40d11145372 0x19b9 0x101e838 0xdc0595ad0a10781942064cc6461) (l 0x184c44a164521d2 0xd1385907c084a3809 0x61311397e1481b21404207c084852cc6d1079b5193 0x5f8a2c1e688da95eb8d 0x800c80c013 0x1138b501601462941 0x344e5fc4c0c2214054420a552caa1b4460 0x160b7214a648c6a7f415181c7a0f) (l 0xc57225 0x71cb54622cc 0x32b64d81ab 0xca385907c08555809 0x37630859032805c436f 0xe309930b20640dad92fc7bc8505a 0x6132309930b20640d8c2180b655f99e 0xe30842470dccd8a57))
(n (l 0x184c8c251c2cad9042aec83009 0x19470b208404aab 0x46128ee3d0783f 0x7184a385971e83c10809 0x1c6128e2900d9d24e6e3d6705a 0x46128e7fdc7845 0xe30993148108e921f71883cffb8f 0x7184a38a40368e9489a0) (l 0xc2c9b007c084d0809 0x38c21640da36360e353985a 0xc264613261642123846ce396a9b0354e355f285 0x7184c98a50363086010f 0x62ba30993 0x57461554af5fe2d743415821a9c 0x8c316ca3043130b6214945 0x1184a33e8130b60a2226) (l 0xc57461716e30858d1 0x18ae8c2e2dc610b 0xc57461214e19c79ff320dc00a2a2 0x230b8b006e30572a2 0x1185c5a2714200c8338c85051410947 0x46171600e140c7010e1ca0099 0x46171600e14144 0x344a6409b809) (l 0x11854b00385051555387 0x46170c6e02d9920070a004225 0x160c6157adc89bb8d 0xa2a273700080a373 0x1456e5178bf19007a0242d821 0x426021993 0x1507a4fd540af2fcd655d946 0x40541e85b) (l 0x261f404108651a30a39 0x981ee10cc9238 0x2a1644c0a515eaa09ea240365d630aab 0xa85907a2953884103206cbac61 0x542c8982fe2940d8191560be30b8a 0x5926e5fc5281905f185c5aab 0x54bf9758c0a415538c 0x40202c810) (l 0x150b206c1789814b184bfaab 0x13771e89c9c041 0x8ab81b26e30e3029088b04d1393802e250dcb8c 0x1b326aac9f8c3 0xc9c40342dc1c7226 0x418590320bc6e99310880630aab2fe4fc680af 0x85d8590223649c9938c2aacbf8ae 0x70830b2168178a48c25fcdc8c2) (l 0x2c81905e64d9097f37230d6cb88 0xdc61186e3c55a91 0x4185902206c17937326c85419ff8c25fcc69b957ed6c61aa5 0x420c5d8111b264c42461556d5c6813f 0x20c0c82f326c84422371866e513ad9 0x3264d908c3372d6d6c38e 0x420c5d85902264d42a018c2e2ca398d3f6454bf8c2 0x10606c17993642a0e30b8b28a318fd8c3) (l 0x19371651d6c38e 0x1060be3098d47683dc7ad7 0x20c0c9338c0aadc7947 0x20c17939267181c7b8a 0x20c0c82f26ea14bac6055630c60a2771e8d5c6ad7 0x1061640c82f50b180bf8c31826e48c445716e3510817 0x830320bc61c4531a88455ad5 0x830360bd42a012eb180a2b8d71eb04b90c3))
(n (l 0x20c2c82f50b180a3b8971a454bfa27 0x20fa2ec2c8110b4a163014771ae3d5d19f5ae8e10c2d8 0x200a83b0840f2300a542430c57a90524518a217e 0x5903629555993 0x542c81b8c029555193 0x2f8c264d55ac171e515078cd 0x150720ec2d03c8c2a585799228ce390617e 0x2a06417c6119a30dc7947) (l 0x20100281d80e 0xec0783c324aad6a8c3 0xa6030078a5078649558c2 0x1d80f14a044c9944 0x1d80f14a64cd8ad9 0x5302a0ec07c6114a0f0c9aab 0x36514cf8c3 0x8c2aad1c8ab5508d9b793d) (l 0xa603c179372fe30cdc883448e315e93c 0x2309921866e4c8ad9 0x1e4de308a5186aae22a0d 0x2a03c4c46107a2bd55144 0x54078a507a64d558c3 0x2a0ec07c6114a0f4c9aab 0xa83b01f180f6aab32430cdcb8e 0x1014c0a82106a0ec07c6014a5fc61944372e3d1c8c7) (l 0x405302a0841a83b01f1805297f3daaacc90c3 0x202981501e262300a53deaa857944 0xa8985543095e946 0x7603e300a53daaa8c9b8e 0x7603c52993144e3e22ad9 0x1d80f55464ca2946 0x100803203c0d81105f1841d89805a649558c3 0x8e4be147230dccbfb80) (l 0x5407c61130aa857944 0x15701a03c17c61076295c58a25b051d1338e 0x3e82f8c25d590a015b2ae455a90 0xfa0540c80f0360be3083b26e64c61aab 0x11850084d1b205dc436f 0x3e82f8c264d55a0109a2bd6ca26 0xfa0bc2d46126e64c612ab0ae80426ad9 0x230993184aad6c226) (l 0x3e82f8c264c612ab50ab60a3238 0x7d2ae0640d82f0b51849b993184aad42b210ae80426946 0x1184c984d1b205dc4359 0x680f8c20ecc98a228e6c96c8a5 0x46128ee3cff841 0xfa0be3099318451d6c38f50a2bc0ba38 0xa61f40a83501f1845794471c8e1baa3627c2289b1b8 0x29ad9472229ba290) (l 0x5302a0663083a24a30c60ad94188e5139b91144d83bb74 0x14c470390360be30992556b6113b5d364afc4ca0c7c4a4055b88 0x4d630ad844ea409b2d7 0x14c9a80d036044178eb8c20e852aab186b61139b9132849c48c6 0x17a0e510255692bb 0x14c3e81506a0e40680f0360463083a324aaca30c3 0x350720340dc61074aac4b35928a33d13b88 0x7d02a0d41c80d01e06c08c6107414cc92ab) (l 0x53324aa8579b9 0x1f40c81b05e16a3083a326aac618c6 0x100801403408c61 0x1180dcac14244d9c5b70 0x80a60540c81b05f180c90c32880e8dc8c6 0x2029815085180528c328889c9f20c658a4045136 0x4d6303e25b2aa0be136 0x20100640d82f8c0648619373723189c2d8))
(n (l 0x3e83901f1805293928ab041d1b9 0x78a52725141d9b9 0x3c5293928a0ed13ad7 0x8c605562949c947 0x401506a03c2d4603265109f0a5 0x66300c3372f5d00b8e 0x7d072a141d2c0 0x3e81905f180c98c3372a15c7a0d) (l 0x80fa0541a83901a03c0d8118c0aacc98c3 0x374c985788ab500babd 0x7d326332152d9 0x100801403408aab 0x1014c0a83503203c0dc6055464857944 0xa60e408b8b14a2585123971f114a383a 0x407d02a0640d82f8c0aa8c98c3 0x1cc6055464c511450748e0d9146) (l 0x40201c81901e046302aa3262585114514a67dc7ad8 0x14c0c8db50a83dc3c5f 0x530fa0640d82f8c036dc4993578a14a3a39 0x20100640d82f8c036dc4b8d184a14a3ad215e3411c2d8 0xa8a547251dc4375 0x201002c08aab8c264852839 0x11856b20c7c4e1d542bb 0x8040330160442d2ab8c26481e146) (l 0x2d5599314a51513b8e 0x80403301604d55c61 0x405302a06c0c85a05eaae300a5186e3d1393e278b611cad7 0x22295c7a97 0x40100401701e0340d8110b4aae30192 0x200802005aab 0x1f40a80f01aaaa3094514a289c7b88 0x10530fa054ab83501616955461) (l 0x3e81501e034088e914a5145144528eb5d10347 0x401003008 0x4aab8c24d89887d 0x30098c26480b9371825111c85a 0x12aae308212fa0d5f40ab2808e42d8a5 0x1264c0b81f1460841a944 0x60131802094606a510c92d8 0x30098c0100108353248e4a205a) (l 0x125f4109375b016c8b138 0x4010032ab 0x1318422ac116aff133b8d 0x954805c5182106a64ccfa3b 0x401003461 0x5551804b445082af4a2946 0x95551801aa3902e28ca2946 0x802006) (l 0x1c04937080510c8015 0x91d25103d8c0 0x95b010051b8e424338be815 0x648c8c44442d74a3b80 0x98c2aac200a328a339c7815 0x8021928c2b6155835 0x1c4b94437208419937 0x803c61556105c79b926c2d42ca09) (l 0x91856c08907ae3cdc3e226a50107136 0x8021928c2b6155841 0x801c04c615b0111c72275aa2acd920c22e4d8860c5 0x8049928c205c51945180644bea375aa6e4a103c 0x1006017d46e0f507013 0x48a31806e49c815 0x10043251856c2ab 0x3c6107aa089ba2427a2ac5aa27))
(n (l 0x230b8f02e514620c1 0x943c640ff83c 0x200864a30ad8 0x1c04ad928805c19a9026a4d8c7015 0x20070131856c94402e2ad482087d04309b239 0x200701264a30ad928805c55a907c482086136 0x803c615b2aaca2040520f889a937128dbc8b239 0x89cdc8176e63051b291) (l 0x1003aab3706044c81e 0x2007013185559b83fc3151b0b307a4dd1c841 0x100432518555944 0x8022d7556514dc136 0x1004324b64a2a27 0x1c049928c2b05552385a65144c015 0x1928c2b04c8841 0x1184a28c402ee34d30c1) (l 0x4010c9461 0x1c04b8f18aaa502821 0x801c04c605b03144c936424e2420abb 0x70131816c0c5132aac9b03d0b6ae8d8021 0x70131816c0c526c08417abb 0xe02630144472b606289955416c9b021 0xe024a223918ae34a0821 0x2891144c0ab688d1db993d) (l 0x1318062aa931c8d82d821 0x3c605563149b841 0x10038098c05196cc2b3024d8ba845 0x400e026301445b22cc9b899 0x4010c9144 0x494502ae2cdc2ab 0x263014571e8e41e017108642148c1 0xe0241e815) (l 0xe64a3038f188b489cb8a 0x801c04c6028a4dd6c8c5 0x49928c05156c8c45a6b440b8c1 0xa2ad9188e3c0b8c1 0x802192 0xe64c62a39 0x726e314dc841 0x701264d6b04008467906015) (l 0x8c26e55e132 0x1264e3082171e05d608dd28e2142ba39 0x40116c461 0x3809326b6230144084055428c1 0x3809326b623014414814421015 0x40116c144 0x1cc9c6071e5152d3ac3ac05c1e1b9178a14268a5 0x476bd8eb147286421c690650a134bd8d1) (l 0x40116c015 0x23019f71a68141b68 0x118160abc10a43141b68 0x8022d8 0x95b251c0a83c7184208317d19c330269a0 0x864d6c81457e05c620a5 0xc9a388c2364a3b8c02e8042698c 0x49938c2515c69b0042598520a3) (l 0x802461 0x9326b64dc8a3 0x1004 0x3180b82f2668dd6a936 0x11840b82f322335c4359 0x46496c46171828cdc815 0x2a9616611510355888d64bf372 0x11928c2b05ba22771c8dd1a816)))
open T8 in private def ml2 : T8 := (n
(n (l 0x511b944320295120c4 0x101446e2949f13c4404301d939 0x5184dcaab2884dc52845 0x8c205cc881f5aa2f49080f31a88dc4359 0x46496c46171828cdcb8e 0x28c26e55581471e640a20a502e03c9c38a 0x2c6107a6c81780f44ae2e13936 0xa308a371e31542844) (l 0xa31510c29 0x8c92d88c2e30519b9 0x1192473184519b871c8dc52815 0x123149baa9 0x146146e8d4c81455ae3156a841 0xa30a3714a050a29385ae2601dad544cb4c0b80f 0x11925b1185c61b871c2940a190 0x8519b846e290bf35907a0516bad502e20ca2a27) (l 0x8c9461582dd0519b871c8dd1aa31148aecc82d7 0x8c92d88c2e3051b8e 0x2324b62308a3370e3cc82d7 0x5184519b871e64113815 0x146171e6c81e8217c4830179351324d91280f 0xa30852370e3cc82d6028314bf844 0xb185c7ad618e8482280f 0x8c90a2) (l 0x10523724dc4a844 0x46496c461 0xaec0b82f18ce2499936 0x4b62302bb03e084a002f028b58528c5 0x8c92d8320aecdc81f04205ca002f028b58a200f 0x12d88c0e300f82105e884ae8c5 0x38f46e89c22ad7 0x155d88d7124d417936) (l 0x21468e63038f320aed1b8eb1ba1116b815 0x2324b60c838c 0x8c92d83201116b80f 0x16c23911816d13144 0x2324b60c8044 0x5472e3dc688d5ae238a08b3 0x2324b60c82d7 0x10a3472645c6c431d603d6b144) (l 0x48d4108c471a285c380f5ac5141e83a 0x8c92d8 0x58c289d1ca966e68d859a8d 0x25b2e30c800f2883109c03d 0x156c82f28a314ff239 0x11927186423080f 0x4af5c74610b60f462a386ea8d84c8b34104f09b044 0x2324e30c8461) (l 0x8c938c 0x55b2e3630a39 0x2324aadc39cb18ab2d68844 0xb663005b554d18cd146 0x1192 0x25b2050a200f 0x16cb8e57e67cffaa2 0xa30ad9) (l 0x146128807c10a735061609285b 0xa3083d288e302200f 0x146128807c108173c657442a39 0x51841e944 0xa3083d0886e407b8c 0x51841e84437203d1a8a5 0x28c20f4221b9 0x28c20f42200f14ae3d421d4))
(n (l 0xa3083d 0x1461 0x46e51ba0f188b500f82114816d55858 0x81e9b9 0x81ea39 0x40f48cb8f4760d0d09d4 0x81e80f 0x103d) (l 0x10a5 0x8a338e 0x2 0xf 0x1b9 0x3a 0x2c0 0xe8) (l 0xea 0x1a3 0x1b5 0xda 0xdc 0x7a5196cabd8c280004844 0xa58048455568e5c5375 0xb64048453fc30d55c5f) (l 0x2d98c211555b8b 0x12114c8238 0x1465b202422a37 0xf5c6461010085c545e46ce2554a8c280294bd944 0x1e80806a2d5559902fe31c59aa9 0x7a5196bad301011155a39320e2a2fa36 0x1eb8c01050154136 0xf56cb8c8c202155b8b) (l 0x7a3440402155629554945 0x1e94671918404044556e291c2a9 0xf40f8355568e09b944 0xb654b0450c62d555936 0xa32d98c2a58229903fc18c21aab 0xf4a32d75a718541aab010e2822239320aa459a36 0x55602410b8b 0x25c5aa9) (l 0x3d1a2b2d5daab010111c5a3626e261c3944 0x7aaed55835470e2ca0190 0x3d28cb65c738c 0x61be9 0x7a5196cb8e 0xf4a32d9 0x908ae3e308b5 0xf56c00908b18222899) (l 0x28cb615538e 0xf4a3009 0x3d28caadc7140 0x192176021558b4 0x7a51955b8e 0x3d28caaca0461 0xf56c0b58c11146189926c5f85881b 0x7a345c786c8c051410937036428bf13957a16513a25) (l 0xf4a32ab 0x1e9468c2500a201b 0x7a51a30940 0x519c7c6127e850218af 0x7a51a30944 0x1e946 0x28e89c5238e 0x51d13c611482842baab))
(n (l 0xa3a278c005505aab 0xf4a0227 0x28e5c8683734251840a8a5036aad6ca39 0x4c3738c20555e99203621155c4007ce2085238 0x147130e3230843 0xb5d1c1b3 0x1472805c88c2d76e616a302bb01006c99992 0x1472805c84c0d02308982d38c) (l 0xa39721304616b85a71a0d4c9461 0x28e5c84b1185aedcdc68a58c006c422bd 0x116554e240d9ed02a2ecf5ad1 0x28e1695505971f1140dad9 0x51d1305a470164f7a2088a06d1db47 0x147280261130a403605230992 0xa3939037180c92ab 0x51d6b8a4036e3630192) (l 0x28e26021c61 0x1e940 0x1e85a324285139d2 0x28e28555809 0x1458c2260c92bd71605004a38 0x7a260bfa1201233d6c38e 0xf6308a171a0f810809 0x1478c206cc980914a1301a2bf) (l 0x23081b18464c52b8d 0xf42d461 0x7b1800d97f1420245eb8c 0x28e06cf680971233dc3ad1 0x1ec60036648f6809554e356b8cf 0x7a024ff8d1 0x51c92c6003664c0ab8a 0x7a1b00d993042e34520b53c64281f227) (l 0x1e85a 0x1e992036afc522d9 0xf4c9461 0x7a6480daab 0x1470b202410bfd 0x118021aaa68cb5dc60f7 0x1e992 0x1ec61) (l 0x1eabd 0x1ead9 0x6e7178bf014 0x64e308ae 0xe2d52919 0x1128ae 0x5d42193e 0xbf924) (l 0x4dc9f099 0x8346181b 0x5146181b 0x6d0f90b 0x33017051 0x2bd1393f 0xaac5793f 0xd1c9f8af) (l 0x4fc57bfd 0xb5c7ba19 0x63144 0x6c85bf5 0x6ce9a14 0x6ce9acd 0xda40d9d3 0xe2457a8b))
(n (l 0xe34839b1 0x8c914 0x6d2bc37 0xe040da57 0xe0d79265 0x6cd3165 0x52058 0x7491a973) (l 0xe3d639bf 0x2be2cb27 0x10fc57a8b 0xb5457a07 0x6e28af3 0x1c6b8a 0x51c6890a 0xc9946) (l 0xa31b3 0x61099 0x4dc4c90a 0xc8944 0xa20c2 0x1c69b3 0xe35b41b1 0x1185c69a7) (l 0xe347a9ab 0x30c0dbe3 0x30d4881b 0xcb46181b 0x6c085173 0x15dabe 0x45417906 0x9f173) (l 0xe2c7ba9d 0x7488ca21 0xd58f7 0x95952919 0xa948ca8a 0x8188ca21 0xa009 0xa17e) (l 0x14 0x20 0x8f 0x9 0x45 0x134 0x6d 0x1e) (l 0x8584371a0f087145448258c92d8 0x8581a71a1691dabf 0xe3021ad9 0x718b6057238 0x8584371825857461 0x45c6115e4e0a2225 0x8c210c57b8f 0x1542d928c26457a35) (l 0xbf90b 0x17f43cb65558c2 0xbfa1e 0xbfad93fe800a32aa 0xbfad9 0x5fcb911928ca91c5191 0x2fe519c5ad7 0x5fd5c919324b58f08c2))
(n (l 0x17f 0x19d 0x58 0x2d7 0x226 0x147 0x193 0x3d) (l 0x118 0x5b 0x12 0x2ba 0xa4 0x220 0xc2 0x1b) (l 0x42 0x10a 0x32 0x57ad5 0x460 0xae 0 0) z z z z z)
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
(n (l 0xaae849d849b8d259126602dec091108c251968a4203580a39805ac792b20720338091e2be86d4049802bfd7cc48b0ad40288751025a054829459415ec64e604ffc8bf91a5892f43c3497c55901677c49600800b1a004f96057c457c1bfe80adafd4f56aaa280ff2479b41fd4142bf1015710472311488432112a36091256124e 0x8523d51e8be86128227c42291e818098060f9cd86610861f5cbb4b36b1286e2b02fec1d60cb68017b3fa80bb8d2cc279127ef9019bf92bc82e5b615d405ccae256d0e8069f53054356172225245cb4c112bc56951408d90565052905714b34b9cd120ef9e403f44bc4e63bd940b543c0176ac266181a01361623cd4088e2612c 0xe0750c16337e18b143e0341460227c422961680c3824095343c0a76aaa83dc2d47b222d40085ad851b16772c3e20700402878b1b09f7cd7c9729c10ff1db5edc8880004a78642be84a59117e2b81900db4ab09b691a24e269128eb30490c00245ebc4881669f606240a932024b306009202c620cd00c1848013e0d003f748057 0xe806f0346033e589054239019b05e874060bee000e1500cf88e58b00cda0b417a0c14b8fb818a2350ec009052c3562c81d0b7b01f61d0f74007959b89ff0b4065c257d85212b6c312c280c9be21148abdc12a8c04412ae2ab654ee1e62c1d9f60314182031e58162c82144c89017a0084620316007f16410a264480bd18081d6 0xb09f7cd6576e2772b7616a3e1097709734e5c3c12de0b93a4f98aeafb8462fc1120d0044a3006ed872036e03565a5fe201b301af418956425ac0965f1564059d79ae5be5832f7fa1505f15645628e1ec88b43100bdf2cc478cc9bfc1d11e84b380d5b43034e12c609f7cd6813abe12781d61a8c000423506280d1a0a5f60761e 0x58d01cb0c4fb001003f094264d13b844a31f104c784c58f547a2130e13068350d5e86172749f3122c0e38905f402d47c28793981c30c4628cd30f425fc0903a59830049016310668060c24009f06801f9eabe81e8812110cacf7445a8012ba853f504bd8d2c9a704d1808865645ada82315e4657f500df84bf001c6af4324bb8 0xaa403756916490414a57d1f0a1e1f2852a143fc89495739961b60a445a62ab144267d07a1618c31801d70ece8bb402519c0ac5912943d8b02ce6dcb1881578074d89a2bf60134be2b50899b41cb12409002310922c680e799a59816f603ec3a6e8c49090c5988ab4b132e6680b20b43a15e4003e2280e5b105042621b9016034 0x78b2a590c9ab8992d5204f88cb39b42602c8571325c2ab7663481162ca145bc3154d9bacb41302134b10fc62ca125bb2f2c0659cda07d21153016bf27dc4d984d7b0252f09ae10426ac269c077c268c317907d5604bedc03b654838e7ca4c8a403f5954501ccf82b8887415a96858ee530a905698a402a20039f6318aeeac08d) (l 0x430a92025a05200a908c08864ad24b426b52009b400d639a1c0afe174657c037e1ec678b00d3df0b11d66289674fd6517d9c03d6da0c57b7152b5bd8c0cff26f87eb40c2c8914eb00f380f195250fd9c3f1151661e69654b1e2e8e44c084d3456bf3e91c8981bd2d029840b3c6710925a1d6547c16401ff6403239854530b326 0x31df1a458183c5ac007249068b18507a62b74ad7e893edc01b6afa28806e41fc6594ab09b6218790caa602d0344d102a2c4bf419581ef2d287633592683247daa58b420cd5288453ac689ce368d2017360e3801f100e45a40ab64d72d02a47d2849006900668d2440a517d67221156902ad9358548fa4b00d338c924d144be60 0xa598d3823a71621d58dafb1c221c50d2c69634391802310303e38310883820663043696a407fc63fda03f5344fb03b0c22200110da5a9206b6a58c535a1c0fd96b4357417398b5b45f4d16c5fb21a53d78d0e47267ea0101aa5ad01ef01f711e8c8f8b90ca0d50b47590c2689f1947a28350b4e0807ccb523ed1f89d67d4136e 0x6da25e192b492d09ad480c4cacf44395c52c76821740d600046700c79672ca4c01907b19e2c01b89a29c41a96b5f33862c4758115c16f41d90ea689f61a2e9071cf55c116950fa7596804df99a0c4fb15029e5385bd2d69d270c5b92c468ba4fff003f7c594e188804ddb1f407cd8f287902035f5c3285a7f07598eafa98e2 0xebadab92c107a8e020b2bca307e80a990a077f2047221a4a71624aea040ec694703647204e38fe46001a02c17dc020643f951cc69fa21f50e228bc1e335fd41ce18404b8080d11c68904e1813d97be202f02cf848d78bbb3d51a83f1505bacb407ea48d8accae204798b5ba568f0a9bd2d0035800118b32b39652600c8679b7 0x92c5fd857b145f037eb88945e2f6e1e1ffe01fb158a632e958da41c898019b386d764380648883580e9581c002d51008d4088cc5709520272c074d9222cb78e2a59bb1a344e405697c7642ce1c8598142980b180bb80a36eb1043e2cb2410d82a02171a8221c316e4b1051fc8d3e4c892680b953858965002d12d42c481099d2 0x6411288a7e61a2046eb2837062d89db190e08cc4aab304a20f030ed8c7f02098088906eb1e408bdfd2ca06e8021800bd6264501e1248344716b92555236f92a0c111068bc2ed9a8749c30374010c005e89244504eb84e9aca09cf7f00b7789e15822b02271a710ac952e49554182415c60dc42bf805cbf4059b07fd2ad23185f 0x13e623d6f85d10b5944e3201005e8304090d690d4061b047e4ab4083ee4185fbf8fea7d044c3c185dd65a0b29300102bc25909ef340655c304b322003219e3642d404ef8a011b0476891420962604be4110889478afa101147d6d50b22453ace20079c078d0113d6589f2089478afa0279c278d11a042e0b7648a5cd09df42c9) (l 0x22ca91e6b2858ba25d1c884d367bb21059523cd12e89441c23cd2cc03be26b5d15a459fd63390419f485ae5250bef838e4eb2950178944f0aaca1110942baa5690247106216ce4ea732251c502897da426b969932c111ebeaf00ff0d933c5d12ccbf4059b4501a20dd0043007fa20800fd978d00adc3e91bf8717eca681e093 0x32595a454da01358e052079804330a11ec5abd9304e5688d5c71d6200b2b5c71d6030401001eb3a7eb690a4296135ab0ad21f425106563881293e962a8e43acb41be16d42d611289c3313ee7cd72d5854b3034b5268f8c1c8c61464df04c275912af911223cf135f932942d70990bc421f4ab449c8950f1f281187c9850aadd9 0xd30fd47160f08a0a0b1248344fa3226f85adc31daa6991101ee9930bb64ca9cb1ab749f3386245c3c9cd2ae064f1417c5ad765f3168544980320130f2064afa40a25f8ca20fe3fa9f4112281c280c59ec54406a8c6028e62b0a281e2a02491de59f2a0329cb452101a13fe3c5404af2ce8734cf841abfc887509fb024b052be 0xc64a49b700e4332b5cbfc8c9631825b1f297741528a1415a46220008d4ff289d0a1b140d0d0148f03360b142e8994e6c33084956a3fa44509812bb0e4283c5a6c02b4a04a62352e8a2c2d28f750da6981d29a024f7ecc687211bf3088820f449278819e7eaa8808acc9e159a6186c11f90204bff0b4910a0e94d0127bf663439 0x7851002658c94b70fb437e72401047a323d02459bf58e58b5c52a8ac0cde5e95ff08c26638cb9204ada045904528bcadf948150452a520079d585a9f2d8a5b0ff11622715202096b104469032de5a8242068511812fa2b4ec0875152e404da6dfc4c144c91103cc6fb2295456066c0bde58978489001e200a1f134a530a5204a 0x81069b1736098a14158b0a9198228051995af48f6445accd0a2f026b45e9da20e85158f4664824017b00019ef314ff26ab417c72c6316bb19f91fac3364b9cd26232109845a880a19f695002674c50644f226d46840d6d0415525ad43f9bf22e406ee3613aa34726b50fe6fc04c6cc1208863de5aa2d481a26d3c6d16b505139 0xb0d6212ace58c32b7cb880bf204f65cbfc8c962198e6e813bb364bea8c1348770be2421474ccd1f681398f61acf8e203e5e3aa3806bb5ed70088166a834d86572ff2026f325d8c2d762d7518cd065219a091162b60b423ed470880f97c00261ec81318e84405a10073544f7ed0df9c900411e8c8f4092d08e8668a2e5c015f78 0xa03b070001eb22cf13408d54688fc3b40019da5884ea189d022318e520ce92c89de2663347b10952d1333f9ed2029b1358a6c601dbdf814a3f8b97f9192c14b8149b0641b6d1338ea33990ae73940a3d192b792f01458143b9452898f1f451051b89f40a0d9c2a4028cd19e4c7716f013fa3151d070148a4801ed41a05b87787) (l 0x1a16c350415682b1c10443bc14faca5b5ca5934814a46c9031591b23465c8266d0a40b5292d4a13c90a48328d1a02158d410541a00459482b3e5191e15a90d774326c005b5efce004ea3f899852b3f44d741acb06a331ca0381644d00f621c6b02b3985205e14f5f2c6a8b533e59e2c4ba914e0583404252d5f9ea001c58548c 0xe92ff7c92fb7c10237b964bd88cfb2f77210b365e6cbbde84bade24b9dbe42ed971bbc96fbb8c7290b4290c4f2055e3a05025b11ba8885b6ca2e3857e2d012feb4357eacd145cb9202ab3fa88f4336c0228fc998cbb3d9700054e05468914e5e7e89ac09dce6a2d9a4c6ea3604c24c9e51a25b1a1214761c1756c52d813c9035 0x65d86ca656c5fd8cdb7cbc2b327637ec6ed8ddb17b6646eeac1b5bab0694c7d93598db82b82b7eb1b7636ef92f92c6cd8d9b1af6076c0ed871b0e361c6cc5d82aa04ec09d830a626c18530f6356c6ad80db0df7f94abeebeeb5cb62b03558ac0c562b02d4c2d983b1776136c69d810a34ec68d8d1b3037799cb9cb0d36657d57 0x297c296c295c294d01a149e1c97ec0e2a292c38281b30dea291c372d201b555d437a8dca36a8daa3628d6a3528d2a3428caa3228c6a3128c2a3029a3bb6bb6bb6b16b16b16b1636686c0dd81bb037602ec05d8e7b1cf6056c0ad8e5b1cb638ec71d8e1b33f781781605ec0bd99db34b34b3376666c2bd857b0e761ba997b0d94 0x15de2ad45758aa515ce2a545718a8515be29d415b8a650566295456d8a4515ae28d45698a25d11142a2b3c082d822159658901730ac702132b8a0f42b0c2afc2aec2adc41a8ab3104a2abd0fa1556154e1546153e15368010a97116b93a15268b966a854785458835150e150614fe14f614ee14e61f945378535a084299c298c 0xa9c6ea8b8b0b870b832d285bf815185bd85bb85b985b79fd42dac2d9c7b216c616bec390b5b0b575fa85a9bf2022344003f6169ebfd0b4b2d685a3977415216867f9628ac6430859f859d859b85998b45165e1656164e1646163e1636162e162602ee161e161622d0b070b0301b70aff0afb652b1659a28810af72ca85798ac5 0xbc8b2abe9155185645140cb9135184e4494611860f860da1e0c170c130c0f0c0b0c07438860185ff85fd95542fdd6805f980ff812185f785f585f3a1342f8c2f7c087c7c28bdb1eea2f5c7b28bd30bcf0bcb0bc70bc30bbf0bbb017b0bb70bb301570baf62685d5812b85d385d185cf85cdb1842e5c0aac2e4c6fa8b8f1bca0 0x53e3e90ca72b6a328ca8a8c9f2a4a326ca8a8c970c930c8f474815d86458643864188d431fd7f218f6521463b9475031e0bd0608639944518de50d4635942518ce5057454a028163018b1eeb0349dae5493953ed0c63270a317c316d30062b930518a64c1492497a8c4f25ea312c1a2188e1886187ec950c3b0c370c3322ea3) (l 0xcc228d0f13c98051a166054683815797d51a065f5467f97d540d2f4a33ecbda8cf72f0a33cc33bcbb28ceb2eca339cbb282c32e6a338d9f25cd466fb4051425c1466d866b96d519a65d12d6a333cb5a8ccb68c9695198e5a546619665197e5957334b2ac32b7c2c6ab6ab38b0a91e815f865d865b812da29432cc32bc32ad092 0x61b5e1b561b4e1b465790d9f016f42aa104db28d9b016b2b086cb9b351b26c710d8f2d086c5a1b4b221b0e1b061afe1af61aee69d46b99a755e14089a35c750d6f342a083c35ac359ccf28d630d5f0d5b0d570d533ac1a9e1a96c68351c350c34fc34ec34dc34cc34bc34ac349cc528d230d1f30ea346c0a3cc228d17308a344 0x4b1f29ec5da014a1c5e1c561c4e1c461c3e1c36c290e170e130e0f02473bea382d0b25693b8a056c06ec381c380d8ba1bfebf10dfb40cbe87d41bee1be61bde73972b437ad80a72d46f386f196a4377dc037e0ddb41a8f550ea3d1600b28512204763cd0dd70dd30dcf02070dcb38cab321b8e71146e186df9c251b761b6e1b6 0x147638761875fb4143aed0fa8eb743ca3acd0ea8eaf0eab434a3a9c3a8d0ca8e9f430a3a6c3a5c3a4c3a3c05fc3a2d0928e870e83026b0e7f01f70e7b029b416b97282973c439dc061c39cc39bd02a8e6b01a760e9564399c398c397c396c395c394c393c392c0a4c391cfba8e433ecba3ac1902970e3f0e3b0e370e3301eb02 0xa603c7ca47c5aa0ebb38acfab42b8fa308d40ad585963c4b47d287bd5da51ab70555ff1e368f9552f6f5612e3b4e17945e6583d5a25a0c163878b8789878787858783a4551e06919477fa4651df69116d2484b9fa909477ba425c2d0ef30eef47ca3bad1ea8ee747aa3b8c3b7c3b6c3b5d1c28ed31f0a375b2816a1d9e1d9689 0xd22ac6b11ab72a63f8ceac3ab10b122c44ad2ab14a37a9a5b638fb299caca28e8ab717b50003dab02a891804172b08a412998ac928e4a0b3c83782cb211ed1ab5aa1728f27033e0d2b3ea1caff94165007919a270494fa526d5c3400c02ae6562aeeb1e062518d4761558f068056284848be696f09856b8562a188da55afca85 0x2dc05fd7831f55814c0ab06a0b3c83782cb211ed3282412420c4785875b81d623512bc33ca8bf283000e949804ef2b06a3ccd1fa2b163e5a4a33fe3d41d222543e15c20568320155472c14040f2f73803f6570425b4cc876994c85228402b06a020ae540f484b47b3583c210c9812f950182faabe28ccac2ab0ca3cacd5fbe6a 0x32c12139a5a8b7e64077b0ed1d4188d80a14431e26644e6543a9950ea407a354ddf821c85efd0c1b5070f002281a9c6e190441941651d55a4506105acc43254db51d8d32806e1b033132b1ca39a846a692b30a3c2b4ead4ab94a3103b5951a556a147a02d34601e6e10d63e6580f886a7d09b1a35685608562d470510950d43b) (l 0x22082e0f3b36443d635880e7953140f1e02804269ec4f71f15ae3028b350886aa6238629904719e9267698340967f7ed8da888f892ad62b6ca5120dd60050955a9512fe404f9fb4ca8df8660c22856a95ab56a160d564147556386a2b34a3d2b56adaa890a1b2b10009d418b221710c953294021086a948ac761b6a50a218f13 0xa03d079f9b047ce8c3e6586b89b1a6532d40c528bc760a432013894f6540c7c314a35a8ec1e065a8a01d86ea830ac62b52a63fba80d8810065080311104c2284fd702040011b03b0d62bf2a01f8b83a80eab00963289c66024dd58a54421f0b207887c51215ae26c2cd571431185520a2c04a01c106a8d384466266eda8c4611 0x7a18623607e1321ab5b90086c5c204449042b91667a844620ec7e01dec715a4c426585b8d52b5ea1604c50ce10564d4785638ffa9aeacea8faa395b547608c248ec188d5715ab58b072b22a3b2e98aa8567ba152358a5983828510c445684b320a7e0310a14431115a1990590ef6c2a283c1351dd5a65125419f61902d75301 0xd6aa702e1cee55436821118293d55105c691d4ac720451e8e188d81f8146a64440aa9639022a36eb5f987182b60b0aab30a3eab8ae15a8e6404f9fb66ad8ab5ca6e2b44a412e9a9b021eb1ac4054c009429b356f56e610c4517851347c2c849831f95af56b5614565d47c50b14db568548156c150b518c3ea6928ec64d50d531 0x165c5d9368aaa07a59e2358aef285aae1be9a84236044921eb1ad02080171531c6f009a6a3b194504f4f48aad3536043d635880a98092853c40890cf484aa69a8ec03d59550cb68a16a85863902298ae23220514149af0ccda0ec1d54460283f1740a0084b95269d6e14681c5aa8c7204551dc00142e0b6cda2b7cbd034e5956 0x68ac72075179d701e2adaab62acda900a6fab4aa42a984b022b8be0e3bdea11171592c55b55345462318a8ba00035008005e20476c3c814151750faa04761caa312325070b9a2ea10ab18a1c0180b84590a2b89b273301e075b6f9484368a01fb1c81148ac3638ce8aa61d0846281789432da2aa83e542231163487260909c29 0x305467f36de3356cd5b456c559b52015e252d14685306b8dba914450c42051643433b9dab6f05015aa71ad6eee2b0891551dd4040402b859b203057a363d4b45481203c343d5cc52d14685306b8dba914450c42051643433b9dab6f05015aa71ad6eee2a2091550101007a16660a9b6e3d02e50108baecde2513fce851891aab 0xa65c868d650f91f0b2f504020b250f512c1401f2299023b6dd6444e0ac7c220c72c8a885f0101f26dd68386d64444423e31083e47c89a5145c3e4dba82e348888847c62107c8f5170e48aad7eb7ae884b3a0164afc09a50f514a9c3770c16f83c41f3a317bdb6537d5a552156045255541f35366b78e9bcb043ab5c4d83c1b55) (l 0x80880031532420808985148e33b128a85916dbab82a6c323988012a148ad174742a328360381891aa87030cf8509158f50a942e543d64740bbc3d4c1fa29d080030461015a6bdd08c22795520a0085508591d02eb238f5105ced453101e9e45148ca3e0f587ccb07e2c060aa91586c713cc6326556093a140f5d2503df056783 0x2dc05f6399c7b565141ef2dd520374a08222072ba41401eae009e495343300805b8f7ac90900705f6399d9a51ed594505ee1d8156f92839e592818051530f058d94c558155f1571bdce5001012845e5514b72adb2b6eada2b3ca41ab1c8294e256a148858887c1b95c80142b2aa3e0c15357684bb1ea3bac6aa411d80bcc87a 0xb40a42a8274b4d80623a4668db2d0789b26010f90c47e054a7e93227282a99090914a94876cb86e52294890453ad532230c55573c17f808320a17ab9ab79c0dc64208089b514991cc441bcab54805905e60e5465ba57116ea1b043d6641017505c49481150f3652a70dd1a43d6cb2b942a210102248330c940049d6a8d228544 0xf633a41d81b2858acb296ab1e1925e8e1200a5c991dd80d1703252909ac46d2c68623a4929484d6168a7e03282bb342dd6ec1adb0903d7c6cfc8ea7a2abff592e55222400e52901d876ab247d51c10929bcac9af2aeda938eebaa2eadcab6cae82b8bf1c2be8ac9e26082836390628a1e01b9c8ad52914b0228a2eddab6eb0ea 0x183caa42324256f15c65e98a98e03d15a83b88f0602982b25aaa9741481b428001b78ae32aa8165433181cd2cd8f6e957958e158e418a722b54a452934ec023d83eab3ca691d9082c08a33bbcea000761b0659702f8ab8ca113b0de2e2cc8f023d9d2c2ad7e7a1220728761b466d6636108161200a5c85ca868b91dd84805ba8 0x1d4378a6c1020075341b103504d50551883dbce919a030f2d2fa927518b036082a0e43dac55acd0796bb26f1554372b110ead8e418a722b54a452a2645f830b030769691b4d80623a4668310024c521308da8c612169705fe8f08bab6cada28303373eae385aa7a2a648a1522064adc2b8de199e8a16a846ab10da38ce502385 0x5b5009bca782e9081efd411e0b1f23c516d596500c607b94fe76391ffef1288291c56e94e756b548d50d150957b563003ea596a83a65bd5713d028dbaa50056ed6205108660c0231dab46a442be86352446f95c85220c422c91d2c3ead1290ead10bc5009fea090cb72a313843189b8500b169764de288288b55508c2a0cb9a 0x46286683c4d9345564350527f03b0f15439716344bb1acc2cb9a1d4380ae529b04886fa8ec6895c2c3a1eee2e94422e2c58a680365885433060698f734b8a873864366a6a4c4deab1c8415a45225532378b1e2966ed28a3e99bb6a41b76a742b5ca4728a4022e2b7ebb61c95129412a125949d54d864aa20a472c7c659750402) (l 0x4cd54803c1d7544be72c3a00507ab23bb0097a16ec5040141daae46250500e94c053355200f075d5b7704ce6ac031339aa600ec386a01fb0eb231ef640de0579d511f1d77d9851f052c58fe2d2aefa22a837a0aadf28a2edfab7ab27284aee0ab80af32e32953f7b94220e3c20afdab1c84d4eb56c54915208660c0631fab4ea 0x61da9d5806f3519b5063e1882e7831b2d7f22a217c8c00810919aa5d6cda831f0c41efe36368da95949b568866ab12828074a6df8b8e01f2b1881419b50e964f46b799aa6bec8839aa420ec386a01fb3414cbe5e0ee418d818ba4e4892a65d359b07354841d870d40326a0f94acb1f11c49d69d2d43b2b410ed58941403a5301 0x6756415d290ec0ab2e56de274010c835543c0cd566159b520d5a25d51291f202c82a7a2c8e87c7a4e40c2c56aa26a892b1038975151f0883204314cd51f1606461f0e93d103e3e0d0939b0c6d795a2e828336a1d2a36a6dfb9aa630ec386a5426250500a3c3a5b5126a1e01f20494c811dc7c6408e233558f449b7ca6dbe45b2 0x654783443914f65a48632a742655a1568d5a4590941ef44cc4538dc357015c252883020c82a29048e442017114f2dac132acca908b7715d718159c216a4c2b40ad12b3aac1ae9487630098e1244219139402762b64a4928660c073202b50a46a805c358fd00684a032b214a0c9c67fbecac0a685755466ab30a1a19b520d5a25 0x31192529270562cf71d4883e89450088175645460a602d06674155b2013996d327149257155a27190e12c50a1983028c86ad5a920b2928e4c219088241839b047ce8d3a4a09c4524da8705462c721653b95b45251590430a823b715419788847c2b12740c54615641023b065e8f8e2aa7473d6920a0a19b52a472897f6a0c652 0xdc3e4d09631ec62324a524e1ac59ee3ad8620a449482c704c004623148024e1a8c659209a626002dbfb45e742b92a332ba6a2a2ed409892286402aefbb4a09108666db87ea299514920c0c2990e278ac54adbab5aa4ba924ae32b88ae2ac8aa311935ab270d4b2012380ccc322ca69c7533d5d15688292a2ca912bcaa0194c66 0x5841d1135199709533ac4ef2a200002a7594031fac72b9a1d4392ae9a9b030d75341b0d2140380caa9111751a28ec3e946248ea2220d95a15101521577d46657255d352890a8ac8a1e1698ccb181c9510d6aeb2361d3cc2890869d40ccae4a8a59d4a2a1a20baec83a32890869d40ccae4a9d4af3194431203150d105e79980c 0x48812f22e06593d08615630f14e8719d4c657a02e03604aa6803c5141d24511551d4416f22833f1f6a68393d614a8819d91d433a8a1e3e6c1d3366241f2e40979028482a32ab56a1e2a6482537eef41b2346a0157fd9640c2cd8151780e8f9595638bdd9552aa461ddc585156a7048996f0ab96b2028ccaeba824ed58e9419db))
(n (l 0x545e5067e81555c1153241f4e4b3f2a3f04396b29b2302816f0707dabc6a3e8d0d3800e4c675218cba03d712402a65d15a88627879050f8343443e0d6cba2b510c4f0f2076d88aa8ea0004dfb2ca0e40a12b5e4cbdf190018bdc36686e1878a1bab56a02a43151555afc636655e866104aa9203632e8860f9f01eb0724750b8c 0x8600c81751388da8a40308ca80e813ce1ad2c5175735a9e0e03247d368b90cd2069e4654c2c86285a34a09aa244eb05031a5ca3429c6b57a3c8e87bca54a8ca8279c15621eab5f8108bfc6a51c85d6113110f2990e932b9ca7539e0a34a8671eabb4a2178d6445ff81c01a5a695367ef4034708c92406c8f17fe000435508590 0x1b4a672b6588aa28bcb2af22c86a6221e58bdc130dac0cafca8741f76d6d44ee4eadc52a504c7db87d981ac7d7956246bd6972a1ea832a30aefaa34a26024035707406a602124080748b24a555df4b551e40dacd8151780e8f471515508bfe97707d5a8053c1c13c501b064070558207cb2a7a16b7559a7a0e01b2e4034f23e8 0x3f5f46af8f1bd7966630a8a2a8ea22dc8ac1b59b02a2f01d1e93028665b641f9e048996872b4ca0162988ca390000d0a460eac7e586150a03f1daea35bf12092877d8a82f8632ade9b20c869959c40d8dff04650c506c12149887e183a035f4ac91a580541ad99b418ad710a81f7e9a95b377d15c4f0f768e2804a23a245d32 0x173262838f0c3b569948608e80f54890fdf6c499201299d490a1e76d4bb5ae8daa32a0619b5e1dca10bae20095f45ff850bbf4a18a181402caa3ebd85230e672988b05ad06ccabd0cc20e092036080d8115c87ed81b399643f5c0b8cb97a03028b83a1e1756552d804886aea63900011829921a8a3e85231d712090a3f4daea2 0x441c3c31c8002435147c2850d009848ff802a5583f9d35a9b1e0526b7d2653110f2acea91648fb2a9baf530a55685d8d20aeb4ac82a3d6e8053c1f6042001b599a4ce22189e35e430a8fe31b0ed6b870900252f4b6c80d8db120fb6c911a56752428c2c4744312249e1adf46d519566d78479db52e842eb89f454394d9f898f4 0x7f8a72ac0088b419f47402c126a7a87eb580b14db22ff280a7ae58a6c5415e055d996ca8ff50b0cf237573a160af63867b2d46432836f03dedb2574813b16adaa8968c35714655811425553956653c556558cd56459154dadcd6a43787fb9ed48bf00e64d9dcd4a9c397c00ffc33960b5665330af4196a0dac2ea096caf40936 0xd00b0ff01bd94f558025a9755b3708807fa03776d2906f0b05fa8a406e6809580b14db02c3fc53d56020e96158bdf430b0cf27f8a7ac0070c2225a34d657da1081b417cf951fd601fc89506de07bf674322b1caa6ab70bc915e557d4685545569530cf455a163650ff645fbd0ab32955bbca4159d648553941219cf1b90e8058) (l 0xc50cacab17baf2ab52955bc4a615495bd51ef683fab01fee023e6e16aa6ded5d5ceb70f6b4afa8ff31fce3d6e8753c1c6b55894905ea11c046504f660a80cbb52955654528b32d4ca55a541c18cb5c800009153e948a5023d5a523d5333a0b017f4dcfb1eadcabd2ab42c92b0ca8fef03371d00b00dfcdc7bfc53d56067842d1 0xa928a1fac5e9980c8aa9a924a2429d008b24ade2cb0a5d524965e52815e1583d4560ffb0d8b30a93ce0009453f573c21682b52354e8400580c92b78a25ae48b1a8d8ab6aaaaa45bbd8aeb2aa2e83a0ad400724580b1a8d8ab6acbab2c26494ce5c800008d5580362924a2b3824a0578555448cb30a917f1123e555546175ad64 0x5e0827b0f362309252516043409027071663bdf6084398098e061924b07a8d8b9d2014317cae90276f149ef050f62c8cae37940af0abc6b9d3634757cb0aac16c558144455b1380d0539541c39b6fce89190030049257094a33a0d56f62ad6b262c38ab1a8fff3f9ede2aa2ba1a853c8d5649461f95d204e362adaa0efadaaf0 0xb098c0072016979742594bc2151e53b2130aafc80edce665609ec59a37e2d7bf0d2c15fa20516b462b8be43a07269996c62e5fe464b399442ccaa7ea80658018525039270200a482a08e4edcb3649c36d4592131190cd96da81c79e15410401c5416756e7d1bf5f1474008105ed18ffb627b546e565153adee542135ca1aee48 0xcc12e23ad535589541b51581714075e5468fca46780142444c587d473513965a5b894e5b5673464899c6196cd202c3520c98bba9695b80cd6e08163a6010172c7fe18a138a907f8e6990062704fe2693505219f23f19004c68c89a5152dbd0549774317901309804be8ad454a2ef26920c056e0566e691d20e76adb82bb100f3 0x50575b556e571564e560557252ab7a9542b9aca8a59083d5a53cbbcafa2dbc6806aa9a6b4a030511562a56282b08e01681a55e5344a5e57701cb8343588c5650ca05f393ca380f642eb0f2cc2b31280ebd1b80a0f901b40c2090fabbaa55687789aa022c42a18acd0a17288ca45b8569323a2804344ba84d504c563428ae491a 0xc4003a025a0b009b88a2159d65f4647f2428aa822fd5b5ac0b007055a956b51d157554d941df57545670b07419f4622ad056139001710839b162b675b427d94136d8b42898aae2be2acd2ab2ae22ad4ab5a8e8abaa9648e256602939d61758e03a2c08669568556576b4230745241134a4e28ace542bd2a0eba6ca31b8cfa18e 0x57d38bdc0012aacd2ad4ab5a8e8abaa9648e3566059a1097b22ff091d437156c09a55ad51a462ad609811d5e2120003a3425fc906a53654d750214460e8a00217590955d526fca857a57e6039f44aa0ebd3c92d61acd371bd7f59955e95050baac2eb1c0745810cd2924d65c800010552555600e8a4d2a22e4e2950af4aa16b3) (l 0xd781018e04019b423c01588549b78bfdea550b02a0189cb11ac34ae33b88aa40da14828121a00b27a8a4e7510771c04c4cc204134a542bd2abaac2ea001b6026aacaad4a3a2ed2906f26be22545902b687a0249454290271d5e08222102333caf64001a96a36d958239598a679444e48042b468429b2811f9f080f95d5073e89 0x2b047512dcc23dca4e21c022a816a202b68acc1231282b10e09ea262816bb926951b848d4322b045514c46501118a3083804056d1475503d4083e2a8d3886aa504d585d4c87e44c40e9cd32ce1248a34550545e444c2938138870080ada29cea26a628baab4ab724252314d222cb1c02b0dc2dc071443552823a8a0a232c12a4 0xcd63c3f4768aa31e490a7c02c7013619c82acc067589566244ff8a0aa40da71428001ab8a307beca0994547651390c0a490ec0d2afc28063d544165d59a14ec500827aa314075eea06e0423ec2b975448d314cc015a5a7db81043c00a02261c2eaa517558d55ea550b02a0189ca3aa897e8b2b4c906488389575507560bd40c4 0x4f6314b604f240d4686a082ad05638208877cc6a28a926ac111569d142a380f63f2b1e0704c6ab53c688d81309d4db7cc6b2d2064a63e6c46f43bc5250214be70351fc291132cd6a51601b902f34e80d4ac0701fc1455a01ec7614f84c69740d4a292868b557b62147c22c335505d18558b9caa1c87122862a24ab8de010a150 0xfaaa70b2aa80a898f0cd563fc0a1288bb9a50955055454675519405410fac5ce550ca17c78010f81fcd0801b866a0ecd231c2769845111554ca151c007a81aa212b6ca40dc84a9f0078611531c0d423c010a24282605a1c0d00f61b0a8323e0160819b1310b789603a881e0a6c2b51da70bc1d98d953b9410212a7c0c20e0869 0x5baa5a9d264011115495142a40ec94a83b74f8a6cfc78091902039124b30e90da53619c24844c94afdd161a933039124b30e92644000d81279c0105920d4280d553749d4025dc1455bf57f829b8af35aa30a3eed7af57fcaf56a101883405fb03d64800400574840f7e3492a548dc679155095318601521d866b04c43d858558 0x810d84941a9685504152754a5481fa7d5883c5054a9415da1ee119b1e28f98c425496f920010c01d84e140558f24b500fd1153d8db2b84a50a83de7a22f501541e39721baac16932b880f0c487828a01262dd2820505c003f4bbb2077e0d004283bb5dc2d11ac49d40e78924c402493a0004900e401249d0980555fd5447da9 0x35295ea9eaeee93c5009098090d4a99120436946374828aa30ae37c940906c12648378d4bd6075db602d503bb4ca9967041414d8200454af54f577749e283cb168908492a24807200924e84c02aad4add52d4f1e02401c84f44911374966102276a28aabbe8c2b8df250241b049920de3bec7a51a965551af66b79240393a4b3) (l 0xd01e99235525c8c40420d8fe00a50e96185577d2e5f0d06facb40b1f1473bcd20582d428f4e14535323db0496b35a8c844546958f965e550d52151355b8507a62313f848d41e7836074021014a1d2a58a260242bae9faa5ca93a82aa09acd6a8c2874208ed6d44ee57a800a3f6c82180f54f151c5719e2b50e5430b0ba820eb0 0x415dbca07c6de90e6a24a20a635bc547c82f86da9b2a702a83ed938307be2d90d4a01126033e14203514d330554165051562902c16a833ef4b79424ad7d1abe2a0be1c0a0f6d1409b4413c64299ca0dadaf2a4b505db2050e0d265641e3629a660aa82ca0a29a0a57a20962f80524902a1d46f0ab20507ed4f403cf03d7131e1 0x423de806ca1942807058a74b07aabfe9c2a0dec1703a0081e008407a029453f88140381a0a57a99917c029248150ea37855906a50080f0c02aef681e39721944995c436030ab05924318600ec032efd2ac7c357dc82f8191acc636a4f440f9b6a28207ceded09ca480c2a490c01d86280f6c6c79368c85339482d81f18a2f5f4 0xacc2aa32f86ddabf0a9da884df5b8827218d4021243b0fbaa74a89acc0a6e2ba86e82e16c094b7d5be24e544e5489520507e607de07d6013c1656c808ae78e0c831a660d4b33ac884900e4272165ecc00fb0e99b273d0b35d4da5f881b28650a01c002760d80e41a95f95fc15906a57500106a5928272920490c0032f456b0a 0xd0800312137446228a4719f7b439182dbc3d03516c2272839456514152846478042486315203fb03f76fe85216e80c25ca4300e505153c3c88c95285647516104ad06ad0b83795d403f3564a8f7e4d52325486278790d91fb507d6013ff06f8893321c6d5159450500dc64522b0d80e038186f7ab252456c1272abfe8a28d8b2 0x5429574384ea560b6d4af70bbea61a82e04269528b37d45658b1574290290500035e5433e0d357e162e2dff57e55c2afb8449bf3f923aaf6a79bf8a391f14520e9c41ac692996a419d0969eaf04924702a087049c0bbc2ac836a8064006512378148100c1fa29d08071bdac4f10514433804ada4f0f206d513903ff07e80c529 0x1d5315151416545d4a756f1608544eb019a2ea53a8208701b813fd6e01687040c20e69b801135568170813525115a896aff2b88e09ab012944e513d4da14890dc2618c1e0a3537ed56af3d54585415d5df87141cb9c305009a9baa12a840705c3705a0585290503ac22ea49ae829d47001a883793157a8b7212d3f570ba8d79 0xca832811a205753d54565368500030cc2c46aa1f1c7598d517507f6dfd108710833240e841fc102d41ac34e41ed41ac4ee0caa54a03aa62a0b2a7584aee1a8ca0a083b81fbb7f4430b7414289c4cd4520184c5410505951750715c855a9c3951aa8200b1d603334ca045aad6a3c08ba94848d49081ef0cc545cc0160534cdf75) (l 0x1180a9e2b53dc4000282e50a480342b2c50a000100042a54505009613514549b7c78e33810081e5512829f01bd66244ff8b4a2c29b4e28500114b97f559324bc5115183c12211cbacaa18fcaff2b7aae3a950a09a970b8443804d5370b70142b006b13944f58ad4585368520a0066040c31c15de58455530783804856f14141b 0xa8b09ac84dd1192a29182dbc1b2b710c62a43b00111950795ca5565484bb8748ca8a6b8640f7e647a8ffa9890aff0ea90931d2e37aa9ca19804e15108f03de2101ff91950fd1b9b101b3254bf12103d750e55e155c4008e12822a0e2c3aa6cf94e8c61d804088a818185df958a94845886fff80025d571bfac3faa4df9b5a80a 0xc343fc9236095145e76f0011c7524c26a63fae69d64128042a545050096135145547706b0153c5485c784db98c5487c140544565d518c083f6a07f82808060fd14e842360e15635a041002e092023321cb8840d0cb4789c7880721ff6491b00a29f8387f7300e39bc0a424b8ce282884b8f0c62a4458011ca556545a5020412c 0x6a14f5fd373f2ba409e2ff28147b5695564500be541528f5806d5195e1903def514a59890afea6aab0a37a9247e0428c5ca055451499a990213e295290e04ab86e104c206c1d50715bc004465403102dc4100000f8e4accaaab00202688ab988900242caa88a04abf0145109b012aa22894b98f11120a2b804982a64a96ab5ca 0x5c88590d82e9b26e7aac07fd4a17083ebd8160f851d56385ce8b61735885420faf667470f2f5432ad2e226e865541d0574ce86b964f32e685741565fccd9f452a99ea0dcc740930b0ba01cd8b14db3675b4212d18700a8d480960755cd5ff55dd57655d5420d9cf59294c871c157c5595420b8417221658574c5321b9ea103e8 0x902a28c5758e4b23abacb2c2cd091875317c3705565542d678381633345480dae6a6eeca2c8578855b6a4712c04b352f245fd373eb42baaa51b55b8bf00013ded4857535d66a59ad7dadaf425a1d557f4dcfc5eab13cd4a429c25a8e54006796629795417ca5588d7053a0b328585d11c20d7c7054cd7c508365d55765082e10 0x15660b1a80c5fd48d57d94d201a90795632528118a9b421d422fc2c4402451533e0ee3894f9aa52bae3608f305f64e203dc0291af303bd4705b041809ac78090d40b30203b280c5f948c57d54c20194879162f5520432825f7584c5484c456a9356d9c9a5299e6a856d7a08460d94d95d910c4e952bd4d28be014838088acaa4 0xc500c8c5719d1346f28988544df346004b40659eca11e600bee046749a920490c5228191980a237571bc43e167c252593956751f14032805223653684628a48577a960758a9406308a492bfab391cbf6a9149d7f33e54027229c6bb7a1392989a85053c9114e619d0ee539d65a4a60ca9eaa772f302ed4213ac2d06009b3994f) (l 0x49457fd692497f5542092c91eeacc0b34212f645fe1237156c3a82d2b15a98603185524d5fe5a0905fc54ccc4a0194c1410410aa6798283d94ba49f1b047c01249521f145201f9f06c127c3c91f4afd2a702ed1748124d823cc9c4a98e071d452b5f824b461e60154cb41640cb3d9442520da0a4be7216635ff9802fb8102907 0xb4436dc5200bdb14842f906b0f602818d133f1486ba9e509059a1097b22ff21a602be219e2196067c86392558094ac500a7c21868e061a23e22ed88594d48a1daa8128e542b5261161d02bd4ab500c7094ce610bf027711450116a90bb53c580cf0633f1511795147e5085c85b846f0d7731a806e4cfa56b04ac58b10a80c619 0x663c977465455598022582239f75ea8110dc7a7ed4871bfc38bed92063610fdc723a9421d89f5c627e54217925410ad4029ec18c33d8fca10dd482b3feb578e6bd80bc494a4a91e7c6a1cdc03f8094ad50866a85404f085e4953f2a10ac7b38c5c4a4f8d824a52548f39ad3f6bc5a77048acdd2f8846dc7421be2b1602549552 0xf16b3751829b53f6aee0e8521de8e88423587b0142267e290eb4d4822baf6084801c8208ae3b54f8591d55cf09023eed81ccea06190e7544a2aba05e236c229a9058006caf208be476ab66ad81ccea04229d4a7c297ab484d89fb536d5f958c1108b61c74b60b8296a8241660410ad695571ec81f8a872844f171f23aad6aaca 0x4fda8463550d2b7fd78f4117dc8a49517892948e2845b1abee62964804d908a093fd666500cdc8fef81029006312a4bac04b6130c00ab9108451b549525ab8f443ccff2a58938045b1abe2a20207f2adca4d333e5500530c06310a4b2bfeab104e55ccaa198056b2593200aa898998414a7eac5aa0318752556005a8945fe554 0x55381f8aa00881b925b720c810e491f8acc16f58bdd085c5273950159a908dbec1c6a1cdd0356d143df2256044d0a2b7c9ea119c03f906b32a8c45208406316a4cac08b7138c04ac93200c290ff530a5d204a7c21f63ffc87baa2546bf4a3b6a94af85e55c1ab182ccea2914819018c52b0512c98580d6d258ac0ca5829a524 0x9508a25964a59a968a119c03f90aa7fa82456725fc520c66a5209bdb1c5cd2cd8f018c6af1a873726d651540c08ad9819702da28014231a304ff2891b389609522958d57cd2a515d11071e490156357b2254a4538a538235fdce55afc0311c0ea896582962a8f2824b9342b204826f254a10cd53288df03af16b6d40e3d37a8 0x1d01a54515fd50b15761c0bda1b65392e51173f38a5d8c7a9bea8a2fe6fea911b54aa8d7c74222e65bcc2c889b48005b54113c5c7c5be442910f281e71aa26af80989982e2aa27a6645ac08447d70515bd155ec024ed1354814125c9a15906453352e491fea090f7c8b58102b240d62816457411acc31f363d52c588c32c885a) (l 0x536fe0484a5a805f04cc0085b11f582824a7a018afc0457998954230d2846f427f39a6e3c33577d60e5223e5abc1ad6e5629653511d10c2dd07ca27149551d5fc058a102232077052c501590ae90352d94b252cd4b456d97689c97288b9f5d938a63d4df53f963a034a98aa28a442fe6fea8a5035ed0db2e51173f3929c531eb 0x6b14ac8ea28b978a5f3ca7d90eb2897eaa82eae84c112322c95251415035048dc208bc70282af036144f514149419dcbe09cbc920be6e119754d14f24c6a65aa50a5fa08ee0914d5508e6698bc1b74a0fb85e25283c2cb7001022ff4855a44e0046411ac78a163be8008b0a2a2a12a21d4aa62dac142d876002065495e550980 0x91371133027316688978be53054fc522567f1c23f9a174294564c92b08af62ceaa01b2ea5ea94aa4fa847b4003c94e553b02ca3013e01612e62f28c67448228208d551015045565dc003854dc4f4b93e818a08a5f05058bdc4389a4ebd98a5bad7a4d0fe758c0a30aa48150256c360e482006f3ab24abb2846f427e449c1afcb 0xab1abceb332aa6167866bb28060438a3e4119250281124159c588e1050cbd8b0a2a258065f294ca502982b08a978b14a934f33a99ea962916354ca9ba915f37aecd2bd2ba612f4c42238414087469115b566a757b34a9ba915705888a9b7425eaf6447082914f4c0808f2296acd4dd77d16394451c450cd9b913f33ee44eca8b 0x4241a11558d564536b859565500d93091e08bc70292af04c1048b098081698685eb17d45c5710942907b340122cd0286c597c1337f60e0c621e20a284e710acc372b80421a08093a130dbfbc0090e52b54dee61b082892a918341cb29ad40e4630c02a43b001112c82d92cf1128eeab2abcea01f8483422ab1aac8a6d647aa4e 0xf3e706f635a1b801795781658b4a87aa481501b0c21263947d10c01909ca27152554151659c0200062f77a009062ffa765a0ce902710942826460d0628c48d0286cd5d2409515130101c4250ba7afe93826c1183418a3124f0b3aa04dc00bea6aa880a2f29949c087a8beadc2075c5d5080094902a06151814e8f1715657889 0x8c82045bcf32920a34350184884205c107cc90522d6357c135c2209564c55f43180f26850f860a543d5cf38b3994e5590d5415551d1555217c3025e4a5094ed388192d7285680946648127db12671254e430474126dcba6e7d55557543753915138c964a551d561586d51453c88e8860497049337ef3b22d8a90021a484d9167 0x828242c70f5432280020611d56cb0255832aa8b489155f54404f2a5d445ed3c2e613884cd2cca283282849754ee97a3f2e24a8e55b2c07558a94a2808bb8b6224022a4840047c1173212ef6a8a5eb509564c51ceb7d0426328a5ad0262b24219232964095e0093282a538b0780908aa659156557946a57a15835d54b62648021) (l 0x574c22a59ac48a07294ca354745305118703c4e54030f2049c5c78968f830a1025b9a64e813fd1459514b35c1322936a6ba95c2717503864f5068e8313ba5086127415c6c96c9f1004210d140167b59f3b61caaa10259a7a55002fda34b47aa6891a51e9e2050297994460c45fc200c4435a9869ba5f8828e21424569aace8b2 0x95aad12b46acea962acdab3cb432c00b442a5ab37a841e07ac84a1d6682c7ca99145d2359455e2572ad80907c2f4328412c9c1e141223ca3b2b7488c59355cd2665033b9d1060ae2e0717d4e59954c4238e54284bb167e5129087ce7d5312928a2daee0742ec6422906ab9c1eaa10820268b2575d18a70eec6520de7f5941522 0x2c754cb204c3144b2024e04bf1a55651cb5a956bf64984208fbaadca466c1aff3890e72514b2dc00f814d375828a6052176392e870d69205456ce1d06c9bd4e8f473e8e500cc25dd1495232e4d90748c5538d45d401a2fbe081193528a9a247d51c74011e6bcda33fc8c781ef9f912ab3b05c462a6ed6a488b8414e2da16e74a 0xda8e40c2c687aa36e7d72aa461e575d0cdeb0928629c579994d7740beca1f0b20f0f2b2291ab092a71662bb4c3cac8b3fa8bbc265849538b6e8fa0b2617c157058a94d7fdd95f4e7d1abe18edf4185f053191845c162a52fbd3b5234ecf9cf22346e75119f04c71a9e618994b2be0a0aa30871a0d7058a947bd9ecfa9d408954 0xc05c72a7baae0a2958c22543d742698f494d48d78225d38dd1d4164078a9908e4141be4022caa12804fcbb4c3a554174ed65651c858e41a8a03dd74ac9e527556e538d5355c1a80200e49940601e2a641025dc24117055b9587513948553dd5324010c649081ef8204b3306a6112be6dd07757505901e2a642390506f9e94629 0xa795b14f55698716b229640089da96c9f103c308a996460574940f798bff163ba8841adb8ae89bf93c27844cad10136c135dcca237e6dbe93ef0c1dfcdf904d3595915e20f91bb11b7359e132c71662b8042d85ba4a12c8a6f0267be2fa0423aa596765a806116567f51778f47c148d9885f9c1109f12ab65c5aab1a9afea7a 0x135d597d024d54235b69412238e4c55f431801fb7a983bf902a099ee8d097b308687c156a558d570505de29d07e8c623cba2461aacb475046b40a075d5e509be20be85068c48e201738400a00312dab8de461bc5462c8a885f0d838ab02a652a00f42386213e5350100100e25503d533222cd4081d425009f9769874a8264007 0x55083cd55147dcaced531504b337c9b84517885a65c52a09a9a8ab96d9111f95bb41919891aa5ea5528b88ef5489538542aa2948e7827394c51f04b08e59405089b1589558314a9e2a6b29a6a872a6e8a753454ea53516834e0fd14b00aa25972b142a688271ac75013cca008e6d19fe5973b1bb5a9222e1052b559d5a197a24))
(n (l 0x22d18b5b027787c2f43d14ed549176334cb8550841003033cd5524d1c509d6d0cb85db142006476c852cf68aa52104b33e22ea9a223ae22180099523a60d7cf053d14939cd4a75210f99100484ca970a01950b142a009b26cab64aa7aea838f7162aa584e3596b142c58a64ad069c1f21bd3453b33e04512cbc581168d535d66 0xe11df596a437a708d3e950b88f153d14d956cc50a119d93d027d94f572b6c94c54d18d86ce1254283be922d0aa13449e7a29ea116c95cacc546d2b45a350005276368aa9711c50a71a9b6b07112ca178b14d653a0050a4509eee9100412173be04f377429d552d0053b0aa526552e5503cc547a2ce088d0faf09b56a25b978b0 0xe1d628b988021df39fd49a53b97632257b84ec50841013401909b4e977423cec882f2005d3946cadc03a148f18f2ca85359451f449b4a41bcad51711e4ae37aa582ca7667c9fd4ab52694c5477296cad02b46b02aac6a1079eaab8282739290db18bc023e28feadda0514d5590d582db23309885a2030a8588e2856c9b2baa02 0x90c44ea809f3dd5bf4082205645568875b6c84c634a2976ae98262c50594b2e52013be152aa9be67930a65885f508104290eb00e8c52e95d390c56a0aaa241ed5a155b17a0f871bcb85091e5154dd51f0792804401df2855210542b5aab62f41f03daf6cd0fa7551322205853b12bfa7486aed8420ba5e99274850f25849a0c 0x4eae18c6e1f52912d1f55d5512f0089da36149f537d45a43e0174acaa1ce1717957ed49600410b49d77cea10052344b709cc62a6552e0a80f70085c4eb7010b489f5a1906630fb8645153c1501ee8fab80975544bc174170517560108c8fa98c5c9427f992523d60d7cf45198b47b8de7a28168ba54004ca719dc35d557250b8 0x62005f4d0a0b98a11649023100120a282a0cb956b3506371115628f866952522be8d233a1d500be8c45fc23de059c02282a55abfcb81053aa57f3bc12628be2422bc0d334921c00042e0e5b22b39044c13aab4cadc28b5417520b98accb4f29cbbb41486f07041c6709b828e4db6ca5b1324010c64a054dfb56254f052e95002 0x944210423f6075e8654dc45ca5d2b82ae22b74ae328144a1420006ead69dada5b46a50c45a8c4bf709c42e9aa00804f7c5ea0cad07aa11f73148e05a1c056e55c55029d412755d80a252847ccf9f81af211f172830a416b3a8409caa07085c3100105f5df0ab56fd0f6a78af54a874e005c549146232e32d335d520b88c23319 0x6c90507031b0a0687162752f1760ea8014f851ab460becc45ea00a26515985a0d4a0360a4aa805a30ccf801fe1709059bc4a9cea8104a0f9b81c052154525541bd9c8a481c82f972a142cb7042268a09905ad0a9c2a6ea7c28457a89a2954a10f85070e06c92dc0636480c140c9f12a50e2d20b41a908e5e2ec07c227523fe03) (l 0x14c47e0c50aba92131408214985660df113546976335aa4ea6d0a4120f186b0fa895e74381468c1bd850b50eadda9e729a82619a8c941c5033e8a5d4b31dd5040420006812248a0d6c6053012482bd4c47e0c50743805014ab2c0eacb2980b4a2826e98669503e6b384b0b80029eaabf2b85c62a0da840a8f2c8021d88195955 0xdc5408ea05badf069950f5001733eb136aa87bba58144f942316ab46e9b483155b65a55763cc1065811c11980a26c571bdf61b4290500c35f0b4ad65f5ead40044d506516518085843faae73a2495410430aa4aaacbb80070e27980aaba940205608526154a095b6eb1504d7e7586c5215e359a155320929c3ea485cf9fa482c 0x38322f20329a941e184506066e7c289a27778061282c0f00c4d2b22f5000963b0ef2472a1e1c34e120a1e3657b4308a0e0c2c455541c473e9d7a19031ee81d0b57b10510736e755071d3253056865a8541a0c598ffd72a2551081849317e54eb34e325615426040fc05828661b157574c8058155af564d53b52c951a5bd9d6a 0x3a9aaaf329c2aa1c22a60297c48d28524462114755c08a225809854964257754b352d156446730a8786a566c47d52250f0e22243e31d46c883d33ec538a83c48c711038e6b84dc940aaa87283481c01c30b0651c6b5bb5c8640c6b57a303096e62b6813398751d06d2f60890d816034c89542a59ad0ca60a8c5a64a22a069038 0xf1ad5e5ca9281336be3c0204614890b85d2bd884d04536155473915e057854c352ed5005181172a7e2bd88bfd0356c15d757656c1500dac2fd202aae39260935d4e3550db756e14c2584d672c65770954e570d51854102caf4d7c78071d254af3a972a2e23f9428d96bf7193aeb5fa922b2bbe489c6a38517237e9a2ce58caef 0xe23016048ccdb194198a3d2a26886570a8b9f84d28b097161d54388c0124d2946ae8aba4af1bdaa018bc27bccb5f10f729aab3e06a154261e1028f95bf325445bd8af62664017054ca539d5e3536d4d757915c758406429cca80269f2a085115d05f4deb5000872a36502f1c153254c250a36353cb0448bc581b554d15355841 0x77cc94e4a719266a9f29beaf32af8289df05c10d6056230279dc84eea864e7df8830d48e05235acafd5095af553254cd57c0c5be514990ae3242564a368a60aa08af622ff6e15df5c0164abe0a517924ca57c561b537d5e65083e781b6af3abb8a75ad14865771541ff3395c659eb1cb96b20abaaafd3c201026965d59f95c10 0x54b7c166645aaa2d10ea4e2f64a7e295cbea2c10e230a00be09d5553c600d0d6014ad55a940a3120a4e76b729208aed13038c75954954115c60c4bc24fc27146a2bbfab1a4464a2601f222e3afa39d8a96f82ccc81211246e71562ff28fc454ab21806f8aa866caca442564a154c0164acf8b0fa9543655e555256d617e90955) (l 0x511224d4903ccb81411e00ca4fb2fa6c528b0a8baa30aa62be8a2f003cc90fcd68064c54a9aca2d114a42289bba9048ec4fabe8aa56502b3c7a94dd57a14a30ca1c088a49e529d5d557595e37c54031784f7c8667af887c94845630ed3b25c11d65aeba31292a611907843f15ac2fd441e84a852f4fc04c9c5577e520063afa3 0xf062556bf90dfc521f648fc84273a3d0c07ed6b824ea64029ba782f4ac3ac9cb0f3853328ee2f29d1b639e5359082913c4110386bc7215aa88ab201e352a542f5d38ab13954b557e3686516839456f009c710c9282480524b20548651c98e525159350556f8bd2c42e8d41d7562bf0ab7aa7884e6b86454024964028fea07015 0xd68b002c841497811a435960aa7a9904ad429b86251995701802925f958b5949681510b6d0fe2b30a430865a39524a8d41d709086522540e194a7852655ec515bc90111b9a54db7ac55fd55d146548409a1c2b48a405d07528eea0c88a552bd6780c68305209c37008a9f210525e0469d9a2b554c5719ca33994303c8a0918d4 0x2da4b090cb4582a5414091ab38a41853b124b74449d46812cd61e32bb576bd584c12252a8e3130402b48acf8a4da84405504006d2b46615f054ed415465a2b552a0a05abc4c55e550a49c1b8a4a82a8923a8d5da20383d62b78f4aed71c21473145c9f11122814a15541c921994533fd21548959a520dc6772d69c66d5ec485 0xa0aa06d2b468d7037e95a5543177082a591c70a860756b00114a447092aba6550fc4e3130412b6ba8cc9aa176bcb11a0be89456dd385e3f3b7444fae4090e401c4a2acf06a85d2f2c468b4f9475c285472bce08a97d6805ed972c0a8628e944ca9c2fb709ea3c14d633c18eb75b517b5414fc998e6a41a678a3e3a30cdab34a5 0xc601d6b072bc6a871733da9d4b6ba9cc68b8d562f45f2d68f82aa8a19aa94279cb7524b60eb759abae495dcc04ed9cc8ed385f6ba96eaf72d6eb69bb4507e79555947c524ea455c56430aa60a9ea350fc24a6ee533aa5c2bf0acf282a804496328296a9a17e0dcb8d465f249e44ebf582d582573552689856dd385e3f04c338 0x4327bca30aae7194c292675069fd71e1642498cfe783fef9f100197df17f9deaf3ad1486577b1451f88d775077ec65849589580cc8a497c3e0963eca6625694e2c20eed294c809e2be6b7c3ba4821a649cacc2823fafe5685d5855715f65269cc4556950330d4380885715c8120d61290a61547cd56558dd5d287167524e7c59 0x7466a1615c04239c850d926b19058863aa3427545219a892c860ecb5c2a2c603eaa156c58297caa9fa1c7d54be5a4c22a4f7ab8a2f090085cdaa51a1ca4b282402170429f8a0ff89fb24c03553cf2cc34388c0686b0b3142939dad255768981c63eeab52a4aae30625e127e17aa3515dfd5864a2611171d73b152e115799442e) (l 0x3054a60d09ca5462d61291da7044c0551f755a94c27843f15ac2fd441e952852f4fc04cbd500d5df64109e8d7c2a5c22b830a85b70c6a96a8c652f575a4fc0902c30413bed60937a78176aa57402a1c1588c09e7f102172197ca300beff204b162178be30cd4ed6312d584c12552a8fbaab433153aaaa2a5ea0a01acc752f146 0x1ad59a966b5460091a2e127bd9249b65bd8a5f7d40b462aa9fdea70be8b58bfea25a35683a555288a55470342141252a96aba65515a600ba969d55514d618ea9ead683ea8487492775b4a5428fab6eabe8bde2417c1298db7161400a378a95a1c57157c0bc2402160197cb7029273410e5dafb5cfea498c0553c825169830a55 0x84b4a927b3845e487210522788226bc720bf2ce51795b40707f14c251215ad59a949e5039213c05dfaef976a8185030d62b54a3fa914a99ac02a446c2b1a7e536dd42091563658c0ec7ad10b44a82830d5625719fa23540a7658b0abe0c09c294604164573d1f8b013b746c7884651498be98e4b478ac54806c151955255f8da 0x5f8da0d2d4a8567388ec6aad7ed3282a9245240e429e0c72545d96567d5c675cc122ac181cbef7b168b5553cad50890901b4ad20255314e2791797ead2f544b969033f28be9ad57dd59a54c1555559553159f14655e0a4204d0f75a45202e51b9ebc1421162daa0c68664180bb5a41386eb1153c7f50500612299a59358e2b0c 0x2bed63ca85021557e790a4db4320a6134c24695490405e059a1ec92b2cac8aa46e33824558303d10b44ae086b015cca8f9f8afea944b25ca8c0a4cc2a5ab1ab7028c02e1572e338ac59d5695708bc00c7e2e47200e2f0d7848d4f0adeee504444815ac6b7e86d1aad3e140855f205f2785ed5053f266402aa7f6728c86555fc5 0x5a55460faa94be7553ea25a0eab5145d7758bde2e52695b528d45a25ca02269d4c20e6ac9abf2a31181266a39d3841849752b48a96afd5ab9e64a7194858cc99e5b815ad54c1555559553159f153255c815dc123d2c1c4a7a924a35315c94591e54b9518149986e050a8e579c114999a956755a545e00761a85772e4f4b07111 0x45629ad02433caaffa9aa592e5460526a5a986e05635460170ab9719d6755a545e006307abeb3d26595a55241017816687b24acb2b22a918cef4c25c8f43b0444afb58502155525f2015ec5f29357d5b4320a6134b8deab1725308243d0ec129ea4928d4c52cb92a9745ca8c0a4cc3702aa4a15ec999a956755a54900bc00ec3 0x252d42a591c7ee16b014772911c104aa38c183c60499a8e642e7833cb702c24ba95a454b57ead5cf6b5530555556554c567c54c955f59e932cad32a48a481c853c18e4a8bb2cacfa8cee0e25415721cca611287204faea3a1f33250622bd4e50a0a9290aabf3c84d4a2165f29357d5b4184d2e37aac28927f117efeaa9ca7316) (l 0xa52b2b0ba52915ac22ab929b7f3189bba690a3b0354bc52dd7a24f06a862af2c251e43dc187969720e9b55f08eaf78905f460121fa6b47d954a072a632a0ae87211563566b536fee0571bc43e20522f0903f0b4ca423c42d54ff20300ef579d68a432bd26a2e2b6a51aa5cae821a134ea6109459b971cd59357e54ce431d3886 0xc82251d6d60e6a49a2e0472d678a82bf92a5f1118ce8e2dd518d12f9491d6f1a304755f655281ca98ca82ba1c84558d59ad4dbff094eabf0b702942e8992970f8a7329955915f45ef120bf69bb4a2d541f10b71be13e20949ba5434255942919295b816a026895a5d4a27ed5454bd4be70c9dc1a553892455f08c12453b94da1 0x88a9ea12a9abd5a0502f243183cb0474efc643fab2ea0618b571bd465254657155f5241e56d6aa8452d32c65763d6aa5a814be76cba89554fd6bef5385f41d56abba8a2eac2a54b4d2ba955352f140d52dd46a467a0b0e873e630b06853e9a5cd051d8b429541d5e33580d091c4a4719254ae9954253e3f138c4c0e8abeea4a6 0xcf8ae628f91842dd7a2270b01008278ab999d55291a59358f4ea579cec558d4e639e98a08453553c5050a9a59358f4ea579d675178c5ab8de08a845583352b467a48c15f536dd9249c8425561499192a70bca612890aab12299183d365179422e5a5589e2b280b163f14bb54754a3808e7af0508458b4f15aa0c68664180bb55 0xa54c6682020a510e02884566b55c94dbf7ca104f93a293b52f934c95a526d208528c51425ead15ea56296081e44abc9193ce62ae2486b3a1d4c5050c7aab8b21cfea5f3b8de2f090085f855dd554f10b3bd5e7579968a432bd32908f2b54444240b1e568711794f3f5697aa25cb45d73f2a045f4d6abeeacd2a60aaaaacaa98a 0x1d74d2c2078fc07a68eabeabe42410270694faad85cb08d04c516a74600fa5654d155020c00a2c61014390546bf8ecb5c0c81dc6e5c6956e21741eabf4b15aa75abcb4faf2120813834a7d56c2e584682c80c516a798c0829443908acd6ab929b7ef9f100931551a53c908106f1ba29b623aa8c3c74211080c886559209a3b01 0x31495f3124aafbac043194cc54eaa84a81825255331290aa9a8d0d60692901498154718fba95c0b26ce941c749142e0fa4b14f5f98e7e534bcb45aa87ce8d52d03460e6a90e4ae22cbef9ed6bc46831bd890b12f6cd2b8cefc2aeea643a1c8454c336fcb0794bc95e222a0772a159d21d149348dbc80aa0aab8ab3a990be3411 0xd9ac32a0999d50c0687fd5a355301a244532152058854002d8b41af9c82cb9af514b0584e208500079ad98b0b2ccaafdaa9831d4c655ad51a0bc84d6d25855758480a53002551f75f352beab4a85ca891a0816da0e210081e113e430a4c04b32438c1a917033d0d2a63f1578c9f8950ea224ea3adac46121c26c5af885514023) (l 0xa08bcb7568c515830a4dd575500d4c318e735aa156af27d42e536a692c4cb14aae2a5d2884bc00006450d7142c38a2f2db58086328fea041ba59c14c80fcb5c06012b70d68c65315547713d0b0f290d2db2b39a960250e72651232eb025662a90c29a68440182310da966b51a18d40269d28a021f753d95734fd42eb6b2d4aa 0x8b112dc2a5104a3bcb0ee85c11ca0b55ba567d5158730cd5bb170b581160358b56cc581d495f834f0ab88d586588567a5881403b8159c52d140c4662c04a6528d88601e8158d6a98622588161f500edf5479059b03c80c12bb5fea7839043411801152288d66a3feac1976add2ae639000024b5d4036f2d1aa68a8688a945600 0x4f549639bb53512e6a43ac1aa67268557f52d946d515ad74010b329c5455048f00d25ac5f911c4e96f155ed4ba5a8556d55e567c581562c52586bb946344beae56216235b8946b47e0d65d68120584a2afd0a31807a2e200002cea8267b51285baf9e8260189ac1a41585b2af83394b9535d605581162e55e94db717801855c4 0x1580536dd72538edc5719cb35c114c801c23156e4390d54167cdb2fa089852314fc0c082d4940a48d4551ddb056b161a8109f54bef1ad224a2c056420a6179968156b0d828a0a5114c3bc388d42614ee1a4a6a2d4ca29fa0933582d631560160e536df5e23450b96a31cf8b6e2c52ab5f920179218076cab1ab292c22a0b1745 0xb01444eb40acd86811d5e1733a154ab2aad41586910827c9d144f782803946a1e0a99631536dcdc53756b152ca46722c58a8d0c55371718166a156c640865275c2a2c6001d76302154d253515477588000d25c1159c4aea682a66b05a8c5e6eaa3414875ee8353ab6d638ac31de27534970456702b0e01a0b080dd54cd60b58d 0xa984680421551cb6b55ba5a096bd5aa156bfa59358f4ea579c1155dad0aac12d4eb532b08a2f27d55c9c45e0a3ec92caea0192cf055f0603496904e1bf44695489d81899c0a09d34b824f94cb5261f96853d1552a4315d08bf25968b154d5b0db3530afca2514252bd4b356814d8ce8bd2b88a780aa50b8a03c62ad8aad40002 0x49012808430ada2afaae52805b056bd6845a1543af5ac35448a96ea07382e1a99492e1ac89150736623805bd57155838794902f4b442b50ad7aba880e0497049337eee7a3796ea4d00b463595575a3d5d410884064432a6a84d2682fea702a0ae627934ab42b4ea06014247696a9343901902456b80c0009464b4cdbbaa6a8ba 0x2e6b19f512fcf3004a02167a92ee502818908b3aebc5f9783cc05a73c82dd280bd34296c0e04293c45ae93018d887cc54cb5e77c9d6518d6af038ea22dd5225e92a99174ef90a4025142ee0aa85aaeac1a824e4589d6ae5719cab500b00b60ad5aa11901115c947e55f9a9f98025040ace520c1c2a4afc094535d4a3b3151a5f) (l 0x904422d70a8b87540251deea511865f5554ea8e510fe205ad94a2152a772c156f8b72a0859d6c0570dc9a52d122032d7f5beb86d64153591a48794d250809735c1ac8222cbee7aab44b865a39152a0a05abc835d4c204e92a5489951d55c016ac6a25214d6598d7f2e3c5f4554a8041940d0f1b156b05ae8ea20385ba2e56ea 0xc899e5760bbaac590ea82b8043030ab5503e554a96512d70a8f552595362b28277c084c7e620002305e40462144d40a04e50b6675535428916a139c8396203f1989ab62d8759cdf6538aa2451324450a0ac447421980c754f20b5eaa11c0850782935eb5af74812dd26e16aba52bec3566d5d82ccbc80c830cbeb28b9d13443 0x86561d6aa4b294a50c1eba54fe02146a042275380a5285b71b6e7f230232a30aa85064893536a942ab72c75b9c83058ea8d6a52c44a16dd4c2a24f142915bbe96fc5b4141ff2a9735c26e81b274a2b70a4b6c6b783bb73151b746831d26b562ad7e2f00389542aed252ab6916695c055d54b16c12af6acf2d4097456cd084051 0xdcba94b242b12a5c2985449c6a7b09f3f55d295eef28a6155dd00b42c8abaabac8d14df372c3020880851ab72a0406331ac7582c28778700614c32baea1436c65130a0c92dcb50a410baabae9be7a6a23942ab53c048887fcb46e596763ab88e49a9b576ac971a225921597532112df1aff4c2da0a893946180d1554a75907c9 0x41a446bf4c302080cd90aa52c44b242c96a61b2ea4b9d8fa9b1e6db85bb1a40c139a94a31b12b4c2a24ebaa9689215d84fd2faca237c3b857aa08808e6a950f382198e143bc89d5be2eaa820b4150f38ec2beb85057a9c03b963aa94b112c90a692101b6ebaabae9be16876142846b349e9860410543ce160f25794bc0144348 0x662eca2929680cb8d910eac2c836f8e3381098c235dac287781826e5b2154a592164b504a08808b5a9f8320c5afaca2e79cc90444aa1046832a417c86570a3d54588c0c9870a26e53c954a5889648592d462fab14a3570dfd84f9f92eb211e0024b53cd4aa425ba32b1f28a4ac1aaeca43a2d1616196be2b0ea101b837c62d61 0xe3794c6456d35af9403045536a2f16a53cb20a9872a3da4ee295055d295ec5a9d400fb2845407097b93251ab089387e3166c2f6501c5a96ae438b7eabc84f115a9b7eb9838a71400726902a42b7ca824aada659ad7035289ca1410a78866292f3660bcf10808802b35d05bf385f76931525de663cd312fd62f243b0288d02804 0x5e8205809067f2a0a0a3f561f568a68a4e3db4e92bbcac1c66a390123c6b4c2ad7eb9800e4d235bf15b3d16aa7c54a643cdead4acdca0e7e0ca170d9a2818e15701d2ca640a75ae030162b8294646aad2a8d12d50204becb4bc56ae1ad30a01add41914d00b463b156d5a3d5d410884064432a313c8d52c157e50300a2d15118) (l 0x4b4d52b5f750f84a8adab051275715d957cabcbc9a46b7e2abcb8c0ee53a15620d0c8f8cac8d698e53a8341e05655e55afcecdbe7e4c0c513bb58c4b563988982aeae9954718982295648077aa8c1ee62c26070ca4d1f713bcb55234d018088e3792ff672a783a68af029a0270a12f6d117b501e48560ce058cd5df51c8f1022 0x2ddf570b98ab1aad0b460cd5038273c05dfa59bd2e28082e59d457f02708c427052dde03a3cc473ceb835904446dfde4e92e06ef2bb4ac19c0b19a92077d502914c875eb5805c86c228faa9e91aae4a35a952a5d5800ae44a61301a0abab86b2551c6452ac9588077aada8b5fa8c1e9a29c46b0a1a8d17034d1498382e380c2c 0xf7b00f6c1dd90aae62844aacc8737d6f025c50104077155a2caa6134875805930b60678af46943465034574147d2314c01539143548522e05d74f81e8c22b1ab273e2d0a13074d7be948f1b9da2038174c3d6ec29c8a97035432babde72ab1ab3e10a05cf258b7fae00a0ff84081cd875ac4a01671aa156157115bd5e8b5afc8 0x92261ef40af2b7aa176c510660f82e0c72ad6ec2ad84acd2d9eaa7ac9ab14aabcaeb23f03623492f6abd2887b5657cc44b0aa451a589e31da0d076bd584c1575ac954719d579ba857e313d448a264882b111d0818ea9e416bc17020550a14144838101b81a0911f53d64d5941586564ab44c031deaa897824038a95a959b9460 0xaa008b34172b52810601562c3032caf028533386e4c8d157931f358e4c6d08fc289cd4eb53dd54f589d64d594140208aa7169d55a8cda81ca2f1a959b96b256496d45183d54fafd7187c08624ed6bd09873c531649545d7544959d0aabaa14ab155686e4353d84f9fbe5865289d5e5e4d2354916e2c98b89351d61922626838e 0x562aad0dca22d915781535561d62e577d4dbf48d5245bf17a07445a940151a1ab32253098322b592a8e320358a56735850a7ab259b56494a1700ef556a566e5b51460fab5259ef601ed83bb2155cc54080591892143848044b08af02a6abe1c5cae42a0400758bf14a17f853bead4acdcac92a46b4e2fb4a54322a6dbafea0a1 0x2b20ac7a9443b8acaa0c6394b751b96b858b56cf52a568b44c9c577a0ca6d31abf221b575a006638bd0c01187a0aa513a423c00458b59ab56b382c8aa01b1aa120be53e22e23298d59381020d5039b988deab04a970cb478aa5414083792c5adce75765254a4c20c298b24afc6b547c49355b7944bf595566555d50a04bb167f 0x32361318a7a060132b410e7aabb8b8aab403d571953cd6cb58c563059696f95010002bc56715285a9d5a55f951aeb572137915e35058390d74f3282c1c91aabcca6c2511044340c228c893970650e0141ce58d16a352d14fc27a8d60d68fd53f975a0480514584f0a5182ab8bab5cb39adf4a01d44a300f4300b930a950cb78b))
(n (l 0xd94bcaa513376088f1342ae429b1ca4ccc6b7a0ab81a8c4ed1aa06a01b794a1a05b8358c6ab5497954aab9608265e9a00eec5368d50354154ea50914635a435a0be09aad7205071d8b5735422194b15a9507145e055b6eb3e2e28b712d9aa177c6f29c2a982edd113eb918d5ab94e950914615ffd690d74ea579c11554ad94bf 0x1a420d6b767d4d30a1de1c08410a07c594b68b978731c6fc81512f581637597966156b54d30a1de508ab02c6eb30a9c6545ab94dbf180aba52bc004c2a84a95484b78ed41c72402f003c19460f321c2ae03a9d5ba59fd717540a5c7a15d4526764f13f83ad7e75db29794a23b4e17abab1a28a7f3aa5132a70bedc27a8d6354e 0xd905e728ca25f8004d15355c3572260297eb523061d6b700580aca0074aaf840563858dd49a182f19ad5cc980ae82d48c1875adc03a5458298a1150150bc658163858dd486de94a33b970bd128b44cfc75aaf5e0c4fd458298d098ab1eaba0a593f95da7901807a0000c4e6dfd00b0a0c2692802f82885c16754194e254fd7c 0xac94a388a925d858fd412344a3907361a86c82f3946512fda35147de451301201339a6e3de6577d64953354cb57417235f485c2fa486ae4753ed5d557516cf5719da45bc5400012ac35b4170d5285c22090ea0e6ae460a496f629e2a3910205caa340b0120cfe4134d12fbc8a22190110f253a8fa2c92a317ed295051ac541c7 0xc2b5cb90a8c6897b54b70ac78b5dab76b402a65e650499ab91a8a601acd56757b16445240d12f86bc246a7856f7728222240ad635bf430a04d1c2999aa3f1723900712fcf305f028566a097995f05c8d506f05866afd08534f10700a0217c17235071dc05c455d8576563f55ccdbf1f817bc46082e3250bd6f991b1e5f0d8421 0x300ac3ae2aa416ee2c86a61d25b4cace2fcebb840ea64540442d11c2e8bf974caa7044c11eaaecad5ad62b91a8c6897b5ea533f31ea943e28fb7ab412dd0b69aaeea17ccafafc0a9c20cab62a68aad0dcaac44c29a4fe1a4b5996a411316ad139268b758f57c548e08e134b057f5ac5b94a21a42e0b82b40a8dfe48b2fab2eac 0x4c0044c3dcb4c23a952e28086f4466d3df568faa9a8abeabeea462e552609ea56dd366f452808430eea21bc3448ea83abcca652ba1c72221a7717c08cb4cd2a384b0e8258965f50113b6a9c3b4934664a372568faa807e646c79b092e5eca752a96a7119d58dd4232729185ed728546ffe144da855ea629838ebca8fc0bde029 0xd5512700bf6a683db4f6a917b501e63560cfb55092a8a0b0120cfe99270b98004f97175d8f45ba48dd934f097f01e44b89acbeaebac72a8ba9d0a5417757c16334b8f92e6aabca85530fc0a9e3ad5ef59295f051bd25c0bee1a12584d03733555f832f9dbb4f7c6f475a8247e6b893555a606fb2a25e6b20813f0b5e2a5c7b94) (l 0xeb28b9dad52187e090455a88ca8b911547f26a6d788d2274847e24a046f515171e9338c50f5addc37b395c67bd164300136aa2aa55212dd12f46fca317801c8eae62d24a307e48b018558271559855d950b88aa9c4ad42b34b55234d01808957a3c1df9567017eda7ad5c3714b02e6adb7bd0ace0e553a940e194b187b8916f7 0x1119222ce51a0e5b72eef0e056ab3720668eb5455a3d0067aa9da9c0840c8add2a89ac88b352cdaa003930a762578e8a691d5417fc5122d42739072c407e3326b63694d05f1ad4435642a9fc205abc7450b6675535428916a139c8396203f19b7090ad5e86abbc5a9482cc0a8a29b7eb53c048887fe6a56457ba574ab1aa4d5d 0x5be12843549af65d4dc1680e93b0bce0d4b7d66a5020fd0627beb28953ace4ee1a2a29d6ca3a2b30adf08751b2b0b2d08b2a26b352cdaa482468290000c4e19641b14b370dc40c70c635493475aa2ad1f352c6cab059ea9fc11961684ac84635abcbb538c9b192cf5addde276a8d7e9860411011ef591149af94773154a84c73 0x56b7ae96723700803509b58b4005a05cf0e633cae13c46ea53c0ae79a45a80406a144dcb715c021965a0084bc7619226328835a7095c575a969b40b9e1cc679622ae7dd4ae139e036fc9b3adf5d2d66a59b570c5831464460c4eef11ac301fc6cd5f64daae1739d27702b86ff4a94f0ad1874ed42554209f274513de0a123769 0xa9e024443fe5a372ee95111c12dd2661b86eef0fe50444738108112f98e4459a95b959a94b474065d58657591a2b72e636f81810440458c083b6a62a80aa6dfbb4b5aad6ca81b2eaeba6f84a10d526bcb41b87610748d2276be9a081a9e70a85c0b6fa960f25794bc0144348dcbc88b352d4ea299706ad42dd8d20609cc636ad 0x63f81c06103498d56295aafac163045bca814891a564d4d94a2a779030a895a1d52cfd78316b823554c464540e478a9e1e43caa6dfb86e2223408ea8b298451611feb9d71ead26a757aaca4e1c67bad4d35ccb3af1512f0715ea800e4d40550571957787f282223a35fa618104136f115b0c9320b50a65d5d74df3d3511cc355 0x32643c46e72c06e6ad28b932e2eb31abb6ad7abf8af32d82ad7a8703f9694538c8c3d2a8dfd66ab2558a687e895a1d6ae1285e95ab5165322a602161047b47ab360380882c139026e6f315199eacf2818170c1a9b9c1a31fc0e03081a4c6ab14ad57d60b181488d153611280bf6d4552cf35543019ef56355262829835373834 0xeba52980e112f01121aae6001425c6d59e56a84d26836aa8b2a1ff0316c1c4a842dc0ba6a80891966c59bd70e53f8b513d57c85ab6f2b62a307806a05a839e28fda2b490e052c0bbab6df5a2b41d6b4917058c0eed893e8b79deb45ad12a3c1360851f595121abe2b33a937b0a1e4ddc257bf2a82ab067fa9207f941240ec2ac) (l 0x9b6af529b2a290c75030f8a9a0a8529aca0415d7bfd4094d8a942ecf28286a934362c4aac58100c0cfad209c374295b4545974d591966f5c395b856e94a37c8bcd4806d8ade6b6f28c1f78adbabd98607516a714d848254360b89af17023c08c0706c16f41feb1fad2aa757fc6a54051b1cdea334540c3b8a0126fe2cfeed5d4 0x4d052bd40c3b8ad82bfaaf3ad84a76281c139e02efd25c0b967cd44e11884e0a5bbc0747988efea920b8b60acbac845f9783cc05a70a418ea65710c163a168b5a2552cf7917faf98d78b4fbfcab99b7ef8aa859c66dabd4ac3ab66a8dfb8ce69d74b990ebc4a24e0e20657b144e185dc6a64182c89a3bf6742d16b44aa59ef9a 0xa7a0603b4000313dbeb830581f8af1b7064a9443594ee7901800b6d49f505d1bf36fdde1c08408d112f719ca32402f003c5d64c5183f1a59997e544968f2a08a8006b467a8b06819628c046148b54f55b839939a3435831e30b322e2aa018bccc953e5501567de40f27e54ff57f97cc5d468d7d44bf0135197c3ac9c186b7345 0x8ac92b242ce4adf2e5ca7332d523573159216725c45691570be4000c4e7a0000c0925547f04afa96bfa556655cd14dbf44be461f8b830d20b03f94017c35aa510b82f0a8329c4a9fc90adf2b60b5fac8c3f17061aca2c0fe5dcaf19256485348df29f8b8314ac5820c78db8180b50c955e14ca52886b2c8c3b97729f8b24ac90 0x919492b888d651677e409c591f59054184897e0c815609548dc675090c588289c3b3d55701b4681a05191492c82a1126a56cd6893c0700a0f52d7ea6dfab6a0b012138b016c15b096c951c800183c9a8aaa32e3ca7f1d2690e4055b663d062f85f06916b792166f520dbe56c16bf504e5abe7acb94fd53f846aca5b45cbc3999 0x42ad82a0ab7ca51a8431517801deeb7128c1f6aa804331f2ba4b01ba2b4c2e54b11e36b33abbea184db82390d82e7a81b4112f2206b02283682205df342bcf1a058d8183c9302654894d56a9c2f12fc415492b46a0e2febcd94d08edc4ee998888d344bcd0244b21a97c3697c8007345a68b6289fff656aa065918bc2b60b5aa 0xae23ce69b8f7e15f1537d4dd578949c9a935271ed6d44ee6d232957951fb6660d954355e757995c673d181a8129b55bd56e15285e4256d97b36496675496982498d1aa48a460d8522297c0a15704252128d582442d97a96c055cdb45000c9147d465c7d6de5286816e0d6344ad52684bc14db8546151a5681552f12e6aab9b01 0x8d3ab900712fcf315baad9526bf70084fe0d450881403866aaaff97cadd56ca935fb804208824235550052cf3550c2e713ec4554fdf85809506f0a37862079515a0ca7a1c377b151757a95eb5afd6f55b854dbfad956ebee526a110e257f07fafd49c5f97d2a2efb2898090aebc0eb5baad9526bf700841104846aaa00a59e6a) (l 0xab21806d52b56ade2de8b27a942eea2d34b962c078eacd2af0aaf49b136aa76b4e05c4283eb5ac28f07012a03c4a1a77510df819a7701f0544bdab55fd5c2e936214484fc293a71bea4e8c2991bb489aab62ab945e55363fca481b45f0d7848d4f995385e140f0da7a87e25c273e04f64e6c29939736efd96d2a9bea6f28fc5c 0x683b5eac260be294608295471898003183e139394c87fad6b2a463824b63815043a90b62ab58af5ac50a61c08a6df95c0b260c941c749306af1285db1441983e0b8366ab5bb7ea3516a1a418505c289072a248402027c86147f1bd5709c6344bca241c080dc0d0488fb80ab60e855a8a1aa34b722cd0b3130cdbfb9d7e3392ce 0x300aff28a06cd645539d4d02f8a172015fad6b2a3c1c04a80f12869dd4437e0669dc07c5541f6ad444549889780523ed8ccacdcae9a0f1130dab428bfaaf8a370cc4b8298956a4b3e54686f63d2f1b66ac5afb8830f86320dc67509306bc9a90aa4abac8d14cfacc6df030d983568146258c0fc2d6e89a92c451562060411e30 0x615b2574d49c26085090d8dc33103db4b9572465242b56a4b3dec485cd0715dc2c67fcc84ca01f8b4b83707a11fb0f10080393728d5f6c7dd5c3f7680226e51e94027e5c8755f15c2f298c4ac9ca416f8a8a3ea42b1ebe11a1ab02652605182ea082954718530105147c03c6964e5be56e45183db656215da2f8bdb3639b969c 0x84ad125452cb5c2858ce29c2d88e6527665fd48e2d1f24abc5bfeb416822d184b8a02080ad2015629712f12c9c6c950a45c1b8eda1e8e624257b440702e987adfd542552e2bde1aa195e97524360f6eae490ad5a92cf7b010278d8b507364ebcf4a8c6132906c3ab8ce1d7d9ca8831f1a9b949d5b5a52cfc0415c1e8bea913b6 0xa40abb2c9cb3a2ceea09b86b8329b6f7f280fee339201798e2aa9e018c1e29ee6c5321c9db8984fa97359c143c4a52824a8510c3e6a09a94c94141559486a22a9152a94ab810f5428861f356fd5b942100054686453bab7aa4801751798e282caaa7df6a643c0eb7ba83ae28fc5fee82cd6b36a855e54a0c2d78a02bd7aa023c 0xf4bca94d50944f1c082d88b352881e0405609484028a9442786113c311bca7d8811545545345d454f1491dc5afd13593941370d706536dec1548151a13bf3e7f13a423e7ac520004693baa3ea07a8267e176594d4e02128105020902a3ca8d09ddac45103c564d4a2b04a4201454311bca7d8811545545314922eab5fa26b74a 0xf4d60db4c1aa248015f3584d85508523e8f750190261909c3f2ac1cb4a165caa7f9ca0659eb1c800393048a52e46a35a7e8189d107a1ea312d58e622603417e50495d32a8e325050357ca534abb2af28000268faa40a0728289a96c456f549a547296ca3ca0281455175ba5520593967459dd41370d4db748de4547d40f504c4) (l 0x8147c307cb6a481b8519537aa8409a7fc94d655536fdb454b818bc67fb22b3e1a75b8d5505549691480baa6b2f2cbeaaaacacb932e4eb7dadcaaeb2dc8b732ae00b563252fca862c45fe5a147b152a4304f3c1a082e0653280914a5298092ca0a06a806307be6a05ab88b6ca93cb2385cd6b941d242d5a550c56423d0a2869d 0x7bf8a892ba00cb042ef4f394f5b0abc998852951f50c66f18c1aa38168c12bf41b1024a55382260941407518001b16a3078a7b321c160e49556065ab9232c04a4f4cdc29b6e0224b55cc00646a0aa818a2f060fb657e547aad5c84e0258054724f582405954a5021453d990eaa7923bd7d4f679b1451f938950204850aa130f 0xf2d5011258ca0d5aa685f8373435d385515a05bb59fdb857096e151bd4a4a086d821c952baca469d65d5be5553597165e555565659916fb5b955d65b916e650114daa1877510de1a11859615f753295d206500d4045ce540555294a6024b28280ea018c1ec528441c1210b2faa2c8133892daae6a8011c2685abf7327ae0c82 0x52daeb8569022a25e8102e551a05809067fe8ba59532187cd6a86db0c76fb538af9caa849855e4d4a552d5925e6936ae72ab360d6944d7ad48715ccf421ed84545523ebe305a238609431b9b157e9462c194cab0aac42b8ce7f28d09da024ae9954e08982505508c000e515183cc8762d5533174142ae955ccb0b86d6d40c78 0x63f0cfe1a1ac527b67e16c15719ca6646aa5aa94a28fa458a5b995f5512902284c56d4d051c9216b847d2bc5fe807fc065a594c755d2eed2b8adaab5aa99071d83582569c494a9a0fc5430282b80276d342004312528943f96a42b6ab029980be6f7d528aa4214ef0260165c595d659507fdc2f7215609f553403f24853e55e 0x70fc5630c3a8b40bae801553533165257b15e95349c46f51718756d16005431198b2928d092c686ad5abb692e040be14ed21b940cab5bb18b55aab1063f0cff9ca875b12a016d72a6aabb4c12ce0b002aa8a02112662808b292bd8af5abf0a81ce54cc13df03feadaca4f4500aa650ac58b8d52ca44b0b9ace2a021da5f721b9 0x4a6ab54bd398e911758153360d492d9c418c0656d55ae56b56d05289f39550930abc9a94aa5ab24b9cae6867a98e6d5acd83561151a5a5135eb521c57f188e182516818dcd8abf4a3160ca6558556215c673f95da394804430012574caa7044c0307ca0a01a84a179454c8704b16a19c7d5d559ad543a7162378d603cb946f51 0xcaa5aad6ea52e46a91629654244430b625ebd8c0c3b3f15e05c31a95630e406e0cbe1126c27ca30278d9c2c44892a1e054baa181b90b134338a712529fcb5216053301b6c31d9c2ffb5304ac1a805f559214d01f4a1318353403f24853e55e05ae15a7da958f811512f2fd2f49a1f08ee9216475340b6271146c0c1e498132a4) (l 0x54f23f35c2b4c0e04544bcd2f19ac82041d7652c0ca716b97b3671692ddc4d5a996a7054b0e824700218c6d5d36a3712e2404f9460521734002faab18abc004490aeea21bc781a689793e3175c0cb33a4c132ca052498ccaa50a4600a457a92164753abd9e55f8f72987496db2b70ac1b5ca513ca80ab40ac42999ca8a3e29ba 0x215429408252a23000504a152845a7959406435040111f8aeda1bd119b8b8da2b0ea2d200533165257b1739562553555da9c15825551404005f559495ec5ce562e7dc9aa59487e2a5827ced7147879c5404244fb952ea372541cab4da828a6bf83fb6255eb5719ca657ea28fb70a682b184b03734356ad52e2404f9460437a3e 0x40d0ac0482e57a83302ffa3c48892a9e87414460000a9422d10b872bbab40ae78d88d529b6b1aa8d81315c70c8e6dbc9f5ab2266cf1ba5560eaa878a0028750b1e64599d55a59c14f3c4942b9b505547e665a015ce6c0a79522528d1e3e6081c65b754ab4e706a1deae72560912a34aae11e3985d09da80cc5567e51100565d1 0x94935d10c0329b83519564a8d944d0aaeacd2b352d06b8bac96b71e5eb312ccaa580836f95bd5c8d88b3aa9509994b30894baa193cb9e428000e4650aeacd2b41abb0b8bace6b25a864b018ec9d14b962d8ab9b2e5eb362cc4a04f817eb6acdab982814e643c5fe39cb87a2846927527ded494d8f5708f15e27ea122ec7de8dc 0xc09c14678ec32f8ac5c0b882e42a2a6c3dfa0d7175a696e377d44350ea454106baedc8c8065b7e492d48df8e289e54eb050b5bb7ea59a2c1084fc57e089fd93e223ef128c40806576c0a893b9cae7ad06a4fdc4dfa7ab8aac303cd5559cd72659b8482c8732aad002517090944fcda9aa1fe6ba269296dea9c6a096d8a92899 0x203358380b830d5283d58342700e044066721ab5e206f62e008186a4ffc0d147408052d9942e9b12f574968850a943a858e8f12755adc93d825832a71aa32ae603298321a820a608128001b72d41750cc42a028a3e8ea8448d7511881854a29452163bd8a4d1b05381296a320cc6a0835128001b24c422ca80cc69452b5bdfcb 0x556168351104d14c54f563841afd47392940f1cef2dacdeb2eab283cb633ed1477016eb557566952816329d5b599d662597956955b566d5cbd6ee570541ffb8541a3eea4e0dc500a83435d4080448d751194528bfe50ba6c74942a50eaa02b984755038495ec5b214a03bf34500d00ac1ca6e24a00d00e1383fd410280a199c2 0x57016ee508cc8b233422803907728a5180e5a9c6b2da941b331fdd622fad7e1b29cd4f35756695c556835cbd65e598965f5067d6d59b166d507fe005282e7850184f141aa7d600a9413606b772ad6f2c3606041c928c43d60e5a8d528228068c009c2e69fa0ce2eb4d2dc621a86efac929d85a2143941601023c42032a183dc5) (l 0xf94601eb0a3a00c5f7048a9b285d6b7321e835c5d4f3de20a507c187d34b71886a1bbea6b071495a8e0731e256c506776beab4bd041cd3dcba0ae08b4dc2a19cdb02acfe19bdb0aab9e99a86576c0a893b9ca9eac7089bf5d54305557265b8e9a5c595cf5c5d68a5298d7a6794115322ec45d935eb1aac11fa26e7ecc599d4e6 0xc47d4a118cc5043d12da9b7fa134155f9065f158b35558025c24a8df892b8d2b168414e71ee56157f444ef854a1968a504c00a163942f0529ba928004281b89282444d8e92854a19409fd8981a68b8da8e818e094dfbc08a4a6fef40d0ac138003601a08e728023eae6012dcb504b4795cc504040006d74005ce544b37abe66d 0x1566456e15895e4c5070f1518a853315a355b8583980a942fdd622f858e3526a59b956b7a19419f321d6c507fdfe5288454654abb0114105ec84896105789250068a42b8d4a138de43427c1ba8744129bf7829494da500685609c066e156156125829412c1a1587dd49c3169ce20eaf72cb6aaf1cb550158559182924255cc2b 0x19fc28b12b88af2a943b26e81337a641433bb62552512c4a8e37d7aa50dcad7256c4abd828660d060cfeaed55859d97295285ed8d567f2856d9155cf4d570a5c72d7392d3aae82e34b8dacf857966956416cb5fc8ccc8819ec837ce0ae33e106e1558098b8eafe46620070e665199491c37016ba417354642b3259b54a273cba 0xcce2034289c1a4c0a619b7e33308380a3198ca41b8ce9013259013e7eeaad16b442854a3168a5a3542c784d6b7321e865c6969d5b8c4350de252577392a7aae828749db5a3163f4c9a9540b9e260dd1e24951dac3178cff9997084f870d5cd55b0e52943f429f3029b7f3b29e78c2d0cb992a14cc559559a95605cc155e5bc54 0x45d4b20621a2c560955b9a144654d050a9462d14aa1aac87394343859740d90564d4db57bd6cb5af908878d3c292a6a4b62360a55a5a9d8e582d4e20347014a270308b2e44609840954e02b30b5ea18c83719f04530d715f9ab5d49350d564280a355b8583980a8d4bd1760557143a942e7961ea1404b07835cc214930c1d4d 0x1454d942ef2ad38a215de5a3d73425c934322ac72fe868be6759a570802483822942f36accab9a2e8ea0ffad6e643cf2a79e36b44aca0a0cf845995149a59053a9470e20340693129866dfb74b4428647384a47233eb957e82631eadcae66b372cd8a56093d84891952b98f245d5165608a33606107bd603570d40ada11f6728 0x2944f28c0d26630d11d85a2d42a518a862a8cb69c2eb02a85476147828ca512dacaad5ff9acb84aa5184523abd82226511c8b2a3aba3ab8ae2aec12cac322a942a742e5747470e219828c5ff851402b2282068f1443386a1312e54414a36bd2b015768f15e376ae8a825a48ae6282001b5d031739542ceaa51be66df8e5cd5c1) (l 0xaa801de5a3d63f49a0a299ba3c48aa4d2b8425238cb31ab48b1aad88d7afd1373e61d20ae7aba0ae6acc8ab1a942f77acccae4a58566d5cd1735514c1ff5adf0956616f45a602d1fa5635344c20122431294a915d1d41a374b922944e911d850a9ce26a58c1302da7312ac2b362e68a0ffd1eb46281fb5195643a2b442b26a6f 0x2237d237f61294676caa62394630c0991528be501434d8d5f0ce6d99567f0cded9d55cf25d34619fc1a0cbaa56d72c5b8ea0574d71d52b0122157748aa18ac6a28b6075214a515c6a2a75451b5754aa8c1756c07954043bcb47a8e8997598166255856655cd141ffc20b21c657414de58196055d810a28697306191752c824bc 0xa39908106e4a9ae9c6707be9a541032c7c569e451bc0f7a101984185804d9600c38160a7256cc5719ca175916a3650c72ce8ab4acecb3aace6b372aeab3bad60b9da83ff90ad1ea118a4e04222c041c12826c7756a6054a4169250705609c636af52c2ea2710354255db533142a520a51ac56046054a9d7f546f2169302bd0af 0x701958480e414a832af5aa8b3142306a9b8897dfec8bc0641a6802e8a62e26a106d445041952e04af08e2a66a952bd2ab404f43aa0b1dce24ea700133e89a2c30731d238304c0639849d6a22d07a544f43aa0b1dce268b572974107e7b51496d29b7e51866cc510893b25b638b9e9b04b7254c7738eec5719f0a5285f1c57ad4 0xa2d5c2e73a4efe570dd1ad9347544408402b19d268a7563aa275c2c74209f274513de0a065504c6a00c3e97eac3057021aa8cb8352952828c9bc5af91e05701a7c0813458682e09a2d3e11a47544408402b19d268a7563aa0b1e08504dce00c051572ed0a042d859596ef5b6d4dbf90ca300c3366288412fbac45fb8cf348cc7 0x358118346d4bc7ee80e06a30a44f10d29b7e098a5a9ab66281bf0442a528a04f893bb69412c96d8e2e7aecc774351c6b8ab8ce0d0ac138a100e2c05530e0548ad98b03abca98301d1b8897d9780c95802b5190884088e281053171350400605c23c4d9533575d652ebe478034f93458682e09d7269042b78adcaab00c0e8abec 0x8846d61a54a05e313530936eb8a883f0dada5ec4c0c0c0b8c114d328ee20ce150cad88bf952c14c5b093c6a03234027219578d7f848c2b112968e148939780b1c0e0e80480cac245e00e278791fba0381a8c9e03cfc4d4c29413958694dbfcb961a14b60e0d5b31542e0f508a88b942e0447140e5889055385432b2c0c2b42c 0x8658e6033b152a2b40ab9eb53a5abc2210ee94596d40ff9fd4dbf73567d59c95c675e54a17b4159259dd67b59f16b45cfd740524865bf5268102c54dc1ce5029402f8e9e157c95b8529065995083668144210a3fbf0411e7cb3dab2cabd71e4e479500e844236a59bca844147b070cc9b7e29655766280713a0d4c5fe93c28bc))
(n (l 0xff0513fadb8a919b7eb3afe294659e95435151358b7c17635eae5ab9eb63ad90aa6ac64b05456ab57da8afcad00a051b35138182815e58b1762a9e96721c073d6a744d3ad5f85ac300876cb1cc0674a2cb6a07fa86a2a26b16f82ec6bd533b1d6c64a32c4a8fefd28b3ada8ae7abf2aa6ad00ad9a89c25d43072cc2d74a2c5ec 0x4355b6351dd358a521c703aec2615cb5b1d6c858c90c16751984d3da8afcad00aeaace7518606508d60327206a70070c586010ed962b8e9019d28b2da81ff5e22683b2760198cf1abc0afa2d8ead7ad8c946546bd3e027482ceb42a810b516ff57e554d5a017265500e02e48c3149a748b150105456815bfd42210ee94596d40 0xabc8b692e72b42aa86da2860fed12ea4c2c50a29412e40ac56d15075c83d2803ae18aae033af1942d2aae82bcc83599515c9143578774220a4b8f7da1020c665a8ab3abf2b5f0a499b35454d39e95cd57354d7488bcfab392b8cee16112263623785bf2e60e0a47862f1dd282a7b6ca45967520ea398baf8ca14d55b556f58d9 0x2985475a00ba2aaaa6a820c09d212554f14e04e42946d9129865d45a6549a7b1d5aab741565ccd4321adc401d45add4734ca9b7e5d2f8528ca4f97b52936423dd2512bce3bd57255719f135285f2c5cf16af5a2144350df4510904233895094151214e2a243cb610f829aa9e20f080e278790bcacc80436542b913104852eb4c 0x40a50cb318a699557188a934f6aac304794fa8672621102100ac675742b55415ec754eadaaaab2a807157243d0aa627315d8434a284d3d62d3f432daab742c755aa813e7729e0c3971155708f061f0d6e02131e08a0a07370ad32a6df8cc28ca539f3f5ed44afb214c81214d2daaaf11841aa9120f09bc01c1d109aa1ea796be 0x34b4e2bceb6aa83ae796aaab081c8ba3fa3786105e07427855571c526dc2a0454255316235cc54dbf0d7e0d76038f9a95a9145145d4d5c0892a9c6bd2a6eae33c48a9faa78abdaafaa7122700e37008840892a810041d205c278af02bb4b39d461819423580c9c81a9ce2ae487315d8434a284d3d62d3e7729e0c39420370751 0x55911f18c838515c6784c3211a4692542b6c285c70f8258a52388170065508f23caaaa4aaadaaa497ad4b66e01108112552cf7008840892aaaaa391843e4a047daaa01dc0221b941c09b788d4dbf0302e2c44073f8451128f5a9c69d06183851a07ad622582998aa25f0c28258401c4514f8dee4138c120ed0c59d4b909b0485 0x47d94fc544cdd50570a9aa14056085d3735f959f56b879a796a257ad6d95a7141d7c200cfe6ab810885591982d66a21bf0bec09877c5c955a559168286c7386aa5ad12a10fa749fe55655935f604c1122e4a29695630fe5cb8429c5067dcaed9567d70a21466d433d906f9e9436187c7a017475af541ffc5d5d857595ae5b0ca) (l 0x68ab9ca4d3c04b44adbaab82d3ab3d140014a294b83acb72a8e4a61dc4a25b92c18d69f78171756094a17b6550a0cc66d6805d1d6845af5748507fc4a1c69595c301afc1aec071f752b5230a28ba76abfa9747d94fc544cdd50570a8e1aea84009dab04295e740cfab5c4814f2d44af5adb2b99a83aec112c551886acb8bf297 0x7c4061fc28bc2d06a2aa5255a6a950967b49e8791705b756025a255b3e20ad2e02a4d3ee73b2da6bed05553d1494b82a541c942e2e0a52dc79112fb75602555968955014529701c95d6508866cb29d55d940ffa0d4554a4ab4d4a59bda50c9e8791705b75632404b44aa802e0eb29e424e2aaae0334794eae92b45281fe61a47 0x2e0791c95c90e82bb08694509a7ac5a7cf253c18928406e0ec281498c938aa93ee61d14a3309a7b6570a5dd96a3557019b2c478f02e2eb4ea942f982e80b59ad18a21a86fc294bb475930ef8b9285cd915d234d2a1345cd691480b82aaad2e5ab69aab58aa89633eaa4a9e8b82ae6a9517050b8792ba4897dbab012a96b44ab6 0x438af91c895817804d5a50a8016915a3588541a276af1a140952e5511094aee42f0ff023599ec4d8855a573c19f20b08181c48b13abc056541a30814b289c2a04ea1036a45aaf002022081a0869e51204df8f0a855eb5b6541d718e14544bd7e55fd581500c12b2140514aeb29701c950e5738172720b0088c6897a82aa01d65 0x2ad2dc8614b85ccedd5548d43b917a8a7872a00b8c2bf8a11a78bfda0c0dbab7ca78ac885d8eb2fe651ad1ab6e294680829caf1409f00e4ab4fac38b042e66b502d6ca21e1aa7fae2eadb2ff69760607594a879cfcca25a316db5008d43b829c0eb992d3eb5aa88786a9fcb8b2d3cb0daff8938580aa9532a9cae969d5c8d57a 0x46bf4a2f0b4b2dcab82ac14aaf2d22b9bab86a7b28602986f5d3b6bf9950b492afca401045d287031c50cd96578a956e1568d6c5503fec14c52d18b46aea2a0ffc1aa30fdd2b10a8c7742a25f8fa846d11c960297e00abab48280c8601ca866cb00ff250ca28955f56d955d96be5c6b1920853207aad928cc0f2b3c4fcb00d2a 0xae7eb99ad5aa4d3e90b4a28109f14f358143857b1432e72720b010a7ca81a08a4034a638a7015c0675e2a5528f385d215aaebb5a5144350cd140fa0c102ab3cadca97692c472ab814f85839563020642a747c2aea832da0454b514c71cabfd4540765397c54c471a829e20a8dfc64b696f847cb6c2b80b63255d5b877815045 0xcb2bc54ab48a82692593560d518c9a7b856da5aad60157b15de57a96ed50686e251d158331112a7ea7c286cb0f28ee7c882227a1d5235ec104c12d9319a88ccfd6c055ab99aa37e39ac2a08331580167246eabf294694e1dc189903e146aec9466147ff485fabc0b742c7488f974b00532cd1ad50b70aac2ab12e54ac4ae20b8) (l 0x8dc3752c34ad22dc4a4e16356214e259cad24a11b6d5df55c558a579d1ae912fc295b219d22b5f012031ce066720b00e940643050155c0675e3385d216bb5a514a310d4300f15932e8df94cf6e8a181bc570d4427b2b00910196bb1db52513000cb14bb8ba8aa80f5d0607714a828010fc6a17014e4e546ff4a430c7155c066 0xca0ffc72ab32a37fa72d88ac02e3ced57854fd5d6a316415e4584157c592564a591d6975b9d6be087a9ab66712a1030f86442299670f2ae60e053772aa9f09addea6908e02340244a529f0c02d16a0b5d4c0680f429a62b0f9373428d713a56193eca152c85cb0d32d52b56ab26848552a382dd2b1aab12a0d16250951aea305 0x4aa7e2c50b182e7066b610ff281c35524aa88a3f166430a9365909f95120152ac5ab9409f2f05609c51aac7a9383d15a95ab96e75399688a25facea818e856d52452a0d9aab02f01501329b62ab4d8535c0e7e62a25f8e84814367b2e235f61a8a15832400d18c563549c40ca581685b9d4943c8ad4a864f520b462d12b65aea 0xf42c38c3e1221a0571bf4c114a5b9a9c6a56b056356e755a15665d1560b5349594a5370a930f680faa193d17e5a716eb584170a52eb9eacb5b67c43ff42c3e1eaf0adfea30f934f05a9a4a0e4a6e15261ed01f54327a2fcb4e2dd6b082d2eb55ae4c80a530bf9dceb58abb6ae927c972553fd4a17aa55036d15b75b0901cff92 0x7a15e4544f7a50da6161e5e3ec6588f2ac53513749fc56105e002b827c15c7f85e0e35b9a144f96225577c12110910d02b8dfa5293046354a718f45538d4ad60b572dceb4c2897f95a8e6b3aaccb9cae8ab05a9a4aca40fa9494df5c2bc729ecead6e829306b56864f45f969c5bad55955896105c294aad2eb9eacb5b67c43f 0x70347b304dc297025d1e40ceb151cd5147414b750281b5c790b85142dd4734a02cb50725a5577f285570af033479582bc2b952dd8b5b2986f1acb47554a611418f52bcca89abcabd5ce51cd51442b2d548a100a01932ab857819b2c47957296653bdbda97c82c453acdbfb00aecaddaa44284955f5a65402539dbe2a02eeb2d9 0x4bfcc5461fdd156b746fc23b0e26a5986d6f65a8958957a156caa6a0dc608b62d1044ed286df20cb5eaee6a032a35bc95e657e56bc51e900c5456f25e296bc5553c46660a2d036db8c1bc966516b0faf30a7b38e29075e45225eb5795567f6216f558696cc44bbd42adb2b2c5b56800f4a99563559956d150628057959abeea4 0xe40e6afe4bae0e2a1756c16f152d55669f0d60e2a1654ad14fb2bbe3b2b193628734c52d50b41024608bdd603529ee4cc38b51ae92a411e9734a7b3bb48b344eeb524ec2b912e2ea1b4c2c3cc2b30283ff522ff89dc728b007b1ee5aa97424b48aa5788f2bc29c6d56d3529e611bef35bd974c5d4d7225ad941d7cf149a7553c) (l 0xb812d004e9413d6953d5cb555b55695525a9974a5578cb11e5783ce7e51f3623781feaa7c2ca000d66a470df2bb6a5c28612e8f2314b7bac38b51a8a40642ca000d66a470df2bb6a5c28612e8f2314b7bac648716a351898775ad48a4d3de6b5eabd0a3d2018a92de6bc5ad7ab09a88c6a0411cabcd696cd5a9944350e324352 0x269f5a5a994f35c95fc5238541c1b7c131be595d658596957059790ea8a818c84ac063cb8e721259c8c828853b5098df28269eaab6ba52f20aaf19623c9f9422dfa5af540ff84d5e8567147a421cb2ab82d9aa3cab011e16814ff4bc8754ac27e65c4ed426728445610513d0ea82c744c0d4e2ba78a001ce702a424b39058320 0x952a485928891841786696305330251fa000b326151543c6bb819a668b902434024433011151550d6b950017315075d130836233515ce94f438aeb9a820d0d6125861437381ef0416aa8e4ac8283ff8f3fc4ee394496bd21acb017411551e3d4040af72d542a16330a71b55bcd6b553d0ba2e78b5b2b36b062423f225d457455 0x7baffaa1c5a8d433762a2cb522d24b79afaaa9f5573f6356d56a450cde6a8b2b04ee65cb5e2b75d296cd510c0af7b549a7391c22b80a30fc8ab02a854bb1f7a4710342a265ebc99d958fd928e922fd42b4a5aaa883cae501bade90d62b6bea0bc564139114466a2b9d2d808f1a2aabbf1928481cf3243f0704543c9a2948a823 0x33540c6c4b9a998a8820d0d4f4600b59849412d905c78c13b8661b55bcd4f42e8acdae8aa4d3eb4b532c42b4729e6b92ea2ba121054f140c4001d99b9c9c94013a554955e57828f4a56abb35443acc24a111e900c5496f35e2d6bd584d446097ffd6546d01ac0cb4daa8d616585d6b450c9517167522a2775afaaaf356295755 0x57b57455269d095b3943cf10aafaa21fa396f3040b9aae4ba8ac20ba10a9193c5e98152945a6a82aa2aa5aca4a8f83779075a52ae0a114256215afd57d510fc96a61bfcb9b28070c59194009822dd48b79abbcb5eae4cf7083a800f51ab10aee8af6aa0c570af2b7504de4ab1e2eb98a934f7dadd8a30fffe8587ad55b85be56 0xe62d2ab4709c6e7abac30b6ea8b40db6e7d4f677c55c353795b2a5daa19c602c57bab1eab1ae6b532b8aacbaef0bf1621510e5e59896a85b495b3e2099f24ba5adb4a151b857015ec5941385bf50deea39b9d7cb7aa89063106caba5b250d8bf64bd6151543169475a01421bcca82d70a0ebb20a019195b55f4979aa0c5d159b 0x50f524d8cbbe2df4b7a2fa07bd5c857e1582b98c9702571965049d1f05dab3884e28e6e6a71bd5b115a15bed57c55e961e500067a5238b35395b8caf1acc59e4a19c602c4c92a26ff58914439956665aad6d55d455b3e2030fe88ab5be46a4d38e53211e845a048a8e58ab181f250a9612b88a3622e52f2a6614f5608e32b92a) (l 0x60a810b7dadfcabe2e88ba2ae90a25fec4b6c29e771af4ba7ad7e88e38aab82801b04c7c168952e2a25e35233d456b9a5707e1f57095c650d8ebcd5f257a52e0a8e1cadc5571d4a938f250c9e9c6000b9925ac144bf66976a5de17fac48a21cbeb302cc2b312d56b6aab67c437c5187d6b709137aa2d2fb5afd2f8ad0aac8d49 0x19b7fa960c2815098c4aa7a7cb69c98ac7a991334dc9b801a5c80899a113bc8a5ab8afb81b959a19a152b04493153353170c554fcf2c481586814781c419161aa25e9120d5d2d61a592d55d5a895bd5b054085d5541d77195a2668068d02b42ad1a8a46383a8344a0d0a8f038832112f8696df52896d4db09114e37ab61ad84b 0x97b24dbc96bb11715b10ab4a8bbd0a898c8c855c57069852826d0ab40a63ba60388897c34a9da2386a3635faa0bfd0517b8cabda9cea4a440a54bcdaafb0470caab86b4e2be0aae7a68098f82f5ca9e544bc3654d2d44b51ad4ab522ed2b53aed4bbe283fe2193173406fb1586815f23a0dcd345a83a9b907e21484c326a626 0x441fe59650586557b51ed0341c8c22185023d28222e5d722aa26c43725e4191456b9a9d0a4b558c70454a2b150479c800b316b092b44a5e3425ec883e1920d13dc979064515ae6a74292d563711d54f088a5ab40ae2bcb0eca88d889eae06130bc110a141c65d70007c3f24554ed4330ca94088753192f6a5e2475925528178d 0xf16c133459e946034067e4b5cb8b8a7e1513573da056854038615fa01a9c650c6650558c2babd3271551c06f7198a3854cdb9eb2a2ffe28b272c70a41e0ea3821f8562a08e2624759254280e4289de62884f9422ffa178611092b16abdae84b69c98a11ee1255ed7f85fca0dfe7a90e08a94562a08f39001662d5a252f1a12f6 0x6ae81ef56083170164d5068c6a4881c0cb3ac1aa07ec2a426b622d84b60a813ed02b42a098696df51b515372f6af7ab90a1b2a696fb5a916a75da95bd5029dc67d896d85b8d7a5d3d422b98c96ee178431082b16abda9104d1b224c53a8aeae5cb3d18c9e2cbc034719413c854c7738d2f6ace0b6422ae81342bab28a30927ea 0xca94011ad14c62435505422d842f8b69c24b7dac98a5e18c3a0645282b4c05a0ccec928c0242d383558f4152c05b116c158bd6df5027da3500af8b7dab2cadea814ebdaf9e8a9d9a1f43d69558b14e3df140119eb4a8ada099ae4552f0c221255ed5c05935474268a1b3d97034b9c0531930722a978068e4282790a98eebe2df 0xad851899adc8ba201e43ca00ac1a0013b0150b1c221c1d8568c39003c0b3adc6b995708f03328f585da14a9f9aaedb5ad144350c320a30d582d6025285c4397a8c3e11f4452a7a83c2cb700e27e04a213301f50802e364496ab22da490e7751523021a22bd8b9010ff298152165b795645658bd2dbeb562b34ad32f489815605) (l 0x2dd85ecc8c0e6152c95b19409f2b07121f5b515a69d45e9a3780713854896802e82902c4475621e57a1642080852647311acf480152c65b21409fd756425c08a17022bb0a8160001067eb912ebea50bea2b102d50a962acaaeaa9c797aed0ae33dbcb71b00ba9aeaaa2d215b6863cc4abe2c02b2d2f101f14341ad49a3deb032 0x500031e36608322580975f5285cba599874a8910f2918d757022a0b272c98a38ac02b8fabe014831c3eb6a22395a683f52dd1bc4f0f21b44b86f0551d0d3d64101f5e49eab4fccc909542e1e5761502c8c01eb5d5c081c0c336fd3d5038270aa1840400bce507849ca1fac02af42c841010a4c8e62359e902c8593d4dbf90954 0xc393d6c9536fc0c1f58900a90cad8cb652b26553c59fe44ba22e5ea04fd26205a9152a402bb72d3cace2ee0b97a83fe11d4d1a4a7288802bd00902bbcb750423e8a892480152c95b1973f5401505f87962050d66421b32665626508b8881b9c0f788865171ae58ae1a954b1ceecf2d3eb72a88c07fc2c025215fa501894f3950 0x952c5900fa28709414446e0519786837803b5648794015872308c0542c704a42a0605c07072d4b1b2ac8b342461e4f5c895a7536fdf252581ea6b8021615cc57dd42812a1557478a00dca22b55058f1c09ca080110816a7ac26a10078607262d92b53112f80570650066fa115530801101c1205900fa2be4a9005c2dcb615917 0x157305e0d70e58316e657115f5548059d016ca571d5f25d8cab1a1c374078b0ae62a2812a3c2ad745b0f9ddacbd35fca0381bfcf3242524b110742f8b53d5ba3a0b9141e040d912629a77e112f0302e3435d4e080a60188d81587969ade54223a14a7a80230f4b91404155f10de0616152ab63c1cca4d461180a858f00aad87c 0x2f3400039854b916235027c805285a96e65d8abc47851eb6ad576f2886298c473a3ae64a30fc1ca11fa7255815482110052e44795225491440591dd84b5740005f65481112dcea6171561b5b2d6c85b257845d056947a435829bdcbcd0000e7712c42aadb86566550947e2e4ab91f15090a9aa9aa1100afd4406a82fa90b235d 0x174a5cd54b22908803f48c8387b0b57e546e4900ab798a455ac559df426515b0838587ff5d541f39f450a01117359b0460425570eaf265b4d63b594d5604111fc29eb232898090aebcb2b242c82a97aa5aba4a8588856235c11552b42b512e64a0ffaa80091ea00046020d8954d57cd5a839c079a222150d0009d822858ef8 0x31e91c5232b207c975280430848044d424ece5147e07506b6bb0baaa62aca23eb76c2365c38587ff5812eea3f1f659a50504cc53c655215b6500287e2e49a505049d440591dd84c950346fc131fabf4bbd625690322240ac2e8be1c7ab6aad48b2aae50bc42d9cb662eaea6dfc4ab132ec2b75aa05c95b3d6d05b35593b9d423) (l 0xaaa229315675728c800275a6309613640eae68c600af7317fed94eaabf4ad11200cfe3f24d552141d4c60eb56f337570dd556883c067f08873f8981f8a2293154857283c25354c15db546fc0218bae465c71448525aac093250889114d52576555df7cd63f5ece832ae6006eb501c4cfaa9d49445262b9400db28224d840b299 0xd27e147b5b90117805f429145a82e74a4d17700fc4983da2aee22be663104cd51bf93d1adea20120d001dab205090d5604fe24e503d26aa110e8429870715db0589d58a58a55895d7977e51c8c202c7de5444531af87202db0b53acb0b8b2e56bc5ae14a6df844524108c03538803b078a62af07ed6694a5a9d4b5ad3a07133e 0x1fb209754d5503b4921ceef2a37f13ad8aab5280832976ab0864ce34a420d0c5294cc297685147d646c2b72288714a914010722d9d7d845ea9a1c456155d85948561ced2fd0d17d5aad2ab52bbc2e70b05a83ff24ae36b1204852729184d548a47579d0a54514d5557714ac1830fcad55df8294abfa2852af61f3f7943dadc9b 0xc99c69d941a18c5299262e18bb52803f156a4644d6f1050d26518565c3724d9caada4b682975c96b6b22b262d92725184aa1f8a20ac78020f36449eab52ca0a00ec0f2ed5350e812c3747f54cf7cd941e5daa6a1d02a0a5b00756c15484a0b958b6888217e24c5008e1316ca8913304c4cc1f873fa8800e6cabc14422803d0a 0x25055a55355577e2c50d0009d87a858fd03a2044b4019090914a94874995c377a15ef5291506000ad19836a2dacb77ae36b2ea959f05de04f9008d15ac56314081bab552cceb232e60b082c82b27a9b7f1da846042ea4b9eae2eb8b2e4cb21288532566cea2c18d8e1c228145522593965654cd5df538bb195605010652a8561 0x70ddc305be0f9d18bdeefad746b89b20b5b514cf7ece832b56cb0f6280371d4bd956d27288ca959432070ad3902ca64371d03e4b716ab550500824ed455e9451f381702cd0f90565c5bbd6d658b5593da17765b09432580c700862eb93d60f5715e2e5bcd5642e494e305d15b6177b5027e1a559d5cc03c0b079d5142c24cb5e 0x9e242ea143ccf7d6b88e2c508ac8d996e9510e2e5228020c25b62fb08d150a392ac52bbeb782d7ab55ad62ad52b5cbbeac20a0ffc9eb07ab8af87ad308095625900f5a4d91d6a83011411e9ef22b91fa9d4adc5d6b3ad5b488fd81c96148b552947adbf7729016b1aa32a5650c8dc7401f18249c4d9147d13a03f07a143d452a 0xb479d680200ad162adc965558959aec950105e184326163d04be5f70b22345851314ad52b8aa3d3504f82b8b823f5b5907175b48b601c5184aa740a2ad56a0f3445f804a05dac838bada45b00e28c2553a05156ab5451b00724287b0058d6565aad5d049c6010401e1aeedd01305aa05c16ab2ac9c6008a2ab56d55d015af3b2) (l 0x9a9a6f222814ef0aecab2dab061158714cc2d4ba00031b2b5ca6fac7eb562c90b21ae4cb2529b7e59c5ca210e36e6d4744b0aa72bacb09cb6b08ae803300812859214dbfaf1182a475bace8ab5abc6a71e64b21ac88ae2b82719518c24b9faaa42302956857308a010662b23a90063566858456ab58300cee1c3da9ec58623c4 0x45712c38fb0e3b6ab164562f51b53dc8ad9a2e406af12ef0b772dc6e33fb8bc955554b0ab2869b1abfec0d42a7932c94ac928ba885fd8128ab20b88a8a1eaaaf34a6a26312ca9d69255339556b22af24af12d5aaf900414ca83143d1c4a71a36d2daeac9ea8b932c94a04fc60b7aabc4b1b2a28f60e5ad5ab55ade4bbfab58ae 0x138c1200cc80436522b903c2009ee0b6ed448004b17422fd7b50314005f0b310a1704de8b6dabacac0ab06b6e2a9cd715c67df147374db2bb2adaca118472059894c30386aa5495e2174ba0dd2c22b172bda842da6ab0e3c0a7decb3f6312cafb83ad24ab55ac8abc92bc4a71a0d0c8abc4a5b1463a09156ad54501165e15756 0x89ac2abd718c58951fdec9aed8a2ba709816fd6c15b096c3510c421caca726d10727620afa2891bb011c0844158fc87007158ad808add8421c083919124221022c8a2300c593108810805633a6f149a7171740005e8b6e2df0aeb2c47996a735c5285c1454ce0b0055bb5db1f907158acc80095b70f0a52593d5bb512005a974 0x659c2a28aeacaae1cc5beace281febb133a282ba14856fcf9f8053295ee32c34b9f2934e63b942fc12d9caa1dfea2108c9271e4eb34a9878da8c5634f7ab6d1bc0380325655c55000d7abd4a896c24feacb28e54c094438de20b027a04d97566171757c9589530b395690be0018e953eb455a22eed7b952fbd763a5b6a9334f9 0x19601fe016e395ca5410126190ba0e62902c336b94af4804d8357c1472b6e23356f45e14dc29e81ac2209a68a4005800cd5157652b96eb5510f5e96fd5b35439795c398658571c570c199c556af04ec4a28fbeeac729859cab485f014c74a9f5a2ad11780bdf297dee96daa4f9d71915dc54e55a31fe53814f2439da0b140b40 0xad20592f289c96562df971738073b02cb6d1da91b47627bd1bc038aa2d8738aad5f2b2bfc0b126a0c8015c251ab570959b5d8951a1740836aa010326bbc2a2cd31133642d6b78aafaac12cfeb9fa87370329f759d943998ae98ae79ea504acc286018d3fcafba9b89b80ca818e1af0abb2ca0335100160c02eacb7eaab8478e6 0xe700e760596da3b52368ec4f7ab0e7159353e280278aed81a46f00e029bb4b4f0e12b86a4dbad5e191ab5d8968d5899c7add2ac9a8a3ed720650349f750691cacb04a049be284250c8d5aec4b46a8a3e0725c3c84f0575d94ae50a09e7cae1ab38a63bb10a002ddd74c6dea1c27450715c282c3b5073f1d8a5c5378012b52b4b))
(n (l 0x5344420e964f9b92be4a1a4b88f06649e04651085ed156755c4571d7835b3d543269c44df5ea993e38bb1adaeb29828ca16dd51ed35c81946ea0691bc0380d23951152b4b2c12802c0e7e3b54b8a7620095a8de3c84f0e12be03415703a38aef92cf569594526f76ea0e861156e8378f213c0edb05766c7a1efef04254a12e2 0x52bd641bc1151ce4450ea6165ee1503b6f0d405f1081d2c3ea0e9e4f8579c4cfe9ea31dd9466392b65af20a21a460538a3e11942e63b82810e40a5930e6e5cb14e24f15452bc6ec9421f868018c4d0f0444a4f1160466100beea86e1b8498278016d1413e0faad256795c8594ede50c8056f80441d08135b558457c1046de4fb 0x10819d0d767526dc9cda070d09a0f8a2550b8aaa8e413201e505800cc094f03846156d2528edc57316df5905464df8aa2f38c4eac0069ea160320ce83ab8136215f043100beea9260dc37000b6b7162827c3f033a1f55aaae42b96b0daca730ab8549a710819d0d767526dd1af01bf875b4d543af11341d93b009963358c54e8 0x884087df8e9d8466afe286ab766aa8f874f366adf41d6d0979d0a91ed4a5f3c66aa6285d5d8434a284d3d6272a7835957d84f11660ca10bb88ee5acc63309a728d740075f1a056c16a756d94730ab8684d07c512a85c55554c027e505800cc094f038428edc57316df51895ef0359d5800d3d42c06419d0757026c42be086211 0x44664e1d40c0b85c16a056295875b1d6845720da21058f9541524df1423a8646c17675147cde026496221af568577450302e38f50e1492cf2ac4ab06a0e2bd5e9143ab0ab8128b028ede512a8a6bd6322acb28244972be60b9c3ada6aa180511780e3e583562208093db17a4310a31af10ec89a04caec23158cd61b51f52ec10 0x17feea5c0544bf9610f28dc0ed61813869990c120437720785c16e428902e8c1ab10a019ce42b92b05aea83f0f5a2e9b98bfef3ab5c87958343183806bda9b604bfba94e2a7301526de62698e256335641473a8bc6b74a875f01cf732dd0b71a846796d00e23e55054103e001d1a68320e46c17675147dc81b02bee02b4088b0 0x11a478b5b5d5439097085187ee458ed67a58856e353f0e6a7b15d2e0d5c81595592beb819ef0a3d815d06c30f8e01ac3d3b98b41abd2b4128d844c40a12a731442b02ae4287636581e10dc4d90f28769f2090c305d270560d588572147841d8c371f23d6b5465879d5ae26c87943b4e4a89082d7541f87ad174dcde75529138 0xe960ca66d5660b6ac330b503bd180b6b71adcca037aec15d3844cdb54e82c48af50037806135f492d22b08246512fce00c788aad5e11a6748526df8c5b614a350f09538c44bb1a942e71e4aa6f1ef4aeaa3684a3be90c6184016f2b96abd2974de87e14b457ec073b48acb29f8ee05d0264019ce5ab98a2fbbd4b432d06a091b) (l 0xae845a156225cfd425436293569944bf5abd324dbdc8a1d9cc529848000c6895c2300ae8adc6a870e042008d33232ea8ab579cab46410b07a8142d0399d6bb0295ff13c61985adb4acdac50a282ba709742c18908f74142241db893e590d4dc6bcbd909e19ab7a304ad12c047a8b7293088358b09ed601518d185860d217c0f2 0xaf5aa8742ad08b112824254360e64d328469912ff4052c16447d6afd515f069804d765a314037806097e191cd56d55b4500d433887120d9757ad70a0d82c0e0ede178d2ab6aa39805432c0604886053964a0d7a02cf6b72a9f87353dcae9735a83d5cad97592bee13b0ba04ca7e4019ce62b9aa2fbf18b6c2a86090ed67ad41 0xa437af0a8903202c52d17412d4fc0e6d2aef2bc1adc07314b0b8784daa84c9f341dbddc03bb99759815eb5a154039906fa1162250950d84cf18b6c2a8630f877f024434c814e126ccdf04db44f6ac1ea1deccbaf5c3c91e28b09b4a160f0e6005cde2877738aa1dcdaa1cd583d59753f1dc0ba04c85ff90d6e5501bf8c53055b 0x61810b99a8581c028e1c58917655285c02df1cb6d2c8aaa1e16afd7dd2c48a1dfc1910ca1f40814fa12cfaa49ee6bc0a8783046a92810fc8d94d7282d60551f93bc803d94553722df1ed00776f4a7101a033fb162220951a739a966a11a867c5dc957450596e2be083b38d01c4389068c2379302abcb6189443186100161b790 0x1d4039906fa1960a57c17b613074d7be948f3314383fd4a05e95c36f07fa970a306e0787214543d68587312b789715a1462d0c30b12ac0b2800e1fe9801948902e6aa7b9ea5d343a886b28d8d354217b81448a010e660e6e2c4680d60659b80ca7a8587d44ad04ad2286018d414b01acdc371031c30654a06115825d8948013c 0x9eeaa7a85a24220a5a8955b44762fc11dabaf42220ed4b82c66f2d52cff516c5807b77936ea9c2eb139ea58bd03a8743162b04de316272e549d54b5544be3d5220198954b5506b26df0c4fca589c11acbfaad5e190ba0e600268178456a174c22c898bc2dfcac52b1eb67ad18a11ca146228f846b138c738519957cd1fe9ed5a 0x393baf1eb86246559d63355fd6b3aa158a5b3d68c5d0d4033f28b28584ff2af2b9d68b0ee5a628f563565816371e0e41ad4e5020f06e09493dd14161dab381d8a695378692b52ceae7a878b0bafad205935a89c99962df620f80d07c0c4076a431999d89bc09497161878707c98d56151283a10c230a3d58fd4de2309675b850 0x57a6c70e0e743e27bd57a7e5dc2b52a0c88004a0e609822ad4ab54a0021b1332ea6b94a887a9a814e28f8087646a2aa56b01060976ea2be0a4b1ef5a214cc548c21f8814105400b92c8de4a04fbe6b38aecea58ede52869f1328b891af1690f84a801fc2808305175a846b9c40001d7120f931ab783fd19486e5c0a255049bc0) (l 0x6915df547c4f7aaf4d8e1c3d89f359c543202c1cc130455a956a946c008708794a842f972c06e9abaaa2aac8d4967b4b9100830b1e022d92acd58cca456e4571af696f2be48c250f1e1ccf06b4bb12a807cc9e008761eb94a81de5c2325d9d4a177454115199c8a820a362404f9f8e7917ad43af80e7bb97095027c9300c67bd 0x4bf1cc130287d1c21e00cd163e72b09e624b79f06a11b474f5cb14b21802f8d26e1f63e4baa4348a04d3d62d3f7029e0d9d5b86c894c23649c0844163f73c0b9b511040d1d251203c0e2724b1e2d4c1cf32f62de4b77ae14b762846c1c8d4554ad64b1ef5c2972296b0106f75407d57e7a838f972ba6aea28b0f356331b3679 0x8d0ab4ca24bb88aecad46f50f2384a555ad510951613c449a421789561d524f7c5145f6e53f766878a4a171898ee393cb8af7928242378e22a518b075d443bcf86574887892c9abc229f9b117c237087930840513ec1f511093e6b8ad52b847656ec5bb9783530a980b80aac62a4d02e1847c4a63ca43494b405d94500eb6a03 0xfa0eb684bdd2cf85cb55660143c8e3ad36a33298512ff3551ce030f261080a27d83ea22127c6b55c23b8b77ade2bc32d36a037ae502401e30b80cac6aa4d02e2047c4b9201e521a05ff4a5a02e39ae866140a0e67c2884066d8a33361512fc133e8e10f00668b1f39584f3165bcf875d4d7305945421746bddb5b7946aa29af5 0x112ab80a20018cbfadc4950505040664597ca2f4e97f4ba65102a83ea8acfc7014ee4f816150b8fb2b80a203e25fd6e54a82828f3040664597c3cb8b2393ef9ed43202c01bc24d99be09bb0ad8a9c44c126101421dc779f0eb9828a40c6daa10b8b803367eb9a6791c650283984433a92c05b5aa791c658695a151dd75a81456 0x742807469a0c8037bccb85265c8aa0e3c4ce4c84b0507839002b4c0811804fea593c2233272ea060500b88ed5875acd805ac17065669592565d6945e781e6de9a9d5e0b27e440a592c3ba68542e52eaec29c47115d953c8e13323809b3277748af08bc32cb03b905c58567b589541c546fb2c26a2cab9918085843baa216fa36 0xfa459260502e00f3e577d632ca6461d92565d6d75a517735d515661e4cb95c65acc6a0469855c9001a95426e1b0aa065613cc5943219939714510c06f98167b51854a2a10bb808be5498d8a8c2f98281c3211e2900f610062e3abb8a002b95b7d68956b5784500e7ea040dbf48cc7738ee2ffa4f0a2d8e02dca9504f30400797 0x10b2b1ee30c45811c44320583307a1fa026da2aa86cd791500ef2b28a847565c5d73356b0ba2282f2a3fee2256696c4322bb7280caf9bdc6188b02380e64b0fa998aa8ecac58a0020588820697aa890be17305075cee47f20707f6e8459ed40951e85995c08173a6615e8dbd6880008e65982836b66a8aea080081b7e39b60a3) (l 0x8595ca57f00a00ae00b7fae30a04fe38a21de7c7adf4a49a19421730f44544cdbf08e62397797234fa27c83713445ca0f2a005c9600a873bfead700154891a2c92b6a02f553817a8c844bc005bf16fd5ee16f3e396f9508f1b510f505a296365db98eaca483b105d278563158d15b25b20142a795514d517b5979122b26bb828 0xe42c06f80326fca390164aca037878ad1510ba2a9b58368130897426e55e050e1552d22b832daaa081b850c8e621f514a178957d23400f4e940596c016c9641e8cb3fc0cdc549e4044a2989594e64037c4c1376f7ad16a418dd4806dc35832275520cf633cee5742f1e55abf38508d6d55da81828c63750c176e0c8c7956af53 0xe094530732215d9e648b1aaeeca50bcacb8e2e70a037807515a2d6375db93aa907dcaebcba178f2ad5e21de7c7adf4a49d6d513085c0479514598ce62d24affab055b55a7946556ad473416273d6a35a8949a79594003c8b73a80eb4fab6aa09e7d6eb5be57aa5e396915e316a2501bdae5895422597def1a85e9aa500015514 0x126ccdf36b04c32370adca9c44050a5b3931b7a942f9c2806bb622d5188f09295a4553800ae00b7fae30a04fcacb8e280df12a9969f55142a385f17867b0351282483ea83c28c1b90b13421df5123551b032250100818cf09e46abbb2942eb4002da00bc570c2f8a8624a094ae8dc2b72b1aa8d81904009641e8cb3fc0cdc549 0x595f44faa7cd04cb9f575d6234107801b2e683d59ad58bd6005a5d77658dd63552b159008f72a89d42bc5ad2ab512ad5f7daf1aa3f35c2f2a007cfaaa0955a35095141e01b4476c7e17c3880d019f8b54a27d4568b50016885281188a6d64998aadc2b72a19ce14732013e0ba1266c3abcc36d288a095785713dac510a0b1434 0x88c315538012e65e32a04fd802009d66b0641ec0a133cc7d512fdfd657500de7c82df6a5108f1d510e7241cecbf1f74a419194f25e6e62808f2a283d9a9252ccea7d5b55a794be4d5a809358878d6335a8d6a25269c3d7bcb56e3dae505bde45de0e11b55a79413cfadd6b7caf54bc72f18b51280df16ad32b12ad3877d5d859 0x9094b863ea50be72b29a8dd48e467e1ab24a0450666120f0a806aa70025bf96ff5c6575f5d15409fa883cae501bade93d40640b1771ba5551cba91cf28b62cbc9a25280794a6394306a0305813eb2600973b8bb96fc5269c3e19ec5d325041efc40a6a0b6ac0c7cdee13cd095d75187f395e68ee03dda4b48aaf49ea1e150f6e 0x350af030db3cfbaaaaeaacaa2704aec2b3c2ab9f7eaf78b90aad5e11d24c25108a808dd4b86f0a1e21616733d883c166f2d0a4720155a3d9c570a3378ba054d402c0c941747204504dba51b0b62b4488e298029583501974a2055dca4fac98025cee2ee5bf15937269ebd459ac7fecc85022dc6b7355b574e405abe72b1ee13c) (l 0xd45d078d4240000cd71b5285d4e008b81ae02a04ff02b2cade7c92dfab8fa88603787c70782fd2d4b41a86273faf1c2c0ca49b76a36002081bb52287226a1031ee13cd11461f2003219e225e399008121ba0f10b2cf473a0f960f01f1cb5291c80d568fa0d6385190081bb51cc8055c2128de2e76adda86781596571f510c06f 0x755958f709e22cef17215187ca17ced4732013e05101317d532142802c81974a504c32378a711014f803202c511ea0cc0bfe916d1a8482cee04c72d9b78a0815429860d40c5099032b0aad1a80c8a0024dfe22c5d324c134a536a1782ed4b90abe7bba934e06acac7b88b061fde57bc5d794a17ced4a84c9a099b50483c6a713 0x67b2569dc7129b1440a1f53d0a01ec3e79ba576d4d61ec0a133c2b108bb44bfa45bc16fe5ebd697520c06fef94c221e4d791501979c504847597a5001b40eb2d7bb0f055e9343edd7441444b0098642850d294936f15bb5de15014698206ed63446c27536de40140018a13133e51032b0aad1ab041056a007280c03544bf5657 0x2a50b8d4a3250bacc2bd733b5fc9256a5e07d30ec9b14b5638aa083ea79d5d452cfe939403d8a1b6e9472319ac0a133cc017925f8ec854ca897e84a39c06026c472338ed68644c228be085a895e8500b6640a0fa6ba55d2881579293eb2600973b8bc9700564dcb77598dd2dc68045b76410bbbadf4b7cabd2a5c3495285fae1 0xc167f4009500aa2032158130917ea29350913ea82008f8f5d896e55458d2ad86a25a3d46a50ba99ea6b530aa380f5600d0c002e79d73b574d6b3821609574d48e476a4baa191308a2f68bea251a919ea61547112ac10a01a19c61e757517655269db38c94bc09ce1a94c2afd2a9291c44ab042d0ce30e9a81424e3a52e1bdae9 0x9a55ab3c859bd4aebaedebcb2934fa2ac0744a0001325e57ad5ec57a55c254eadead667d2cb436a80933844f859deaaf5aedeb80a934fd3ade6bd92f3ebcb2f28b55a80de11108e4c77f054f3c8ae04a8908ee2662850429105b106bd6dd46d6c427e526dc0057aaa88609408508ed2e0287d7314b10592ae7ea6d6c41bf5077 0x58b1b44ad3adceb522c6c8b5404f83d7bd3543fc04d9b6f09849bacaf529e470899d4eadead4cb29abb042be410f2cc8bc721c527c6d94b5439a0b1556b552a07e121665988977cf96b32d16f8555cf2f507db67ca38aeb97522d0e2e3e5352d06d2129abb042be410f2b70f322c5aa9f1b651cd596aab5aa56a85577f3c5b0e 0xa092c3270ca50bb80b2f2e2ca4523abc06f06d5e4c405a3d241683ea802df66a03f8188255592199a18928251c05979406f2201f7dc16ca2641646a52588df2012b99604f8dc3a9d18c879d40278025810142f6a07ddaf5e1e2162749f5742d132891148eaf27b6da28e824b5abc0ae1ac2203cae84c82d20bd3ad80ae2bc984) (l 0x4125864e1949b76b0c4226680a05a810a15abc079d4784a4ae41023e899a244b91292890c19782cbcf0255136d1474125813e0420f003a34d2ccf75a36054a4083822d2e951386805183c02ccd8892b9478aa0de823aa8d015c82047d133448972048012b832f05813e5a4c4fee95579d420d858041bf2ec8ad52f3ca89b68a3 0x808905af8d57af70e162689f556af1cdc05e1d6d3d456915d70502003ea2968e54a00d07b4d420f0144d13bcb00215514e82b72a0b09bd87475babde02ce10941e0114e392575b853cc36d514ac028bbf472945e0429a00f175aad115287052a270d00a30780599b1125728f1541bd13411de63e0a555e750f16175f6456d147 0x508f495e817895b0021f2cb81c3970353205414e472a1c11e2af32660fc5101160f18355e0d9b898a3168e5fe814072144e0b0032bab82a04a8869c831487e09864d306a15a9866df87d714487802c0a05426312a9e243275ca172a59497405d057a75b014ac03ae190e2024ea0c8220aa2555d0150c3e4bb81bec190ac015da 0x259d4e01dc68577f57ce5613c61995288606a8c610b8a68dfbe0b60aa7149ff44bfa02701185c387e3554b0077310528d236ea7a6197caf18b03ae60ba22e8abd2283afc128c3e11aa74b51cb285fab5bdd7055ed9722192c04a2a957b96405b08029dbc2a358414255a52b663603658794773e4411a8640b151a6141370d40b 0x8af7adf2ab1df2ae0a969f07cf2dc4e05d24b5045ef590d43f18bb56016e2702e9045ef590d4b4d80af0184d7b82a00373526ffaafea50afc63ab9445d87eb734a0e3ce88795601a546e16e4fea8fac254c5f2a97a5392488c868cb1002ac541b9f0f7ed1802aca720fce8d0877968910197b9aa70399508bbb289a81c7201a7 0x82557b143db8b51b137ca878aa7acb5623d117455d1d413942f16a21e20a083985e894fa584be560e2c6402744e0ab4a8dc4fea8fafd894c13ab0953925e80579245a32c400ab1506e7cb44880cb4e0032f95a1144bf3e971ab0908a81aab568dfeecbbfae00af82e04b20ac9aba82f64e98016cce2a5882256215b5c414fa3d 0x432b5cb57445d1557d5c7544a2828b01507c516a7370af62ad105ac20aba2b02a3a1b6f1f9257e81d1aa8d3d48a85560c16026e2a81aae2283be1dac4165aba2ab8aa0b3de654a45512f0c8f62b002700e17384542354e96a718a7312e50a8df887cc2e1496bb08f7ad94803532f34ad98d814c61f9ed7a02702e1c3ddaaa146 0x4bfaa15a55d184a22f52d06e0421fbc612f39a62fe6401402d2a7037753b9bc2f02af9cac278c332c5085d12f84d708546ff4b580f845187ca17d1947320102423d0ae74d538c72c5314e8cb11172c4eaad2c889014b47e7b9686296ab700a4009e30ccad423ccb7e83e6d5a9eb2f5271b9e8aaf62b8aa5818544a36c306a222) (l 0x702e977c3435a8d7ae48aa5accb4aee0bf9d40a2150c0dca95010ad5aec98fce16af069e050425d20fd69a94434fa4b50eca824aeb2cace6bf9cb2b502885430372a54042bb22e7380b561d7f38a6df8eca8225aacc44bb88745520e4154e07016ad5372837f42a21e8d3ae870d6106943c8faabe0aeeaf26b582d42abf2ab94 0x620c0a729cd55d5b3943ceb339c50080c3807916ad12fd29a2abe0aee2ac6819264a1dc57a90c1c35ab15b95b11540a82ecd156405598051c3525157c7c15dd5d496b05ab944bf25119370612d184022f546b2d0182c407ef79c2a1f9eeebbc2a807ce5613c619962842e5c2435789264a1dc57a8027c7929e5d8bab55c35ab1 0x4d3544bd800385ce13510c933cdc7571979a5d05425d877b41aa806ceff07d1a4a6a58bd6ca5e5ac284c276418b2d743027da7a4307c15dc57696be04613546fea85e715b31b1a5ac0630fcfaae3282034903ea6a52611d2c1c0fe6b08b322850c0adaa35b9c8020309455f20e702ac332c55ab085f52507d1a2a6a58794bb49 0x64026395ac29890a0c4bd484a032fc512ff475c455fa4caa037bbc275ec42d4b610ee704b95abe72b1ee30ccb54f338908779f3ca10bc28bec2a37e30f8045331dce3c2558211ea687518960375007b4b839d41ab5a1765869de210a11d306bcba8495b9fa3d687590d5695dc16b35592ac5343e3f21d06ea251092a34fa62be 0x4ca57be4bd7adf8b7da80dfa32c18ab1a077629194aa7c94937755db5b095f1c450fee2d6e2055f4afb2ed080ef465084eff517682c4f8abbcba02897fa628e701be6b6129f5711503d72df4b842f72bcea80deb52d48aedad7c0cb6650f820b54ad62bd32a5eafc51cf4756994175c456805c4b4aa64145848c90941751a50e 0xa56095414891f1509aaeeac228e81f9257f48a9a8ac01732e5206386d10f9f951a70581900d510820285c10504c1259f976c07eaa96cd54f5982e8eba42b90bd2a897ee3af1ab32a87ff211f95a80df0a2a468df88779b8cbcda80cb09212f84418361ee65aa5dab10f8ae98ba3a87fb295f01900b115d1d5fa16bb143bb1001 0x50a155e555050bcbca082d660efe40abea82d346012ff985e9158045fe39b8ebc72e9aac3103eb959e56956995bb56c65aa976b53305ca00a652bdef540d8451d06ea84e9159117b141e29a7bcfd9c229a5a45646566ab2558a687c7e43a0dd509ab88e8d3d2a9ef535140d59f94d358cdb8704049b90ae3ae8ea399008b5fbe 0x86636051006655d82534b062dc581c35530aa88a57166430a936590a595121872958270112cfcb64212056264050aaf2942f972bfc4301925c5dcc88304a095e05da82cf81674ca41450dcfe8d7f5716db5ff2461071b1bc038cd60f18555f55bf76dbea86e8d3102c9719c0301a88570fc32138070aa79a8b3f2e7005819288) (l 0x96563dccbd6f3e8170b568847b92cc13a8a9049e080f3e0f5828d407029c2aa59810d4158c4f00b6586e16c73e8840581a992208284865eb11cb2ba3ae90ba52dd68a941e1df4baa9b6a9157f88601638683c76870900a3038e6a2cfca1e0403899dc8895d500ae285e5e5d31020bc52d663a1b252d86fa952cf1eb077dee50c 0x6a36005bb4ac1c2e0719656509543cf95dfe3942451b0f9ac1cb9bade7a62f48bd5a8d01cb9e8a6a0286f21cde25016656b1a108adc884099f653e9d9ae00b7fa80dff9c88a352b750516b35c1a52ac60ef98ee1140d13b8b9ed47a6a09f0570084eea59ea6b17f864a386ab8423e4a9a822d8b48c963e516121ab8aa8020c64 0x858285dcb59a572f5a7944304dcc5e7d5f751e9546ae42c8aa206dd0af382280308048aab72cd2b40106328ad1af0cb97a83ab2b1ee20e843a4e12c53085ce46f0f7170c5187c06fa55472e185d854b3d4d414546fc1df31de3004cb9b2e96ba629a89ba4c03a6342a0e3b98a0a283be205d08ac18d8e1c03c107c320e6122b9 0xdb82391e62b8abb141e29a7bcfd9c229e5918a07be6b242938d456426c2ea4a897d04a0804324ef372d5cc572979f577d5f658603d27214a2dfe2a8561fdd2d2205574a5b4cfb2bf965e52d9e0bfe9b537a931b189c40d9f559157a15d1156d5a9549a77155d8940f049c8f71612c53187f5051ce03058140720cee4e37753ca 0xcc44bb9b7fbb006466b1b2845b0026c99ee15f5001eb957cc5911794712af709e0d8cc55cc51cc145085df55d415e2580f4759abfd542aa2d37608131f4c59679591152c5d0a96d7081f000f718f707d23f5cb168062ebc4afb020019f647b8360b3d4d4217e98d1a943bb10b56fb2f66b802dfeb862b98b5c280dfa52ac6184 0xcacb11a083e5adea5a8d5f7551280bb0fbf7cab90b762503dc65d4d76f5a75421fb4e9c50417d959e56445c813e6a0b2d04a21a998aa8f9ac8aa4d39c88614b3d4d72f5869331edbae68bd2aa37ea7ae4d73358397375bce5d5d2d74c5e917ab5d1d66aff550aa8b49114de5962c2ca1fcdbb166256a4452055045856795b996 0x5b22af92f380457605feb719c7372d5cc51b06c2caca5b8c201c1e1f2500ae5e56c940621b12f58e6aa1cb5ea54234e72ff5e7027ecfe4ca28803357ed42b46a097b883ad814800c3e032ce50f3cf2abea887ee65a8d682558d68b5dbd503feb36fc4320cb3d4d7525e3979259894145a7541dfe894b6f9f35099764a5b6c12f 0xc56d69e5dbd623d3973750de6a2d7faca172cf535a7559348999aec0ae33e64b9b2cbaba5ae98a21de6116f6a6456bb46a21c3be98c5a2841181e0317750a42bd20b0aa8b4a4d4161a8e98c8a838e193dc2bea08299cae559fd7cc55e543c018aeb4860b73a60577d110b4147ea143ce1a0581e29a52aaaa7b040e06c114d42b))
(n (l 0x5a054a1705d76f5077e8e5d59423f0c9ebc8aef8a1192564e346ad0a800889852b0c228020524d22f04bd4aa8ef352edab3f2bd2b73af647256a459357a38c2caca011b82d1914c9263024191504146c460a612b2abeb3facf2be628dc2dd6609181a152cb541df25ae808ac7ea360165a0940258405bd2328a1f7c209cb0a88 0xeaaaaa7f06bbdaf66d12b04328862ba7c04a14c6a6f3101101eb0f8c0002533ac5ccc1c7a5d4ca562547ac74548b742e602fcc1aa9e1a29b5d55451f715e6c528f6237e68a037cdabdaa9faae7ae64b95a8d810ee39e97655a0542179396855618d32858078072f26a161655af147ab50aba2abbf89827b2396a0431a5a99658 0xa89ba4c03a6348a0e3ad1e205d0a2c18d8e1c03c107c32695bd4a13a80b72e09f947a4f82b85bbc030c9421056f806f2ef5880880f587c6000102801a08d43cb5a18451f90e89d97c0c418daefca4502343a18451056228071d44126dcba46beb40fc8964fc29717720946093e6d7e2ef44f845a0155cf60147aae74bab074da 0x6300b44b0e0c1527180239e0f12845b2121bc5183707aeea52de6541cd7f7d95ec035b765485e88820332715e89588158450394aa834a120cc800561140e52aa0d2a4950e84ff9d94b82d8181d0d3d8681fdec03fdc00512b4500f0d7760059ae648183070aa7b9ca39e26fca9dd4188704520c033bc19535402051fe09502d9 0x3acaae1b810c696e95e316815ce97365a0162e52916aaa50b895dd4af900414ca83143e6d52dee6e5732524b79aae6eb08ae72b11e9cba7aea2a1d2106e7b966c5939092924f9a099558a60a10660d3ded5879441787bfd4002ec3efdf8b572b92b58af42b0621c033b078f6a38b6392d1ff9016e1e85723059ed42aa14addb3 0xd09a1e09514b8791613c049622047e90c80468482ad729839410865c03d0ae47ca3d4c10063841f9f2106ee8002510764653942e16018e3a90dc7c98dadd4a6bfc4ebdaae02b3c2c3cae2be587285c1c9b183553e4e5a157a01983691703149b018ecb05bfc6d21201120b168ad5c475c566444ea209c5bec910c84848a54a4 0x141a5be25595d6f5cb17c4a82baf4bbdaed8a018a01a23e5f592aab58ad030f5c3970d5fb57bb5eb94000a3ef924310d0341343c12aacb89ac54584f186026a083b312bdc544ffccd7805cc96563dcbd7280829801f0d03dfc4a6cf9aef372832bc82f08b9b29f5caa918780cdeb9a288611fc6515969521504f26bbf28854c5 0x7caa842e1948d5c4730c1b5715e5c508c005dcd780594d4632e02098b8da1a7138d9a2e2e367ed356a237847ab12ad5f97131b4a9452e82900c524ab8aaeea08af2ca25616010028abe2b6abb928465b514ce0b9aa847f948911c84259f841e9c90a6b5cde3f0a5c084724283edb16ac52f0cadfbd26a5d2ac448a4574c0185d) (l 0x338ae6ca21836b45ae95ae0e5543210b8103705964f01e058c4fb202412573d65f4aefbd45b946ac9283cdbf553abe7053692aceb05c8d6f295d5431dd0a6b327ace795ff4e4aa09b04977d5051782e7a971f198f5aad6cb572f4cb2ba978a8b256480aab02c1060928a6012dd713049f5caa918788ce2bdcae6cb97a9e621dc 0xab9eae6ad6cb572c82ab62634dc2b08a033c8b09e68496c764109e503cd770cc2c0047355989bf284657a288558db9423c2aefca0025c5c92a185b173a6114b939b85c39711518bc7f59aae15a30fa125b1d90427940f35ddf94232bd1442ac70aa0007f588aa65030196461db6505071ebca2d6c74746fe705a09738501be2 0x6840018170212cfc22e664852448b64de08e5fba378071f852e042392141f6d8e563578956fddbc1bc2d9278df94d87a51696550b8a97755719e2455812b360c408c01e97e540d7c59c941c1868dfb94b852e980e09228e4420e2847afad42adb2b78a019c5737510c0159657825cbcb60419834f2e56853ef043e788530fbf2 0x6745ce5443ef17325b8c2300d647501aeb9d330af4726b4400047320fd6f151ed4080a1e39375595546c4e6b9c288611d44b22a217c7f5342461c0255c1cbaf04a4190001f0c12215c034cc172229d28b65d9973f135b01a6dd05ced3225494d80f4a393745070618a3e6f172524b1000605c02801a610ae60b2d9173704df33 0x1e4368b4d5a88de126ac6ab57faf169f0314b2aeaabda89581ea6637cba6038237eaa2986932b70ae2bbcab89bf284657a28816cb715b89560e979215cc53b909caf400cf5ce805981b3a415008f8a28ff12ab61f94232bd1443885ab00140cba1919746fe4050aa0401339ae76a3fa9a1230e037d8eb452f8751a924620f284 0xb546fe6a728ba994ced555ef147e755e69406f95d4133b2f7cb9dae68a3633d510ee3081423015421710f0aa5920be497a4faaba4383288a1b65e194503cc1ccd4e5973c59d573a510e6d50118728f4a013f2e93ac38ae17caca510083ea11808a77203d70496c702a08792157e36805564051cada0b85197c15514df06e0a29 0x6398474add56a45a89512fa194e97b7138011934cb44006fae54a82828f3040298ad7406398474add56a45a894e97931692439e2b546fcfaf6148c3f14bc1ad358064a578d36ea9531250115128f408071bccb850a06dd66c589955234d0180880e79b03f566c2aca01ecd406d8ca2546955e35990e9f6954ca61ca036c4622 0x30d70a2d295d456da18f582ba4b5daf56a82eca056bad496b8b892a0a0a080cc877784469561204056951298caab2810a3d1285505c7f4063995d4e08174705630a6882ccc891a61a6520ea25a91416560962b546fdd751cf1380edc5261c073890e74a82326995e3544006f94c4bd27750e0964282e54a82828f3040298ad74) (l 0xc8e62359f8fab8cf3bab8ab272c96a902a6541bf645c2d682536ffb3b55394100d32895cd4a3c07a4b0a217c216c00cc7021000e07e4d82e9e12b10d5c55a9940038ca757bcaa475304829085c6a653344536fc0c0a0e2148c0089dd451f3eb9d973c564f3f52e962cff42586d743588f585d6575b5ec94024908c065e6d7865 0x8e7178753a5d06dff6aa8b922e1eec8e43a25b508c07500886734ab2328801416aa6e15ca07a850492a4b07835c19fc0c45ea218d6aa100221a6508151ab8de00bc4b2d32ae50480f0389162895d073bacc4a8dfcb0a0ca828d4d57560d442f842d80198ba98402349a55595d7758d54425d40315332344947eb21040517a8a4 0x33607a17502028b52b1fd00cb230ea0b822ad2a82c01aec417115bdd472118298003cd5dc2bb6a3fa0196461c51fa5d6795a797015af941d561569452ec60d3cbaf8f0740d835ded788546fea85d9565b53882423508c0850a1ed6fe2ac44820917cbb94442eb6367d99569554400df1757035f078a6d6564011dc12b36aac44 0xb351f5571512b7995f7575d4d33fa812b65adeab592d22b462a50a91f10ae338fc5c926ab900712fc2f8da1a650e021adf704379fc0783d15a20a0da1c86fa82203c828b82ff597c437843583c7dc0210447f0bd2b4abf52717e9c51301215d79cd371e7a39f512b0b0083db5285f139e1403282c80a57a01ae0290b0a882881 0xc9e4a850acd7285bdd64959e177340e2baeb5b2f5ca01a795845dd962222c7016495228d425a4f7222100076efb14d9fc11c82abff282cf0b9f288610bc92ad1ab50010a61f850d00333c57015c22d5e32b8bac0ca0037b5d99451f285c24d8e8fb5a80dfcfa8a74428782ede2ed689de1f5b3943ce5d9c6d2e7d4cc2ac5fd5 0x458f709e355e78a51ec6a10b83c6a1d91ee3aeb1e3734affa1cc317c1500f0d550c1c50b0ab37b5d994a17ac80f5c3638e6da31300d3cac22eecbef00718b646cbba6a4122f924aca0bd980e35ba9d352ee622fe49574d40719883450a417ace17b90a412c414115f7821cc29640a8e43abf0c643b6a932905d99451f9e17ae5 0x4aada490e78bd789508848a11812b2da804f241274d41159257b2451677274d4af51da81487e3908f95d3562841226d245b6ff202c70adeaf92a93366510b707d7e5447b4f4abb4bd72834c89050b316b35f0e905bdd43d98bbd8047a3b58e1404f8a2cbbb9b9f9255d75ad9443ba2847cb1c2c6828b415373f24ab80bcb2900 0x538bd412e2b8a3e05af16b2f288667597542289f818827254e971303620052cb8a0940e66de2d3abcaa13000ee244cc209022bc3aaf05108a00f42878f4be6a1cf1380c8a52e97828801ceab074a3a5e2d5a956ee43a25d55e188ab52a65312501b657bc04118147e795e45779540fb8501be4c7b8b3d2d3eb53ae04b5fab0cb) (l 0x78d02af051126002dea99468d4d457422033f8b4af6a08bc38d1ac4eb28aa957dc2280c8b8adeeb48a844bef2ad7ff0310378ca96725450440d40e868d46ac6c4552d4eb99b8ce498e788a977f166ef2a82eeea8d810c26508ca663aa1a29c5dc96965085ea6536559851eb1d1522dd0b980bf30611868aa94e3a757645b014 0x43e4d77b5099423085dfd50117821f3c0779d85ec1443985040a2b3caa214613db00b7aa110ca4d8361dcae6674bd7693558aabf2a022f75a4556bf9394d4110e18b725890f169fc4b82d000d01d62f0e24760134f6759ffde5f81881bc654b392a282206a0bc199e78b94aa548c73c456a752cf337794740d5bb4719f89508b 0xc3c482f9c9654e29d2e01a4b1282888337aa6a24c10be1eeea154e81f0c6a2ef4030c20edef019592c18ca84405003421fd67a10f60dd54aabcac56aae7978b00f316883c4428075b3644ef282c9cbd9781c92a833801361cfe0b3fca2aa55f70451715bdd69158b556bff7962e58bd6a75bb911c874724b2faf673dae82a360 0xa57aa5cfd6861bc8067a634ba1f45dfd47309d423147c0211979432062f18a91148837178f4a0a801bd52b1568b172f661329ed5fd57f162b57dd5e087cfaf54984d17d7caec2d80bd82f62a452974bc1447c0b8988007983c42c8286329414cf70186bbd32022811aab0051265f003c62010fe8589d29a53a9402380738e94d 0xd572584952ac46a482a85553ef85a494e39f5742510fdf58b928abdcb3f54b0d12fb0351240b63dc83c28c1b8c5ab0445003dc52ef6053ca0fec8579205b1ee4a306e30401ee0f06a0445a27769176053cae2a8194cc088714bb505c5d517ac60b18ac24a956235241542aa9f3eae84a21b8ceb5f8d89a171309d423085fc553 0x8594552c37ca6a24c5c42d9091460dc209682a0a283c10f4453abc5290af21297933b88604961d04df29a66a21c4988497106e104b4155e0d9ba28b8903cd055d0348a5b05b581154840c7b90b6f59f5742510e03215ca2f5390b19953aaa0bc1014cd403c689401dd26a2d5c386a038f9147b8143e2e4b4b1428b4a996315a5 0x8c0f55dd52230ab49aa4639d2140e500f74b302a8412c820616d47d0ad10781a6897b948c14ea42565326414f2a38aae552aaa7cd497d419512b1296965d194486e66dfb1e9f2684a21201000093e0153231d7d623d8974b5d297495d1d74859f9743588976050084606ac246f94ac55aabdc9f355dade087cfafd5d95ec56c 0xa0aca20a14bae5eabe2b9ea00a091763239292fea6b2e462299a149b94958b5a0141d51208339b481e5d257145a2d68f500ef0a50bb9eabe2db08014e8aae494142407235d8005e63174959515206d8a25741d00a8dfee4b91b18b8b0536057495a3d402aefcc2ba5ae90a513f66099fd745564e24588f615d897645eed42241) (l 0x94029d24f53a90867382ae51342007c8c82075318b7820fc9d19048c801fba45e3d4bae4d50e1e951520179f6a22f51e0d134c5d2d7495a01467f729f528843552abaa99cb2c5e9178f5d317e255afe325aad6a05dc95333f52d1e5e5c218d542b94899536556ac0ac66ba52895d07402abbf57aaf8a00ac8dcf562d6d84e8ac 0x2a6d2a1cac922d2b785422f9386daa0922f13d6ab33b0144724fb98493b62d50598f02cc5804d029494150f057475be149259249316fc051488a6054924828447a1ff2f3e7295e0124905088f1602505e6cada0715f2c72a8dfb1ea0c2e63daa631521f03cfc359b14533bd104a23918f0ea29e1d442190882766504a3ca0953 0xc02f9f07e5a942e49ce8a5e9d702b12a4a3ce373e9140c44a6712d5112e68ec22b0028e92e00b84a813e893c968080e291b0abeca8225b59356205fcc0a68cbfd5d15c21204e212a8194da024bac51126515d9456654f2307cdcbbc2f8aa695991536f581d563309c4b29c36e57b15662ec7a96ba964b017a35a8bc5205580d6 0x2753e84fbeccbf9c5ce217cd63a0d403c1f9ea81cf0ab1508300497cabeeafc2d0854889b6e480a17af708be05370380a453ab012c5aa01b896c955d8a9fb30af51b62dc07158aa4532a1029812ce0a892c17b2de4a03fc0c0123e8afaad088994ce4faa581a33c158401f63a0a8297ab780158a7a9607457085c2940601427d 0x5ab7cbc5295e4d3fdaa41285e4851ccf8bc1fa6ad15cb04941608a978059e16a3533878201f6af903abf0b70a804b3c12e0cb082b26295dfd4ce544ad1d7c8c97c2d7596567956757715dcd6d55e054bf7c15582b14cd6285b08670061fc7ce8455caa644148d9d5a419c63562652f6eff94522a2f211b4d9d5a417b3356e672 0xdc8beaaa8712dc201f82db52bdf2a0b8a717fd02ae9418a436f56906722f59ed77f501909aac67d1e2e1d08422cf9380e82f820d7a77dac16b4ba889f1fcd0804bb90a41a52121840feb2ba5b30aaa52b91568af6064b85724938404871803e0d964d66ab2558a687d922289ac5732fe568d4937f5443420da5fcaedab302a11 0xcd1cde80a61cb012f85ceab3b2bc0939418024c0160158096840e482882de69741903c15e49c75682cfcad22b52a614416f35402889717097437ea8a22a0782bc938eae6584b682cfcad22b52a09202402ab9d0838edeb316a562a22505411a7c4b8b9f885b4d51bf28aa9fc1fb0a10bdcea580053a125489e5328993950371a 0x295f402934e05114579271d358ae6778b3f2b48a2127dd53fb4d788500ee1cbe0dc28dffb0a517c842e029c582e7548c30a9904920512224ca2b9e6e35b916eb5f55403d95228766042ee17c807f3baf7a9c2feb569d502064dd4ec54b6905eeda97c02a30be82755939453f22fcea79dc6b722e18b98aba68ca82c9e3cf8040) (l 0x98095521f003fcef4f970807f3aaa46293cee35b916eb5c3173150600930058056025a1039209b282759921b4bd56605d8b36906a81070309b8f9994b140ddc1c9c050062288f0579271d358ae66b2bbc59f95a4530a34e4a133e696f1454107d884c33f28a88f053173329b2945469bbc8184c90da606a01bd6baa20b79abc5 0xa3a19c7d945ea5efc69c3941c9998f24da8a185c4dfaa7ed22de8838549830a7e54c8d5224c926d2a85d6170357816d7569140a007d8bd6f44f9b30c3960256f978a52bfb05269fad534be6d22926f44a560b6d49f505e46584dc47b4d5f28dff07ec2842fc52165021e8a8ff2cf8a11de099409e6e45bad4085ad3556d48ca1 0x53d03e8ea01e941a84677a8bfc430978807e59825f2e9290203cf83e0cb010e13fcb73a8c61653ceeb5c31731504900ac58a11462804385232874a68044dfb2460146c8092f55c222c4e03a0be08342b2e0390b8b281424e46024a17eb5444583a011301aa0156c90a2824bd57088b142012a0b80c9f17b436c9a46e0a830377 0xaded1fdeab31fe5c394be381217c30309d106ad1ca361d249eae4ca3258d954d4397556340274a9215bda3251620b0228c7c52897fed2ea484842f4eaf04a846fd030ca77594140a7e7882cf8a35003472bd4070aa7a0689d66ba80ae506b17ff148614087a2a6f080140858533eaceea917f960453f91f021007fb0c932295 0xd483500a155d184042c7e70e62e30b1aa9d05f041ad087f34213cee62de4afb20280234097285ed656d96e4a516d31f42b4192d28e9792beca3159c90149f54e24033105565331f022fa0a25fc25daaa29c251bf2f9e0e1707ed2d06b3aa8c5842fbe2b4cb7a2a4e7751a05f2d3d1e8555af10b18ac64aa6a1cbaab1a013a549 0x9250e153caffaa646201f9c82fae663c80dd26718567388fbead6aaaa7b30ba7adb6a0176b0500d08b1180870a9e58c9bc30e5f5d412406b16284127725419792b48ba919c8c940a4fab3e2844e24b180cc415594cc797d3408a1dac7d21225fd340e9fb0089b422b06c90b2824bd57088b1a108459f2701d05f041af4e0f5a6 0xfb404b4330600920e58116055185e3750dc609d555a08a6c5e4bf4b26148dcd5a452c9bd6335e480c29b61b5c7d09f7c4568f59e94a17bd14217a795ff54c9249490117322a0553f910812bcc61f0ae167a53bd01fe01ff06be82515049022c58a119326f5291b9aa15b48028672335c454a347a942ed12c22b0f52fb63e9192 0xa8e7845086e033acffbf8b01aacc3e8fcaa528bc49528a807761d5ec1b02e22b782c4643097c844b04476600cd6dd177f5ea88ba97df27c087e050022dc0acd5f68a110d12a3fbdfb58095b32f1254a2a760f654a3d882feda8ccbb5632f1e256335ab14274f42aabe4bf4bf05598ffae1ea13a8cd6aad0b5e4a7ca0c0164361) (l 0x480f2dd50e9b7655af52fc620e7856c8228d8d61fa100f32a8db948105c1a653a20de209c465788428abcbebd4c59247888ca89c4393f0ca8698bdf42aae6e33c487dd7aa5f91508f8bfd3f459dcc36104a944c62a43b07c0f3b8c233bd0c5ca4217553c33442cc6332118e84520c3ed909df04a4fa8ce8550876e393b8ff140 0x15c3ef89da96d43e7462578bde3308417eb3e7fb322ff36104a98c300760f81dea7e503fc033eaf148754087b784548156ee504809d114e09de2fcee1d0a69f95a8f325dca4193bb7a90fac3aa1d4c0af446f088ccf796f058bff8a04a8397aef587d61d5e4d50eaff2c0aa092fc5454ec179a8b3f42ab8cf762fb8a07760857 0x8cf56529209929a88ab232a63b8bde027420752892427e751e007e84008a33cc842c2e3958c698a40be8d5385fed48602eb1bc1eba7d57452fe620b64b3a25c10a49a70a28bd86a1f124380f6d4a47d6adda3708eaec084017ef3cc82e72c9b20c62b7f52a13f4982825354ed6fca91811712484cc775bd0406111d4780c2246 0x3919d0cb432a25225e4729152ffe2ff6e2850bc3ab15253509976ac0ab77a82404e88a7215bee1d427e9482230a69b808bfbb8a234a50b8b49fd587d61d53050cc08cb6b782fb6b17fdd8a042c26127421a116ebcb3a822ccf00457a8652391988b7011704c94d4455919531dc9200484c086b564751ef5116678022bd43291c 0xfe704fc457a14fe3c8ae23b44be12be2a670a4140368601c01e78a0678c6945a194a17819697518b009c621a254c2f4828aaaca8988c01948fbcd5f0bfd66855657ac509bb6ab8655a0d221052d08c2865b70291bc2819f020ce6a5a72abb28854c8140187d297538ef558696f75c596f65a254034328864225fce6632901362 0x61610a157d26030943cf15b8ff78d916f401dd950445d229a6c9c38a88b814825412030033e86531dd730714200838b15342b3ea6555a0903cdcc1d4b84050844740c09afd5381b5a16d4e028da2cce36cc3161554456a156914a0400a9fe6ae18e0370b700b438206180f4dc5654c0580a542a2b19c058ef32d42a870b85bd0 0x5ace663052d083cf22cc4552ac3eb3178ad0df9356821422a7215415789951f821c8ea6b29b23e0a0b7c12b5608ad6148478240d89faac17095d7d5d9579d618b7aa7556a30d88c2bd0303684fdb55648d5a3654d0b372cdc5154dcaef23653241176d8b5a3c0838b14cfa995568240e605cd5ad4b30b03810a5655683569ac4 0xd523524207bf304f8a4f28145d0b2a858e670f03e8be42bd6a019482806d014019e35125546d4144607c07f613f074684be7959f15545b417d62d3e352b3e295a423cadc0b4236a196dc153f291bda819e6713c505145ad12a05006632b7d2ce44bf19849a5d43250b8e68c500d06a3314ed4ce346782a4d10a0918804229974) (l 0x580ce40402364e1182b4dc9027304e3a1f0f586170c5fc57f259bd7ad573230110bb1dd248e9d6df4f413c59f1459537a8b08c0573249029a7a0608de973e2af0a2b7ffaad6a8148314120300c8b89c819ff4a03129f88a69c1abf028dfb4fdc832cdb35cc1c217b265c45f8186c00a4560e5a8f3a36c9b9204f872c30ad6aac 0xf7e2dfaa0434c225fd34b4ea942e1127dc32214cb28d1ea31acda6a2a1aa5c9f428ab41a97c73d5c575e9343edd6ed2bc0a920545d09e81b06e976650480c3cb534ec3499c5443ba8a09842b5616885419450c17a8557d8e23edea53269792a52148140df159827ab462df4b597996ca827980a4e2a23ef90538273bd9001455 0x472e054c2acea31baea131d951136b0b8be2b0086feca163825baca7f0ce792afbaf96af72e5580652148140369bf2e84a067c18ac92f9596ad84d88bd51d3485d4bfc50cb0b2f30409f4817a90af904daadc3cf8b3629c542cb1d0e64e72da4ce8aec2b47f16b59d87c6ac26ad2012cc0ce6a5a7eb6428e50280331c5565331 0xe00216a1159f173c01aa7c506fe43fc03e84c717f0c54ce3d55800a28142111d092d73e106b0259c121299cf4f115c4961b51c11a23451b02635aa7310653e2cfeb9e1c576b54c19ab650bee69d48ca380f640c021ab5793a9b6f6b56b6569d48ca3800d47b2063b0a9989db021ab47828a052a75015a7328c59fd5137095a24 0xd94fb9c09fac95c00339f190660ecd180fb070a62e2c622bfa2dec83a011f32cf4d003e899b9fd68050e987acd8b4fbd0150d165f2f641d008f9967a691b0c1b83a66cbd94fead6aab9e93026074cd80fbd3fa9cc4194f8b3fae78545dc577a0d90547082f83162b7a660119069d18a0520f50485901853aa043573033e1056c 0x91afe8a01acc6a71ead96910eaf52b4e28049e744bce250b9848309826f369c75529505546a0145282b1500c74da806dc1c55290912d6512fcabdfd4b3482c64e216855008e4d371b0ab021128ab655082c1cbf1a86af47cbca2d28b25a88bf033d417c62f9c94c21ae6423ef0f5ac060fd7b054551895bf9099986af2da2d0c 0xd28b811a895ac86a01cab3cf825033c185c8147c2a65c12c568fa45572a052556ce93528964327104e26f3c6281277b4258048ca92c08240600512b5a395295080a81384e982447d40a422a167a4ca45686548c92897c24ad9814c7952a5a39574008d3a1381295505427ba374a830050f3620ec03d8c6919271c58c9c4ad0ca 0x613a9b6f7f14620331f58c9c62897e52148140033c02e8144cfac5e41542c6360c0ce812d18c2c727de9f5c8a25f57a942e05746a258b2229be813fbae30bfd2c28a090330607980493a4540cf68c56d9abe2d21f02e24b14202a04e13a7fbaff2a9129270a28248955c140c0f349891de40cf00a25e11c8c5fe61a25442593c))
(n (l 0xae52b96a813f2fad2c00f835c8819ed19d09c0614d4b22056895c085652c309e00f47571d7285c4819e471de51186c857295c7d4c84052321f4a457224fb970a755475539799590d426288aa80c259a38dd46c09988ae2eb102f50308e9b117aa3a690ba97f886d7985e5027acf925690a8243501889c6944bf1c11a28d11b02 0xad114820303ccd3bc819f9144bf1152398aac6742a0600900a4beb48ad24a75026510b175c517f95023ebd946c0e8931c44130c74290290a28242080c2a258c9c62a6631f58b79033d12f8555b3c893ee4731558f97995af178c3f48175c7d65f510e4759056445791560b36ae392facf8b7baa582b7832afd2238ef2cbeb90 0x520ee25af17695c4173391fa946c3d294e590d644537d71c791560b36ae393e298cf7ba15be5f5e656435af16967187ed345f90ac2ab88a91c8cdfa52fae2aa25bff4b0a28240cc181e649e440cf245347572939ba4569253a8a3aa9cbccac2ab1c29c4098a22c82aa82884e9e28b14aff2a63a14f48893e0e145fad41244aae 0x38df1567d05315bcc4260577ef855328afb12bcdafbf5d4dc42c7abd1e0f17fc28b99bd5b8af3537ac23dd5cac980453d78e57ab85175201f904afd79f5c4d76c5c0ee35b916e556cfd650cec742e222ad4754812660f27996e15c4979e5b9174399d4cf2bbc1857266ab0080a8de55b815b7503001abd1e0fa1a8bc8a1b14d 0x515826a3884e962ace8723024aca5436038b2caee33a1bb3591a45409a28e492d50f8962cf2bc653c201d059b23c9335580403cea06154f0b89a2a90a46049594a86c78d51f40324c846a89c04edb5c50e2161484786cb655e7560c83321c5f4ff2d354a16795e329e100e9c423cae75ac0202d2de7560d54f899295e06232d5 0x2a14a5ac5493321f140a804dda509974acc6aaef988a994fa00c8517337ababd1e0e982d75bad7bf59ad6e252cf521638408902423a13ceb712812b560b0c2a1db00bf89a96814e222a5150ec29b69ea401ae53588a15306a4c870b1edc504107c4b1528504b70b13252bc0c046fc560b0c293fb539434185b375bcaaf3aa481 0x232c05a30be070e6dbfbe52c1112118ee7532472d4c0a6ca72561a7b895067b554b23dcb17782770295ab75af5ea622295061ebadb4ac1ec77389df50a82bd5a62f06dd283ed9b8981c9003b151f81da509931afd48c8f577efc560b0c298453957837583c9240a89e00bdc039cdea125266ae2743c4c0d0392481292ae23b34 0xbb9a804ad154b53537ac02c23d8e6c9f44097f717b317f8afb12bdeafc2252da59a962f57a95cea231c09a64bbd5da598961320dc478b54187b6bd1ecdb2b6e282bb43dde34c961e59855ec0f5f89ac4cb8aaffcbc9a3926476153223e9d85ff90bbe09b543530c6c70207d66ad7aa07a6af0763b9dc95d45505224e75324ad0) (l 0x92a590ce1beaf9af4554ff7d7d35f2d4340267254e95495461e9a868b794b219c37d4c3395079c153a59915a155b17a0f84fbf6350805a9a16e65bb801fc282db5b2966b512961bfcb6568154724c91829cea70a52d08432592df57cd7715b9d5839cd7945553e2e5719cc4190fd1577c180465351f132acd6b352ee0bb7aee2 0x9557e25671352d8773adb4a233da90ae0f4f754b3f4f8773c9bdd71c93d623597966856712526b5c515ea5382e24b8bac52b8eae30b91aef6a9919c4eda86884c13742ce4b382804c4030f7179450095a2ee2a6da1096f5ff2a01611ed520e6c9c34bd1025fb3a1033fd155096b60181f01f010521569c4613729c7d15afd182 0x60e861fc03ac21ecb3fdd2b19a20bad5e2de8500579261ed871107f059fcc25d4b3a1b65db56d659c9400506ae0e861dce7ad048b2316ad0461cc1bec1a690bff90e90b0c3780b41d1cf530d69a148e2d1ece010edbab36ac6688013ba15e55bc566b5ba94b3f8fa7a3cd299560c6c6a131c374acb5bb862274030008b82295 0xdeb59cd6715bc14b3e8808a002a646a93c4b662c27bc2ddea01ab5aa6a55e9b1a8405d596b2cacdcb5b2ec51f001fc2826a5310edd54026ccaf54e2b5a19202e845d9923a8ad529ad4b036df3829286a9042a337856ec568bebd4592cb57e57775bb56ee552d6205553cb63d5812f12600ab8cff12804a235c1d21608d365031 0xb71402e86fb077a42fad7e0a76e5518d82b1d28e6d328988e797735df965e59cd6d05bd2ef5804afd402c0978e14180afb12bc0cf20cf6a643de4b73a96649f994fa0a5e6602a858e79018f57e7aa64045f0804a032c62a353521672b5005446bbbc07411a6858623c0ba0e8eaa988b4dca47168f04fb71ad9aa883785bb95e2 0x4846f84a5cf26f544c0e842abf806f45442c640bc328184fe0b3fa309e0250847d393b2884520c35b59f17dd5053a067dcaaa3a894b0e325b8d6d85d483d22fff6d67950d0392f596267386354b2b8c2cc2af1aa6b955c9172858c96e04e6b8f2e36b90ac66b7700998411b0e220b456f5e3811b6211c5a4e4b782ce86f17735 0x6d5bc954f59e967c59c143e5b795009b3014edcaa04ad3aa844c871f13c2cbaacd6013665f89e95ea4aa2b7ab43a025ebf119767add2a6737b5bc558353d54452caa9f3e28662ff8915c57b0175b529b6624c6af96c8a15b3f994055033c0a2a893653f2c7d44a006b03ff8c2aa6b9559d966858c97215e15406ea5882151039 0xa8026cc3855f8c388804719a64eea216c26da725168012cf5bc165e59d0de2ee6b6e2829dbe57780e97f1d55dd55db45926800f718970e8ac759e54345b8c550e7b5719e7851c92d7ff5acf8b70afaca09d8e6e5508d320c284096e6993a141f8f11fff6a2812f5f800967aae09797eb59f17d650c95c1e917fde4b73a9677e2) (l 0x8ad54e70e9dcc07c8256025c39409501d4727b016764011526fab852810a239d7c2b0d40257eb050c3445601df570a55080aa35380eb6729c2afc630b6728e8a795719d39530abc73b2aa6b9558c967a59f14725eb2a72ace59855e3e382da39d45ab392d3c02569d567358a15b3f99405e990f8f28072158cd7225cb5439dea 0x40e55314244020ae0f450f62529806b40d50256f553146e810a055d6c4523094271005f55206c7f170c5329500c4f884ff79404296aeca50f6158ab5294a6019d061f62cd4031409502940b51a13e2220992b0d48418c008c11e805a80eb10ab6488437c888224548de0039821f41bf7a2e40a501d5b074663131515adf43136 0x38cf3eadb42c8ff207546dcc458775adf0b09813e239d652bf8992040b043d869c4a2c57aef055afd536d2f8462052592f1520e055e0d405faf9560efa5553e855577cc539a3008a82754a2af7c70009cecb002bfeaf0a86c4903154c20104e116fb5845711544bc02e405011bb1ac82a042816a643830fb940d502940cf6c8e 0x9f00a04dc010120100b1cc0978ab53141e6f34a065b71676540e0c6c7092a842c8e52b688132518808cccb3a22b5d485735012c5594ef4803be00dd211112b873b2f700f93eaf0cbc0acd0a08f4424213b4a9ac24b3d28a00ccfaa21b194025f0b0983cf3b2b42ab62f41f09f7ec6a100b409c24b3d28a02c901adb444825300 0x276813441007d874921872c2c928802a001bd211f7a032d44e7e5929242a01802c9042e28a63fd8eb212830fbd684503141973b0f3312544bcdb4317081eb9eac5420c8aaa7ab9a803702d6c9752f43a1c7c284691044ba7280538c0c55affdd5329022b8ae59615f53870f82daa0d383f422bc6a922152a0338d1e45e000d19 0xea828a082826ace2109264d0d5f2584cb3049413503d62956c91086f91107c824a07ab6007962d17477d0c027485571759f94c006e898410fb45f3e22202d0845f6ae3ac5cb73a834dc2940369e08b402d0cab5fc88a0c3f1578822a072c901b5180a80882ec410fbf0bce2435061f82820a06ab58ccf805026e0091329085cd 0x55afc4759ac1a6da0a8440fc2bf6b452805c94c00ae7df09323f89f450d0e165e1344e02a013f14aaa7c94a620aaf8259b578d51b5504baa2523f89500966a8a58660a59aa76002716b8c2a25e29a294c3672805812f23ac90a07a824a64383005140d5033c63faac44e208a82aa6116c55e0dd61b1240a830d602b0934ed2b6 0xd97cc5f21552012dc694425f2aabbe01639c90a092812ff6ad04b0cabc59040276b68b1bb8bd77b2916f7a2ad2a2a0821a618500ba297cf544bc099822f0e3faa88282568a11b6c70423df8b40a8b4bfd674396bc12dd6a0e36da01891008eb3faaa9e70b3fda0b24ad08bd6ae00a2956bfb4c4a5e8a89aa6d05925513a117ad) (l 0x2c099a743fab872815e09450436a7ed617578b44041009dada0683288dac90a6228a5bd9451fa25701504e00316e91d168b5157d24e552ab203166620020c01d8043b66a9043b171066f11de087efc585d4ca04453210053404464b75ae1cab5f98af18ab1086f91101b51809218a2a91e87ec4366ad10ae3381376661a3015b 0xe268568d3c62da8f17345a056775a114f2c44fab3715f335141484b96ae78ba22990f8032b58a9992e60b98ac98bca281cdd38960441a175440410c250aac83895055a25211be6f5074e7910aafe0a8858c8178650128612787f059fe8554cde8b45a8062600fd047b7b2fd8bfc2fc8ad1d65d07d6adb4079c84750838da2142 0x20905d4135c88f9ad689fd65002e90e7a115f557a15323247f13e83112a6afa964b7d407e87ff211f06af16b8c2e0aa39742af7eb193cda0bb5a82ca06282aaaa24d965cb93a894a215a353bad0636ac9d5a35972868329962e5ab9e28a3f3f200d607fe85554d748b20ad12bf2aceea07ef9c4d0af1e4ea9f2c82b9bad04ac 0x6306c5c0b38af70041456b3fa982b185019a10fd4008c165211f66007f80ac275a1f459400ba439df4644419de95f8d323247f1444c44b0a423d53581436164b814086c10b072f18b8cae04a7182caaa780493571466186865c7171953cc33317e7cfe4958e54c5d908f8dd4165147ed15db140d5715e4a50600a2819ffbac85 0xbc52dc0aa7287c540a6ae08a28017427fd06bde19a57f322595be85a0ba284283e0f5b872828e5b0e3241de8aa9b8cf500847021ad1867b4a9888f32109d28ad67f5d8fb828404d164044e1703315e509fe4e94fea1f38a5059a1f2fa0208c618b62648022e8b3573fae10ae17dc0a04353140f3e46f7a210a929ae8e58cb8ce 0x865a095d2fb65a1108f72d6e048c049c3e09638de9ba319e9d8f1dee8479950503fa0735c57ecd4c65aa2556ba8d6144e561dcc4aee3a53154feb151139a2c8eb98ac88b99ac9ca19c72b1a2d08b80a88cf6a0b815ad5372d6c1f0bd2835a717a75db322687062d44719e8259fd6a65d8dec18c7211ff82a84aeb2c8410962be 0x30a10f83edd0b10964f300b0ce4d58f569ac1a5147c187f6b6aaee0a29a4142208ab8ae0678678ac997f91682a106d6895a19563acd7bb59054c6b85b404fc0d296c4c9004318bb2f18a0cac74a71250e34bfc2ca42201b8544819e8402cc23fc177462fef9668509d18d30d0d48570081ad55ed1425d88fb500a186d37a311e 0x85589271e53cc3393563d58ed4520c3fb508834a28f814355aa97216d70c80579c4b53d75a20209de2f957f03a18e342c4e97d298685418df3fcb802a5cb224a07d0a9b4642381aa505a886225d1791531b6b916fa030d4e85a25abce7542a824c0108d980d2807e19814d05d5c8a09a9d55735192958a855c7171e5021b2728) (l 0x2c94458e16144051c0ba98ff452ff6b9bac7aa295affbb5acf395b4e885a2d4e75dd2e35ee82f29409722bbe765e39212d0eb4f342e8a58f563e5059014d4e5464b5a2922a875a2942a6a58b975d2151b7087cc73830e88def18073c5fed45208373759217335d095c578a99c2c96b9b2e6ab2928a8fc0ffa84cb917095e3d68 0xf2cc6a3c5147c185acabda083c47998f518801d715d5a5ff1692a9fb14020e2836a0c2bc8b8e59aad9531d60c5a3cb864d4e1c2c382e6c39ef4a9ad52eb36a11eeb7d5e446fa313f8e200b88690bfda823d8f545344a81fe48a0b06853c481ae557a108ff061d18bd4d5e12cd8b35a84e847dbb959abe21687516996aac75b28 0x61633eba49682e33ec29187aa95685097eb9542653b2b7c841787bf10a61f7f1c58e56e3098657d64e424a1f0854d1835bb2bd110438b5be845376572aacca0c743e18495cfe7d1abea90846cca39403f02ba19e92b482837bb2b5954c779a38cb02ba6731e5069554fbf940fff9554306541255afcf279f0601619d55c9cb1 0x3aa0e2c3cae1d62aae2a277528f4bb96e559d14ae2d7e1f068508a42a54934758a8d0579502111e91cadcab3a295c00fce20c2925a4d6485c257526a008059b748495d403c54c847ad85963e03e10a950347657a2082ef9558162ac1a50d863cc14750e718cff5835583170aa7b7aba9c10abd4962c6a1100fc3302baef2ac2a 0x3061ff2b8ceb02ceca862bd178b5083b48a98ff5ceb7d019eb20451b30ff7e7d1abe44042a9084007e05f74b5007b6c2ee6a19c04998f94164058f94187fca0da8a3e0ea81fff3ae14be8a819f5920fdca11f554020905141a50794c7d831d98f72cca991fc58fd43384d3f584ae44b48ae7cbfead4510d920eb11cfdaa09008 0x8ed409e990b190708e3047361c8114c819acf5088828f500760f1a62a6423c3cabc5a2945a5ceb842ce89d95d45bd178b5cc1420edf2bbc074bf8f6ab206988820451d143cab250e97ca7b54744d31f42204b0129d492c1555efa1d7063a26056a8948f18b773a84be131c6a7a6407f6356221d48adfeb79a8c1b0cffa4550c3 0x9d4a004caa5022510360e2b4808557450894c8981e557942050086003744c2087c66f59d37400df935c1d411b9a27321e0c5a1afd2ab86a8043361f0541f51d10bcbba228179223bb994744333cf2b48ae14be8a8a0e9ca78e3b58e9730554d75aa02ec6afce08d7fcd964a593964b5047b48ab4cb9d41353c2e2eafba01de 0xa0a6d04f5290272aa684952b8242af011d72b51194475bd544650756111679510d462c435b994425a802029661f2874105604080a2620fd63a07cb0003d5659072a1d2ce80e975841b2a640e159206ea25ec33564018ab300d1454066a1b0325ad818aa840c142d516d05caa920b5696058a6702b5540152b7a820520814283) (l 0x9df25a26f118016d579f2102da90be07b40ff0082da833f9228b6a12fd24a0f3fe7660b6a147810b4a28b0a25fc5416d459f051453f0ab8ef96d145b50afe6a0b2a28f9d87982da941fe8aebcbf9a6b14945d744bc2850157d3f1ff558a0aead3215960542aafcca2bae2414d73e0aaa19a1494515bf829afd5896a4e2139548 0x12a0ace9674dd0c5fd0d40a5a974648c27f435fb3149209f42950557d20d37e3f9083a0b3400500ab9f19f67455323eb2d4e444205b5217c4838c8d9f33c29947dd0aea6afa74064e33feb55e190aee1c35a74611f209a16d484f328fba15d47bf2b100ef0aea6bf88ef19ff3c2850dbe82daa74077e391090700f3191716c19 0x6e87110d3cdd568850c3b313256209c1e7781291053053140b74078d30d777d119fa0ba32c86ad17f86caf4422425754c0a1ae256e8ee2b4cbcb59aebcca15f875382019e841e6909fd8aa25b23dc0cfb496795449cc93830f9e140a38585357da33110a4a2cb9f592612742950557d3f1fc841d059a002806b2c53530d5a4af 0xbac1343dba2067bcf3d483dd00819edd01e4bea0bf69e5de8487a23e657780abf445129090b18c8269893496cb171df4595ce51309228de20adaa9f5ea79862d64c5c5023c165041a11a00a44847b4d51245292a9cceb4215b77a5c0e605d8142340148a25e0905bbf1fc800a00a854bffae64075de57d2597d7ba03c17902ed 0x161d31914a170cdaaa2aa94617c91331e244c310c8247a70dda1b7633642809d0417e55208469253c239442a15088d0996928d4e1d4e30d9bc5af10a11e3d4aac60514832e11e39423fc28c0a11e694121b3403dd05e53d2cf2a791481470b2a6afd12b46a945dc6b792bb880a192c3a0b53a11006a7f50adb715cd067d7ad86 0x1f7923127bc20e842de7179d538c522b7ec4df5b9b4d5fb4e0a188e4a1f5adc48983230f836da495027112363592da8e139b60332a05e22757c5162122e7709c01bed28a8978c20e844daf179c5e7d7620b2e154c97be24bda32dd03b5540309b797a2d3cde17865e1140a5be2549284cdb4d468706bc0af00a517d74a01abc7 0xbc035d2806bcd2f2682ed3510fb2575d29be862aeb8d0169c1e4e02b5d2a6ead5518ad7f161d31914a174e14a2a2793c11a0012806dbf1446185a526096da2708db80ada6a3404b6bf68c9984206b8e4a1fb4d5fb4e0a188e7635d2d78a2b3d78a7304368917470045b7d2009a6b2e95395f13b8c1d41bed28a88ba24b85a6a2 0xa1bf6c95015a042fcca21248644afbe9004d32002bd76a089b39c8f3ea592dce10a9c01c6ba74aaf66bb52c04a009f867587fd13832fa6d174aaf16b472f06a253808d2505838b5027e19d61ff44d76a0cf7d3ec9937006b472973f6b2f651201ad76a9ba09ba3946de935e09e43768ac808686fdb254056810bf3292442191e) (l 0x3ceb085ac1cf048fa604757837b0d2a6f7fc68d3811b00ff70ab51b46a34ab89e1c378d5e3979b467ff26bf5019a06a839de2d4020901d453019788578cb060ca4a007f9e75163735eaf67875e0d453b594376810d015a042f16a8dfd2ab7d2009a640057aed539c8844d2c973ea9c372e9a47085071af1908abb50dda2b2021 0x1d36a367afd8a4933dc08682ea01a55102c953c32d32a0f770004dd03941150e9434e874d20859fca2b8be1d74d206385dd289e40650015387a009ba048c049c3e0960d6a997da6a002fa699574c02002df483a50503e027e8cce4556af06ba0f3439e872d269cb2fb292cf28d4ae27c703276e8d7a23930cc0b9e160ab0091f 0x178e9b5e4544a70e9bf62f26a491e9c53c2ad30ac567046bfea41a562ff5482031a8fc32e06a2f2dfd7520d2b17faa62c532b21329eb55468194b19470d4a77f84e86d532fe03ed29a5e650d842993f0daacdfdb4bf90015e3b054c77025429e825d5cbc623b64acdf4a6bd82a2f2a0aa6995e3d4c7f025429e8e5823d18a39e 0x59a08a6145aa8ff14b7929f7f1e950d4a85be0ca248d19a44c3360a802ab9a6d4cabb0e58e13723fbe3356104f2aa2b7d9ea0437ec524c5fe08a83dda65552246c3301461ca1174c1f6bc6422b056cf5021a082966b0a5bc9088ca9b065b3d44918086c6680f544e2f7e2969e608a8022c22619f4d86b58a810d04541eef1ea2 0xc6642137444d8a2d547ca1777003ab04b85b4b4b0031b54c67c6546b5323c031ad45f70094d344bc9ef9080aa9600a786a5339f0250754aaa14b66230380aa137663862ac0a716665bf143a489846d715e6f544f6b5bca6a8806d567bccad94af249c62f705d432f275f09641b5550f0117fe51b5444ff097d3a6d573852e08a 0xd7ebdc6fa7140255a9d6b700e332109bbd92b90d4a7438f85e813a1b5602658c352996e40a818a053c35299ce81c7ab3b5095e0a5b32aad7f3ea09db38acc405534ca1fc8ec886a52c5fda54b0053c35299cf81283aa5550a5a67bccab33286731b7140555cf22657c352962fed29a5ec8a881f61cc0d400520d3040201c86b9 0x5fa00091b9c21b14eff308ade02332611d210743de874d0654864090295137dad0f680715415361d4d44ae1202a63394e4a14f673210e7a11f5c20c290c8095011913081eb4021034d281c8b3286a52c5e03063da41cfc802be221a94c67608069c500550008ebed0ae4352a63ff9ec99670d4a4f38f80501e3cbd3f2d14d8a2 0x542b6d467281181f535035a18743b6836a4320c818a0938a6746578b0cbd0034a43208816a91acfa0c8d40339ad040305061b17024fa96d64c9abe31406924e4cb986c5663e8339a996f5daaf3d154a48aa80d8aa8bc8841812ec2349021e84cd98c05f2f101d403e80bafcaeb391afa09cd68201aba64f78dca403996b1adeb) (l 0xa0c1bcf05c24054c01b4b87255a956fb5b9ed0db2a8306f3c170901536e55aefb569b6c079a65ec65dc372ab7ec1bcf064059fd45df24abe4b8f00da7255a9549ef40c3e10a8715209e32c10560d9a4e9f814075011722b3483eee4abaeac5eec1e0eb8ac7ac9ca3d6dfbda7605b0f44315908f68fc5c3323df3a3a99c9c6fd9 0x26647fc4acaf221ee1676d3510f3a0f290c86207aac41c0c818cea586926e1a0486221e35c30c8c1e0ea90c852072dc412a965d368848d8dea222e8de4675365267e4c2ea845ce22a9914ea5242be877d07148642103540379b4a85731a2a80dcaa8be264420c0fce4e010b692e11350a49d3a0c461201c04095dcdf6bb4038a 0x1acc101a8eaa783e35a9ca0da21ed1d0c887d9319481cb69b884752c755155dc476754aca16b54d568883bd0998765e8556ad2f290396d21fec392a95f71001752d912ffc3e970aa3f818cbf8f25180e6a15fa454245fb479171563a28b8f011cd4567279c322907d48641eb472082ae6665330600540057497a8cbf87156d3d 0xf8b5450e148c7268143628e8a13fb658e6a35b857e61710052f50b94a8e6a5038a5a25f59639a8d6e2cbf061751d542870097c3899915657a8ca2a39ab5aedfbde415da32e45b85adb8ba639ab8814b0094385c481eb322acaf51bc9a5934edc2d2d4a8eab09ba947c547258bdec33103940d500d8641827165135106572ea89 0x5025661d30f59b07555a7cd368b04940a5577d6a758f020a2998b357f2c2830d005533ca55e3b22e270304940a5e89016a242dd1a1c9405f84890f274acb165c4a5ae29c70ba8eaa143e52b41202d414511961d5416f02558320c0b584cbe8c8f4e805ab0eb091401f22ff04d5c4f129652ae2be24bac02570fe2893945fa92b 0x42c6d040304170a50f5578b88ae76ae45f98b4fd3c0757cb43aac4704578ee056c54785159e2ffec97935e4979450b1b8ba810b672bce80d544bea6540e32a89159734bc8a87dd101b01638aa38e81ca40c7aa943a6838aa900990e9908b4476504a2bb1bd4032b2b3abc3e97084782012825c3005693c18c806c304d7239180 0x96a45e4569e664a4ca181f00013b5b406541a506d422502960c97995ba143653cd871e282ca12282ea03284dd6f947853a1c7c018ba16ec5ba940b50314fac56f0ff63034917f2b2eb80b1c551c709fa1d34023ba907b1d94126b7900e06785dd0cda1974b8f075c8bfbb9767524f339228eca50b848d04940d5c6571751355e 0x24e87ad54b209c454920914844a209045a110f5a0900ee4226c7892a09d8805c400ea3c2940f352ce452c245cd15b843ba8cffcba8f2a19171c022170804e45dd34058209ca023ed350592a8ae85db10f0a2b7d46034f39355ed196f522f22ae9e64a4ca181c19506941b508943d52eb391774d016085a6ad1a0592a8aa3018d)))
open T8 in private def ad1 : T8 := (n
(n (l 0x4ed04f3591c9456970654875185ccc781243a9c4667c6d482833816bf3052b4f811b0a720538905547589cd33ca0ae50fa05c6701d6d25114a04f19ba547201b41205f803e22f40201cc17e2b18a40ac5ef8b2e75861d0c5a193411548d108a803e840307541c5f656b65a65211e203428538c66626120dd58b9d049e0f69188 0x29949924be4520900b8de1100ad3f010c88633b924abce0cf5128e39645219717ede508895e0100dbea49159c5 0 0 0 0 0 0) z z z z z z z)
z
z
z
z
z
z
z)
open T8 in private def allData : T8 := n ad0 ad1 z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 38 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 64 38 (BR.at allData 13 832) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 64 102 (BR.at allData 26 654) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 166 (BR.at allData 27 597) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 64 230 (BR.at allData 28 681) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 64 294 (BR.at allData 29 797) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 64 358 (BR.at allData 30 850) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7_ok : checkRange allData 64 422 (BR.at allData 32 106) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8_ok : checkRange allData 64 486 (BR.at allData 33 473) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9_ok : checkRange allData 64 550 (BR.at allData 34 548) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c10_ok : checkRange allData 64 614 (BR.at allData 35 603) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c11_ok : checkRange allData 16 678 (BR.at allData 43 22) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c12_ok : checkRange allData 14 694 (BR.at allData 55 1002) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c13_ok : checkRange allData 15 708 (BR.at allData 70 844) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c14_ok : checkRange allData 8 723 (BR.at allData 82 668) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c15_ok : checkRange allData 18 731 (BR.at allData 96 403) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c16_ok : checkRange allData 31 749 (BR.at allData 110 621) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c17_ok : checkRange allData 13 780 (BR.at allData 121 713) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c18_ok : checkRange allData 47 793 (BR.at allData 136 495) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c19_ok : checkRange allData 1 840 (BR.at allData 150 597) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c20_ok : checkRange allData 46 841 (BR.at allData 167 518) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c21_ok : checkRange allData 21 887 (BR.at allData 182 318) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c22_ok : checkRange allData 16 908 (BR.at allData 196 870) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c23_ok : checkRange allData 5 924 (BR.at allData 210 566) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c24_ok : checkRange allData 8 929 (BR.at allData 220 1013) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c25_ok : checkRange allData 11 937 (BR.at allData 235 188) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c26_ok : checkRange allData 14 948 (BR.at allData 250 239) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c27_ok : checkRange allData 19 962 (BR.at allData 262 914) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c28_ok : checkRange allData 15 981 (BR.at allData 277 577) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c29_ok : checkRange allData 9 996 (BR.at allData 287 218) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c30_ok : checkRange allData 23 1005 (BR.at allData 301 644) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c31_ok : checkRange allData 11 1028 (BR.at allData 316 558) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c32_ok : checkRange allData 18 1039 (BR.at allData 331 242) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c33_ok : checkRange allData 8 1057 (BR.at allData 344 732) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c34_ok : checkRange allData 7 1065 (BR.at allData 357 357) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c35_ok : checkRange allData 7 1072 (BR.at allData 371 427) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c36_ok : checkRange allData 9 1079 (BR.at allData 384 852) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c37_ok : checkRange allData 7 1088 (BR.at allData 397 655) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c38_ok : checkRange allData 35 1095 (BR.at allData 411 759) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c39_ok : checkRange allData 8 1130 (BR.at allData 421 852) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c40_ok : checkRange allData 11 1138 (BR.at allData 436 20) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c41_ok : checkRange allData 20 1149 (BR.at allData 446 1000) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c42_ok : checkRange allData 17 1169 (BR.at allData 460 339) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c43_ok : checkRange allData 64 1186 (BR.at allData 474 980) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c44_ok : checkRange allData 24 1250 (BR.at allData 488 179) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c45_ok : checkRange allData 29 1274 (BR.at allData 502 781) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 38 0 0 0 h c0_ok
  have h := step 64 38 13 832 h c1_ok
  have h := step 64 102 26 654 h c2_ok
  have h := step 64 166 27 597 h c3_ok
  have h := step 64 230 28 681 h c4_ok
  have h := step 64 294 29 797 h c5_ok
  have h := step 64 358 30 850 h c6_ok
  have h := step 64 422 32 106 h c7_ok
  have h := step 64 486 33 473 h c8_ok
  have h := step 64 550 34 548 h c9_ok
  have h := step 64 614 35 603 h c10_ok
  have h := step 16 678 43 22 h c11_ok
  have h := step 14 694 55 1002 h c12_ok
  have h := step 15 708 70 844 h c13_ok
  have h := step 8 723 82 668 h c14_ok
  have h := step 18 731 96 403 h c15_ok
  have h := step 31 749 110 621 h c16_ok
  have h := step 13 780 121 713 h c17_ok
  have h := step 47 793 136 495 h c18_ok
  have h := step 1 840 150 597 h c19_ok
  have h := step 46 841 167 518 h c20_ok
  have h := step 21 887 182 318 h c21_ok
  have h := step 16 908 196 870 h c22_ok
  have h := step 5 924 210 566 h c23_ok
  have h := step 8 929 220 1013 h c24_ok
  have h := step 11 937 235 188 h c25_ok
  have h := step 14 948 250 239 h c26_ok
  have h := step 19 962 262 914 h c27_ok
  have h := step 15 981 277 577 h c28_ok
  have h := step 9 996 287 218 h c29_ok
  have h := step 23 1005 301 644 h c30_ok
  have h := step 11 1028 316 558 h c31_ok
  have h := step 18 1039 331 242 h c32_ok
  have h := step 8 1057 344 732 h c33_ok
  have h := step 7 1065 357 357 h c34_ok
  have h := step 7 1072 371 427 h c35_ok
  have h := step 9 1079 384 852 h c36_ok
  have h := step 7 1088 397 655 h c37_ok
  have h := step 35 1095 411 759 h c38_ok
  have h := step 8 1130 421 852 h c39_ok
  have h := step 11 1138 436 20 h c40_ok
  have h := step 20 1149 446 1000 h c41_ok
  have h := step 17 1169 460 339 h c42_ok
  have h := step 64 1186 474 980 h c43_ok
  have h := step 24 1250 488 179 h c44_ok
  have h := step 29 1274 502 781 h c45_ok
  have hlast := h 1302 (by omega)
  have hzero : multiLits.get 9 1302 = 0 := by decide +kernel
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

end OMA.E107H1R1H2R1H3

open OMA.E107H1R1H2R1H3 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H3 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H3]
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
  have hanc : Anchors g := ⟨hcent.1, hcent.2, hflank.1, hflank.2.1, hflank.2.2.1, hflank.2.2.2, hsp1.1, hsp1.2.1, hsp1.2.2⟩
  exact core_false hp hm5 hm6 hj44 hj53 hanc

