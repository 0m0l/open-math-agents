import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step h1h2_r1h2.
-/

namespace OMA.E107H1R1H2R1H2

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
  g 6 7 8 = false ∧ g 7 8 9 = false ∧ g 5 6 7 = true ∧ g 8 9 10 = true ∧ g 3 4 5 = false ∧ g 10 11 12 = false ∧ g 5 6 8 = false ∧ g 7 9 10 = true ∧ g 8 10 11 = false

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
(n (l 0x82448d53c594b8f255a98d9cab5b632ae29537849d58d01239cd8f255ac01238997a63368d9abc8f251ec01259c53161ed8e9daba7f2f7a8e9acd16737bd8fcdbe63e737a8f9bde02737bd8e9cbd531a1ed8fcebd00673794c597b4e9611d8e9cada3e6b7a8f9cde 0x53165e94d597a0962af02345898a551e219524604e77bd1a5627004a73a5f9cde004973e195248825448d1a58244e961193c597a0a737be8e9abd0048d74059cde08d1a24359cde0d677bc0129cd00567365fc9de531a5ed2a584708d5a24129cde97f2f78012359 0x85948d001235e056737825689d08e737a1c92464e9591d2c684b8f251a819cdef4f1a12e2c95ab97f67398f9cbe095a2f001245c9355e252a56478a54d1a09213500e737a06512308e77bc39cdef0048d7d2d684b004e73c0139cd004967c059def535a1ec0129cf 0x4f1a52e19523615ab7bc01235c4f1652801239f8f655a93d684b4f561ea2c956b8b655aa2c96ab095a27e5f98de006737c019def4b1a0ec0125bc97f26f58f9cae819449219523493967352c597a4b1a1ec01259e4f165ec259def8b255a94c587a63e72f4267abc 0x4973802568986549a001cdef9771a2c25689c08d173e09512497b5a726c97ab97a5b34139cde4b561e96ecdab004e73812359c97a5a313c584b5bf3af56e8cad005673e5fd69c52d65e91756348a54d221c92680967378029cde8b255a23c9468048d7363c946b 0x52d65e22dc56808d173a4e578997fa734568cde0495a2401245d9725aae9edabc469591e3e59cd15a737a192345048d6780239df08d67341239cf4f6711c01239c5ba36ad3d597800a77be0c912804a77bd8ecdab00967bc12689e00497358e9cab63e76f98f9ebd 0x8f251e93b594a08e737c0235df4f165a13d8a475bef3781239ef8f655e97fbcde5bf7aae5f96ce53565a94d5cab4a920dc0124894f565e93c587a8b656322a9347095a278159def00497bd2d683ba7f2b782345ef97f1a6e5ec68d4b66d5a4c578941d584d6e8d7a 0x673be8e9abc00967798fcdab04a2af00125df63f7aad2a583708d177c0259cd055a73423789c8a54da12d5b4881484d14d5c7804b37bc23689c015a73a4c578b9315eac2569ce05633791a582697262ac12345d8a551a00259ce005673a2d578908d1e252a5637) (l 0x48d16435689d864d1a13d594a048d7380123698f651a01235df0d637bd2c397b008d67402359f00e77bc0239cd008e7393dab47004e7be3d956c004e77d3c564b8f255ec1239ce53165a94e6cad83244940129ef004a77e2c957a8b655e96dac7b5b631ee1c9258 0x9315a2e4c58ab86549e0569def095a7365fc9be63a6eb65ec69b08da2f25ec9bd8648de13d5c78004917e1dc26908d1a7024789c9771a6c2345cd091a2712b693a0d6737c159cdf091eaf20913459356af001245e19e277867abcd8b251a25d9689824c4966d9abc 0x41cd44a1c956a4a8e15a3d946a468d91d2c597b048d2256f9ebd5bf36f92a584697e63393c497b53165a13c687b00a73bd3c58ab8b655a22d956c468991d6f9cde86495a25ed68c5bab5ee5e96ad00962f023789e08de27d4c597897a5a358f9eab9355a312a6837 0x4ada0e81569cf15a737c12469c0566af01259cd048d17905123400d16263e98cd0048e780125de0d1a27401259d8b24d1823469d048d6740135898e551a23c5468864c9211a5624048d7bc035def8fd67791a582787248d412359f008d6796fabde4f66d590a3512 0x8b262ac258def8b24d2c2568ce095a3361c92ab08e2af012689f01177bc58abcd97722ae5ec8bd009627026789c8b1522d8f9cab63efab58f9bde049a2f00129bc8648da16d8b7a015a7365ec69d45c98d107561209737bc05cdef5ba75e815689c9b21eac02cdef 0x8f252ad07152305637be2e956d4f5592c01239d8f656312d8c568fa55b619546886548e01237890048d154d6cab97e63362c946b08da27e5f96cd4a960d24f59de0d5a2729fdace4f5a1ec2568de53166ae09256800a737c259cef83245611a2836468a118012689 0x49e263d578919e273423459e8f255a13d5b784eda5280135cd00d737a1932580d5a73d6fcdab8f551b12c467b8b15e2c1235cf5feae2436789c8f95a352c59785ff7a262e57894b4e5ea1932784f1e12e3d568c4a8e1192d9c56008e73d2d8a47004e6f23f98ce 0x97f1a240259bc9bb1eb54d5b789355a714d697a5b66dea9ecabd8654de24f5cde8b14eac234abc87709a01568bc004d1716ecd7a08deaf18fbdae08d167012689c52da1ea4e569c19e273812345f52da5e812469d049177834789d08de2750912784a964dc34789e) (l 0x4b165294d59784f16522192358428944c258cef53162ac129abca3e6af98fceab049a2756d9c7a00963365e968982449625d968ca3e6b365fe6895ba2df42345de535a6ac0568bc15a73bc0259cf97f9a702569cf015a73c6789cf4ade0ea5dc69c08d22725dc689 0x87655a20913584b4e1ea3f98de535b1ed2c38464a8d91d2a384787655b12d564b83244e11a385604e6af013cdef00566f015cdef469209e0951484f525e93c497a93d6738059cef9395a3024689e8b64da22c936853562ac059cdf93d67365c968b0d1a27005689c 0x562793c596a9725a253c697a015a2752d597a4b5a1ec3568de535a1e826789e00977be0951264b1612d2d59784b571e8678def4f571e801589f83248d66da7890d5eaf13d8b574f6715a3e956c8fa5b352c36ab8fa56312dab474b0e2ae0915684e9651e3c957a 0x48d62619324504916781245890d5a279091245824c5141346890d1a27a5fc9cd97f1f7a5fc8ab4f56d225fc69c004da723e578c04da2713b597a97b1e2e5ec69c0d5a738239cef8f651ea3f569c5be36fa3c948b00d67363d548c8f1522c56cdef00562700135ef 0x4b1e0ee5ec68b4b5a0e8246abc08d16f02469bc049a6f21c256887089a22c55694b531e20c512483049660c15688b7166c1368bc0491e254b69789b71eae0c213587715a01269ce93d5a714c69ab8e551e024789d8b24d2815689d004916609234500d167a293568 0xd167c6789ef63e76ac23459d67f7aae19226853561ea5d96ac87249aa09137804d16796ebc7d53161ae2a8346049673803459c5ba71f64e568d531a5e03459ef15a337c8acdef08d167e5f96894b164ed2d8a37535a5ee5fc69d539a6b65fc69e97b1a264d578c 0x8b162ac24689d08da2762d94684b561280124698f15e260c95689b65e246789df095aaf28f9ace09633793c5978096737d3c59ab82484e11a563746898de2c937b0055a250725138ba51b14c68ab5315aae2c958b536b1ee2c94ab8b24d156d8c7a5ba35ee1d9268 0x522af13d784b87255e9173524055a3782359de87655e93d8c568fe63353d8c47468d4911823564f6315e1c923882451e12c387a8f215e8139cef04e737c367abc8f711a01359cd05673bc1569ce16337bd3c49ab53565ee5d98ab469649e152234048d1729feacd) (l 0xd9e27a2e568d015a37a2d568c8248d60358cefa7f6af826789f15a33bc135def0d9e27d7fbe894f5712a2c946a4ea251a2c947b08d62f002359c4f66d5c1239bc4f6715d3d9b674f66d1d1a2356051aaf10923784288d153a584587255ad2a354787256ad0a1523 0x864d1e0256def0d1e27c35cdef8e591e22c53698f151ee3d548904922763f59cd87249223d578c4b158d63d569c1a737bd9ecdab67f3aae092458091e27a3e5689531a5ea1932464b1652c2359ef8f95a312d5c78a3b6af12c587a4b1e12c0159de15a37bd2c397a 0x4648de25fc8ce97f1b351a562315a2f34015cde0d1737a4c56899b25e265fccde4ada52a1c52358b70da53b684a4b56de25fc8de8f95a713b587a004d670235cef00973793d694a008d738045cde4ada12812459c0d673bc013cde0d633792c58ab0d9ef796e8cbd 0x4b5a4e8568bde83095a0135cef47973360c115987095a60c13458708d160c2345877166e0c124515a6f781245ef4a4d5e22c947808d227823489d0966af0469cde5be71ec1235de15aaf354b568a8b251e801359e19e26f0569abc15a2af0678abc0d15e24345689 0x63e7af98f9ecd87649a92c6a3b4b5a8ed3d7a454b6acdc0258ce8b952322d548c4f121ee1952584b565292b59484ad612a4e578c9359e264f56de9bb5ead3fab4515a2f7d4b596815a6f7c025cef04966f02378bc08d22f02478bc97f1b3a6fc7bd095a6f29fcabd 0x15a27c05689e00d5a240239bc008da240235890066af001368900496242347ac46960d209215846958d219234853631ec015abc8b651ea2c957b08d5e251a2534004a778129cef04a737d4d5c7a4fab1140259df8b64d168fdace97f5a366d8789049637a2d937a 0x4a9a11d2a38454688d1517562445d588d0a124541d588d0523144144c908abdef0d62af0356abc0d5a7343568ce0d5a3343568bc0d5a27c348abc0d1eaf034789c0d1aaf034689f08da278158abc055aaf01568ce055a33415689f055a2781356890491a24123689 0x8f256ae3c58ab8f15eae3c578b8f15a2e3c54ab8e615a23956788b24eae2c57898a4d9e22934788a4d1a229345887255a2193568864c9a219247886491a2192458824d5a2093158824516205312481448d16ecd7b5baadf56e9d7b53559a94c567b4e9a11d3a6846) (l 0x87148d14d5c6853566ac158cef82544e11a38274a958d0236abc4b126ae0951289ba5f352c497a4b66d1a6f9bde8b651b12a58368b151a12d5c4a4b525e92c4978a3e6af68f9abc9b65e325fd68993d5e263f57898f95e263dc5688f655a23c98ab8f25aae3c967b 0x468d8916eac7d86a09161c98ab82448e13c598a4e965193a594586a49166ec78d055b3bc138cde0091a263c958b00916252c564b0496339192578004b37e0c12354eda1e93b784a00916714b587a8f7162e3dc59b055a6f21c356893963353c48ab87155a53d4c78 0x51e27c58abef8e551613c697b049227a29335808d673e0c92388fd522402589f00d627d3f9c674648da00158bc4208d141238bc4f6ad5d3d8b56008e2f12a39458f25eae5c97ab00d1a253d9b464204914023abc008de250a35245baf2b61a92364f6719e1c93ab 0x5b6f1ed6ebc7b4688d1858adefa7fab796fcd7b00de27a6dc78c4b5f11c12789e04da27858abde00d627858acde00d67bc267bcd97fa778058def82548d80137890dab7be3e54898a555a00568cd824c9612a684663a76b03468cd00d627402589d00562757dbc89 0x8fd73793d5c684f565a25dc68c8b151ec3569df4b165a026abcd8b15aac126abc00e737d2c387b049167e5ed6894b121ea6e9abc53632ac0159df04916756e9dab8f551a402469d97e62fa2d578c0495e251a6846469a0996fab7b9b71e265c668997b1e34035cef 0x4b0e52d3d8a560d6337d6f9d7d4f6299c3569de4608d1d18234553559ee3d967b468e514239abc08f37be2c356853559e17f8dde095a37e3d96ab5b629ee2c938b0d1e2f209247853559ea2c9358830d5a20c312500f37be3c556883155a24f57de4b4f1e20c5123 0x53eae263964680049a712d59688708da61c33690d162722c53788f25e2e5ec6cd8b95e3012369c08da6f12b587a4ad65e92d694a870c9152b687a0d5b7bc028abc00e73bd0a56124b166ae1c38ab824c4a10812254b16128349abc8e515a17f9cde5feaf796ead7d 0x97f23362933684f5612d5fde9c00de27403589c04da27401345d9355a26295678008d1666c978b04967bc235cde04962716d9c7b095b3796d9cab97622ad5d9c7867f36ad3a78468248de25d869c52e25e92b784a97f62ad4c78ab8fa51b13c56ab048d6f2195478) (l 0x8fd67392c397897f5e268dcabc0499e263e548c049227c5689de9be5f7a5fe78997a67353c68ab87149188abcde428d8492c39ab8254da001269f4b1a5e823589f9be5e2423589e4f1a6ad3d5b469bf1f785789ce4ed652012489c5f6ae2448abde 0 0 0 0 0 0 0) z z)
z
z
z
z
z
z
z)

open T8 in
private def pktPacked : T8 := (n (l 0x234b7bce239c2368347b256a247b8abd368a015c59ce8acd569c7abf46ab356a6abd568c478a6acd1259248a4789256701599cde23589cdf1234235c2367359c59cf468a39cdbcef689c56cd7abebcde478b01233567cdef378a68bd2568348a347a23454bcd69cd1235458a89cd58cd59cd234747ab7abd0135012523597bcd 0x245937898ace01346abc8cde789d59ef8ade3bcd59bc78bd67ab678b35692589568b89de02357acd589d8bcd5abd0139bcdf3568345825782456126878ad58bc259c268a078a278a3469236903591239369c68de56ad34686ade89ce59de367856ce124559bd6abf234a347813597ade238a25696abe9def467835894abd5cdf 0x235babcd7abc12479acd68cf89cfabde19cd378b1458367a67bc78be238c1578159c237b128a68be467a138a29cd267a67ac0145258c23571456589f034737ab78ab89ad247a346756cf568d056c345c124689bd9cef48ab58ab569d236a9bcd156a247858df358cbdef689d239b589c0234237a59ac234968ad456a24670569 0x6cde345f457b012668ab1346278c67cd46ad69ad67ad359e05688def1367126715670259134a3457467c47ac134526782468239d27892348237868ae67de589e569f569e368934592458156915683489158a29ac12580245257aacde3abc5cde0129126a79ad245d3abd129c145c346a59ab456b569b4567178a9bde578d59df 0x5def457d68cd345e5cef68bf89bf89df8bde45783578125c359b139c158902582489345a679c 0 0 0) z z z z z z z)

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

private def initPktList : List Nat := [0x5678, 0x5789, 0x6789, 0x89ab, 0x8abc, 0x9abc, 0x5689]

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
  bindOpt (addLit s (tri 8 10 11) false) fun s =>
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
(n (l 0x47 0x65 0x6f 0x22 0x24 0x26 0x128 0x182) (l 0x274 0x139 0x137 0x147 0x1a5 0x2224268485d56a83d71e8d492899 0x1182224243c6b54d983d1863146391a1a249491802 0x1182221e35aa6cc1e8c518e34452815) (l 0x2d518600dc7a09 0x30c01a97 0x4608890996a8111327f4018c3 0x11816a9b5 0x8c117a2242684878e092d5 0xd020f36a0081d925 0x2302d814a03e22ad52fe4c81ea0d 0x2b09c04a0f) (l 0xa80836b0996a371 0x20da9d735a84c2c190 0x2a7563090471ee19620a4 0xa80836b0996a442 0x80d4a58ebb680b0af9c5460 0x41eb5407803 0x54041b5 0x541aa0d0070990938d54caf0eb01b) (l 0x541aa0d4243adc6aa6006af23081b 0x540420f 0x92ad518c48a28445 0x24ab616ab8c244cc86322e 0x2d85aae25068c1 0x20e00455c178a55b0b552d2377128bd698c2 0x1541c008ab81905e29492ad8552b55c6122826d75c5a5a46e045c48a2 0x5404002) (l 0x6d107003086aa457a07 0xda00352c2bdaca8b 0x54da04305c8194500a0081aa30ad3 0xa8080862bc022c0 0x8e087184bf9fc 0x2a6d02193e514014fe461 0x6d00c20600a230fe223 0x2a020218af) (l 0x2a02021805 0x61b327d0b6154b8924a88863122 0x5404043 0x18a5184411c420c 0xa808184e2106b5d 0x5404461184e2506898 0xb00b 0x5f03f) (l 0x20838 0x44041 0x60041 0x10015 0x4788a 0x638c2 0x2c83a 0x35842))
(n (l 0x45043 0x8a894 0x908a0 0x4788c 0x638c4 0xeb9d4 0x36844 0x46045) (l 0x4b045 0x62045 0x67045 0x67097 0x740a3 0x918a2 0x8c10f 0x8d10f) (l 0x92119 0x92119 0x8c898 0x99898 0x99918 0x750a5 0x928a4 0xfe9e2) (l 0xff9e2 0xff9fc 0x107a0c 0x197b2c 0x1f2be2 0x199b2c 0x1191fd 0xc9990) (l 0xda9b2 0x1c2b82 0x109a0e 0x152283 0x1542a5 0x1a2341 0x11a1b3 0x11a221) (l 0xda193 0x153285 0x1552a9 0x15eaa8 0x160aa8 0x16bad2 0x1c00a 0x1d00c) (l 0x1d00e 0x4a02e 0x5004c 0x51050 0x4b034 0x67034 0x51052 0x4c03a) (l 0x52058 0x4c03c 0x5205a 0xd911a 0x15211a 0x15c174 0x1aa174 0x205174))
(n (l 0x1c1266 0xda126 0x1ab180 0x1c2272 0x154098 0x1c62be 0xc078c7 0xceb80f) (l 0xc0d88b 0xc4a82f 0xc5084d 0xc57999 0x7c46805 0x144b833 0x20817 0x9e8ab) (l 0x840388d 0xd403897 0x2d40399b 0x21819 0x2281d 0x10983f 0x19983f 0x1f483f) (l 0xc883f 0x5404af7 0x5404bad 0x840488d 0x244b835 0x4780f 0x3c63b2d 0x3c4c83b) (l 0x2181b 0x84c17895 0x4c4c83d 0x2281f 0x109841 0x14b841 0x199841 0x1f4841) (l 0xc8841 0x105699ff 0x104ffb6f 0x1048d9b3 0x9a889 0x47815 0x544c83d 0x22821) (l 0xd599897 0x9887d 0x109843 0x14b843 0x199843 0x1f4843 0xc8843 0x10c8d9b3) (l 0x9a88b 0xda86b 0x84c4c83d 0xa5c1e899 0xccc1e899 0x265f483d 0xf4d9919 0x84c5285b))
(n (l 0x2954b85b 0x2959985b 0x6d42d925 0x99885 0x109845 0x14b845 0x199845 0x1f4845) (l 0xc8845 0xb4cff845 0x7fc22b6f 0xb5507845 0x6cc2291b 0x9a88d 0xe3d699ff 0x83dc7ad5) (l 0x83e22ad5 0x83db8c5f 0x1185c4a93 0x16aa13 0x1b8a13 0x213a13 0x1c4a97 0x21fa97) (l 0x22cb33 0x16c9b5 0x1185c6ac1 0x11856bb8f 0x340f004 0x800300b 0xc1f04d 0x141f051) (l 0x14c1f007 0x8878f6 0x2420053 0x10007859 0x20878fc 0x542105b 0x4c03e10f 0x4944a059) (l 0x2581e919 0x2582d925 0x311061ad 0x8dcbf9e2 0xd79e2 0x238d79fc 0x319061af 0x260d79fe) (l 0x838d78d0 0xa948ca66 0x64153abc 0x7f9692a7 0xb48ff2bb 0x68153abe 0xaed6b220 0xa09c3343) (l 0xd5d41386 0x839c2b70 0xe2149343 0xe2149357 0x6c9ae385 0xd5dc52a4 0xdd1c2a34 0xe39abace))
(n (l 0x8496a2c1 0xaa5c5b5a 0x849b835d 0xe214b35d 0xd75c72d2 0x118608387 0x84a13413 0xa5a09c3e) (l 0xcca09c58 0x104d69444 0x104e2f36e 0x118209b86 0x104e30388 0x540b007 0x3c0181c 0x478aa) (l 0x5c448b0 0x1f8b0 0xfcffa02 0x7c5708d 0x2b819897 0x478ae 0x2b84c839 0x29457057) (l 0x208ae 0x3c638b2 0x254178b2 0x208b2 0x3004a82f 0x3005084d 0x104ffa04 0x478b4) (l 0x2641d8b4 0x2942c8b4 0x218b4 0x358b4 0xd461097 0x3084c83b 0x2942c8c2 0x84c509d2) (l 0x8187e9ad 0x10cffa06 0x97a06 0x3104c83d 0x3105285b 0x368c4 0x228e8 0x750829af) (l 0x644ea097 0x84c519d4 0x64c519d4 0x6d4ea123 0x989d4 0x820ff845 0x820d890d 0x8dc36a08) (l 0x820d9917 0x98a08 0x28d4ba58 0xa0d46045 0xa0c22ac8 0x28d99af4 0x28df4baa 0x264eb191))
(n (l 0x6d4eb125 0x999d6 0x2954ba5a 0x2957b333 0x295f4bac 0xc8a0c 0x8308d9b3 0x9aa0c) (l 0xa41699ff 0x14bacc 0xb315f9a1 0x83d6aacc 0x199b2c 0xcb1c3a83 0xe25b4293 0x83db8b80) (l 0x1f4be2 0x1f4c1e 0x1f4c36 0x83e13c50 0xda9fe 0xdaa0e 0xa4969a01 0x6d5672c1) (l 0xda9c5aa7 0x16ca96 0x1bab32 0xcc960b8d 0xcc9c7ad7 0x215be8 0xb05f4443 0xd75f445d) (l 0xfa16bc45 0xfa22fb73 0xe3560b70 0x1bab88 0x5404461 0x2a02007ac1 0xa808 0x2ab04d70c2) (l 0x555e041 0x15 0x3c 0x20abd41adb8da2c0 0x1055ea0d 0x15eb55048b5 0x41368b5462a09 0x82e3169a36) (l 0x105609303fc1f002ad2 0x9a01201a49404804 0x826d1608c501c28422924576b4d9438f 0xe46278830002 0x20abd582820529fe12e2d40709500816cafc61 0x4157ab0462899 0x4136826230a3159ea9c10a88 0x1055eac1) (l 0xe92601689e10f 0x1055ead5 0x15edc45aa09 0x20abd 0x82825c50b4 0x20807 0x41410085c2207 0x41))
(n (l 0x16 0x24a1640d803 0x1b284d184929194cee342c998 0x36509a3091912ee345a809 0xe10d94268c24948c91512e99c49b8d 0x232d58529755aa8dd1a85b0062d41d934 0x1196ac294499755aa8dd1a808 0x2131192ea8d41a208) (l 0x1549b284ce2c5a099 0xd928284d18004918 0x6c9414268c0aa5c5809 0x2a9369099c7b8b4e216c1d919 0xb55f412418448628445 0x5b0b056ac6001025d5d81b 0x8dad8230b056ac608840204b97e 0x8da82076b55c78095768dd1097f) (l 0xda2825aae3c91ab55ac16c0386a0422304c002 0x2a6076b55c78095ac5f904803 0x16c38f7d0250aead7 0x16c132076b55074602fe29407a0d 0xfa40715e 0x1f48c5 0x85268fa407125 0x5b00ed6aa0e8c203cbfa0d) (l 0x1f446111c2256ab8f 0x464c083b5aa8dc17020 0x1b25b0465ab0952680396ab8e 0x2138994ce2d56a045 0x6c94b427233185c511722ad5933934 0x109c62935 0x5526c952427232455ab461 0xe116c3320b6880d6460) (l 0x2138990400145aa09 0x15211908a8d630208 0x1b254b09e30119 0x4602640ed6a97f14ab6022209 0x8c0fa0992c1076b548297f14ab60010c4 0x11816097f14ab610405b 0x23083b5aae24bf81d0428dd698c5 0x230b8a5aa414928217d0e3c62802) (l 0x230b8a5aa414928217d0e3c0d8c5 0xd92a584ed5a30918 0xc511ab5504844 0xd92a584ed5a30ad5 0x1b254b09dae919 0x2308c3268e1c01a81 0x18a0381085a 0x1184628c3268085c3a81) (l 0x1185f42905b057c4b2d3 0xd756ac617d0a416c2bb06a00caf84d 0x1b4236a95aead58c2fa03608c5010fd6c2a7 0x6d1aead507641630b8a18a4d01088c5068dd4b009 0x46118a11141b8987e00c1a897 0x31410a97 0x1b4236a95abad507704c82c617183149a021 0x1b4236a9613b575aa4601dc1320b185c60c5) (l 0x2d5077184622d841c8dc01058 0x16ac6118848c9238f 0x4c02146e00d6985a 0x6d1b8ad58c231001ad3462a1553b89 0x6e304c6223152f0d9c0008 0x368dc609c61130311ba237268a5c35009 0xda2d5826fa1c3b8f010ad518896 0x6c960ad5231181f4008))
(n (l 0xb056a93207704c82c607d002491b33 0x368b55c780918882001a23 0x7086c952c27 0xda46171484dc4808 0xe11549b2 0x17002 0x8c2b551b8ae0405fe220b5 0x2d50422309285b) (l 0x5aa00ce9a0f 0x1b35aa0842d925 0x230ad50426d452003 0x2d5042494049b5 0x42c615aa084048581463acda20f 0x42168ea44446e33e2e80e 0x1e640b9358 0x23088e7d0d65f138d) (l 0xd9c615aa084038093682adac9d5 0x1b46b3111c72d2 0x8c2b542c20e004e38622d8 0x3671856a97f0b0838014366e8209c70c4 0x6ce30a96166265c335d 0x8310e8c4 0x1549b38c2b5609021 0xd9c615aa1a8101252fe5ed062d3) (l 0x4615aa0805097f418b4801b8e 0xd9c6108a6d169208 0x2a93671856ac12 0xd9c615ab09d69b8e2fe0821f86a 0xd9c615aae38bf8210b030062297 0x6ce30ad5826b4dc717f 0x2a98c208492009368e245f003 0x2d58c2084041b5) (l 0x11840180970c084da0a4 0x461006025c3021 0x461006025c30a4 0x8c2294042d5 0x4615a80805ab8d 0x8021c61 0x4010d0405b3602961fa8d 0x8a00e301b44100d1943de0f84215cac0) (l 0x8021ad5 0x4508718160009 0x802187c 0x10043 0x102b57071640708b 0x10208 0x101fc 0x10003) (l 0x20 0x45 0x6d 0x1c 0x1e 0x36b1804c05a 0x8c0310179036d0b014938a 0x14ea213) (l 0x41e00ce9b71 0x6d63003e036aa41a924114290829d36d0b0149003 0x6d63021306a490829d5 0xdac60 0x41e00c04c27 0xda803 0x7808 0xd009)))
open T8 in private def ml1 : T8 := (n
(n (l 0x2d059 0x82103 0xaf15d 0x628b4 0x4b099 0x1008 0x2d006 0x2d008) (l 0x415e 0x4034 0x9205a 0x2d17e 0x99084 0xd7104 0x150104 0xc048c5) (l 0xcea809 0xc04a59 0xc04af5 0x6099f 0x8356a8c1 0x488d 0x83462809 0x31404a91) (l 0x31404b2d 0x31404be3 0x8cc04967 0x24eaacd 0x24eab69 0x24eac1f 0x261ba59 0x2628af5) (l 0x4853 0x7859 0x3c8d103 0x16c8d125 0x4d046119 0xf11ad 0x314038aa 0x5708d) (l 0x24eaa04 0x62099 0x7fc4c9d4 0x7fc4ca08 0x8208ca21 0x8d504173 0xdacf0b28 0x3140705a) (l 0x62a97 0x5aa2302d925 0x5aa6cc2d925 0x154c615ab04c9200941a5f9c72d3 0x16ac6101049209a97 0x8c2b480181b5aae3d538a4 0x8c200c04b86 0x1b5) (l 0x193 0x3e871918451a806b2a59c4808 0x7d0b0630a905b0024d71253665fc2c2d5 0x1079c6461 0xaedc7a375aa5fc0783b 0x11802da97 0x7d0b06302bb56a02092444 0x20f38c))
(n (l 0x107892ad571eb01c5809 0x1258c0b0004270 0x1258c0b5160008 0x4940485b 0x1d710c0485813083613371 0x107892c60 0x83c494c813418a821c2009 0x41e) (l 0x11800497f006839c3835 0x2302d5 0x213 0x8c109e2c8c5 0x2a9230cc9f21b2 0x84c0c58c2b0609904 0x552311068c1 0x1096) (l 0x2 0x461 0x2d5 0x2c1 0x442 0x124 0x2a7 0x8) (l 0x5b 0xc5 0x99 0x20c 0x370 0x96 0x45e 0) z z z z)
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
(n (l 0x5c0805210b612c260b2108088b889524008cee1701c21c64911083240380b802b1041680a89500a07c90031d258602c96f0135883fa0cc7ced89402a0fc87d43e259d0381101407b51e08210f807e3d228db80a8b324107efb7c0b91d0794940961448281f8a80716d07843ba5952c89634b121c8c452210c84404d825614b02 0xa01110f7c149c5da6b5a4b0b73334b83a16a44d12e5d0168007b90718e23bc2d838b70099964270b52e64782e042292991ad28284905a0330bc0e8018242da025b1593460b4b02a0582142e8b31c6fa6b5eb417d6840efe2631603ec06d80bb2092512992e5fba14566258920619188402a106882440a428140027930dc8910 0x7240ea2dcc78c938140d21a8bc81a16d57b10c014749281d01e5b9cbd0e023e2dcbd06c79a83485d24e5e4731e10607a0d725e0285dc6f35bfc41d5ddc20a241d7389240074ced300ad892c4907011f16e5e8350690ba49cbc8e63c20c0eb9090fbc0980d20b09392617039404801f77008ddd8ed97502c080070df3c0059e19 0xbb2545277d0b281be1e72521344b97405a045c4778f211e0b8050100210b819428b40bc2e28660a81604d06070c8a86f843a0b3f435d0f18c5661256b740d0e545825301a41612724c2e072809389adf7709289075ce2d2e798f28b609e10cbc85cc92814052b70ba0e85c12e878c62221667883ab5adf232150381101416f4b 0xc92f15281423c8d4d1813b97171e0460ac4eaf715fda666960228938a848c5801102f822d06406b11871a05437f3d8140f592d1620339804ca4658114a4c7a89604523595d6ed0c233bae68c25658687603b0f3720eb1430c8bd0383a8d4fd2555980ccd2c244b2714497c2255f8f40591700191084a0e85e151db45c90d0958 0xe5e1e660153118b1800e991c2007e8585ac2e48ac00e517653111279c97881247d123005d57cc4e0ba21480ae9d2fe26cc192c264291e9c04c1b0d8c6ad7e120be42055d723d7bc0c9f11721408cc72d53118719804c92f15203782c9613213860cf81ef0a04b41303573117e11cbdc26c04cc0d8c323b84d182153118719804 0x300107b049a1871c27dc788f002c75f12f697a5b19308974ef30a1b06003d17c2c4e4b24f08992abec128b0c4ccfa9853083c00d049a1d849a0afc32040e4924e03c0461c660161f3cc167d00e171e04758a9421d7c3bc0c82b1794bc2d8d382f8778bba600120767ccbf8c013660c96132148f1306c3631ab5f8482f9081575 0x6122c150ae7f61ac5c189112b9fd04d2280bfa265000ff931032562a99b0bd17e3b00c851192c102fc9b0bf25e80961130032268423ff00646109a0955f60945862660681d9f50faecaf0a610bf9f30240684d8f00c02caec01d80649a8f11e03049a001c38e102cf25d015b5f53bcc01850d83001e8be16274184b24f0898f0) (l 0xe0a00080d0f310e0ec61d2a6230e366b40b4cabced16f19389e41b8280c32fe021016024041b46154dc6112fc5cd92d5311871b35936902d32647926bd1835f40536095b5ac5c5f6198c2d2f1602cf886d112104040acc503d1814511131cb1e0a988c38d92063a643abcc00a42c7308d9421d80411b8f027b444ad2f093e669 0x19fef43de140368c52968f20dc1407a1fc31c08404ce4629381894f40f3f3847233de623c600aa4c4b727918026d205bb854c461c6002970d94cabae3d7ff17a264611300322682882b0325c593a988634078c42091fe0fac341440118a10ada2cf3760eb17e1b42756340901a3147f462079a240786d1e37904e21080b0126 0xd7d41f7c0940800c1aaec8224c3803028113e80353d0204f00098651be92409e2d3e1a2eadd80ec3cc0848b1d63187b81913200e91400cafc00a9f301131e98e41018d4c6200d4f4009480d1756798ec760eb1ec09c97019278640823c0253b1ea18651ee921ff405005ed12084da316ab2e7463c9c9f93f8638108099c8c527 0x287fc2852bbf311e3968500dc0487a0998877d6d5681802a93dcd42f157dc004bd1324b8611797930323b84d1920045e9108ff6999aa6230e308b0562b96cbc6e51e41400082c108f99acc893f27c0d44c805283bd0e3cc370121aad52e968bc81080b0046a69f06a6443593f00a4871e61b8090d573e14244a3593327a0d400 0xcf030f220667c4b851801243949bd874c5ff3c02013c278240286585afdee25c450a23205004e861d06ca2138f500070c93b1665f45a7c7c098638c41903e48bdc203e0f60c9a130c70a5588020040509880a449b00b5c19adf3125a14009130103005527b9bc400fca9f81e4084c70c52724e8368c922791468a24c8a5000a3 0x1418ac041781d41445c8f1083e800686198c2d2f1602c078f10560f42889e1137880c8020800401865d644359ea19231801d024c2424e8713e3909f0bd1da3a80256a6a96dfd130903d1e62a6e3c000f4cc4324c3801880cda5c27814143290a211425c7b99709e3e8450cb206052195410028294e1a1337b84f114040c80483 0x6237855a2a95101f854a2a10046408600a4a00a83f0c401e802660127e866a6caba886cdbae21fa10bc18c218640052864a0ee0197e06202a385838a10a40de2e85a3db2c0201c9bae27720b1e03a04a727410de4f44e80129d0ec27d1409a2ca0ba0e63f01a0386cb1f8bb00f4072299008035148078fb144225e34ff004272 0xd13328b359a20033080c126ff00a022901f05059203b7472f37c0b71ce1628a640201e0108b04e71f00aca38080af5fe1b777d8fe112f1a518a281a1c05004cd8357dc2839581bb70aa4e1928358f32465d21038f020b662990c44c4054070013301bc0412947e8017e09d0ae4c809a15a81a2982ad1bc6c892f2a0a74115285) (l 0xe09a5a3d4a16499f41560e19e4116a50c433a99c5490b84700020442dd336a045200000501c38de62195704d014800a616877e8101adf04551c7c0b71ce3ec7b08974628a068701401338081510c1886414300a0385294200216ca8c5140d0016eb081856cd2c0b241d741bc7e0216309996a9482f0a30092170c1b8be1c3832 0x972854f42b08001ad1eba0de3f010b182d52905e14601242e183717c280fc298d223794a0a651005936ced1a7b9970bc4b60bb40aaf184f244344a4a295ea230ac20326a70223a58268181c4800052002986b7d687685022a8e3e073801bd80a05d20d1e31a05401332e538490f051086712000302cd16ea045200000501c38d 0x7c8361a84860c34710444a0ee03d22fd0f82b932026856a70865f22745e00d2543180d03f042fd0bc410147f530fc0c25a1af069d025b0c823b008240c4fd08ac7c4a02d91880a8a501c508520090311bc6cb0436ba1fa0247c064a94720c140ba3016259bc2fd02087c34c812e96e1397c9a541167014e01fb8bfcbd581641 0x131e05c03261a89d43a14929a0446698733a0000a05c0020f444c781cca4840508d5a828c329803c0100a20e04006e0a06cf184e40c354b381500404987031510a85c0006606222a0832080880719b00e0306a53302a0cc00e40ccd8a714c040008d6f8502e0e33b2c3980c294ad3e2b29614778072c231e85117227844e8632 0x2f3e635da42ffb88700c9969b307fc017a782931920c188308461c681348e53c32c0a05c0a31e8898f0b0d24ca50419c584ca47720633000e780087307a2263c2dc08c38c563c44f14f2a339ac800088730281703252341594e01a4760c840ca31d23076b6b1747060a83305000a04346b5c8cb0e61460c2418093190447a125 0xce8cd0c61a7012040060e22f71701c032a9b667334067c3199d61b1506840481b056404cabd0d10710d34c387433a18c088cd0d38090200307117b8b8d019f332e833a066a318662810018383a0750cd5490cc4d720080022ff080a83420240d82b202655e86b438b82a1042060048200e1c6f080483827bc8b6b51ccd01df12 0x20180401c34af3820c6680da2a02e082330070110482dbd2b24ea01474f0fd7288a238ac7883c112d99c432d3c32c3983d028170cc929a260e20088c38ed35106d150170411980041c026a03341596e1e2024d18cd0220aec175a22921503a9d1b5e8ce4883b3ce8f1611042cd00068586c3a00a6ee2463804310672441d9844 0x1c3386084c34c025080385482af80c080111c37f1173aa86084c34c2a4320101c23860733c03488334d3f8989fbe4979b0931804c10a2105300b270db14e105e1a481d4c1098698d2151263177930d2868a4cc1828898e62dbb870d4b34119e89802fb7cbd21511b04998180402e262e2fbd5e70418fe296146511687261a42a) (l 0x1a4419a68001a68e05c22000c53523b39a8998045c206d925914998801969832891f018c98a420386e7ebe6c7f0cb29650568fc58090710473205094c7a1443985c032d131e0a988c38d32d9a06c23e0c800407010182338d30094200e1520abee1fd442a067a06d6a58b800c3207018dd26032d328ea04c491f35133c320010 0x20256c5271371a8ea807d0105c04f0d641034e3f58ec5b169590040d14030180bc64c380405903f1b64a60731781c0c8686e1f828441a93504d47c94434e0a3f416d52c87c9a80f000c021db448405c070d38b21b346aa01969ee7419cabee080380180e1a41b7f42882fb2ca599c22f74180f2320b21104d4080552a43879e0 0xac96816106c1fd83dbccee3b8ee3b4c0c5a4de30255e30215e301d75ac0a5d6b035612c0e584b03553300d5f2c1ddb15b15a65a65aa76160e6d2ace2f82797b144e8382becbf5ee41bdec4e3d4835b06778d7b980bccbc89ac1290164201a0e64d132691d8190221424a546b37004a394298b81ee13c35d040510d9a44c23b03 0x2c10e121e17b05c8e0a1f50b0a3e215d5c043faf417900a4dfa6f90409bd49e1bc4dda6e93728cb4dc2b718c3be6806dd1401054834202870a1ca882a20287ea1fa87ca1ea878a1da874a18285ca172858a162852a14a852a14284ca16a858a15ae87c1f077968560fadf5bb5bb5845b06961ac19586b0615b308760c2b35832 0x6af122a94d04f0a2795e044eabbe89c5779140a191dd44fabb89db4ed22755d94c130c3b0898575d12ca5527594902494be46b2928022f49dd278012afa2cc5d0eaa7513a69d24e8a74139e87b51e35639c9cd5e03c83989cb4e521dd5cc0851801c947a1aa8a21cc6585c13466472508c1583c1c84e3a71938abe43889c3442 0x8e51e63ea8804fa27cd3e48d957c54f44e8f827bd0fc8d35a58f727b53d88d05c580e23613d69ea4f4a32d5e84642bce8bb4f90164fc28417ab206382e154c040511390b450e0f322dd4b445aad242d55e5459abc88b35c1859a95e8b05305160ac00b05810572fe42b9602158a6122b1714156af1a2c14884642d380ca31d15 0xca92fe303982a2538eca6ea8e8a742a04a4da9f8a1f29e2a82aad8fc06a203d02ea0b50520702e1fc050fe888a91a910582525843970221aa03a8217fc2a125cc4143012401297800204139c5b811281d2f02793e1d64fc81940aa04501aef10128054008ef57fd76c7f93fa9fc46ca7ed3f49f94fc221d5b4cf8831f74fb21d 0x2355405d790d042a96a41340cd5a203404081acc60a20e0a9a34a8f2ad2e1029e0a9808461880b21106a171c7c34408d03083126007d6825482100d07308d414484ee5a98000ac5361024001fa0da46b1195073cca20ae11ec131454287d607328047cb87e5184c466623caeafb405c08f2a59e4e280de81a1cf499ca54aee68) (l 0xab7135c03083d3646c28caa8d203650dd5c36c81c37103ea360e43480953640e03eb0728383601238de6e23906da359dadf2cd4a2240927d2a24a0135a1868eaf14159d27b9a32a8d28ace033846a0a0a3c4b7cfcc6570bc486198b901201c03e8083f5896a513b9422c4d53bd4f0570dc335268552fc4b350912600611160c0 0xa4229a855c70d566c4d803aa9c80d85ea868a12ac4c3650dd4755558720db46b384e893560264a238a008d4c1557fcb35020003b30d9531a234c3c947e06ab5d64eab403394a9501bc02420b5a14663a930ae126948656772024144735f0ff3370c7f375295faf1f3f35953011504800008766d10f251f8d00ce52a54a289293 0x3090c331598482194de4a57850998f00147852754775073cdf51d94ea541d4fe512fc12682956a2029e6a61aa08ad1214554222c4654c076a8b0689d98101f882b80669092122984a81aa0cad00cf52796324ea904b3115c08faa59e0184c9847d57af3f54aa50fd4f2584d03ca60403600eaa5eac248146c01d5762e433e960 0xa4d00fe52b9406f2b14d25dab85d1a9f0b24c015a0a9445d504c015a0a90180a554898a35e6fa25bd3e002ba9b9009763938080dd4e3568821804b281c4424dc849f5930902af5f331205757da013ca5aa85408818a80723050144255325234831552b0230919b006e008d701c2872a9d621abee5fac2a967fab02435a194af1 0x5100cc227a9e2a792b86e25103268873f2c12080d2944486b43215e26602413aa7f2a0ea307ec84a9710504805afccc5677009a6261aa872a7f29a6a6b784ab081a8018311101f7111e36de37202430cc5661209a06ca1aa872ae410e3e503865103fb9a36a4bf808861115e219bea3b29d4a83a9fca69a942aafb86ab51804d 0x2804d6011aa07590d1594a0bf0da869058bee04fe6d2ee5960b5404453507628b0409602380be130a0cabe03283f2b44247cb05889e099d6a82b860a01944d21663246aa250f5081503ac868aca62f71e563e0c5e73aecc003e224629a642e612cf099584211e562882a4329c480c73851d5e0107d2ec63113f9c096af8889aa 0x30903654c74056ae8c2f8012832a042930a7028eea75a83fe56012096a000d43280b50f869901650380e3447f802a56a97c261419544a1ebac0235328099d6a14ad681ca06012b21a2b2946bc7c3283b17c2088a11aa250f540c02564345652147be62aca1f0254e453394102d456a97c11140a5350762844a81283444a1ea10 0xc888e038d455943e15af26041a63a0d181b012000391133ee378042256a615eb17f97c5281028f818c1f7da01479b6a7ba8fc7b0fd0129944542250956424729a65247a9ace1429d2bb3000f3ccc5cc259eaffa0759184211e69a95ca21a910b39389018f1f062f3851d5e1138947951ed4ed522d41a51fd499538547853b141) (l 0x75402f40185c82c42c01a1a40914234732411c1835aef56dc7d040a511ca699491ea6a2925d2ed806fcaf50ebda86e2964a7968f292de2329fde99fd8062a3aa33b89c2f83fa83087138646284aa9906d654208af5106f20149a53b94ef538ca48f507fc3a50ed40a52b0000081cabb323141b52696900e0849c9864a72a30b4 0x51cee4d2816b102deb87d060a1e457ac65964a5f0465fb018a83ee0b0f344568299367ce95d98007c848e58bfcbe23aa0ebbd407fff6265833ccc5cc259ee33874a1da816a73299c09542f46702e416a211ac0024848e58751a82e976c037e232b87e73a0b11a40bd19c0b90062c0c26994974bb601bf441c8f5350232c5efb9 0x912194c05049d280c0203c1486549d4020607e54c918a74a3a120de0801b5748012694ee53bd40c4fc0ad052bd023ca692234732411e2247e38a61d67968f292de99da80629a8f50e301038c01006286cb492bd55d737151d519dcb252f82329d2bb3000f38ca48f507dc1e0628cef458062d24af52f801051b41e006081b588 0xca94a800e062c529265017e28489252057f13a0d16264900eb482000589519fe8faabce6c0c654ad59f720144bf0c90608160203087426dfefc425ef5169f58804bc513d40b5220180ea48200059500c1abf5884eaf5106f2e8810ad485520955ff3314835deb8911c0e01f902a4c2379c9d504d4227f79e2a43a820a3fa9e4a 0x462800ae904830717a24b00c859fae1157dc0249615ac280c10196604a916b7b0a1f08841e7d681ac5c860708c9d504d782c4e7003d72d9a0de6c0c654ad59f70d1416100abe140f1a562d40802b520037050004a11c58a6811eb15a3b106bf1d642a97ca412804f15212d7680a1e147fe52012481ef4e17922d2c2feb15822 0x9639b864315235482525548d50182a286a8344090b450d81da85ea45aa848950000190eaa922545152294be523941306042290aa25bac606280492cee46bab861528e43b525074c88112a0aaa848854c90ea19a27fc125141e98600c91013d4bc580cea4462800a07048326c16227850af610752e815a89ea442a442f160348 0x52b0d60430b0b151c87903050d95936abc9052e17b24c28728060708374010d1606000380a7040550860a78a151c53245c97558c8753e9563d100fc02118a0da9faa52ab448e5649a8a45a990a592bc4d951c866a47ab048d528924b1823c105829d49150d9000fb71aa16ca77a0e90403b5bb0221520008a50654b0558916a 0x173ed41c53f94a656c91eac92397b2310d149057c9b4a4128908b0c1ae5384914d0001d0227c3f52e14ea04db09885286cbf1b27c96a114cb25a42ad42760266e05404d7a22c30482c280071bcc6012a6c39daa422e84541c56790f345c28e42c143602498dac086161f6ab13d107ae04a81ee58ab54eb18a02a94233cd1e48b) (l 0x84615b90aaa1653a86646a832a64a966a09639b851b13dcb200f84fb25541458cd00bf298840a400113fc35c2b606ea113720e40095b3c3712b81103e5748c1000e378a48d55a3c315dc823a86c3d56070d3e2a10a36b5e324637966a1653a866198ce31497a88de62298aa7b2a35a5ea107832a442838e51682092506b4c945 0x29c0081aa8443c5e4c3c868a90c542c50b544050081ba9e460c340f942d55487418b0ab2e57c35b0b552d942e735a5aa8cb923e130f845a286a89ac344790b951c80900206c98c5201a34e31d5c3dd07492407683a57600038de5cad74870160f45d4dd05b285c09824af35a5aa8cb8a4f641aa0d10240b05ca88436080ab43 0x919e09208c3ed90d9492524148f5bd850f9f8ae92454cb5849b8a5134984ee6f829577a4300dd1f283f4a079f8a53a968a4329843e4052bc0742e54ab526169a0728e8113fe12c9b1fbc1aa41808ebc132a05376058a78a151c9156f877a2cd4b2887a388d13a40981f29a620280622182010f50788f4154a16012d720606e8e 0xa079c00f8552e20103253c07da503c3e056a050ac57868b8de7d24cb117cee526943e046052bc18c0e8221a21fa381bd03e1dc26d49a5da0147846750721e406d421f53801172416283c5fe0f2fe45312bc9b508c061d43c8072e2ca14e0e400819280c0f908be1f00a5780e8d171bc1e506d48a5247c335c09faa54296aa722 0x6d502b53f54a850b962f725943655f36e188ad50420021e1f8801524d4a2506d42e514c4050404403ca5aa843ed10f50788f4028a622d7c0b011864fc50e3b249a944bbd08309d2382a81f2117c3e1c00090ea7eadc59401ff031ae29c1c801124064a54283ca0da96aa09639b866ae33f4586bff12ed49173b9bd37c1f283f4 0x46a830a1f00e1640882aa47a01bc4f51694a95ad807029da64a047802a49a9dca802950bf12ed4e05087cad526969a0728e8113e27a8b4a54ad6c0383900549353b94720701850281f0b2042e2201e54014a85f8976ae37830a56000134a7803e0140615d21fa80a6f80f88e19c16aa7eb936bbc37641808c1e500dcfb4a079a 0x7ee7fabe4935050098c9bca612454f216237499280de28a8c67115944240f79c0678010f0ca0020141090a8e7ea15977c07834c6000068950a5aa9fc85658d9283e60288481ef0ad63546920285602c523148d50614de50294fef71bc2bda6ca7bb9dfe19a855b1050100614ac0e403469cf6090a05a9e4a0c08e50c94e2118a 0x1bc5253a554ac025e007a04347db82cb6002c0468c0261eab034096fc35bcf32914035215e3c44af81450b2ad4ec53ad7f227a803e4aa950a0313752fdc430b3c0a202a3b480258c3af223186625288284e58e912ff1ca8e110de77a9e8bc16273dec287cec53ad461738805e94044154a10283aa462bc49253fd131fd569a28) (l 0x87c2a143312d63f44da89091a270a783f0011d1e81191dce21a3edc165b0016023291400f2ed445481a460692e060128040a152b0f142cab529d40352554f053c55400867629d6bf90b361878c610f888b341a9e0523e4982b83e4da852a57057528cea55c804b0b163cd022215d42c0a8a082c400e942e176b79955c7a93350 0xd5bccaad4aceb535de41499286be0114540620c85972b142250404b29d5a62a26ba24027049dca76a8280cca4e0538926a472c049453fd131fd569b287ee80a8dcf4e142043a540d176b1000a5e6082852a55682a4d547d728ce9552b08fa32c84ea912a54084f0094d7f0188029011abe80a20fc2dd892a0d292ca051044437 0x9d51212344e94f07e0023a3d02323b9ec005808ca65003cbd511505c46121a2ab12500aa54a954a996253c244318db02804488be56282024c96540858e0229afe00a996a2f2834a4ba920a098188887724880fa82024c96540fc6e13ca11f465909f522d4a8109e022a04e7606e0461e2c8495a20e8d8f3b150252ad42b528cb 0x6031a642c727d4c05361404444167dc4f48d37f2614215045503f915051e572920a81af06aff894a6ea934a092515220f382199e450a2662836a0992ea47aa04a19a27fc20548c995041449500926a890f155a05c0897aa55ade6552856a556822115ca33ad54ae444532a04b7e1ade552ab43cc060187f8482838a4c287c0cc 0x9acc6f41149850cd13fe10aa64d77087e4b46cf8c0a9109950100106d4130754c052454d8510140400c9291b3e562a40b085e2965a1493450d7c1603c48d3b5249cab58bfc3a5e19110aa592500fe2cf93aaac0634c80ce59724242502c079c30aa5008c0a91099501066a838a0983aafb38448e93950e9d58210a4643efc405 0x37d426525949a52c1552c301e5880dd55a1001404ca924a5908e52c9425508ca25019412eb3c94955e0d5ff088049154114af55080c2b14333597030b85faa460329e480a1ec95a3642f144a52722e564d462787ca2115942e006b112595f24aaaa5ad1ec1c649753c14bf548cad50b54aa541d1b1e56293eb2624dd45973b96 0x88de86a94107beae10c4667924a82a894803f2ed5c1712d1b3e9ea924e1e2861e21f4c16511127a42d20a93b51f5cbb510140850b822a8046e1d8048a83886e06c91034402ca0a28044058492eaa96b47a108333e149352c847aa32e11946a032925d679a924a82a81ff2126178357fd8394932a60aa06e832165c1291898a19 0x5d43c52214f05078c1e88c4480532806c2588087d8649582ca1da90ea77a83c0814eb55cb0448724b850900d29d4a012f94b2d8602c078020be56196201e126a612b6836948d5f0c3853094da524d442510b0f15c1f54dc80166a11944aa986bf7e0a408aa06a4d95ab76d00201e21aa4ac8d520059a9e883d70100f25149da))
(n (l 0x79ab846758904aa84c35943150b942d5140760bc5ab0310f2568a1286221e845f22d466540d4d550b56b30b94b850794b1592b34d633333c02e807650d54af53f1652421f9a6a11a826102848a0c28645970b142e508970a0104844a76a87aa44aa6ee0f01410ca78ab4592313b2592a1c90a41af984b612c4043e532a188ccf 0xd46153dd4026163329a2a4529182a14821f09c830a42a8eaa21a9eea090994d3519d4a301165df232a9a0a44a91829d4821f09882ea472908b92034f1d14425349466524be42d54881ca86659aa0ca6ba82602041509d41c523542451cba4b65189f90b92a25195e270d7e0306d4f4570de84157e246a80420535565342cbc66 0xb2bd42e508d48248498072a1e1080a034cc6074059723894f550a132a1963038064215058547013234d081980bb7890a149c54196532754c452ccac58c9a05d95918887a117c9251b550a53086e2868b5986aa252c444096c90d5a0386f9e022173d1503701012a854a4829f0a7d2c0422652d559e462ef20204352b548d523 0xa832e8c048001722507409c068b12392ba40144800c3fd6564227940b2aa117c8e5b090c04ec8008a4fa91ab5905548e1baa39afe65e2918b511283a0ba278b412c041ae24e453402a0f283a9ac1c954052f0b403f525817296c0cd48c1741803629f2a11aa182301519c0d8a0300a010b6303e0a8187d022011041d04416c3 0x63ad44ec582b565434f3014a32f147858ccbe52e549e52614a2dc20378c400950b542551a5c8e24ec58e80df8faa4538606624a2ad4c6568855f4542132c223297ca5528042afa26da85c0983197cb612e90ace68282de81aa12a4e29aea3103953a55075c0de4ea510947b5acc4884c2c645f1485810a83ea88a1cdee281b87 0x6278ac7406fc825229c300351a1620004a6ea8249ac0209894af281402192a16b9996522aa0aa91ebc40801a6a602890a01d0876aaa01f9563e2b9610667c22b14c7534d7702a026bd1161900a107980a67aa2aa10bf14089512418a9200482f0000249e56cad3f5603b53ad77204415d432390585095449445041574026ae06 0x71d30756261f48cafc204a80651a84ca8e5b4042806a018103d88118c37547d50e52517a25e0f30186ca20a895ad02d8940935e4900f4e5a42cb98ca2728c2a9028a811d612090a29a9e2a20a87ca0922819964a66a918b09087cae58602a8c402144253286ca52aa1ebc1dc80ab799c6a35285c2b802280ea26252bca454397 0x484805e03419178c0b43d14fc225160c6070ca078a1ea8465c4b47a35e8a27cfe2d708140e0c8a1d09011aae37890a490521e447d421f14b14d733e88a297de072920a6184592cb4970fd6b71994685c4ced5401508524d7f341019299bea20002102834f88c844d0c6711b0031235b29640cb52b00fa834f488018cc650980) (l 0x2387e11841a7807e5502a545d1fdfc711640929fc22b1914730688b2b410c229486532882bcbe851f4c830a50a966a68aa2a835f50812ae190aa46a9ec3283211345028f48a644e421fcbc899f0254941e8a3205656d831a04f6078a1eacba846f0098c0854120bc06846a80019089a408d849544009aa281b0a131104650215 0x822a57aa30a090017c2098aca7b0a600ea253cc0c80655b84541699716556ffc2e5099406090ecb14d7398d08bf312113d144f9fa32a2df015661421fc8851dca352d54d74a43922a49281eb96099f2986505e56e11529436df9716556ffc2e52a14265ecb038b9a32a2df981234e6f212fe4428ee51a922a32aebc2c198049f 0xa33ab5be8011a532a6e3c520a0ad30220a2a2e29f4a24a894a23a896a450a219976a6b280514546946254503fceb591510f389142886633a976a6b28a4009708ae214a312a287fcc88fd519d5295958290505848d305151714fa51294475228510ccbb53594025710a5189515a9cae5864808f571bcfa1deb5c07952b54d21fa 0x1bcc0509d94b202009054b14195149dd67006f59cccacc35cc812b9112145e0daa0917560a1d43a55260048f584c31d9dc10d5ad47f0217222f28241b1403e19cea492861b0bf7890cfcaa04ea002c8024e400aa200630114861c8cf02929f6ad304b5148390920d0a582880a49ae08ca802a8132d6664b02892e15716092016 0x3e9b9d88a286c41c218630120bcb0c715421452091080c0981174c521240714fa404134bd40c5f8c7d506d4d238a9667901819f8c1b5071462196c504a0f9f48082697a818ae1793aa76a9d4549299b4a8da155c0c5117c22c7250098cac9dbc58d64428ee09816a4c05f554905027496a91ea030b01842a51b944f4360b2e97 0xcc32a144d50455055251c626840f78b40380828c00684eac0408096a7faa66a0728f8b302ea926a93048130a342801fc98a68838b829215550452616420d0a0f23f979009fe2ea926a670b00b8a0038a6ae13cce844f199465515142e50b940e0aca5f78a48984921a0e4a37a8e6a0ea8661d090136ae379e42c54e2500b2593 0x952f14b022fe070935180db00814c1c95eadb8fa50db7a70a7f782a849f0a96300b4b40212a0ca4d282588be99a826be9a5038a9542986ea12bc3c09ca092a3890951550a888ac8415434b1cc5653f81e09c5e496706611c23fd435210aa10452615315ec807e4c2a08a1e1541628c876460f3694730f064032c6072cd315031 0x2f169162084a19a972a2b20d3c2652a5473542549d50014b052a83aae45927285e1d0c5339528533050297aa192994a742a3e835f08d6694b7284cc4e04026980681a8e6a102b8ae8f284aa5428e4a0aaa18a2a24790b06481e312098e8a6609f52bd4305d40107a3a81ef34b2a87809454d54fe15ca0a28c02980da80c41149) (l 0x812c5fd57d50201d08200612a84ca2a0584a07976a9c28cc161160ca006132cd4840178709c4a2ba18c345a4003162485d2732800ef14b142170a14535ccab51d947550894815c4d2d57cf2c7cfd1958bdc1756a9cac5485418500952045128cc5254580c027940152c54b00ecabb0605a49c541d52956c8a6a0b28a3ea4049f 0x58f4a3f2850ae56a57a42940f141283e7d13d570bc12c45f28cd891c1dc20d220008d5018131327ca9d4549299cca8da155c45f2255044643c8e9924f8c7e50a164213a8a59c4a2e28c2a62298ca2b29bea62a835afea28b9f412fca758bff134b555240acd69f3e16afb8feac9ca481558c84c6515949054bd5827d23a0f292 0x3e544142aa98c0201d2c55943e0905e0342994f33723a9433d884e51ada4f21e1422d21cce444cfea40d0147cda85d53f9c739259c19847003f32042147f27945330c2b594b523c8ff4ad45551c8faa2a2a70ae338c8a91a0ad47d513dc822ca1955224cf1734ad455518c9e524c264faa32a2a2987296a47800ff184ea54a84 0x64f2924c32bd47752994a1b6f0f0583f3279492192c60b400aa127c47598c7e570de1342d49f511d50b51684fa8a6e83e8710953a1ea51a99ca2da07bc7e518a56a2aa8e47d52183639824c90f528d60e0aaa37a98c020e960905e03429953d571bcfa001e2a2a70ab5bfc692a6e7d4293398146a37a946a9223a94e7400168f 0x82aaa56a01e684610d51954fc22c1710c027952b5748aaa28fc262a2800eb42d2270a30bb85958862f2c94d3657fe3095479509942750493ea110a14ab51d94755e58f9f9a02981028a42f5ba0fa1c4254e87a946ab8280c1099ca2da07be7041a7850b96099f49d1604356d20caa7e0fe056b37a4890faaaa08295afe62aa8c 0x1303505a42daa20a9628482914c353b545d482b9a0a0ca9a028d4705258b8a8741008608d52301500a3389cc9e53994cadbe074279457446061519d4b625040fd425385423001d62d9e644345a40457a9a56acc25489e5340b1651ae04705003eb425294a0e2a4b05f50e90f1b006604034dce292842a24286ac68e686d79112 0x4a253a36a90284aa01bf2c7cfe2f730c8350df697aa32a1b6d785523c04522dcae53c0ee04af08579c06be57a8fabc144d633e48d2a440331d54ef544d463504c6050c1e139d7d321906bf9411462c160faa2c2992a81aa84a98aee6bca894e96a93590cac722ff4655205849c2a5131295e1aed52f421551748d40350694195 0x84bf2f545641a784eb392267d2b4a0aa548a05e4027f9181650d2b9118152816c48114aa3314c51602f24b545753d94402c799471f985423d44058c4107228b0a25f9d0b098741314e7534d037d0806b53a40ae2ba36a12a895e50a96c18d42610400c285309573d496aa5507a5dcb24e50bc3998295437533d4ed50a14f013) (l 0x3d8320e555882fa10fc3750a143c5c090426950b5281520528b01bd0f54ed4235179010c0a5a82bf5ce7843d2873b5d93ba179071b59fec3c4940b3b213fcc25165104481548093eae7ba04fd4bc0c096225897970a1097e2fa10fe7540c786ea5eaa3e835f159069f3a2267c285230502a90127c061789cd08be4112c4bcb85 0xe22af1c45905aa7f08ac7f513839834481480545506be5e284ea1e0d010c2954a15180762866a672a21e82b8a769bc80ce9fadc44e421f956a0127c454acf689a53151ec0a1427516076aa98a2e21004a2342ec1813d2885ec3c4da4588a4049f119679413786eba9028514cf0134bf98c690284aa86ac264161af800e11a810 0xa6328b2e2a212106aa128d2a3528eaa89a8c6a302c648a444275008432cfc97c5465c5853195aaf0cf033514ef521965201243d18b6a8929f5226a400fb50eb719ca67428e0a7baa7aa70a98ca312622c2842e602852a51663aa2287374c542750207b2c22baa16a320a05d49af04af2c198049fe30470fc230834f00fe8a051 0xc8351f55087b0fdad6af5bd5431f56432c17d2ee360d4f075a7fcaf963e7f17b827340888a250b04fa8b6b2102d6a23fc3d14e654b9300a2ab8e8a4ea946142cfe95cf011119480431962ff1354ae094b1994950a01c5809142851354ae1140202a003008142906aa128d2a3528b0e3aaa26a518c4a31a8c0a322a5aa99a8b0 0x804805a0d295e3124c138cf89a62a30a10fcc9517520ae5fae480d3c045a091e0e0a39e3e7ff924949b505841a8faa1decc7f421cfa210ab4b8b8a9f1115a05366e52ab10a011e01495dc095e7f2e701af97eaa0bc6c149588366e86af44a152fd404500fd2f51738f0a10aa62a64a9a2a77295ea89af0633850023b25713151 0xa199dea44069504c30288be138d4e7508d932017d2490400263aaa26a77ad440f73e9400f1887ba878aaf0d451d551353bd6a207bbc5a2aa1e6e864bca837f42a5e5416f5e5414738544870a94c8516152d56094bf74115425ae04daa62b4225f1605f18b1f56432c149c5190cf2381c4a2632a133fd01021f014950d548050a 0xd553248a28b42500c0865a2138852bca410ea8a212f0e95f40aa92afe381a050f169420500dfa2191e2b2a2ea7d711956a092d952f52e571203de98a2c1676041e5ba9861a2abc10945c52c89929b2aa3276041e1e2abc0fd45a5018982978a0c00e0dea8ba904a542924890e984c30b3014bd50c14ba5071683a1d05fe11808 0x8d3e535142950a15928d28cca13a83023152403020da3388091025941354c5a668ff53f156ae8952d60a0ee5d8b0602e2a451851856343c46308942354c922ca2d0940d019122e9b6f060e1910a28a948225514425e1e2c60b406e2a57ed99fce142880e31a317cb954082731203de61976a202a62a5c2816a8114550fd44a50) (l 0x4c8f9e3e7e515495055501452c63060492a6885b529049aa2884bc4658c16812bf48d0f0a332c658c6a2d6312a3ea810b352c951d52c8d2a61a8ca84e18662aa6284a54ed44052f14c2612859e732a5eaa0a9aea15a82ca0aa858a5329ec54142b58c839156120a14a9ec299aa1b8f128512d148bb5900a43872a0146d4675a 0x6833024516008235e9b21a95515239f1739019c35590c9156c8d4a419cd5c559d32327484796f29aa98a00eeb1c0ac2aa2ae99c013d40809ca392731396b06800df573a67483d94a651354180e50006004c705a8a35320aa3f99413d4080a0a270681049a5a31386f45a36b20c4a04450e2173a5d0255ab103c3c516d52b7248 0x50d948a1910005a3ce206aa923a6387d22aa1eca07064426a8842228710b8a4634826e7c66462f8e04e943009eb142c607c8a809abc2cc61f4100c0301c404e73491018a0a3408368c73048812ca09aa62cf8266b6251e8a8518c5029d6382a2a30ba6aad40e5001c413d45053b551ca731396b06834025090a906adb0000240 0x513945050f16731396b13743401a03a833b20b4254b4958245402da40306b5d1e5b601b1505148c466462f8608a16303e02659d469f28c3ea96b5fc6458033a508099ab989eca4181c08880066462f89aa1804e50f162a095826af20211000b47880e1dad24998f8c02d2d00000200eaf8a3ca352aa2b69d905a11e5d716c13e 0x1022b00e46e420c22106934c8abe1e7cac584004409c0f8a7b2ac611858a0038102ad4ce01c33540029ea67a99ca65286681287aa68a882a65a85aa0b2c6458033a5087b28e412071004d5cc44d50c041c5404eb40440c800d905a0625692b048adb000b6900c1ad70d8a828a4623940018228026014f952852ced42d0e3804f 0x4caacd4601c1e54775165d6a64694a888a45a99aa672a0aaac2d3096bf03dc502845e52e8e873a0813d2c816f0c1489f0694142468da86c0b831aa64a68a9a0b210755a5537418a25ba0a01dd64624ea44aa06a25ff301894cf50f94d251094cc540852add02655c4908c2c380b87badd0180f452882c0d0a01f8eca932a20aa 0xd2514c45533d4af503820a9aaa68a834a182c481e54bc54a552b522d76c037e070ce27405bcd051f553228079591894a916a007904d155a1e031392b01a0f0a180805a200922048002110cd4350c150571c0abaad4c8c4451014cd53394d4541555050ce85869ea3276041e272888a915187c0b300fc8653a94263744c9858e7 0x10d43334d4d75421496532540f75214de50c941c50cd4681045a3700e1538462a9e502a328a58dea910b3d23551d4dd50c94315870b009b5858882f4672c7a523147243820552412ea4e0701f4a11836a0038100c900a6708c51c03d293ea4baf44880a480c7354541b5417d46537143ddb32a5fb99ca19a0cb4d2523d734ed4) (l 0x8ca84e26e8922d1b8072a9c23194435020ac2f4c6e1d226ac674380a4520da7a8107b12321faa1100e20015156006025544358a1152e225609ce536556550c51554565075461f415d02895094475578298e0a990b3c52d4754915022869c4b2ba72a9b423a890bf568d38a69918c2bf3b5426784631e560ad9a50adc12070955 0x34aa72d3ca1270517229d4382a56a962966ae287db757d2954714375065c47519946f556d46251d545a1f02382012a52f9436508549c530579259c19847fad0a421542acae1fa92a32a8b400830a91c4a54bd546d47451001aa840a9da4e92c54224aab0a77a86abc900259c17d46617ea4712752ed56650796225110d40238a 0x4c93c552a3596a4474b898a26a9baa6cf8febba0665195538552d41ac4bf5614dc500e10a8d1cceb113166800474523941200012989106f281460505084286ea1639b59288d1f16c98cc0914582f3d36404a938a790201918b6c0000d1c6f70d4487451e9402502896a342a8525ca3a2984b502b2b18170853e8a0518e667839 0xad383c3c795083d52230b552155e72c7c5363c02086a4fa990a9b2936a29aa2bb81b22a03b009123d0d68f4d95375aa5344a9f210b5055e201153f2a06bff468d2d50a536480c1154785247c503648f522d456716d45d5571432af0f351d953d4f9fa64b19892a07f9c4a1ca986a2d29084828a48984f2a5ea61aa4caa740f7d 0x24ab86e010a322d48d5248d70a755a8750a555e540218abc9756a66155374455a15571c6b55694235549d2050990b1375788948928fa8006b022aa34f562313c6950d5450092a90a8ade4029aab55a323d3d4f9f890a70a89aa61a90e59d841213cb0708314524cb8e455613ca7206c24c21864165f4694004302bd400146a57 0x40350544954f953c511c8053c144368bac5344a993a15b32aa9ba72a9d2a4589eedd1c2132633154922c019d48b58284da904eb578828ac124757a877e9e288f0d6cc2aa6e24a9e0a76a9d8a402a82fa81c2f58944d594b501cd751b15d324862aa22a29001d161af926ae441788858d29d3248ad2abfedd1c236294ea4facc6 0x31d944b508d11509155f748d44f536544f52eb560012914ad51a14165669a35681faa425f592385c4b449789ea282804b329140375694e0508d115091569737d4dd5209416006a170b2db2246a0f2c2010a997a6aa632c7406fd115e082c7999e932a460a0df536d43343d446537142356e8e109862aac01a5116b0509b520bc 0x14284ea242468d329e0fc0047421a3edc464773d801c1540489289aa70a8e2a002990b5aa685486f4fd055eb021a06688a898a702d6889ff20d40212a9246b850aa9ca090f50788f4234aab0384390005928a52b5d06951ad42c6e80c03b2a4589eeb2284688a8e5b40a037a08a122807e011385ae8160b235a8249000053958) (l 0x87683a4b339c0a5f79e0aec06c1314021714059ebae9c502c1e8ba885a810a3fa952ba500654b9348a2ab8743c861a946acacf5994ab511650e858ad6c835f00944c557fc1321aa2a38a88084d539152650f940371c946e565d594557d479546b69d41c70cb181c8551cb68d406f475522c4f759d42345144b50889ca7129c2a 0x395450539144051054df50300709354ed4cc58883521b8022b94a9a886a0a68955cf3b1346a6cffa6382f875c2695446f3854dc513d4e3544c49721d42345940254a824e5510852a17012a0acf58a6b5d38a1758dea160f45d4560862ac0aaf28f4a8d6d42838e4328468aa898a27a9c6a712852a142870b6e07fbadd34ea993 0x538140e0183895b6725149351a90dc035344a5200a56d002010150a7128668b29f2a016ddd54510c2345d7d322153c5335519538140c01c25153c533549358883521b802154510ebb4d12aa6ea0a68d55cf38942345d4f9500fa644286beb12854a81f970a081a95549c6b4dbf896892f1554e25367c12552846ba4a478a4e65 0x40843c6c022a46957a8bf5b5087aa84ac0248a0079faea01234604e16a05c1d943a28aaaf286659c06b1aa75916e292fe5ad5e21884b17bb0672289ea72a8e6aafba56a2ba8eea5d6b2aac4a8c29cca29a9cea090b576e06c932787891af58161c3345d6830bfc0215a812b5c042ae2d789a25879cac56a561c71d150b4ad154 0xb533941e7499170a35faeb0227985a7e851f37d4b3161cc9524d4720f81a50e0279793270290435247d24152a4e1936b5cf2000a554c9c0a910ce830bfcd8f008b1a9caa206d07f5014ac53a162ff1455b257c82e504b054c89aa9180096b050572a3aa1a293aada2823f29beae0b816a3b2d878195c3b9612dac5231c935231 0xa48b9c0a59b668378b2aaa2857e74a9cea7328668ca8a8a742d888a0fb0d0bae110085ab5f124420214d0049c192a383933101109e543d570508801019c2b72915aa248a87aae0a1109c2d4c8e0870e8a1a2d94d32e1403141752002802a20ec8172c16c2560ab012a2f81d052657c49162e072aab21c35c1c561a35c8995f09 0x4b05158bdcaa51496a324d4945b58441d324cc4180a882ac8a7029d4a95620badca2caaa8a003ab0a9aaf0824d24b452b55f612df0a03058c8e15231448058a4e1575000698a692619eb1709c52cc4c00828ab3aa680cf507149c5258303c85a0beb53ba6007d8abac089e462972a4515c154a56a8a4aa0a94ea29adea65285c 0x9a9848d5059d50685097fac165410484b2d28a80c0b2a35a41bce4524eca44ead928d4f1504b19e560c59538d4e25ab070aacea932ad3edbfac8a472ab039955f74f94a0559551a53a94e851554e952cc3209dab1496c844afd8e94444b0003a60192611042da848d4f5c5525527d6cc19c27547c44c148480025983384ea806) (l 0x331430501bc54500c08182a3209651202997de4fa92abd6044f1504b0882cca29a9d2ab4fa868e255a145653a941317b9d0a19a36a1100ae0a210bd4d9739d4eb502068162cd0507549d52585f3ae2a018a867945258b841984aa52356562c5d272a81c9cb0b555853ad52ac4172394e65247c902cea0156117f8b2a71a95ca2 0x82bd5445519354a0f0314677a2c23949352c920050c18acae2fab2a712ad0aa82ad5923eb329d4a82ff082cd5f612de71aa24a896d2a892ea5a8082b54e550304aaa8a9222ccadbf8084884b2a24bc20b650956cc44b79c6b0a15c087b27047289056542bf5555057161281ea3288657a918161281e2a2948a242cc0fce4c965 0xb6129803c229c10ccf25541415ea0f2e4027f99c2c04aa860b17052106732958b440c15a8c965b584729202211205653a94ec54ab105d6855ab04ab4aaca8cea580ab5255452120228562998a54a8aca752860a48bad3eaaa8a41ccac52bd542a10a4564535395e2562d9a8640a4a4b4c9c44d887e4aa91cb2b0731382a08844 0x46b53e0a4a521362ab2fadea3a28bea6daa7aa9828844b5088256b500a02a012f54103c04dd6cf4d529d5e662a8e9445c804ff1cd4a459c8955519354a89252057e5c28e6a19211b622ef82199eb32845555360a528b1e9e205819a36b316095a1402b82887aa425e56a860a17ac5fe0214b52bd53351ad36fe7229c6a2d2a9e 0xb68c7054f91b356367fd7223401561519555f51914e054915355c98227a0ea6b2a82a7d29fea27a9243a514146261acd8b4d19fede14a405636ac79942745a4ad1430296ea3d6b028c8ae27826350241b4aaf28c6a414f83626cddd4041ea1a9aea42aa42a602cd826519fede2d040562d6262fe82cd46652690cff381acf67d 0xfb8287bb407bce95718ea020f01005645a91ca88008f14a6cb6c087580ce153a5cba524c123628c6ad18e2a9f14b449aa90a6e29b0aa22912a013ed510011f93044f345546514a6ca37a12bd0054215255385508f4055a750ed401758946655814655208a2a31288a0b3606e5380cff1854b8536b0cda89201aea011ad46251e 0x43d7d01022928e9f51145acd8558d01569d44ad5a5161d2e54d94ec53854d7550948e50ed40073e145247aa9a8d7550944247280814a6ca3628d89b7f23d63624040d424128aab2b62a28b928a0909147044f41152255eb319cc850100806c55310462354fcf858eb58d5a5003d925aa8675030613a2191ea42844dc53615445 0xead3aa6ca4729d8a70a9d2e36ac799427429c86e4312972a211b140ac5adc4718d47ada31c57a046c4d1ab1b3fec11186460438219d40c184df86b7dae8c8f3a5522008108d8b1b08b502b711cba524c5ad445421cd854055a751c10181811d2a33a8203085d2916a442912a36ac799427429c86e4312972a211b146351c56d6))
(n (l 0x141261250a3280a81ef239d5021f1a10cde38a529360a0c38d8b3704af5310080409b28e2a31a805a308f6088cf80158082e9432a3adb08db54f8ed01ef1b1366eea020f6dfc8b551549429e9da03de0808855114bc1b0a45a808768dbf9b4a060e950104428e094452f06c2807e0566b3974aa229b4a44aa4aa847876a01790 0x872414fa51954985feb7a0147b46350241b85254f876088cdd563829429527539d4bc55254dd5229524504046af68058210725097ff58d4370a4a9baa832a48a081b25261471448aec8de07254dd5c57c00462ec1119d3e75aa86482abeee90082c6c807e843aa4a9c2922aa6a4c1562519d55e558d4a229a904525007d6451a 0xbf01c67f709b15df369d91524de07254dd4422a2972dbc0d583c31d58a19fe5ba8a49e80a1ecf04c7859d4ae1f8d6ad18e6a23ec6a28c6380992aaa92848370a52b64ad0bb64aa9b9bca7ea8de84af4096d94237a14a93a9ceaaf2ac6a51423d62519d5e2d10011e7d28a6a1eaabeee958fb20e4a9ba884ed0a821c51dc6c941 0xea350725eb911f6423546a294a6f2f4413fd245051119d0e212df46b39255af37083298454918eec713b428fdbc84bf6c555475c555754154d804831549753ad1a59bcb6ea52954b51495b8896513035024184abe020f360d92b42e5d2a749534ef2db425b864ada4ae2a9ab1d65119bc1616caaf2ac6b0939d6aa1aa69de184 0xe81618d95940951b85526c8505624e6de4c5204a53959089c14d4314292978848b4809f07c880788c8a31a8c4a30a8c0ab117945d517145b528b16541348fe62c28b58aea318aca599463315149555295461bcad1a14a93a8caa5e28202357a2191f11a94b702147c6a1bca8b072507380a81ef019041ea529bcaa8a49144226 0x9aca0a29083bd49d5419c92ee446b7a689b8001b60ceb526550f55e954a7da8d3297cb09af8a8111053b151f56b147313863a98ca32a50d473522548851c940250a140150a540050e97f2202fc6e3441aa002094ae102a820805b603fa97aa3f2d94dc9a6b910f9a9b89664620f2a593136a06253f546153f54605b49718c169 0x56794a255c9566f7b15a1734b00b0158e2793d96714a154f5414501546c10c1457306095165838712854a0901a035897e0229a0299aa1b8f0dd5f40aa8f15710953b02a14aa2aa482bc4a99a87caa028b681ef47151d548148a500d4f050d549d5b95133e8a106f6e047a970a8e29deae1a40a90a986bf2f183f07f019f2c1f9 0x4e1b18eca6e3aa8806539dc91764f5c00d565f31d75252152652d84b653115b153d1525550ce97059732040a93654ca5b0c6596ca622986ad8ab25160eca2ff8e4a0e749554384bea2d12a70a462917ecb2b859856754a256c957f5ea0932838acb2ae4ab4fa10e4fa9daa194e524ca0e2d84b653155b156cb46312fab469d96) (l 0x207fed080a884078e166159d528958e242ac62ae4ae2fea552bf2994b611cd0843c557151a0c5207f2b1632f0aa2494815fdce9ea51d1ea2d12a70a462917ecb2b859856754a256c957f5247f631d94dc755100ca73bb25b262aaaaa39a108b8a8d02b1632f0aa2494815faaaa64158a7e2ae2a260422a8ed0a95f94ca5b09b0 0x816d56a2007966a0fa8e60118d5b080086082a8003e55055a7078799ea03ab9eae82a24ee00086082a8003e55055a7078799ea03aba0aa926a0acf74a155c9075c152608ea4caae6d12dd0906f0554f850d56f381cc80463155ad47f27d4120163d403321381f8bf01f05719fdc0984d8aef9b41ab55528e9bc158ab8a9e2ac5 0xc54f4508143651d5003b4e1d5a5ecca5a20baaac802d087597c51f495373ee13dd6802c6258a9a2a2f0527b2894a7d286eab4b8983dd4a15d8905895fa9c88a5dc5a65ba93e2a482917ea5380c1d1133e48a858ed16b5448d88be2838042a558e50c8441c53d545250255c6f8e0daa920a30bae49430aa73ab6c12bc12000020 0xd36aa912b0312b455a5ecb8dfd41a32d1420568d43651d510600ed3876dd4432905d4733e96d31c00b42612853dd4a4405a508d6b8c8be021439014a30fe67433002bf4ed46143d2887ea02920a25f8ba905755d20ce847a6c31ff2a133e58ae65f29da992ade288ea0e79e6ab13a53394824e1936b5ef25a283aaf98e8899f3 0x88ca04a894a1fa8983dd4f3528546389c8ea4475550ad6a579eea1ea8988cc26042869ed151fe52c1a8e8899f00fcf8549d4f654c12d2eab2909f4a1ba806f762415e0e6a4d1548824178562230294e875a7d540983d94f7520e68162ab2bda4535cda4506b12fc49d88df398f4a710cac5e748c06322380a4a30f938b4b4813 0xcbf95a5c03295692a53b10af1281403f0c95aa39bbd0e0bd403f50f96438600629e0e522ea5ac53c94f65008c5a653c153c54994529503b4aea96802005273398f6a2a38e844144a258a322385464264a8c287a510fda053e96ee401e8de43650196910b0951dc6dd652d104ae5942b76a267d5ad47f72b52bc4adaa08504a0f 0x61bca14a990a8442622560528b0ea95714945023d87508844f8e64d28610a52300502a162b398fca2a3de6ab347094af09ecaf987cae97014f853cd4f3b4df55263ff269a56a1ca922edda800e46188281ee93cd406666f80902950a65f7abaa582872b95099f88dc6f24072acbec3ade2844f335544525144bfbc13eea8339f 0x4adabd93cc4e93f1594850ba04c9080542095ea8814112415dc6fbb8fa2dc58ec1d0a5a160850ba0448a23e2b7a25997315b4b5fbe8a0efbf8a5cfb085692b29e30852909584582e70fe283af820204fa2ad2e266df2581ddf553c3dfe5f2b12f7093b50aa1e476900b3c94c452d552754a1408664764690f54a255a060ab74b) (l 0x6cf025ea2e7770257a54a7f29aaba510a52600528aae41818a00bdfa8ea55cc18de07b28781c554e56a83b210143f5e4eec035532734dad500b00ad3e79aec4917295413a9dcdf88ca794b78b62fb44f08651e1f95f4bb8fae1b29f2fe22b0821437ae719616bf7f1f2464cbe96ac7d15fc54d1820204f5289bb5ebbe55f0af7 0xc4116f3521549570147f54097b2012ba541529953f5e4b54a8d112af26c08c2b02a40c350478db7c202d0b02839f8934157291028e969155c5fe9928198ce7c2aeaa807eba2aad1571100a3efb06a5cab32bc96c9c6a321974a5c28ec93aca654a5402dd05abce414887ea842984b6144a7f2dfc85974f553f54555a8562027 0xd3f1e4b1aa60aa5a82bf50d548526944bf2e170044c7952a59aa6aaaff956b31a5ca016e82d5e76b94d2b4f8a4940d063d4d355ad463462fce4c238c20d45ffd4d2f5dcb60a5dad84061acad62da4ed503d418721d522008568da002a8289581aa2c3f86a129aaa8c2abe8597e0f45ab510c03dbf0a2739446e1d8649fcac1a8 0x8855c97cacf2c28011012f54bf590b423da9578aa6e359b0802bf1187c04504aba9ad5bc845b754eb24c43c05295ed7ab5cb416b5f9a55f741946553b06e2b0eac1a2b5f146e5e729828a223954a5b0f153b55555051456748a6543557d0b2fd9fcfa44201edfb5139c434594715dc8c0a4da903ee02e46c6028a30f89fb5e5f 0x57f201b88454b5a3d69760c43fcb5afc14258a096c1491f1c96aa7960b3ea1ba882a1b2ac5c25b0847025a28c4038224114a252891469406c5bc6068da547812be1380cff285331f41d09a6aaba419c04005035e0be6c02b1aad8ab65628d1b02bcab023064acaa061fe23c6dbc0c350478db7c202d080b896fb1df840fc45 0xa02ac5207f1a03a0d55059b140801e39ae8e658f56cd5d20f302f9b62a0329c505fc19138a98f8eaac228ee0554e1da8527553770ce248256197a353d4b2c160487cc801d8a60d91865201c408455ed532f5f95b43e442501860297ead62952a042b12aaaaf8682be0a9fe5707edae0653c1c50da46712cdc31fd475475633e9 0xab92b31ef9b800a9ca95eaaffcc659fc806a00a806e0944958a4130746afa3a940f8d04a03ac2c376a69ad45e3c1329752c8ace4025328783400982ca30f9984a17e200a88cb31b4dfd5263f9229b90a832807ef9a00a56a974aa92ae0a992924ab529152c57480442cbf53054620d090046b4c15c2cea015c806a5fa982ad62 0x8f2c2d1e02b14ad5e50cc7b2ca7eaae592254baf04afe79043e148185117c0e513baa6ab8ae129f1737d74a228a4c0145155c2a02ca00ba383d16130612840c2b2bfbc03c2141ed4e456a8252a00a7ea9456224ab84b61a59fcdd80baa64e69a24a56295aa5513a53fd47c5649ca17876595726612a556170840c288be5e2aa8) (l 0xc79480d5bff6454a5531954d527944bf4c94af550dc67c3d61c8d4fc3502fe330581a0a8f295aa4139a328a0167d562cac54e54475195417540fcaf56455b653394cb57c875ee763c90b0007810a012fa572d92a6aa63ab86a48fb78a6a2c260b2869ec92d67334138168ac6e4401054f553c5559506145671cac5b2565d70c4 0x911bce040553656a01fae8f2c66634566129d0227da25111e205673ab7fd44d7065c4300cad52b556a530810089b10365e4ad55a55e2f971544bf46bc335191813812d5e2fa221443f2f15305663d5ff30d64260abe4a4f2a0be15302f17cb22a9516a502188a1d55395569110a73fa3aa0e7844715621798f104b5f8942e57c 0x92242996a63ab86a79b94acc7be7028608c01445167322145470a9c932b05545e7670300ad52b14bb5c4d356b39655d3952bd4fd52c8187f88f1b6f030d411e36df080b4202fd188de7029d29b2a8f2e248fe78ccc55c444a8fbe022984ab62b451a360aa9581404e95a541cf6c8186a08f1b6f8405a04b7028951ad50c1d10a 0x254317b88ea8d1c3551182d6b01030ff11e36de061a823c6dbe10168405c4b7f09b6b416395d2622b46a0226262aa546c0ae24236ab6713a1c880ebed6b5788769011472d9aea4828529260900a6432cba9c4a95a8d40114d8564d6c34900fd5755d1423cd0785061540765144753f1b5168686922e2180e1656aa00a562e28a 0x806a1639bea090d150e50503caee4b5578845b25d4a4ca45fc5fef9992ad8af076230f814b022aa6ecd28c68c5f0094cd572571204a88572390782180843551611ab097b8c2355b7fe4ac433d12d1ae0e2206a360c456908eaa40a05afe5c75bcb2aba9cc80eb3128d40653616f2e02d8407554804e862844538aa80d50b5088 0x2f150a56c8a65912943250794d8f6b05aa8940f14425079506f6e540e500d59452c54daca4519fcfc7442c70698b22ad4b550f07f08e545fc0c52b56d22aa9643154cd5a15b0868a642894ad600801ca01a872a1638c06d14b15415df376616e2b4fc5fee52a804394322903150a517944f43601e571bc025c4aefb496542072 0x5622d4a865b356c9773590c0062858e010c852d9763c97c8f4bd1187c638ca0d3c4a5bcad3e6fab88a01c8814a2960907184062f2340bb54f54a20200e53f0590088649a1ca290409ea8d03f0010394b2a1a1ca1e1b23d2a14b691554532c872b51a66a3bae2e83c510941e541bdb95039403565159750b1cb55351703cf2087 0x9871b5890c9435512d5ac0002c95f3735544a63496872d94740f0bd94d14b653554646244e447a887e5ea864a1aa896ad6000164af9b8106d81d2990ae5aa0ae21a83ea837b74a07a808acaab32a01a99cae52858ec5acc51753902e2a81e770b057454f314cc2192ca46c045a41c0aa903d4d67101441580808ae62b94bc10d) (l 0x3500541308146071ed461f008c593812f154f43a0c200804b16b315c1622d4ad60500ae043596cd5f33215b256d1763c9dc818bd1187d3e51d008012c5acc622d4a882aae2b2202b66af9990bb1e4818a3d2b98bd1349702296c02d995bc8c3ea1c5fe07a9844343d754158a9c2a72a5b287818064281aae142d50d5b88aca29 0xad1238102ba9f99c0ce49201f9004294ec5886c8c82900e20472b0aa997d2558574148f56d0262a28a1215953294d8f57d593548fc39b863f962b6949d4144b5a20a31aa30ab917141f5503c82c50739d45e3650c51814c816ea062810a253962a86aa12a0a002192ab9c0eaa9bb74aaf0205417c2d580b0569f01d41250254b 0x655cc5e305f374d543c20ae61a7ca86aa12a5bab851056e94e4501d40850254e0567141446844171c43303352101b28341cc941fcadb04af04800008398a5b296ebf96f952650eb0b0e229be896f1a808aa0aee9d9c5cb34d7e202a9a5ce5131442c574cf084064a1028bceb9669afc4917485281e0118c55a7c145058692b34 0x965b3518a83ee139841151097ce10298452c148944747208a41c510857e110480612741bc19f01089288a5c4765d412a9b904138100812a4104a84021150884521904886f108ba412e100a24a410090402cfaa388544fa0d2c32dc7529d40c73f8550ec5431400d9083200d07334043132530155b55e54e756c800008c62ce53 0xcc1c9c42a4110c8045ef30e3a8224702e5388e5d4f00a07e2cb81824864ed5001562313a7c0263fabae93a02d4d2315e7c934c964327f3805b6f6a15425914 0 0 0) z z z)
z
z
z
z
z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c0_ok : checkRange allData 33 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c1_ok : checkRange allData 17 33 (BR.at allData 11 523) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c2_ok : checkRange allData 64 50 (BR.at allData 24 397) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c3_ok : checkRange allData 64 114 (BR.at allData 27 303) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c4_ok : checkRange allData 64 178 (BR.at allData 28 155) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c5_ok : checkRange allData 64 242 (BR.at allData 29 97) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c6_ok : checkRange allData 58 306 (BR.at allData 30 145) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c7_ok : checkRange allData 13 364 (BR.at allData 42 979) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c8_ok : checkRange allData 35 377 (BR.at allData 54 901) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c9_ok : checkRange allData 38 412 (BR.at allData 68 710) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c10_ok : checkRange allData 9 450 (BR.at allData 80 290) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c11_ok : checkRange allData 24 459 (BR.at allData 94 1014) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c12_ok : checkRange allData 13 483 (BR.at allData 107 159) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c13_ok : checkRange allData 64 496 (BR.at allData 120 504) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c14_ok : checkRange allData 21 560 (BR.at allData 133 429) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c15_ok : checkRange allData 12 581 (BR.at allData 146 666) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private theorem c16_ok : checkRange allData 15 593 (BR.at allData 160 909) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 33 0 0 0 h c0_ok
  have h := step 17 33 11 523 h c1_ok
  have h := step 64 50 24 397 h c2_ok
  have h := step 64 114 27 303 h c3_ok
  have h := step 64 178 28 155 h c4_ok
  have h := step 64 242 29 97 h c5_ok
  have h := step 58 306 30 145 h c6_ok
  have h := step 13 364 42 979 h c7_ok
  have h := step 35 377 54 901 h c8_ok
  have h := step 38 412 68 710 h c9_ok
  have h := step 9 450 80 290 h c10_ok
  have h := step 24 459 94 1014 h c11_ok
  have h := step 13 483 107 159 h c12_ok
  have h := step 64 496 120 504 h c13_ok
  have h := step 21 560 133 429 h c14_ok
  have h := step 12 581 146 666 h c15_ok
  have h := step 15 593 160 909 h c16_ok
  have hlast := h 607 (by omega)
  have hzero : multiLits.get 9 607 = 0 := by decide +kernel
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

end OMA.E107H1R1H2R1H2

open OMA.E107H1R1H2R1H2 in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1.H2]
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

