import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H2_R1_H4_R1
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R2.H3.R1.H2.R1.H4.R1.H1.
The checker and its soundness lemmas are adapted from the merged proof of the sibling step
R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R2.H1 in lefttosolve2/open-math-agents.
The certificate data were regenerated for this step from a CaDiCaL LRAT proof.
-/

namespace OMA.E107S112B9FFT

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
  g 0 1 15 = false ∧ g 0 2 15 = false ∧ g 0 3 15 = false ∧ g 0 4 15 = false ∧ g 0 5 15 = false ∧ g 0 6 15 = false ∧ g 0 7 15 = false ∧ g 0 8 15 = false ∧ g 0 9 15 = false ∧ g 0 10 15 = false ∧ g 0 11 15 = false ∧ g 0 12 15 = false ∧ g 0 13 15 = false ∧ g 0 14 15 = false ∧ g 5 6 7 = true ∧ g 6 7 8 = false ∧ g 7 8 9 = false ∧ g 8 9 10 = true ∧ g 5 6 9 = false ∧ g 6 9 10 = false ∧ g 3 4 5 = true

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
private def origPacked : T8 := (n (n (l 0x93295ae4ca58b9b69e324ca67ba7eb37a4ca57b93295e001469a92e99e29eabcd414508e29437893295a66da78b052b7bc01adef92e95a013569a04d1a6812369a048d2698f9ade86915a412569a6366af29fabde92e95e18e9acd8e915a412469a92e95a58e9abd 0x93699ee4da57b4ed25e014abcd9b29e2e4da56b93695e0014ade0052af11756238690da529347804d2b7a6ea7bd9369a326da7bc93ea778014aef8a915a64da67c5b26de24ca5680095a6a1a4269006b3796d9b78936962e4ca68b8e515e2394678115a77823569a 0x5b62df14c9b674f5a5f00234af0d2b37801349a004d66a4ea9cd4ed65e04569cd8a8d5a56d9c7b868d5a56d9b8c4a0d1593c49785b671e0124ade93695f034adef5ba6e364da5694ed25616d9b7c5baf5e12846375b6f1e21ba249004926a4ea9bd006af356d9c8b 0x4ad64de0a1569536719c0abcde9369af24ea56d8ae99e24da68b86908d64da56c12af7bd3b5a7886508e16d8c7b9ba9f353c597b93696721ca249004ebbc01369a93ea7392846570052b3401569a048d66a4ea59d63e6b398e9abc8e515a24da56804ab3794c9b57 0x4f5a5ee2a43698244d6229436806b37bd2b49780092bbd052413004abbe1a2369012b7bc234aef8f691ae4ea9bc00d5a696e9c8d116b3784569bc936a6f24ea59b12af37a0a4159008d66845adef5366d5d6e8d7c04d1e24134aef872926e1ca3484a0d15e1ba349 0x4e1195e2ba349004966804acde0048d2802469a82904d51834568fa923434abcd5baf2364ea6bd932966d8f9abe4f165e1174623a7eaf3918462393a9a353d597b536715e1da348008d26a4ca67893699e16e8d7b86e99e01249de86e8d222935784ad18de6c978b 0x82915a56ebd8c115a6f51b5937012af351b46378ae95e16fde8c8ae8de16e9d8c936966c0abdef5bef7394d8b5c86509e21a42494f565f21ca2485366d9d0812354ad24de1a25694f1256e1ca48b8ee99e01349de5322d9e1ca34904d2b3629457882459e01abcde 0x8fea77a2da46c4ed59e12b5978004aaf21a2349815048e29537800492bc24acde0049a6a2da48b5ba762d6fcdbe5ba75ee3da46c08eb7bc034aef00d1a680134af8a515a21932688ee91a1183457461189c0135895ba71f4459bde5bf3a356ebc7d12b37bd6ecd7b) (l 0x4ab7bcabcdef1166f3402abcd5bf363a9fabcd53a35f219436882e852413adef4b5a5f11846374f565e12c693886908da294678116af361ca38b63e6af63ca6788b299e18f9acd876926e09123449d18d609156887691ad6ecd7804d2af0149cde4ad255c14acde 0x5ba75f129345753a35b14c8b5700ab7bd1b36278b29a2c02acde0492bbc3467895362d5c23acde536316e4fa9be464d1e22935689baaf363ea46d048ebbd1b562711673792d567b461589c3acdef4f1662e4ea56c5bf7a2d4d9c6802b37be1943784f1a5ed2b4638 0x82848e60a13498284924124acd0492af01abdef8b68d222da38b4ace5e22ca49b8b291ad182456460915e4d9578414504a29536882904950725134b125e1074512421144a2ca48b46090d9293456004a7791826378648de16e9d7841d144e3da48b8f695a16e9dbc 0x4eb3794d8c6b53a31f53d8b6793a9ef53d8b574f129ed6e8c7d4b62cde1ca28b8b28da012358953a35ed0814578768a2d2c8b37048da261ca678536716e1ca46b420509507162304eaf360915784f119e21da46c4b124de1da49c42451e21ba46882449620a1234 0x47128dd3b69784f16a2e4ea59c115a2f22ca57883285241237894acd9623ba56986e95a54c9b564ada4e11b4a374f1a5e003abcd4b158e10813254f22d9d3c8b578768e2c459def008da692845374ad69e13d6a8c424505a0a11690099e240367890119e261ca468 0x460d89e19327800d2b796fcebd5ba72f63ca68b8fa91b23ea6bd4ad1960123abc004eb363ca46b53a31b54d8b568f2922d6fbecd93a95ae1a326982e84e61ba2394b51970013abc5bf7af23a95698fa9a34013ade46d649d3c5a78414504d3d9b5746d189c04acdf 0x4962507561282504a20ba2494b1262c12acdf82e84a6192368004ab7a2ea49d4f529f024abcd8ae51a16fbcde93ea6f24facde8f2926c2acdef93ea6f53b4a784f569e12c697b93ea73403adef86509a14e8d6b4b1256e3da56987689214c8b564f125ec234ade 0x515a6804569a8b692312b5a374b569ed2d5a784ace55d3b46588faa6f63da49b4b169ed1b263782e8d263ea9cd4b0e5e23fa9ce4208c562ea46d8b28d242467898b28e2d18235686495e105341282895a423469a8ba92364d967c0048e68023aef41cd449075613) (l 0x424515d3d8c7b4b128e13c4a8b536319e4ea67b051a3792c345b8768d314fcd5787691a21da9bc42c655d0914560526f793b46578244de13f9a56051af7a0a13598284964149bcd0566f34456aef115ab78456acd115a6bc4569ae115a6b44569ac115a6ac24569a 0x8da240235894f5a6312c8b365366d5928563792e55a12d7b3c4ad68e11b5a3746d689d1b5a7846d68e20a11498728d2d08145653ef15d08135763e6af24ea67d4ed299d4fbd7e53af59e1da34b87692312b345786e4d214d8b6c0066f794d9b7c055a334123acd 0x93255ad4d9c564b5a4ee1da36c4b0d96e3da6784284d5d2c563b8b28ded2c693b45d148e2a46785bb362e2ca3788768dae2da56b8ae95a61ba3684ad58e21ba5788ee95e21ba26941c548d2d693c4b558f23da57846d28e13d6a8b4f56a313d598b421148d3d698b 0x8f291a11834264b5216d4c9b580d26fbd4c9b684f26d593c9b464ad299d174625868d1a61a32684b559f012abcd8f69a311836574b521721ba248012af791b4a274f169ed2b69784b5a5ee19526882e85663ca5698728e6e1ca368048d2bc0238bc8f299ed2d563b 0x491e263da49c4b1196e2ca57b4f66d194d9b685baf5f17fbdce8f6522e1da2398b695e13c496b8f25a2c0139ce93255ee4c95780d273791835274f125623ea56c93a9b353c498b4f11a2d2d465b4a0d95d1934569ba9e361ca26b4b5ad6128346787289a12d685b 0xd277be3da56b828c8d13b46784f569ed2c69784f525ed3d4a7b8f65a300139de4f525e13d4a784b159ec0137898f515b12c567887688d13c4a78460d0960a32584f5262d3d4a8b86909a13d5a8b424d1e12c46584b26d5e1da29b5ff36f92c485b4b11d6e3da48c 0x8a54d610513124b12a2d0845374b16a2e2ca56b8688d624ea7cd8b25a2c0129ce93e9b352c468b46491e0249bef8b295a22ea56b8688da0024ade4ad25593d497c4f559f11824378b65a300129be4f531592b567883284d20ca1394f6711a1ca2398f69af24d956b 0x8a4d9e20ca12982e848e0a23598288561192457116af7834abde092b7bc24abde004ab340123af4f62d5a2ba36846090d52c9b4693a5a362ea34900d277a2ba34893655f02349de8b651ae4d967b8648d213d485c5366d723ea4ad4a114d92c597846158dd2c5a78) (l 0x4b168dd0745234b165ed1b4a7882884d11924568b28e6e2ea6bd46d58dd1b25374b125ed5dbc784b12d5a4eabcd82e84913d495c006af3e2ca3484b0e62c012acf8b28d2d4ebc6d5362d9c2348bc8fa926d2c3b688faaf342abcde8b251a13d485b4f5196e2ea9cd 0x4b571a11b597811737be0ca15983284952d597b4b565e12c593b4b168e13c698b4b164e12d4a8b4b56a2d2d4c5683284920ca2494b525ed2d49784f159ee2da56c4f159e16e9c7b4b5262e2943588288d612c397b8faa6f22ea46c8ae91a13d465c8baa6f402abcf 0x8b691ae2da4684b4e5e00125694f121ae2da3684f1216e2a33494f1a16d3c465b4b4e62d4c6b578b69a2d2d3b688feaf7a0a21234f22d582367894f1195c2349bd0aaf7bc2347898b68d622da58b93696321a235909277bc012adf86891a62da6bc8b69270234acd 0x8feb3792d3c68832848e0ca3494b6711a3da9bc4b4e5ed3c4658 0 0 0 0) z z z z) z z z z z z z)

open T8 in
private def pktPacked : T8 := (n (l 0x6bcd2abc2345024a578b02451469467849bd49cd023abcde01252acd4568357c8bcd134a1567012a245756787bcd4578019a357b05671569014a49ad4acd9bcd1267123523592569124a2357013a357868de236778bd013568bd68cd013435683469149a349a023578de78cd2349678b68bc4abc014578bc3569256701233567 0x78ac67ac58bc378c12360167035a025a015a034a01241acd02370357358b468b0234056f056809af89ad89ac89ab235a8bcf126824592356049a13679bde69bd5abd146a5acd3459235b2578257b2368578d68ce1348367868be578c38bc016901260136014648bd1368014948bc3467468c057f34894abd9cde2568237849bc 0x39bd468d78be346c78ce67be568d459c38be249c469b23ae23ad14671356236934683458234a24ae5bcd478c3479bcdf249b249d24ad29ad349c349b126912492abd23581abd26781abc245b268934aebcef139a2467245c34ad89be237c59bd1369123723481568 0 0 0 0 0) z z z z z z z)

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

private def initPktList : List Nat := [0x4569, 0x469a, 0x489a, 0x5679, 0x569a, 0x5789, 0x579a, 0x589a, 0x6789, 0x679a, 0x689a, 0x456a, 0x4579, 0x457a]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 0 1 15) false) fun s =>
  bindOpt (addLit s (tri 0 2 15) false) fun s =>
  bindOpt (addLit s (tri 0 3 15) false) fun s =>
  bindOpt (addLit s (tri 0 4 15) false) fun s =>
  bindOpt (addLit s (tri 0 5 15) false) fun s =>
  bindOpt (addLit s (tri 0 6 15) false) fun s =>
  bindOpt (addLit s (tri 0 7 15) false) fun s =>
  bindOpt (addLit s (tri 0 8 15) false) fun s =>
  bindOpt (addLit s (tri 0 9 15) false) fun s =>
  bindOpt (addLit s (tri 0 10 15) false) fun s =>
  bindOpt (addLit s (tri 0 11 15) false) fun s =>
  bindOpt (addLit s (tri 0 12 15) false) fun s =>
  bindOpt (addLit s (tri 0 13 15) false) fun s =>
  bindOpt (addLit s (tri 0 14 15) false) fun s =>
  bindOpt (addLit s (tri 5 6 7) true) fun s =>
  bindOpt (addLit s (tri 6 7 8) false) fun s =>
  bindOpt (addLit s (tri 7 8 9) false) fun s =>
  bindOpt (addLit s (tri 8 9 10) true) fun s =>
  bindOpt (addLit s (tri 5 6 9) false) fun s =>
  bindOpt (addLit s (tri 6 9 10) false) fun s =>
  bindOpt (addLit s (tri 3 4 5) true) fun s =>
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
    refine bindOpt_sound (addLit_sound hm ⟨by simp, by simp⟩ ((val_tri g 0 1 15 (by decide) (by decide)).trans ha.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 0 2 15 (by decide) (by decide)).trans ha.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 0 3 15 (by decide) (by decide)).trans ha.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 0 4 15 (by decide) (by decide)).trans ha.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 0 5 15 (by decide) (by decide)).trans ha.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 0 6 15 (by decide) (by decide)).trans ha.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 0 7 15 (by decide) (by decide)).trans ha.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 0 8 15 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 0 9 15 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 0 10 15 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 0 11 15 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 0 12 15 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 0 13 15 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 0 14 15 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 5 6 7 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 7 8 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 7 8 9 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 8 9 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 5 6 9 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 6 9 10 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)) fun s hs => ?_
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 3 4 5 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n (n (l 0xee 0xde 0xec 0x136 0x11a 0x144 0x134 0x46) (l 0x23 0x25 0x27 0xc6 0xd0 0x1b9 0x227 0x2ab) (l 0x347 0x3fd 0x10e 0x118 0x142 0x23c 0x2c0 0xe6) (l 0xe8 0x1a5 0x2d6 0x213 0x38a 0x297 0x45a 0x13a) (l 0x221 0x2a5 0x341 0x200805453845 0x5a0b65c6a3b 0x7a750de2edc7c61 0x4056c21d 0x88083e00c2e81a86f) (l 0x296c98f3247bd1daa0 0x2014170030ba178b64c7992 0x40287905c00c2e85e2d9 0x980a3e2a80379923de2f4452d9 0x2008028550f2 0x1d00a3507c451aa000c1895e2d1 0x20080296c9a80b87c4c938f 0x10040142a96c83e) (l 0x10040148e0d41a01346495038e 0x10040142a96c992 0x20dc1b01a863 0x3402e4c99f171c1485e460 0x5b26805338f 0x10040140a8552d9 0x80200a43829d1bb8653428dab806 0x200802879ad814e1714238e) (l 0xe80521c540a11690a300c111c6460 0x980a4726382e2a05a48580a0636786423003e 0x404c53ad242c050c809a 0x3c1e6b60530b954059c04b8e 0x832ad84381b85306c0728595d006 0x2008028150aa 0x10040142ad6c8a7 0x100a1e66805338e0dc1b11b006)) (n (l 0x2008028152d9 0x100401487053a3770ca6851806 0x10040140a853b8e 0x10130148711cad2430859420a35a001822460 0x111ca160c60d19e06f1271815e06c 0x4010808b91e6b605338e 0x85ca0e14ce3c3706a0d8054c8992 0x200a338054c7807) (l 0x40100502a 0x4010052d9 0x80200a 0x2008b65c70f2 0x401628e302d10885f462101 0x40111c0a771c3ccd4192 0x4010d838e35464c2f06c46c10822460 0x100b5b2e38d41aa32610969008) (l 0x385b264c04853 0x11846738d 0x40116c8a7 0x2008b65c7460 0x8022d9 0x1c3044540d54be190 0x80238e 0x385a487004853) (l 0x74b4a300444382311c990 0x25b118080008 0x401230844 0x8020a7 0x71e2999e20e0a42f0c8992 0x1004 0x51802238e 0x4402e31017b8f35ccf1c3ad9) (l 0x518022101 0xe3c662d9 0xa30044 0x25a2b34d71d73509f9412bc 0x28c0e385380a 0xa3038e 0xa302d9 0x3d691692ca9f90b2b7) (l 0x12e3d070a3540cf01e285 0xa30190 0xa30043 0x284571e1084507c3248e55cb8d 0xa30192 0x1460 0x271c10cc9238 0x96a8433248ccc00bc) (l 0x9c7043 0x4e38c92d9 0x9c7192 0x4e385e201 0x138e 0x2 0x7120f0172d15a628cc68043e2d6c371ea 0x4603242f021b8e) (l 0x3306a698ce897 0x46010810d6921c06660d1c89b 0x23019217810c022d9 0x1922068716c33c0882315cabc 0x17239322dc4288a3 0x4603242f021804 0x8c06485e043 0x1b43c8e55e0fe)) (n (l 0x23019208405422096118e3d6c2bc 0x8c06485e004 0x8c06485e38e 0xa809 0x1180c90bc 0x2f5688a70343f432814 0x1180c938e 0x8c0648022d9) (l 0x46032410c022bc 0x3804 0x504048b5 0x3f404bf1 0x78bb 0x40c07bf3 0x4581b 0x6181b) (l 0x6682f 0x7b8f2 0xd58f7 0x7ba19 0x7ba9d 0x7bb39 0x9004 0x2f402813) (l 0x3140281f 0x33c02833 0x20016 0x20817 0xe3c79a17 0x118479a9b 0xa006 0x2f403815) (l 0x3f403b3b 0x3200c 0x1d80d 0x40c06b3d 0x21018 0x21819 0xe3c7aa19 0x11847aa9d) (l 0x1e811 0x41408b3d 0x2201c 0x2281d 0xe3c7fa1d 0x11847faa1 0x2e83e 0xe3d6c9a7) (l 0x1185c69a7 0x1185c7a15 0xa008 0x3200e 0x4700e 0xb400e 0x2101a 0x2181b) (l 0xe3c7ba19 0x32012 0x1e813 0x41409aa1 0x2201e 0x2281f 0x2f840 0xc1040)) (n (l 0x32014 0x1e815 0x4140ab3d 0x22020 0x22821 0xe3c7ea1b 0x11847ea9f 0x610bb) (l 0x3783b 0xb64819af 0xe34819af 0xe3c81a1d 0x118550903 0x30842 0xc1042 0xf8042) (l 0x66043 0x1185c7a19 0x53064 0x5e03d 0x670bd 0x820bd 0xa00bd 0x415c69af) (l 0x415c7a1d 0x118550905 0x31844 0x36844 0xc1044 0x67045 0x11d9a1 0x16aa0f) (l 0xafdc699f 0xe3d6aa0d 0x1185c4a91 0x1c69b1 0x1c7a1f 0x10e1af 0x1501af 0x15021d) (l 0x1185c7a1d 0x5309b 0x1b61f0 0x1c2274 0xc9982 0xc9990 0x16c23a 0x1c62be) (l 0x1c72d4 0x230388 0x11856cb8f 0x140f80c 0xd810 0x3204d 0x2683e 0x47077) (l 0x17c070ba 0x2f021814 0x2f050814 0x68100a3a 0x68142abe 0x8396a285 0xb6142a34 0xa4990b88)) (n (l 0xc85c62b8 0x16ca39 0x1baa39 0x1c6abd 0x1c7ad3 0x22eb59 0x22fb6f 0x4821) (l 0x5c448f4 0x3140e8f4 0x1f8f4 0x6c858fe 0x1f8fe 0x24d3157 0x2bd03a14 0x2f4098f6) (l 0x208f6 0x33c19900 0x10c4d8b4 0x29c308b4 0x358b4 0x10c5d09b 0x3081a897 0x28c61053) (l 0x218fc 0x33c1a902 0x21902 0x2f053863 0x368bc 0x22904 0x8690086d 0x6b8c889b) (l 0xd09ae 0x6b8c986f 0x107a1c 0x8711a975 0x8711d99f 0x8710086f 0xa814189b 0x149aa0) (l 0xa815c975 0xa81679e3 0xa815f99f 0xa816aa0d 0xa8037a85 0x11c993 0x15e993 0x169a01) (l 0xb64c1a37 0xe34c1abb 0xe3cf8ad1 0xe3d6ca3b 0x8edbac5f 0x1185c6abf 0x1185c7ad5 0x8c064821804) (l 0x230192 0x11805e38e 0x8c02f021ad9 0x23020e4761319e0ba7e4a0d00a84 0x8c02f0218a7 0x11801721c5b029802044 0x11805e043 0x11805e2d9)) (n (l 0x46017829c0321c 0x3629829008 0x2300bc 0x5e864 0x23038e 0x118017004 0x460 0x387) (l 0x2a3 0x1b1 0x5e0430888e169b8d 0x2131aaf41988d 0x40c222386eab4d5e88e 0x5386205ca802223946ed5402065 0x2f053843 0x5a6110c8b8d) (l 0x38e322110d038d 0x5e0a7 0x5e192 0xa65b28d821844 0x2f16c843 0xbc 0xc4 0x140) (l 0x64 0x2a1 0x1af 0x21d 0x293 0x1a1 0x20f 0x1c7044) (l 0x4700395e8978bc1b0f0804 0xe38c9238 0x8dc1e0f6 0x1c7192 0x1c7008 0x38e 0x2d5 0x215) (l 0x285 0x385 0xa6 0x8 0xb5 0x272 0x42 0) z z) z z)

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
    else let (x, br) := br.read t 12; (1088 + x, br)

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

open T8 in private def ad0 : T8 := (n (n (l 0x1182200e0041e0090532cb060299648644a1347885c15004048070e0d628df8c6012e8210220c40b00c0280860f02e0041803c00e70649588a572b5fa704484484e00124b27d0dc26c0d8514c8180b101a45320b0460800700420c80e84203214ac59a4d2ad66930aa5984b2a56592892482390150088034012005000bfe7f8 0x440bc0e44a01c160a970ad7e9d082c20380fc0b95c09c56c168083a3015c0448609053249463309009d72e533f00d182225a2d93cac6235a1802002f0111280705828552d9849fc02d0f80301107a4040290580250980e82b00a0056ac1e0041803c00e270e4c22220fc02490c5360b2482a168c26025d042044008580618185 0x652c18c918b118197c2682c232c40fa26c0d80003c006c2020510230580fc0e0172c00cc619032be00c0390380a81a14201a8641408101b03e13c228050242800a09f0080844f04e02206c1f040263150140080503806f014205c671c8a7b8000312061e03208c20a7038990e13063148279310888af15d17ac000c43c568600 0x41414b38472cc0f8030100224100b02603a0ac028170521513a00c520c6066446112c21440ca8c188c50580d02c854b2844018590300100a2091289d0032c81eac626402710d4f70081c208897c990e302530100d182044020f004829ca5d291789a662c990854060510a0340441104006002c1c40083c0120a607242e92cbc 0x702431cb485314a10420808068172332953dc02050320107802414d32c17cd86b351158160084647a02283a1200908906019c1c00c044e4721510301869a9019911844009461102021c05c6fb40c100e104108041e009053830099ca6613416ccc502020518c16310c21500c0444a14840c033080878ca402706821cc42a284 0x758200696b1901440008201b43f01a40d282460195318a81f83e0e4007710401c0184990a80105d02ca140680800a01a0644082414c32ed32968dc41544614c07098c03488080d161ac8461d05a13808849212018130100140241c420b501502002881341d05604542414b38472cc0180810404c0741f016b804e09218106052 0x183ebb307903a8000500a89d008038806290270332230881b0fa0660c04588090420c90180e02a32c3700c2da1500d821000c569d00364808009d0658c13804052392d029ee1903c3e6d2297b28b0c072264384c18d62394083490c120a75968c45b3398ce8732a12d8068228c192404624163245396402002878d25f2811040 0x8c68854661712e02a40c1802688710c1661001400040c5ee441385bc1d001b44041881cc2140f0027348e4008852c2a7bc0732e338860501a01c1e00905320939e86d2f1a0ea6e21b0a80c8008382490802a005e833931382160502e04850041940811080a82c70c2162a0b70270c2010048408181380cc40038168550000061) (l 0x785a40380201a14c048298a5ce611b8ec5e351c0c0773a95090507c11c0801100c0980e8c19840402414e236974ec753a14005e0683442a1100a06019ad92c0368e640273c94616008174060150280840ad00c520332230881520a5050ad602009d09584c8ae71290d00c3342cc2002828812a09104680004485845ee3f1001 0x80100d24341ccf46f443816b0b1050bc8a406644749946f0194bb9762ea06866174103190000c86260391717c0407800f3329e4f06e62a80e0f10a801641720a2d16390200440500d27310a14a0c0a0c6d904829827833994e06c3c988806e928868dc9248480604c0400500e0c2a92d4054008c0528c702e04820cb20900841 0xe416f864ca070bd8000c805a83c214717c5445ee69620240682101980c2420303307015013370cb1560301896610036028108072130883002728c4e0101486402831d672229784c848e67314b28808068ca0a602414f632998da77371a0fe7e3e907049152054f49400590216320099838020086a7b249071070035383b02202 0x1248629808069c19cd06f3c9c0800a00afe4130900c0980800a152b1ac5520542484850804180511e00701261420bc21218a78307af040e5808c0835601069b9fcce733c9f8800a1b0a80c82c8042428004e008610b15020cb70272fe18402011a8cfa1661b014144410722fc0c5b200c506082f4710cbbe8ce2f83208717202 0x4440a02181c0c90d41115e3b2643b95b858a06eb1800305a440608091b2fc3ae87e2738cdaad1300c3c2b1c9d0d268359bcea436150190690884850019c008304e01010d466e1962ac060412cc2006c05031418519c413861008104720400880a1c670a801cc43201465031da74229784c8c80702608c198430a0d58e58f5824 0xf84d06652406454688280e300bb599c6803a00017c1cc1e0c40e9020acc620728be108001819341f018f9200082e0700dc0c0460046e47ff0a0012851e01844425e4217f0c5ee85043068c9f67020f0be2b48a00022633c5606605c0dc0c1d9b4ec6e201082c0c1d474b0e10741911203743603641aa3a1870344120335860e6 0x23045c290061a838beae04043100c03cc481fa067c940041c037030008b99dc8ffe2915207c8c344809e183991102834038c622b80781ea0400c2de346d30ec5c00f15c46602521a0180ed2e6860741881cc880c40a0463100080a3c940e01b8183723ff804fe9806112b0883635900971210b8408b00a10228c690290000b01 0x6793d391e4e64ee024e81a01b024a0a3d12026242398280e33d023a6c0b001e05c1703703010779e08ffef16d70ba0300a1cf2084d4e040270e819b0aa82891931c144c58a331a3143dff1862c1602d61ab9e01280619a1668006208c8680cc061490181988007075045422288821a3987706a1c78a0424d615e082b13128d5) (l 0x3806e0ffed70241e4051c100140370e91d1ba370450751b6648c88350120e83d8471b401880d620ac378010700dc00147ff0499c08958e0f6762b438641c020180c704c425a6c84188720470208c9d86310c00721e604025719c73e10054020183a9f9e88f00481706c2c0e8c6c8207601e4681c0370560a012963c890d70ac1 0x10115c6704fc4840f4058480221705c36c1019501237c00ed394c3a008068180821214a1041c8040e687d38900d40858c04b22e2300586701800eb94123220ad02811801003a806e2e06a007714005e068034025ca3158011163000b07c23c010290d501e0041c0370ee1d02b809339931ba004500d41d026a6f00604c03c008 0xa8047ca2c14565c6f0060180980cc400a4ca801847699258740584911a05c158332066580180e23a3706e88a1b6047240d4048470740181307b0020e01b83ffb6860c03e8842e1914111c0307b04c13800c4f42d2400801080822b02540377ab06818092300838e11f2c35a1c200280089c98e294c804119320d461200e004b9 0xb00e00700f86f0d20e00c06707ff880281a00201611d8350918901cc022bac8c3e47c348d98e00103ff8ac80b500dc032b19106c0d40482aa588190de1a41c00628ffe670544281b33b18f053408052559e462a03247c348d98e01ffe243f5be5a21e05a806e019585a1fa210b8342c8a5e3b01402792022ea54c2c83104d601 0xae03005867173179490370460280080a3fd300cf29b2462cc1493c098e103606414010a07afe40050003b05d59302823810828220340021782072f67f2000e40781518980eaa816066017138016d0301690400cc400208b07e164006118b2a53ecd022a81497310a0400e01a2838cee361991019222420d81a8090e38a024002 0x4866c08c4c330132e87a4c870c99c578e316a4982281f3f35a00824003c6b8d902428020cf40c0a4a0201519a000145b88bb82fabb0cc133000720541b81201e028118c4064050f13919990e370267c6611b300dd661a4170020300ffe710034708f383c9e8802a10ba046204005502941058bdc1a084005025480460cc8060 0xb56207d0686e4025993c098e113606c050511041c8bf05131c155c38be97c19c0c4a0ac3df32830a58dec000641c5f151017011201e10a09c02941c677f2e3420c320603050f72030331000e1222286e1a033e3901919e0240ec4f800244674109e9321c6c1cc3b8091a8090e35a0da03e11419057024000938ac33824057114 0xa00293c1990465006c050e50d668800b490420920481d8011954358c88160c684e085c6629540132e3420c301800c0cc400384888a340370cf8360126845a01a03e1a41703ffc2587c5a06905c4800c806e321c80982281207630601a38389d1085c040340c09120d46043b3e1031403504962f7048c40b50094b01402000400) (l 0xcd5c0901c806260087301800819803d40250554c870986905c0dc2c9a306c1a050c2314861826110480cbe9f880aa00a814a0b283c1a112c8cb19d2300b07c00200aa072812ad122a1d0140770e30785f2520008ab2b8ac19e4459203300105c0dc2c9a306001abf905147ff0e90f00e0841b06814308c5218609807c204281c 0x7280aa0d2836a0a2804a0ca83c2f80806f43726900c2a281b56941b10d69c80c81a90481a50006899d348084020730e304540950114c8747001140770128f032118d8148680c350c1310816bf9001408501d40222c0b005a820a702584ac0f84f08a01595c598518ac008580200100f55afc64048950e70002c49399c0f42405 0x9118ad09a485b466a2b39699995404029020f078095b86d17014c2d00b0c62665f0c7754c402bae4123317038030004145321c724d980806019826390080328ffe218745b00704200cd401100d40f5055407506947e24c000011cc715a716e0e09d01341c91d6410da69864ca60a689808360198c56c00c048861d00e026a0 0x4c7728c566265e300d0c2c1040800418cb600406064035041415502d41b59480f22a014140ea2d394b1dd024b8db36c12e1d26ac369aa0a60ecad30280b07a1081701825c360d58e90101b4d50118ea80289808e481633c817024107a90f44a8040e70d41e04980b34c18c1d10e725663b8fc1d00007347a1ce2e6ad1d02dc2d 0x835010691841f3565a01618c150640220ba899e51602018066099640804c2d8190183107940e503141852800b0b013c5385181005d59c0faa664c5c98d81af19d72cb96b1f10f68164c87613105d704e2df2586d012f5c02008c880f49841a801017f83cd68ea0794118f08bc6b0221301d602610796848cc60e60200e1f0059 0x998a4acfe3138c9830a03a828a082a36f3826e4b49a1a98b42a8080040300cc133084c2d8210183900832a04a81ea05a83ea0b04410496320510096e69c0082672c7f42726e138da86d0fc000168080a65e032935034000d89b507e5ae0e4047b41c4194d981c26c06dece26a6c854d33000091395f16e6c4969342601442a80 0x65b062030180664904ce20b2822a04a836a462de045a3586d08a444a76171968770ed03c6ec000130b600c0694105970442059250001a563e0c875416243744e41d8af16a38cda1b91d202c358921d81401e8432175c302bc718b53725b0b1089cf5808ee50bac85442220d114709ff358f700143c81736e65cbcc080c619db1 0xc10944056580424f08a700507cb82503cc2603c68c400ec0b8062826a2eb8c80900108c2241864623196c1c9b001819944133c81ca052816a0ba824a49a2496fcdf065648a24111e81611c88d4502541603d0ee0f3070241730cef4770ed03214607aa83ed1880175c1ae93200010f8399b0098293880402330b04b0483c088c) (l 0x41c41de1540480c06019ba6e1986290134483aa092ae64da66898f93480c34c2653c04993609853d0580fc075f864f0e104ba868ef0964810731884e05a086e2b82c2cf581101186a0954a2184008050d182030c524eca2b080c9ea655013408041c505d411508d4da14cdc12c03e4e82286960503402c358016921200f49d1 0x643c8170240ec20dc03c0538b2342f21c03c0499360a35c6058070075e3270c289142a1414089f481283cd01f2b86860b052fa8be284f20093a89c4070126d791840a0a2990e1029ac06658e20c9ceca4b2715b36c3bcd4cc3168551c304029004026910501107940e503d413506541a50955e20bc591b19706482327c08836b 0x916c1304485a0161a67162f0b85002ad1548742b84ccf0626e604a18c2a508de02026531dc941509721cc01871a542601111029fe0f38e45c2900100c1d46a00d2b8be1811329d0d0175c4303809a64140642300836a10a83eaf023614ca340ac0e8de08e3a44980b0ca4fc17852a159b9a342e04927c0bafb700c14884c555b 0xc22298380620de29ee5921b0680b22866304cfd20b906c00c048950980442c53c82c13cc2bd0bc080893926c65c2c02c4280572a18190741e03784a2133cd3384cc60a8133f430a554f73ab5a1d1015805945d700826a10502108c120ba82aa102cf0431422827202b502595884a3a8d680f2b2d0e148030d4002034ae2f9663 0x28b85a10f60e82394400ae221807a01844d1a4062b02e00425011679842a0e2a9ee09aa5100a4ac04630076004220ca82ca08a824a0ba96e8b65bf37c188530f10cac320681c84a2132606c0161a679f2c948b93940d801828012254260110b80bc2d51689e62c0738181132cd0703b03109442679a46a7bb44e59ca0ee0a038 0xd2c7c0140084a16c1303600b0d33cce82e48c80c3cb4a84c02234c6b05f2179cd390224dccf61702f515c1e85e2e60761aa246522860140781700212808b20cf30ad54f7009f5a2007545d71803b0121186413588c417508941e504941358e9a51ba0040307502150715c5f2ed2e44505d28880c140090f2d2a1300882f0b817 0x1121702b9cc00a364310401d418880c575a1c5580802330d2e7240c2407a9b8350a21840084d815285fe4c39e02c34c0c2059000f8399880880838e0a0cc8d1a26b188c98822008238061980245175e501660c2990e4f16604c18fe37092339c06c8f0010503904c23506941b507d573160a6182a584e830111c2fd018a20260 0x1985d8940860505d02c130187d5006102e0906154f72e94512c51ceb9697657119083350e8eb1a912e1e84b0940cc465a2e9d50022c0f37a8e1a15830aa7b92007021044024017988230027500381562905a5200b1421509d41e50654be74c7a065232558590c32151c0a14628a026132807a47440f863a1e8632e8062a2d008) (l 0x141f535d1aca8c51418c98de06b0d55db0d44431ee2e8a581e2e2f7604c14864a182838118f70d35320d244b09acd140934125ced09615310ef3978160f801c020098881082ea14a854a10b80aa010637b01116812283ea0029476833d524390430543ac0a141e50cdb5f644e1d80229800619c86610c0a0ba19e0b04c059040 0x8980b2066a10baa6232f302542c1f000831850ab5f804263d802031a402d04405aa4107d42354f80100019032960d941e0034b803302e6e2102c0c90a85f5800858610462580cc1c5342194c032007825265801ac800000487c1cd030c8066c2bcbbab0d14217675c222102ac443d470c0804c7b0291681628e41e50c9422509 0xd023341998443852c860a0f2846a21c2b4a06ea359793b610c7b86e23201aa901f4b1200780981ba9448170f8bc0039b1534783981009542f536d774a788d64909d41f52a0580a0000118896bb1281b001819880560460000469c1a83690901cccc4e094a64f0d742602c8e60c300c52066a102842ebb006080258eb1187704c 0xb0d21d2aec78c060384c86613c33c2e8f90b208408d42171a0f800e088e8d7a06402610c943950916980643891c28e04ac2a02a0261c0a447784f8df29e0d438d78400478132a1bf4980000a301704b06a2a60f0025e68b02c01ca8815a862a1baad7e710080d4d09747c0072a2062a1bab8ce6fa74ea003830cde409884110b 0x386080d30d5420f10c0e025021b2850a4d1441c8bc678834c2853c84ca34002f1f84070911321984f0ac13e3e42c82102177c0bc1be064f0143008052a2838000ca459c6b12c3c005780d010f7c478014604b132278a800cf9b01a0a98044581600e0100b943455afc295575c1211118bd3a308c52220e219a876a13280c7c8b 0x9a60d18c2f87d87724b8fa08612609845121b2862a1ba878a142852a162f9024ced4ed12afd02f40003f1a43a03b1470341e70581d68ea418298bfc03cc004b41d28e8439d1c0001d78d673a690257e52a61cc943070910f3e430300c21751862fa159caaa41342184117c126972c37d83318c3e806809876a182802ef50aa 0xa0e15d2fb03c570d86d97a8d15e8c9ef8c17b8b9218b13d12a7c6284134cd5471065366070f601b286de822f41e6a947acaa1ea133120bf143070911c407c9a899d283c91e290348b0f01ea842ea996c34c1a3ec308272c37d04309304c32640021baa442d50c95233c17643bd7a45f85e0a3a90600430b07c00e0100083196c 0x64c07c52d83ea9f0880534cd33ccf3e703b2b86119ee86f57b03829ec8735ea039afb04ab77834acd01a944025018d7cc5a60e0660bca0d0c20baa0806a51a546859182b2b501654f80b2b29a541415780a2a911dc094aed276094b3804b51489904455d02b2f8810555204010144e082a680d81642d09703657cf5c0dd5e27a) (l 0xaa3e0a80eb0ff4a22600d4650fa0fe42c29fa85756f94f0555f387e23ed3e41454be53285a2ac82cd408166a000b2532058a81c2c548e5102284f04c0ac1a1480fa54b04152b97bc080b4c03f52b17d007ca980a858f04e2926a4a292aa4a290641d46e108d584c8c508b23d46323d51e112a7ca2317144ac7205611c0660180 0xe8124052861ca896a3d28faa1926306d41c519942651bd41ac2174012081f16d2666646e510544351a945a5f68498c2a1f28caa1dab189c878a36a80ab91079470508547250d872281838d55e1c4a160e2538867a8c833946019ca1d0cd50906628ec33154e1bc6a876074128310a816607c0981700203c8600304408c1689e0 0x90ca45151b146d5d4f12033e8623a5613720967285a429212862f64265e8421457d65e7de2e02ab105c480b0a1b2878027f524b10746010652194a0aaa236a8aea5e17c06ca04fa088e25353c42242ae56bf28d5308d44050c955d718140233abe4275149421554841e09283eb991c542251cd64a7b840d2240d5f29532a40a5 0xf0d968287a38d4d3f3f03c3b643450e953ac4a507940a2682103628aaa01a88aa2ba862e48172c11d542f51a17f2f10a140752c84aa107924a201f982112143c30742ad07e1649313977a1b6aa7f89ea182806a3428d2bf23e21507ce43191b5457574087214545c5b48704886ca04f868a4e665e7a14357c04809961a2726e8 0x81480947722b2888a3c2b243057081ca4968862b0934864285035412920d6268a68900d211d81321135af1a9f258892445108a56f8d8a2b286aa2328b0a5181478fc4c559786baa33e31129752011d9400564b442f57c9640c504bf0061403524005182db0e3535bf0e004b69b082aa3f38d2a15aa20bac2687cc840c6aa5033 0xce8ca210016922ac0d4a4903b54b03d3e55c04205101452500e45802e0964865e2e174b647a50cd43251b540458c85aa2c2820a813c8a42a584f244233ad851848bafa0c90d1f160c2252c9c443651fa5382c0c14597144553f42c0c1451002ff1f48056a305243f44d0519fee3728dea2c29861ba80cb599e2a17f890a2d2 0x50299055492c1b46f1a3a81e53f8012814a571f80146cba41a538a247208a805d330c70504a30170702b3be4b11c4012806a0f2be5e28b0e9535bcb208aa0463d1148deb510f55225404700844015ba8422ac0aea4911b4ec03b5191602102872b0107152102d28b6a32a814a11a9842177cf32c30037e89b94358382e88469 0xb563311028010b142e504aa4b23b292627a8b0b21211d11f94027f3ea016bb1d48aaa1a01d546bc21501551f4743a2a17e0027fd8ea6422aa852ab11d30815e301147e503151e47ca851efc00a40412e97c838a172a1aff50fe042a05ae78d8ea7022aac0039d47ff048f0b29005c1e50754f2297846a09a8440d51c943450c9) (l 0x4802a05023190b5412107c842e50c1432b934b8c40a4896a00cbf9a46aaa2d0fc03c292638a8dea39288ea840e65677f522528e47b58c858a68281404c842d50bd422b100ae4c2d83dc74c489084a3ba8f2a9a2ae242bee7d8240f9e85e758e6a3728dea79034fac866b994811dca6a7f243f50d944554eb15542955082cab10 0x3f28fea0a28aeb89899f210fd453491e80fca31aa06942171d2743cb88ca210594915ee1a1a8948508b2a432820b69a4846a1eade4327d6792805101d6a090507aa8049317543e504547654997e4f91f700850257e024a9ca7c4ab85d6c11e954171ed46557cc44544b1b146e500ce44051d56d21aa8c0aa106543150bd4d159 0x6947551789726b14612d52148e720f4bc16cc80520541851694023ea87aaf1005d2c4f212b4f305e724d8e9a0cca402902be1830a2d28d8a2a04cf0c8b43d4743031422e6001f128090c8861567aa883e8db8d0b11321e6369719c495ac84ca13a914a20a828b99c4e44723124152a45bacc61a07254425514d00179194a5266 0x6883ea4929179b8b24ea1f0a6b7907a4264ba27404c5130a727900b511695fa0f4028c11cea356102ed2af3990e403b07e41a5d4b4c14e782267820a0fa8b8a1e2ae41b56992148e52d605e024a7b39a6e68d34acb874bd0bc0395962681e866b824b0186582e2f900a40aba41851696e205202102d382306a0f0170a35a9c00 0x902e5799c9d6b3809c294d254f722b4dd26c8055dc8c6a222ca53552710573ab3d950ef3efff47241a590802a808bf918d4221e8a3ffd44c77e8ba604a862a4103fc0f54d108419512831aa66bba1f2a4da875e02aa359e2a2d79047e704f444c578c8d505944320951b7d4840a643b8ce40ae664da814e11d0924a20a2c0601 0x804b2514fd7448011aa0b2a7c9b2402a7a81354f16c59d4f61b8a7689b53a3c2250a145f56883ca0508d55b07da9adef1e64535fe1fb0e8285834a5fa80aa022ee463511153a41729fc0454ae3f0988041b502981a4854a11aba6a7b812a3920842f018c82cbe109b5097c8d51957f47241a590802a808bb918d444506d53943 0x8d09209ea017882eb999cd849051294475069792202846531909d4126930a88903587dc9d550d0f4ea126d1f401f51c14f610cb012a28d07c024a0bab061c28daa412884b311195d20b2e44495e0984b2422832a2f1415b1b24788d905165351bc8faa1c2a808f75437c8e5dc802ba113540c504167c012e2228a6a1baf661f2 0x4fd345140971e54521960ae49264391eae98c44241ec847c211d084433504866a010fd52221a86481750844405049c5807220ba858af1a0922a1dabc7b915d7f67f00794c350254085ec8cea2429fca8884185d08f80b9485511d54f74c81aa81856b213096421700882b3908b8ce19389a486506d45e28aa7e01aa4960c2ee6)) (n (l 0xcd2035f15952d214a6a7860a19717c62128abf14a41679262fa8b8a0900dc5a52414085141469510c4249083cb31c941904b2d11cb267a2a8e10787904af408b5239692020ac164944b37102989dcb4486807550c4f0dab4ca9290310d51b75215250e28e8b30c8390445219477505557c118aa321e9c8e570c6571a949252 0xcb8be3ca81ca4da912aa822ad479725549652754132ad4017ac8b82327bc5c1582846346287bf902a44acf4550a7a7a1580835aa1ea08f50455431d54017e0b539033ea6a00912a862b02e0c614218a21821d4895008b0a2628cce1b798586aefe0bc6503c3cb2f7aec20d2c5de0c2820a3ca918aa6fd043c02514c418a9203 0xfd2a62b6ab210ebc96ad2e315915940eaff4aa1c561c05a5790fe2aa298c8d0bf0d9ff30a1115887e820b8aac21f5c4cf55d0c4120bf0320caa29791ca012595564498c2a2f2864926900dc34042a09288e4b2d918b8438024a08a8c4c2873e6564705128162924a29abfca00aaa55124c4cb4cd534781524520135545564705 0x7cf42663fd826545e525140c515143051f141052694a1500850a01a814dc82482f11c984f26974945fc46c581468449621f0a1742de023557d2bc88f50514975fc0498c4a2fa884025d8808b7109d40a6a4023138ba5c2492cbfc788aea0755f325d492503d40a51494380f4a172ab88ad5083c0cf039498527d5c03f8075763 0x64ca045168249433ccdf04abcee2fabae63f892eb1b946a190594023ebbefe1caac898231558a91c80504701fc320ca8440217f942aa100ae6b1a9200e2afcf482b3aac3e84f2fb424c6958c884320104a44129cb8b2b2114a17ea988824b3848042a52482475580826f2f90083cb3f1fe052a6039ad624ff025558555cfc979 0x59d50492b329c838a1100899ea03aca8b951c864e1f27950241195c801050205142b110f268287163cf04050f1682495afd1c7 0 0) z z z z z z z) z z z z z z)
open T8 in private def allData : T8 := n ad0 z z z z z z z
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c0_ok : checkRange allData 4 0 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c1_ok : checkRange allData 4 4 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c2_ok : checkRange allData 4 8 (BR.at allData 0 0) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c3_ok : checkRange allData 4 12 (BR.at allData 0 35) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c4_ok : checkRange allData 4 16 (BR.at allData 0 74) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c5_ok : checkRange allData 4 20 (BR.at allData 0 100) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c6_ok : checkRange allData 4 24 (BR.at allData 0 127) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c7_ok : checkRange allData 4 28 (BR.at allData 0 187) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c8_ok : checkRange allData 4 32 (BR.at allData 0 247) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c9_ok : checkRange allData 4 36 (BR.at allData 0 357) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c10_ok : checkRange allData 4 40 (BR.at allData 0 859) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c11_ok : checkRange allData 1 44 (BR.at allData 1 585) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c12_ok : checkRange allData 3 45 (BR.at allData 2 921) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c13_ok : checkRange allData 4 48 (BR.at allData 4 22) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c14_ok : checkRange allData 4 52 (BR.at allData 4 706) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c15_ok : checkRange allData 4 56 (BR.at allData 5 784) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c16_ok : checkRange allData 2 60 (BR.at allData 6 118) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c17_ok : checkRange allData 1 62 (BR.at allData 7 453) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c18_ok : checkRange allData 4 63 (BR.at allData 8 628) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c19_ok : checkRange allData 4 67 (BR.at allData 9 602) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c20_ok : checkRange allData 2 71 (BR.at allData 10 195) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c21_ok : checkRange allData 2 73 (BR.at allData 11 453) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c22_ok : checkRange allData 3 75 (BR.at allData 12 618) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c23_ok : checkRange allData 4 78 (BR.at allData 15 539) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c24_ok : checkRange allData 1 82 (BR.at allData 16 274) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c25_ok : checkRange allData 2 83 (BR.at allData 17 644) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c26_ok : checkRange allData 2 85 (BR.at allData 18 1019) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c27_ok : checkRange allData 4 87 (BR.at allData 20 436) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c28_ok : checkRange allData 1 91 (BR.at allData 21 46) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c29_ok : checkRange allData 2 92 (BR.at allData 22 1016) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c30_ok : checkRange allData 3 94 (BR.at allData 23 1007) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c31_ok : checkRange allData 4 97 (BR.at allData 25 305) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c32_ok : checkRange allData 1 101 (BR.at allData 26 342) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c33_ok : checkRange allData 4 102 (BR.at allData 27 784) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c34_ok : checkRange allData 1 106 (BR.at allData 29 625) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c35_ok : checkRange allData 3 107 (BR.at allData 30 652) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c36_ok : checkRange allData 3 110 (BR.at allData 32 190) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c37_ok : checkRange allData 2 113 (BR.at allData 34 309) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c38_ok : checkRange allData 2 115 (BR.at allData 36 587) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c39_ok : checkRange allData 1 117 (BR.at allData 38 129) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c40_ok : checkRange allData 2 118 (BR.at allData 39 114) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c41_ok : checkRange allData 4 120 (BR.at allData 40 133) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c42_ok : checkRange allData 3 124 (BR.at allData 40 947) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c43_ok : checkRange allData 3 127 (BR.at allData 42 484) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c44_ok : checkRange allData 3 130 (BR.at allData 43 702) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c45_ok : checkRange allData 2 133 (BR.at allData 44 793) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c46_ok : checkRange allData 2 135 (BR.at allData 45 779) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c47_ok : checkRange allData 4 137 (BR.at allData 46 783) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c48_ok : checkRange allData 4 141 (BR.at allData 46 864) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c49_ok : checkRange allData 4 145 (BR.at allData 46 944) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c50_ok : checkRange allData 4 149 (BR.at allData 47 43) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c51_ok : checkRange allData 4 153 (BR.at allData 47 99) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c52_ok : checkRange allData 4 157 (BR.at allData 47 146) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c53_ok : checkRange allData 4 161 (BR.at allData 47 207) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c54_ok : checkRange allData 4 165 (BR.at allData 47 257) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c55_ok : checkRange allData 4 169 (BR.at allData 47 329) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c56_ok : checkRange allData 4 173 (BR.at allData 47 390) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c57_ok : checkRange allData 4 177 (BR.at allData 47 475) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c58_ok : checkRange allData 4 181 (BR.at allData 47 528) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c59_ok : checkRange allData 4 185 (BR.at allData 47 578) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c60_ok : checkRange allData 4 189 (BR.at allData 47 614) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c61_ok : checkRange allData 4 193 (BR.at allData 47 635) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c62_ok : checkRange allData 4 197 (BR.at allData 47 682) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c63_ok : checkRange allData 4 201 (BR.at allData 47 755) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c64_ok : checkRange allData 4 205 (BR.at allData 47 859) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c65_ok : checkRange allData 4 209 (BR.at allData 47 879) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c66_ok : checkRange allData 4 213 (BR.at allData 47 924) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c67_ok : checkRange allData 4 217 (BR.at allData 47 996) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c68_ok : checkRange allData 4 221 (BR.at allData 48 17) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c69_ok : checkRange allData 4 225 (BR.at allData 48 60) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c70_ok : checkRange allData 4 229 (BR.at allData 48 134) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c71_ok : checkRange allData 4 233 (BR.at allData 48 233) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c72_ok : checkRange allData 4 237 (BR.at allData 48 253) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c73_ok : checkRange allData 4 241 (BR.at allData 48 305) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c74_ok : checkRange allData 4 245 (BR.at allData 48 394) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c75_ok : checkRange allData 4 249 (BR.at allData 48 510) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c76_ok : checkRange allData 4 253 (BR.at allData 48 554) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c77_ok : checkRange allData 4 257 (BR.at allData 48 598) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c78_ok : checkRange allData 4 261 (BR.at allData 48 698) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c79_ok : checkRange allData 4 265 (BR.at allData 48 800) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c80_ok : checkRange allData 4 269 (BR.at allData 48 860) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c81_ok : checkRange allData 4 273 (BR.at allData 48 936) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c82_ok : checkRange allData 4 277 (BR.at allData 48 982) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c83_ok : checkRange allData 4 281 (BR.at allData 49 2) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c84_ok : checkRange allData 4 285 (BR.at allData 49 46) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c85_ok : checkRange allData 4 289 (BR.at allData 49 90) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c86_ok : checkRange allData 4 293 (BR.at allData 49 134) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c87_ok : checkRange allData 4 297 (BR.at allData 49 178) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c88_ok : checkRange allData 4 301 (BR.at allData 49 222) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c89_ok : checkRange allData 4 305 (BR.at allData 49 322) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c90_ok : checkRange allData 4 309 (BR.at allData 49 422) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c91_ok : checkRange allData 2 313 (BR.at allData 51 556) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c92_ok : checkRange allData 4 315 (BR.at allData 52 728) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c93_ok : checkRange allData 4 319 (BR.at allData 54 415) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c94_ok : checkRange allData 3 323 (BR.at allData 55 883) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c95_ok : checkRange allData 4 326 (BR.at allData 56 875) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c96_ok : checkRange allData 4 330 (BR.at allData 57 593) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c97_ok : checkRange allData 1 334 (BR.at allData 58 160) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c98_ok : checkRange allData 3 335 (BR.at allData 59 906) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c99_ok : checkRange allData 3 338 (BR.at allData 61 996) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c100_ok : checkRange allData 4 341 (BR.at allData 63 114) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c101_ok : checkRange allData 4 345 (BR.at allData 63 696) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c102_ok : checkRange allData 4 349 (BR.at allData 63 820) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c103_ok : checkRange allData 1 353 (BR.at allData 64 586) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c104_ok : checkRange allData 2 354 (BR.at allData 66 277) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c105_ok : checkRange allData 4 356 (BR.at allData 67 311) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c106_ok : checkRange allData 4 360 (BR.at allData 68 214) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c107_ok : checkRange allData 4 364 (BR.at allData 68 579) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 4 0 0 0 h c0_ok
  have h := step 4 4 0 0 h c1_ok
  have h := step 4 8 0 0 h c2_ok
  have h := step 4 12 0 35 h c3_ok
  have h := step 4 16 0 74 h c4_ok
  have h := step 4 20 0 100 h c5_ok
  have h := step 4 24 0 127 h c6_ok
  have h := step 4 28 0 187 h c7_ok
  have h := step 4 32 0 247 h c8_ok
  have h := step 4 36 0 357 h c9_ok
  have h := step 4 40 0 859 h c10_ok
  have h := step 1 44 1 585 h c11_ok
  have h := step 3 45 2 921 h c12_ok
  have h := step 4 48 4 22 h c13_ok
  have h := step 4 52 4 706 h c14_ok
  have h := step 4 56 5 784 h c15_ok
  have h := step 2 60 6 118 h c16_ok
  have h := step 1 62 7 453 h c17_ok
  have h := step 4 63 8 628 h c18_ok
  have h := step 4 67 9 602 h c19_ok
  have h := step 2 71 10 195 h c20_ok
  have h := step 2 73 11 453 h c21_ok
  have h := step 3 75 12 618 h c22_ok
  have h := step 4 78 15 539 h c23_ok
  have h := step 1 82 16 274 h c24_ok
  have h := step 2 83 17 644 h c25_ok
  have h := step 2 85 18 1019 h c26_ok
  have h := step 4 87 20 436 h c27_ok
  have h := step 1 91 21 46 h c28_ok
  have h := step 2 92 22 1016 h c29_ok
  have h := step 3 94 23 1007 h c30_ok
  have h := step 4 97 25 305 h c31_ok
  have h := step 1 101 26 342 h c32_ok
  have h := step 4 102 27 784 h c33_ok
  have h := step 1 106 29 625 h c34_ok
  have h := step 3 107 30 652 h c35_ok
  have h := step 3 110 32 190 h c36_ok
  have h := step 2 113 34 309 h c37_ok
  have h := step 2 115 36 587 h c38_ok
  have h := step 1 117 38 129 h c39_ok
  have h := step 2 118 39 114 h c40_ok
  have h := step 4 120 40 133 h c41_ok
  have h := step 3 124 40 947 h c42_ok
  have h := step 3 127 42 484 h c43_ok
  have h := step 3 130 43 702 h c44_ok
  have h := step 2 133 44 793 h c45_ok
  have h := step 2 135 45 779 h c46_ok
  have h := step 4 137 46 783 h c47_ok
  have h := step 4 141 46 864 h c48_ok
  have h := step 4 145 46 944 h c49_ok
  have h := step 4 149 47 43 h c50_ok
  have h := step 4 153 47 99 h c51_ok
  have h := step 4 157 47 146 h c52_ok
  have h := step 4 161 47 207 h c53_ok
  have h := step 4 165 47 257 h c54_ok
  have h := step 4 169 47 329 h c55_ok
  have h := step 4 173 47 390 h c56_ok
  have h := step 4 177 47 475 h c57_ok
  have h := step 4 181 47 528 h c58_ok
  have h := step 4 185 47 578 h c59_ok
  have h := step 4 189 47 614 h c60_ok
  have h := step 4 193 47 635 h c61_ok
  have h := step 4 197 47 682 h c62_ok
  have h := step 4 201 47 755 h c63_ok
  have h := step 4 205 47 859 h c64_ok
  have h := step 4 209 47 879 h c65_ok
  have h := step 4 213 47 924 h c66_ok
  have h := step 4 217 47 996 h c67_ok
  have h := step 4 221 48 17 h c68_ok
  have h := step 4 225 48 60 h c69_ok
  have h := step 4 229 48 134 h c70_ok
  have h := step 4 233 48 233 h c71_ok
  have h := step 4 237 48 253 h c72_ok
  have h := step 4 241 48 305 h c73_ok
  have h := step 4 245 48 394 h c74_ok
  have h := step 4 249 48 510 h c75_ok
  have h := step 4 253 48 554 h c76_ok
  have h := step 4 257 48 598 h c77_ok
  have h := step 4 261 48 698 h c78_ok
  have h := step 4 265 48 800 h c79_ok
  have h := step 4 269 48 860 h c80_ok
  have h := step 4 273 48 936 h c81_ok
  have h := step 4 277 48 982 h c82_ok
  have h := step 4 281 49 2 h c83_ok
  have h := step 4 285 49 46 h c84_ok
  have h := step 4 289 49 90 h c85_ok
  have h := step 4 293 49 134 h c86_ok
  have h := step 4 297 49 178 h c87_ok
  have h := step 4 301 49 222 h c88_ok
  have h := step 4 305 49 322 h c89_ok
  have h := step 4 309 49 422 h c90_ok
  have h := step 2 313 51 556 h c91_ok
  have h := step 4 315 52 728 h c92_ok
  have h := step 4 319 54 415 h c93_ok
  have h := step 3 323 55 883 h c94_ok
  have h := step 4 326 56 875 h c95_ok
  have h := step 4 330 57 593 h c96_ok
  have h := step 1 334 58 160 h c97_ok
  have h := step 3 335 59 906 h c98_ok
  have h := step 3 338 61 996 h c99_ok
  have h := step 4 341 63 114 h c100_ok
  have h := step 4 345 63 696 h c101_ok
  have h := step 4 349 63 820 h c102_ok
  have h := step 1 353 64 586 h c103_ok
  have h := step 2 354 66 277 h c104_ok
  have h := step 4 356 67 311 h c105_ok
  have h := step 4 360 68 214 h c106_ok
  have h := step 4 364 68 579 h c107_ok
  have hlast := h 367 (by omega)
  have hzero : multiLits.get 9 367 = 0 := by decide +kernel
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

end OMA.E107S112B9FFT

open OMA.E107S112B9FFT in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H2_R1_H4_R1.H1 := by
  intro g hp hno5 hno6 hj44 hj53 hc hy0 hy1 hy2 hy3 hy4 hy5 hy6
  exact core_false hp hno5 hno6 hj44 hj53 ⟨hc 1 (by decide) (by decide), hc 2 (by decide) (by decide), hc 3 (by decide) (by decide), hc 4 (by decide) (by decide), hc 5 (by decide) (by decide), hc 6 (by decide) (by decide), hc 7 (by decide) (by decide), hc 8 (by decide) (by decide), hc 9 (by decide) (by decide), hc 10 (by decide) (by decide), hc 11 (by decide) (by decide), hc 12 (by decide) (by decide), hc 13 (by decide) (by decide), hc 14 (by decide) (by decide), hy0, hy1, hy2, hy3, hy4, hy5, hy6⟩
