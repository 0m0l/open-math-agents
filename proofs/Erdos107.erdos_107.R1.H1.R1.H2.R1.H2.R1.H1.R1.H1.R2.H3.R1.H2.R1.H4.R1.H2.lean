import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H2_R1_H4_R1
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R2.H3.R1.H2.R1.H4.R1.H2.
The checker and its soundness lemmas are adapted from the merged proof of the sibling step
R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R2.H1 in lefttosolve2/open-math-agents.
The certificate data were regenerated for this step from a CaDiCaL LRAT proof.
-/

namespace OMA.E107S112B9FFF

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
  g 0 1 15 = false ∧ g 0 2 15 = false ∧ g 0 3 15 = false ∧ g 0 4 15 = false ∧ g 0 5 15 = false ∧ g 0 6 15 = false ∧ g 0 7 15 = false ∧ g 0 8 15 = false ∧ g 0 9 15 = false ∧ g 0 10 15 = false ∧ g 0 11 15 = false ∧ g 0 12 15 = false ∧ g 0 13 15 = false ∧ g 0 14 15 = false ∧ g 5 6 7 = true ∧ g 6 7 8 = false ∧ g 7 8 9 = false ∧ g 8 9 10 = true ∧ g 5 6 9 = false ∧ g 6 9 10 = false ∧ g 3 4 5 = false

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
private def origPacked : T8 := (n (n (l 0x52da9e013569a04eb37a4b578a004973805acde15af37801abcd055a6ba1952480056bbc5abdef15b37be16523400497bc01adef055a6b6065124016b7bc5abcdea7aaf369facde8a54d214b59780057378015ade819448d4b697815af7bc015def52d69e29fabde 0x1737be5fa9de49d58d13b6948004977d29364800977bc12acde0495a680125cd004abbe4c579a0056f794c5a7816b37bc02adef055a6ac01239a004d6bc015bcd869491813adef055a6bd8d9abc006b37812369a04ab7bc0125af004eb78015cef531a9e00125ae 0x8ed52280abcde53165e14c6a7b86e95a58e9acd829449919462781944d25da9bc02af7be1953480056af219523853165ed3b5a78055ab780125de00ab37805bdef8ed52252936474a518e00acdef868d5a54c5a7b8a54de0015acd5316a2c1569ac8a94d180125bc 0x9355e294c697b4ed65e002359a5b6722d4d697b8ad51e801235f0048d6835adef004eaf11946378f15e6a4e569dabf6f3a4c578b4144c913b69789b69e2d4d697c06af3780125be096b7bc05bcde63e6b798e9abd93d6b7a4d578b92d5e692b693852d69a61a2569 0x95a6823459a9b29e2d4d5a788e551e012abcd8284964156aef8b15e6a2ca56b00496b25feacd8b15269afbecd15a6b353b5a4882848d415acde87295a52b594700496b40123af4ad691c01235e8294519293748531a5e16d9b8cabf2f7aafebcd6bf36f9294738 0xaaf341235ae86948d96e9d8c9b69ef01acdef08d77bc01235d46499220b51268b151ea0c51268ee95a25fbade4ed65224d578c6bf3af64d579a0055a69175623531aa2c12469a8a551e26da78c8f6962e0a2135004ab362ca469464d89c013aef97aa7354d597b 0xeb37a0a51368f695ae3ea59d4ed1a294e9a8d52e69e25facde53169a65ea9bd5f66a329fabce4ed651d3b5a4704d1a681abdef00496f5192748829448e0a512482e8495294637004d6fd6e9b8d8f1526a3d549a4f1a5223b549a86948d14d6a8c531a62e5eabcd 0x97eaf797c9a8b15a6f363ca59b4a158de0a1245055ab366ea7bd0048da80125ab0d6b37a3ca5688b691a52b69480ab37bc125cde6bef37a5ca68b53565e22b548a8b55269afbdce8ed5e2a4c578a8f15e2a3ca57853565f14d5a8b41448d23ba678004ab79192637) (l 0x5316de22d549b4b1a4e21b52464f169ed3d5a488f2962c023ade86e95a13d697c048d16a6ea7cd08d1e2423469a464991e2da568004aaf001235c8b291ad193728004d7be2b534697f6b3a06523482d45197d9a8b5366a322c549b8b14e6a5ecabd97ea7394c6b78 0x5356a325da68b5f26e2a5edabc4eda9e13c5a478faa734023aef4e1591d6d8c7b535662c1569bc535aa2d6c9b788ae95e23da67c8a951e51924378ad526825acde004d77a3ba46997f2b7a0a51495f6722a3c548b8f1526d3c6a484eda9224c579b97aa6f18eabcd 0x4648d211826478f151e80126ab421584a0a31254248c5c25cdef46498e035cdef08eb37a3ca4698f15a6c0135ab00eb7bc0135be9315a6e3d549b8f151e61ba23500d77bc0235de53269e21a5346531662d1856248ed51e96e9c8d4b169225ebacd166f378015bef 0x16737bd4d698b5f6f22a1c529a5fa7236afbcde056f37a1b52495326de98e9dbc15ab7be5ed69a4f169213d5a784f16a2e3ca47b4a1591e2934785b671e21ba25904eaf354d5a7b056b7bd4d6a7b4f1a52c15abcd048d2262ca58b055a77a1ba23900496fd192738 0x4f1a5ee2ba4694f5a530159bcd535a9f13946784eda51e0914788a4d5e22d539b8ae95a056bcef0048d6d4d69780aaf37a2d539a424904e2c546b004973e2c546a4eda91e3d569b535a6323da59c016af364f56de016af797e9a8d8f152297e9d8c8f552294d6c8b 0x87148d97eacbd87152693c6a788b68da61ba26953569f23d578a8b1522a1b549a6bf7af11756244ed59e10912379355ef219547815a6b7a1a546908d16262da56c4f169e22ca5688f695e23ca57b008da696dbc788b695ac123ade41d58914d6a78539aa360a1569 0x5b66de22ba47882451620ba1294ad69e23d54798b151ed2b6a4782884a52c5a478e951e57f9ade464d91e3d5abc8ed51aa3ca56b5bef73a3da56c831451a4d569c53169a24e5acd86e891a4e56bd9356af109132486548d14d5c78531adea1b53468f55e697d9b8a 0x46d591d4c9a7b461591d3c594b46d691d2b6a3863eaf7a1b529a97b5af23b579a15a6af456abcd4f1a91c569abc4f1a92e3da68c5b671ed0716238f695a22a356987295ae1ca5685ba35ed6d8b7c8ee91e22ca45b872966e3ba5784f5a52c1569bd82459e16d9b7c) (l 0x4b1a5223c546b004daae1da235004eb363d546b8f691ed8facde63eb73a4d59bc93d5b381246ae461189e5feabc93d5aba3d548b8f55e324e579d535b1e14d6c9a53669f14d5a694f5a5ec1235af8714e680235cd5366a2d4e9b8d5f6722eafecde00eaf365da6bc 0x4a4d5192b594882449201569cd4ad64dc03569a0566f7a3ca67b8b295e21ca2398b55e6a2d569c46098de3f5ade8f551aa2b54794b169e11726348fea7791926344ed1e2a5febcd4ad69222c54798328495092314009737a2c5346004926a3e5acd5befb353b5a69 0x53a72361a53494f1a9ed3c597b87151e4235cde63ab2f62b54890491aac025aef86949256e9d8b9769a321c547a04de6b63c578b42448d0015bdf86d48da5db69a86948e62ca59b81448d0159cde0496bbe1da56887696712856348ae8d210756348ae95a53d5a7b 0xeaf3796ebc8d97ea6f91b49278f551ed1b6927464d09c0146ab4b1a52d6fcdbe8f691a56e9dbc004d6ba3ea56d53976311947389395b364e59bd97b26f52c693b4ed29e23b54794f11a2a1b53794ed1a693c6b48424508d4e5a8d52d69a14d6c8a86e8da54d9a78 0x41d588e3a54698b6962e3d547a04977bc025ade8b551ed1924388b696722da38b08eb7be3f56de4b5b1e22c578a4ada51d0735128b25a2e2da4788ad4daa3e56cd8f95ef62a53498ad4d262b546a0048e262c569b0966f797facde8f151a93c5a698f2922c35bcde 0x8ae8da60ba159048d6b40159ad8754a6e1b547a4f1ad28678bcd4f5ade21d529a4248d1d3c9a8b41c548e1ca4688729a2d8e9abc83289661ba2388f29a2d6ecd7805677be1da569049677a1da58b4a0d95c12359a87689661da59b8b2926d4d6b7c8f695ee3da59b 0x8754e6d6ebd8c4ed1a253d9a4b4ee69217dac8b82d48da3d548c8714e6d4c9b78535ae280234898728da50913478714d240235ce53a6a314e9d8c4244c9e1d539a86d4d241346ad87149261c524653669ed3d698b87149aa5ec7bd87289a41235ef8ad4e251b5947 0x5bf3af63ca46b8fa96711936280d677bc0146ae461589e3e547d4f269e23da9bc97e9b380135cd0d6af363d569c4f5a9225fa6de4f5a5214d6b8c8fa91b5283647460d91d4e6d8c9355af24d569b9355e6e5fe6cd63ebb364e56ad5fa762d3d469a93d5af459bdef) (l 0x48eb51923478ad5e693c5a4b41c944d2c397882944a61923488b29a2d2c598b4ace5e17eabcd4b1a91d2c369a8b951f63c547b4ace51d7e9abd97b2b3425bcde8b14e6e0951288fa9af60a21254b5a91d2d6c488b14da92d6c47424d04a4f5cde539ae363ea59b 0x86e99e21ca3ab4f165e13c598b4f159ed8f9abe8768e3012459a872962e0912584ad58dd4c5a6b8b295ee2ba3458b295a60912384f56a2e0a14598284d660a13698b291ee2ba3478e591e13c9b470491ab13d497c8b552722d547c8b55a6c0129de8f291e12b3a78 0x8714a6e1c549b87151ae3c579b4f1ade17e9acd4ad1ce97ebd9a4b5a4f25da69c97a9a740159ab875526e1b526a535ade21b54795f66e326db78c972da693c9b4a08d17364d57890d177bc569def048d77a5ed6ac8728a2d8f9ace04916256e8d7c4204d153c8b67 0x8f95a756fdebc45cd8924f56cd0051ab118463746d589d1b49374b5a4ed194638465188e3c54894f26d213c469a4f669211b5a3746d64dd1b56378714de97eac8d008d6f94e5d7886d4e693d9a7b536722918563404d26ad4d9b8c53a6e314d9b7c5326a2e2b538a 0x4b16d223e546d53671ee2c5349539b2363e56bd0049224259cde5ba72f52d5a474b5711d2b469a4b569212d5c484f5b11e2d54794ad1a2a2c534b0eb37bd4c5a9b97e9afa6eabcd93d67793d6a474ad59223da6bc531a1ee3da46c868c91a3d54690eaf7bd3d9b56 0x82d44da2e579d4b5ad1e2c579b4b5a9e12d5a788ad5e292b9a478fd5ab92b59784ed59222ea6bd46c991c123aef8ba95b50835128b95a74359cde004a735085613814848e0ca1294f51e2d7fdeab5ff3ab52c397b0049ab0359bde4b0ee6a0b51238f96f364e58cd 0x8ae8de14d598c87695ad6ebd7808d5a694b56784a519e20a1239048d1a90923788b695e22ca48b8b695ed3c9b574b5a52e3d547c87549241235cf0d2b37856bcdf096af362e549d97f5af17fadce8b551e8012abd4b5ade22b539a539aa322da46c8f552712b5946 0x4f66930678bde9b6de281235bd9771a681235cd86e91a13d9c5787295ee1da238420588d08152387289616e8c7d8f691f13c8b5787291ee1ca23883288d53d9c4705737be1ca23b8a8d1a52b3a4787695b16ecd7b8768e721da3ac4ad591d2835478b28eae1ca259) (l 0x4f565ee1da29b4b1ace21da26b04dab781236ab4f569f01345de048d1761da28b97a9a340159af00566b25da69a19e26f17ead8c9759a692c9b388694da4015cdf04d17362b638997b5a726ed78c4b1a8e10914379315e242345bd86949a54d5b7c86951e65eb6ad 0x86d4da93c9b788714da80235ac5356de21b546a46158dd3d497b008d2698d9cab8f55ef00236ad8714d181349bc53a762d3c9a7b53a6a2c1349ac53aae354d9b7886e8d26aedbcd86d4d292b9a384b66ce14d5c7b048d73a1c547b0056f3a5ea6bd97b2f352d6938 0x93d5af17ebd8a535ae70126def87689a42abdef4f26dea1c527b9395af00146bc9395ef53d468a93d5afa4e5bcd86d48d20ba1465396a6d19462852d69e423abcd86949e53d6c784f5b2693c9a4b4acdd2a1c53794f1adea3d578b008d6f40235bc04de6b20b5239 0x97e9b363ca4688fa9a34059def4f16d180135ad4b1a5ee0b513a004d22401349a4ee691d3d5a475feaf793d6a7882944e51b3a4746cd91e0ba1354b1a9216fcd8ea7eaf365fa9cd4b1592e5fa9bd004d6f519364897ee7793d5948864c9212d694c464d5196fde8c 0x5faf2b57ebc9d5febb362e547c46da4dc059bde41c94522e548c4b16a2d4d9b7a8b951b52b367897f9af52b49374b16d1a2ea46b092b378246aef8ba96716fbcde4b5a9202479ac004d6f23f5cde831448e2d53499beaf793b5a4900d6bbe2ca4788fa91ae0ba239 0x8d6b352b368a464d8912d3a7b4b4e5e13b47898b95ef42346ac46ca4dd6fce8d8faa6f52c6a784b165e16fde8b08d1aba3e59cd97fa7353c6a8b46098d12c59488f691e22ca38b4b0e55a2ea59d464951a2ea56c4ad1a252c469a4f1ad1c035cde4ed1e68247bde 0x8244de22da3ac82455e12b46388ae8d1a2da59b8ee95a41469de87289218f9acd4ad64e14d8c7b8b28d1e3da67b8b691f12d9a4b4ad1e291d59250091aac0135ac8b54d661a32354f125e83479ad4f269225ed9bc8b55e2e2d548a93562f22d548b4ad25e02568bd 0x57f79a55ecd8b86e88de1ca48b82845a41468bc4b62d1d0812458b255ee1da29c8e551a23da4688e559e12c385786a55a61ca34b8f299e10823454f26d9d3d5c474acd9621da37887299ee3c947b8768dec139bde8f6562c0239de8768e2e1ba3688a54da0123789) (l 0x19e2b360a115997b1a6e6ed78b97b5eae5dc69b97b5eb12c9a3896d9a6a5db69c87549a92b5a3887552721d5246535ade92c493a86d4dea4b57890d16f34569abf15a6f7a4d678c08d16f92d9a3c4b558f12b6a488755e6e3b5789048d6f93d6a7c4b268ec0346ad 0x9bea37a5da69b048da2619534604d16be1954684b1a0ee1da268048d1723c5789048d6241469ad9355a6812345e8b68da00159de00566b80159cd8754970569ace4b11cea2d54895fb3668126bcd9b2de2a1d525b5b2ade21d547a15a6b7d6ead789b69e7067abcd 0x86e88d8015adf87148e53d5c8b57f7a2e2c63790056f3e1ca4699729e2d2d9a3816f37bc1479ab5faae34abcdef00566f13d6a8c87289a0125bcd96e9a681269ad576adf01345ae04d16ae2a536904da6b41369ab9b65e324b569a048d16c015abd048dab53d9b78 0x8714d2d2b347804d1aae1d549a9355e71091427535ae6a3b679a9359e2c1346de47165214e5a8c5396a74146ade410488c0236ac4f5b1ed2c374b63ab6f14dab8c04d26b61da3698714d280235ad8728d254d9b8a5366af01349bd0496f781479ac4ee69e01235bc 0x46d18dd3c4a8b8728a6d2b4a384b668ed18462346d689c146def5b6b26e3d579b8754dea3d64798f69e301369bd46d69e21d536a008daac146cde87149e53d9b4a87151a8146bde8f191e4136cde04ef3793c6978008d6ad7e9b8d4f56d321a53794f16d221b578a 0x4b159212b3648004d77e1da2464f56d200159df8f6922d18362482e84e52c8b474b22d1a3ba468424491e3e549d4b525f12d467c4b559323b9568535b1e60c5246872891a4f57de9765a300259cd87549ed2c9b3a4b120ec0246ad8758de4016def0051af64da69c 0x4f15a2e0a1135976aaf13d59474f529ee3da4794f565e00146cd46ce89d1b46274f129e20a51344f529e00139de420d49012349a8e991e63e56ad8f551b12d697c4f56d1d3c7b48008d6fd2d478c8f95e752c6a4b0d2b7be3da69b46d649c356bcd8f69a712c6b48 0x41c904d2c3a784b0ea6e2e5acd82949198e9cad4acd91d2c4a784b129ed2b4a784b0e51e2ea59b82885262ea4698ba91b11825344b5711a2ca46897ea6f13b46788b28da53d6b478314d1a0c512483148d92d3c9a4f165213c596883285191c3a484b519ee1ca235) (l 0x4b1ad1d2c5b474b0da6e3e547c004d7391b47794f51e2a2ca39b82948d9073514091e77a3e59bd8b951e94c6a795fe6b360b534682d491a5edbcd4ad692401246a8294d191b347853af2293c9a478b28d1a095148420d4514e9c8b8b18d240126ce53a722a2c548b 0x4acda252b36795fa722a2e54794b5ad200126bc4ae69213d6c4853671e22c578b4acda6a3f56ce051e6b92c597b0049ab93d564b0d5a2f23c958b00e73be0931284b0ea2d082513095a2f12d9c564ed591d3d8b47051a6f014acde8fea7392c398b8faa6f12b3956 0x8b691ee2d578a4ada9e25fdabc08db7be2d548c4f22d193c8b474b529e52d4a7b4b56d222da3468b691ae2ba3684f1592d2d4a784b66d593d5a694b4e5ed2d3a784b56a2d2d3a9b8fea6f57e9b8c004dab93b5a794648d1a3fa9be8fa95ac23abcf46c9ce51b2749 0x464d4993c4a7b0491af119342897f2af52d487a97f26f52d697b97f6f3a2d57bc4f11e297ecdab4b11a2a2b537808d67797fdeac8a94de4129bcd4f519f22ea46d8b55e722d536a5faf6702479cd97f5b7a2d578c5fe6b397e9abc5fab6f22d59bc46c98de2da6bc 0x8244d2228534687691ee2ba3578284d261ca24782c4918156bde82851a52b395704e6f360a124642c69e01569df4fe695a0a134686e891d3d7b4c8b28d213d9c5b0d15a693b46790d1e6b12d7b4a4b51e292d694846cdca52c478a5fa76f22d64794b2692d1d5624 0x86e8d662a34594b1611e3da58c04d9e250913788b28dad2b48364288da401bdef4311c6d0c371b4315aad2c395b8728dee1ca36b87299e12c385b8ee55e21da36c4b0d9626e978c8fa95a52835574ad60dd3d4c7b5396b361ca23487691e22ca34b00d16680259de 0x8755e693d6a8b048e6b61ca57887695ee1b95780066f7a1da5784fa356c02358986e89610912164244c590a23164248c590816574f5662e1da68c8728e2d2b38574f6315d3dbc574b0e11e3da57c048e77a2934584ee699d0a231942c8d153d8c674f6f19d2c5937 0x87691a40345ad8654d601469cd4b22cdd2d683c86e89a21d547c4ada4e92b563a4b168e20a1358051e6b55ecdab9b6de724d679b8ad926a2b6379049af781246bd92d9e281246de049ab793d6b8a86d48e4235bcd8f59e301236de00d177a0954788f562f13f698b) (l 0x516f00145af00516b80145ad00516b001459a0051624013789004da6801359a004d17c01345d004d16c01345a0049a6801259a004917c01245e004917401245c004916c01245a0048d1401abde9769e2c1369ae4b564f13c5b4a048dabd3d597c00566f52c493b 0x15a6ac045def0116f340359af00d66b40359ac00d66ac03478900d1a680259af00966b80259ad00966b00259ab0091e2402469a008de2402345f008d17802345d008d17002345b008d1680147890051a680145ef00517780145ce00517340145bf00516f80145bd 0x4da6bc1369ac04d1e241345df04d17381345bc04d16b41345ac049a6bc1269ae049a6b01269ab04966b41259ac04966ac12478904917781245be04916f41245af04916b812345f015abbc056ade015a7780569cd015a6f40569bc015a6bc0569ae015a6b40569ac 0x95a7342569bd095a6f02569af095a6b82569ad095a6b02569ab091a6bc2469ae091a6b42469ac091a6ac2369af08da6b82369ac08da6ac23678908d17bc2345df08d17782345ce08d16fc2345bc08d16bc2345ad08d16b02345ab051a6bc1469ae051a6b01469ab 0x15a737c569cde15a6fbc569bdf15a6f3c569bce15a6bbc569acf15a6af8356aef0d5ab783569de0d5a7343569bd0d5a6f03569af0d5a6b83569ad0d5a6b03569ab0d1a6bc3469ae0d1a6b43469ac0d1a6ac345cde0d16bbc3459ac0d166ac256aef095ab782569de 0x464d1e119267846495e11924784648de118234545d58d107561441d584d0756124148c51051314414485068acde19f37bc67bdef19ef37867adef19eb3bc67acde19eaf78678def19e3378678abd19e2af06789bd15eaf7857abcd15ab3bc56acde15aaf78569cef 0x81484d205112463e6af57dbc895bf79e16fbd785baf5f16ebc7d5baae696e9d7c5ba75ed6e9d785ba71f56dbc9a5b6b1e16dab7c5b6ade16d9b9a5b26e695dbc9a576b1a55cab695355a2d4d567c5315a2d4c567b4a4d9e12935784a4d1e1194678464d9e1193578 0x86909a61a3469868c9a61a3259868c9161a24698688da61a23688688d661a23458654de219536886549e21952688650de2193478864c9e219247886491a21923788648da20ba56982945a60a3569828c5660a256982891620a23698288d660a21598288516053124)) (n (l 0x8ea55a63a94698ea51663a64698b95a6a2da5698b68d162d57898b55a6a2d559a8b551722ca67b8b28d162c569a8ae99e22b57898ad5a6a2a95698a951a62a44698a591e22954688a54d5e2943788a50da22936788a4d5a229346887689161ca24586e89161a4469 0x97b5a6e5ec7ad97b1ab65ec69d97b1a6a5eb79d97ada765eb69a97a9ab65ea69c97a9a6e5ea69a9771aae5d969a9729a6e5ca69a9719a6a5ba78993d5a6a4e569a9315a6a3fa56a8fd5a6a3e569a8f699e23da5698f55e263d569a8f551723ca5698f15a6a3b569a 0x9ba9e366dc79b9b71e6a6dc78b9b71e2a6dc7899b6de6a6db7899b69e6e6d978b9b2de6a6cb7899b29e6e6ca7899ae9e266b978a97f9eb65fe7ac97f9eae5fe6ad97f9a6a5fd7ae97f5aba5fd69c97f5a6a5fc6ae97f1a6a5fb6ae97eda6a5fa6ae97e9a6a5ed6ab 0x87289ad1c5a478f963352d683b4b62cdd4c596b04d1a260ca1595baade468bcdea3a6f340479bc4b158ec2378bc87551ee1da49b876896d4c5b894b1a4de5eaabc0096af26fa7de9bb5ef26ed79c9bb5e6e6ec79d9bb1e6a6ec78d9badf366eb79a9bade366ea79d 0x535b1e92b493a4ad18e94d9c7a535b26d3d6c7a4f5b26c1239bc4f66e281235ac9baa3341236ae9bf2b781246cf535b1ee1ca34587291e21dc23900737bd3e9d8b4f5b22c56acdf4f6b22e1c523a4f6722c126bcf4ada8de5dc7ab049b3bd2d6b38049abbd2b5638 0x5273bd3d498b05277be1da46887689214d5a9c5b6b1ee1ca2364f5a9ed3d5c7b4f5652e5c669b476b2694eac8d461588e1d534a53ab6301349af8768d261d53495396a2d5dac6a005673a1ca36853a72f54d9c8b46d68d11b593404d26b8125bce871496c126cde 0x82e88d93d6b7c8768dae1d546a53569ac679bde4f11a6d3c4679051af3a3c649b8714ded8d9bac4e919e468abcd008db381379bc8f192695fdeab45d58d63cb49a1a6f37a1ba3794f569313d594c4f16de14c6b8a53af2341346ac86e8d193d4a9b04daf7e4d679c 0x4f12e691c4a3782d45291c5b3746d1a691d9a374b4de312d7b3800d16f92d783c82889642345ae97b66f40259bd4b5e4f21d53799b25e2c146cdf87551b21c536b051af3e1d546b051af360b52498754ded2b37494204c921b538996e5a68136def8f6926d1b5a36) (l 0x86889180345bf00516ad2c9b3782e85151b4a234f5a6313d69bc4f52a313947784f52a2d1847234b5ece94dbc7a4f671e92d9b3a82548e14c59684b4e1ed7ebc8d4ade4e12b4738531aaac0345bc9395e280345ef08de26c0259bc86949660a52599315a2c0146de 0x4f11a2e0c515b63ef3780145cf0091ab11c5a3747528de0c514a536b1e11c593747158dd2c6a3b4b11ced6e9c8b93d67394d5a684b1ece8126bdf8b54e30025bdf4a9e4e22d679b4b1e4e92c483a005177e5fdbde9359e6a2d53bc19e27351b6a274b1e4e12c7b38 0x46ce51d3d5b7846d689a2cb5788768af12c46788f655b23d956b87688e63c946b8f251e01239cd04916ad1b3a7887691b21a225946d69201246af876922e9fdbce828c9665d968b46ce9221a3468864d5a12d9a4c831496e1d526c8b18e2e4d56ac46918de6ed7ab 0x4f125ed3d49784f6ad213d4968162f7bd1947280051ab61c93ab4b1e2ae1a624986589e00235ef005ab791c56244b26d21283767004eaf52c794845cd48e3e579c4b5e5301245cd57b35e117342357f79e1173524576ade23c568b8f55a325ed68c4b1e12d2c684b 0x8eb341239af008e6b80139ac8f651e109122386d49293cab484ad19e13c5b68864d1a13c9b560d1abbc36acde8fa91b03479ab97e9f793d4a794f5a51e5d9abc82548d15dab6c4f159e25fd9de97eaf3a0a316953565ae4daabc42849151c46788f655a14d5968 0x4f631ed1c493809273793c698b8288d222c54698b951b16f9ebd4ada15a4ca78b00491a60ca1474b531e66facde9325e2a0c51494b5b1253b49784f1651e0c51398b14dae2b537a4b532693d4c9a83144d00149ac53a76f40146af4b164d108561483295a60ca239 0x531ae6a2b534a53aae314e5b8d4b12a6e5ed6ad8b192698e9bbd63a72f609214842094518c9aab63af2b66ea8bd8b952293d468b8b151e00359bc576f1a53d9b7a8ae4d20249bde091a6f10713344b128e20951384b12a2c035abc9329a6e5fabcd46cd9a22ba468 0x832848e5ea6cd4b571a005bcef5316de66ea79c4b11a6d2b37894249060678ade46d1e292b379a0d1e7791b47894f51e6d1b47399bb1ef40169ac8f29a6d07231497b1e760a5239005a6b82479ae5fa72f60b512453d79e20b512982d566845bcde82885192c6b49) (l 0x471651c236bde468d08e2e578c8b95e292c6a394f6712d2d5c7801673791925488b28de25fe69b8b951aa0a112501673bc045aef0d6b37e2ea9cd4608d192d9c680049e260ca59b421591c3568de4f66d1d085634464911a3fa6cd4b0da2e3fa9bc4b4f15a3facde 0x8faaf362eabcd82e848e2ea39b4f5ed2a2c537b8f95af11b3689004db397e9c8b4b5b1e52d3c794b5b26a0c512963a6ab51b279a97f9ef63f56bc8b966f52c5a694b0e9ed2c5a7b4b1a51d2c5947470a51e2e59cd051ef7a0a5569051abbe2ca37b8b299e11c2a47 0x496252d3a8b4b5662c3568bd4f5aa711724234ace91a6da8bc9bea3362da68c8fea7356ecd8b53159e00123ab095ab352d398b4b1ade92c6b784b0ede43459ae4ad68de5fbacd08d26ad2b5a7908dabbd2b5a364b16de12b5a468fd5afa0ba1364b26d592c3b56 0x4f66d5e0c212941c544a1ba578015ab356fbd8c8f6aaf23f56bd4ace9e52d367b4b4da692a36798f55ab12d3a694b4e9e60951239ba6af00569ef016af3e3f59de4b569ee3d957b00e77bd0736129725e2c023ace4b565e12d3b9a8fd6f7a5da78c5b66ef12b5668 0x8b696320ba568015b7bc059bcf82e91a0056cef81484916dab9c82949262daabc572ade12d4a8b8754d194e6d7c53975f20a134553559e14d5b8c4b56da22da68b8688d212d9b5809677be5c969b8a58de13c46788b655a13c467b4f121ed1c367b8b68db1085617 0x4b51a68247bcd004a6bc045ade4b569152d5b478baaaf12b4a378b68dee2da6780049abc0236af576ae723da49c4f159222ea6bc8f691ae3da5bc4ad59e22da3788b699f12d5b784f1e12e3d648963e6af10725348b551aa2a53784208d583468bd8648d613c5847 0x4f5a1322ea68d86891662ea3ad42490e13d478c4f51e722e56ad97f5ab52a46794ada9253d9a7c8b651ec2478bd8ae55a22d968c8b54df22d546b0166f362ea49d5bf7af42349ae8688d262d5abc0d1e6be5ed79c0049ab4247aef00526b52946344f11e2d3c479b 0x8b55e6d0824134f11e6a2b53795ff36b93c7b4a8b54dee2c57ab8b54de52d369b9bb5e2a3d56bc8fd5b352c368a8b14de13c49785fb36262b64790049af53d794c8b95e365fe69d4f5e130125ade8ae59e0259bcd82891a53d564c8f659f22d956b8b65a2c3478cd) (l 0x48d6ad194723004dab60c5136008d73c1235df012b37a0a45694b51a2e5d969b8f952312d6978460d4920531348e911a51834278f952299fcebd868c9203469bc049a6f25fa8de4f571194d5c8b4f56d193d5c48864c9a20ca1394f671595d9c6804966bd2d469b 0x8ed1e6a4e58bd4f5ad252c498a4b5e6293c6b4993662f01249de8b5516d3d6b4800916b80245ac0091ab93b5a4682e8d254e5c784f129e41259bc4ada5e28f9cde93d5e254e5d8b4b125ea5fcbde97b22b52b497a4ade6292a467804917be152234048dab00136ac 0x86d49e52c7b4a4b26d2a5fdabe97b5ef17ebdac9b6deb01236bd4b269223d54894b11e2e1d52798755a693d5c7883284d41245df0491ab40136bd47524960ba1494b9a734025bcd00d6f340359de9771e261a53598f952340134de4b921765c969a414488d3c4b79 0x97b1af65fc7ad5f6f2692d9b4a4f1ae68125cef5fa6a2e5fc6be8ed91e41236be4f16d1c01abdf8f951e83479ae46ce49d1c6a354eda9e4036bef08d6f3d3d5a4b87149a53d5c4b8fa9b352c36574b5592e3ea56c0d5af7a3e578a43168952c479a8f951e65fecde 0x4f531e61c52344f11a253d4b7993d6f7a6eb79d4ad1e697dac8a4b51e2d2b378a 0 0 0) z z z z) z z z z z z)

open T8 in
private def pktPacked : T8 := (n (l 0x3469156a48bc6bcd2348478b6abd3479235b2347014778bd013a0234256735678cde6abc89ad235d68bc8acd1235235c89cd125979ab1479246912342378469b2478015a23595abc89ab78cd5ade89bc156969bc89bd02351279acef5acd89acabde8bcd7bcd89debcde013578bc6acdadef012534780134abcd01230124acde 0x378925bc347c34679abc139a134748cd5abd15ad69ad789b012a256d235e127869cd478c13795bde025a69ab1abc459b2acd234668cd79cd69de5bcd8ade369b378b135a237959cd15ac126879ac378c68bd456823573acd35699bcd12671247247969bd15ab56de2abc0146124679ad5cde125a9bde235a79de68de79bd347b 0x239a35681acd34592356259a58bc469a569b2345abef14682367346a13591346126a124a59bd56be46ab15bc15bd4789abdf358b3578678b359a0567236a23aebcdf247b234b23ad123a478d46ac48bd78ab9acd014a15cd5ace8abc4bcd78de38bc1568023a45783abc0347269d236925685aef14699abd56bc59bc56cd8abd 0x78ac8cdf239b5cef9ade1236246a23ab568b234a259c23689cde246868be89ce347a4abc247c8bcf01377acd48ad46ad78ad56ce69ac569c56bd0127348b67bc23583678019a34570236136903672457acdf8adf35ad79ae1478124936ad4acd13673468237b8bde269babce59de469c89be469d234949ab378a369a159a56ac 0x59ce279a1378346c129a49bd278b58cd278c12579def2abd789c126946bc48ac136a49ad359c379a69ae68ab67bd56ae56ad56ab468925692467245d0569457c569d0149147a059a89ae6ade0237348c378d0157568d013939ad023901291356036b1abd13682459134802450467bdef9bdf24584567246d278a89cf3abd468c 0x356a345f345d345c345b345a34562678256a245c245b245a15671467145a1245056a0145369c368d015959ad017a045a7abc12581458145778be34582389016901360126358d159c069b01ab016b013b0246056f238a279d248d346b25ad268d5bdf79bc7ade1237278d246b25ac259b236c246c349a249a25ae12487bce249b 0x1239359b679c35ae579d035a248c134a034549cd146c169c169a126b156b5adf15af01af146a12ab159d234ccdef25bd016a46bd348d689b459d48ab57ab35bc137b136b5bce47be4bce349c49ac145c368c015c38bd38cd789e047a9bce89af69af67ab679b678c59af59ae59ac59ab56af567b468a46784589456a45693689 0x4abd9ace6bdeabcf45ad9abe26ad247d289c29cd25cd48de234d789a68ad0156458d5cdf278946cd36cd178c239d8acf35bd456b458c045624560568025c056c36bd7bcf39cd036967cd236b268c568c256c5def249c479b468b47bd239c39bd69be69ce1349029a348959be59ef) z z z z z z z)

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

private def initPktList : List Nat := [0x5679, 0x569a, 0x5789, 0x579a, 0x589a, 0x6789, 0x679a, 0x689a]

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
  bindOpt (addLit s (tri 3 4 5) false) fun s =>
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

open T8 in private def ml0 : T8 := (n (n (l 0xe0 0xee 0xde 0xec 0x136 0x128 0x11a 0x144) (l 0x126 0x134 0x47 0x22 0x24 0x26 0x65 0x6f) (l 0x182 0x1f0 0x274 0x415a0b65c6a3b 0x2088e0c623404a9e5a02d4c82d9 0x8259c04aba16a5a1c7b8c 0x410b2341689ed 0x10040820f4d02d971a2d42a2d0) (l 0x80204115417003061116040d529c358a78d02d9 0x2008104470060348610d29e41cb60b4192 0x20ad919ce35651a0 0x82318c985a144681c738d 0x661e4288d023a 0x2008104550f200c030212d9 0x415b0338afb8e 0x104030c45b064867014) (l 0x20822a8790060181096c192 0xe42081521cb64c680919c648f59a0 0x410cc3c80310e0b43096c993 0x2090e108b611cb8d 0x4100c4382c0840b43096c0ce 0x13fc1e401c53818 0x1056c9ed1a0e36219a0 0x413da341c7460) (l 0x20ad93da34230b8d 0x10208f200eb64c798b3247b468461 0x2085c71ce34d00a6 0x411e4b64c9b8f 0x4010208aa1e401c0a2d9 0x8330f23243081d8d1 0x41718340bfc60 0x802041154170032d914ae3821814) (l 0x10040822a8790065b2295c7043 0x2072104550f200c5316c80d 0x40102088e00c6496c2d2430868b4043 0x100631a6801a814 0x1041326b600a843 0x4010208f200c64d1d98b31ae3c2100c 0x2008104550f200c6496c38e 0x40101c8411543c80314c) (l 0x200c2941a814 0x4018d51a83260d4618a5 0x4028208f300cb64c9b8e 0x4010050411543cc032d9 0x1004014104470f300cb60c938e 0x4104032d83240841a814 0x80200a0822a879806 0x104111c01d6c9a814e0cc1a043)) (n (l 0x4014104c798b3242956999e8c2a69480c6 0x1004014104470f300e0516c98b324e38210c3 0x2041028e3a3005a 0x2008028208f300e0516c98f316649c70c2 0x104111c3cc039aa3260cdc7043 0x203d358680c98a5 0x10209ac30264c52042534a79c601e 0x408201cd01930a42cdc7460) (l 0x40102088e1e601cd51ac340604c98522fa2902db8e 0x10070f829dc723353486019843 0x801c0a05c46ee194f21a418820210a5 0x40102082a1e601c0a07c5b06482e38e 0x2082238038a7472e3cab043 0x81051cad05a48590d0421151805281e 0x8104038140f88e5c7a1608422a300a5 0x40820a8038140f86491cb8f42c10845460) (l 0x200eb60c998f42c6a819843 0x10208075b064d0b0a40a416c212ba 0x1004014058150aa 0x8209925b2e380a81a 0x100606ab4549052 0x82080635028dc70c62fe0d40dc60 0x2350681c70c606a06d062be 0x8030b53502951d014) (l 0x1004014104798061fa6496c38e 0x80204100c6496c2d24308590d014 0x4104c92d842c0542138d 0x104032d871e85863042026295c6460 0x8050411e6018c9b8e 0x8c9ad23546801aa3a 0x80200a0820a855806 0x4010208f300e29dc72d95a61b44b843) (l 0x80200a0823cc03814324e396c86d 0x34671cae8c8460 0x8208f300e0f453b8e5b2b4c19843 0x1020807012051c71a814a60421460 0x20080241eb8e4706a169b86534a783188f 0x20081040383d324e3cd42d9 0x100408201c53b8f42cb611c843 0x805815007324e3d0b2390851815e08e) (l 0x20080280b02a 0x20080280b006 0x81cb467f88596c3748c0638c4236 0x2008ff00383d71e85907461 0x401005016 0x10401843400a8a3 0x104000c0d4840c019c6496c814 0xbe2392fe461b9b80) (l 0x405c1080606ae38840c01186491cc614626e15e814 0x100a02e0840303571c420600c21182f867192 0x1c705b22c7ad6baa4 0xb82106ae382d809148458519eb2eab0230ad7 0x80b84400ce38840c019c64d6c814 0x80b90831a1f5698e90ae804d938b 0x40280bb8e210300611935b205429c60 0xe38510a53dab5c8c2a4) (l 0x80501771c420600c2326b640a8510fa3f6308a5 0xb82f2143316c87d8c28f55298b 0x5c17b8e1981f630a015ae6cd6038b 0x202ee382d07d8c215d0081144c6e55bb8d 0x171981683e857402dcd092c04ceadcdab80 0x405c3ec6146a5d4b723a718370ce8e9 0x80084030ce3268e55f809 0xe3887193472d74098a5)) (n (l 0x405cc9a398c26e03e85a0a215d55a26 0xb8cc326691ae87d0b415d66a675acdc911b80 0x1004014019c70f2 0x405c1080606a6496c814 0x101700c0d5c70f3324b640a8c1 0x20800181a81514b18168809 0x41000303571c6496c81502629461460 0x2ee39068c1) (l 0x38e0262949cad6 0x1004014019c7192 0x2f181488c1 0x17042024f5c605a2a4c84aaa 0x2e67e308c1 0x405c2200671c3ccc9814 0xe40b80606a64c0a809 0x202e0181a8f3326168e2ad98c0b25698c1) (l 0xc83306a3d4c9ad98c0b44cf8cf 0x2e0bc799930267156cc605a2b24848a733e7b4672aa 0x1f56ca388c0e28661b8 0x2401815 0xc8780f 0xcb480f 0xceb80f 0xd2d80f) (l 0xd7b80f 0xdd680f 0xc6181b 0xc6682f 0x1487813 0x14b4813 0x152d813 0x15d6813) (l 0x146281f 0x1467833 0x1451851 0xb00b 0x4780b 0x6380b 0x2d0f90f 0xa8c0590f) (l 0xcfc0590f 0x2dfa90f 0x2d19969 0xadc05969 0x2da9969 0x2e04969 0xb34059d7 0xda4059d7) (l 0xe0405a5b 0x2e28af7 0x1c00a 0x2c68839 0x2c52857 0x20016 0x20817 0x5cdc8c1) (l 0x5d138c1 0x5d558c1 0x5da38c1 0x5dfe8c1 0x1c87815 0x1cb4815 0x1ceb815 0x1d2d815)) (n (l 0x1d7b815 0x1dd6815 0x84038c5 0x1c67835 0x1c51853 0xc00d 0x1d00c 0x3441d80d) (l 0x29406859 0x21018 0x21819 0x64dc8c3 0x65138c3 0x65558c3 0x65a38c3 0x65fe8c3) (l 0x1e010 0x441e8d1 0x2940885b 0x2201c 0x2281d 0x74dc8c5 0x75138c5 0x75558c5) (l 0x75fe8c5 0xb6519969 0x1185c0a5b 0x5f03f 0xdc83f 0x11383f 0x15583f 0x1a383f) (l 0x1fe83f 0x6851d83f 0x6855f83f 0xb550783f 0xa4dc483f 0x8303f 0xa95c583f 0xd062d83f) (l 0x830bf 0x540490f 0x5404969 0x54049d7 0x5404a5b 0x5404af7 0x5404bad 0x840488d) (l 0x84048c5 0xd404897 0xd4048cf 0xd00f 0x4780f 0x6380f 0x3d9f90f 0x3dfa90f) (l 0x3d5b969 0x3da9969 0x3dc0a5b 0x1d00e 0x3c1d8d1 0x2942c80f 0x2101a 0x2181b)) (n (l 0x6cdc8c3 0x6d138c3 0x6d558c3 0xbcdc8cd 0xbd138cd 0xbd558cd 0xbda38cd 0xbdfe8cd) (l 0x73076 0x4cd890f 0x4d0f90f 0x4d5190f 0x4d9f90f 0x4dfa90f 0x4d19969 0x4db49d7) (l 0x4dc0a5b 0x4e1ba5b 0x1e012 0x4c1e8d1 0x2942d813 0x2201e 0x2281f 0xccdc8cf) (l 0xcd138cf 0xcd558cf 0xcdfe8cf 0x7407a 0x87908 0x2b838 0xe4689b9 0xe468a27) (l 0xe468aab 0xe468b47 0xe468bfd 0x75080 0x2f840 0x60041 0xdc841 0x113841) (l 0x155841 0x1a3841 0x1fe841 0x1051d9a1 0x1056aa0f 0x840c1 0x1550e4 0x10015) (l 0x47815 0x63815 0x54d890f 0x550f90f 0x555190f 0x55fa90f 0x5519969 0x555b969) (l 0x55a9969 0x5604969 0x55669d7 0x55b49d7 0x55c0a5b 0x561ba5b 0x5628af7 0x1e014)) (n (l 0x546883d 0x545285b 0x22020 0x22821 0x36835 0xd4dc8cf 0xd5138cf 0xd5a38cf) (l 0xd5fe8cf 0x7407c 0x638c2 0x8790a 0xb4964 0xeb9d2 0x12ba4e 0x12da56) (l 0x2c83a 0x35858 0xec689b9 0xec68a27 0xec68aab 0xec68b47 0xec68bfd 0x75082) (l 0x30842 0x35842 0x61043 0x66043 0xdc843 0x113843 0x155843 0x1a3843) (l 0x1fe843 0x10d1d9a1 0x10d5f9a1 0x10d6aa0f 0x10d49b89 0x85043 0xa95c5843 0x116da0843) (l 0x850c3 0x9f0c3 0x5006b 0xdc0e6 0x1130e6 0x1550e6 0x2283c 0x3185a) (l 0x638c4 0xdc8c7 0x1138c7 0x8790c 0x43e2db3f 0xb4966 0xb6519969 0xeb9d4) (l 0xe3d669d7 0x12da58 0x1185c0a5b 0x1d6baa 0x2d83c 0x3683c 0x3685a 0xf4dc8d1)) (n (l 0xf5138d1 0xf5558d1 0xf5a38d1 0xf5fe8d1 0x75084 0x31844 0x36844 0x36862) (l 0x62045 0x67045 0xdc845 0x113845 0x155845 0x1a3845 0x1fe845 0x1151d9a1) (l 0x1155f9a1 0x1156aa0f 0x11549b89 0x86045 0xa95c5845 0x116da0845 0x860c5 0xa00c5) (l 0x5106d 0x51097 0x67097 0xa00cf 0x6d0a3 0x740a3 0xdc0e8 0x1130e8) (l 0x1550e8 0x1a30e8 0x4d08f 0xc809a 0xff09a 0x14109a 0x18f09a 0x680c7) (l 0x8c10f 0x11a174 0x15c174 0x1aa174 0x1671e2 0x1b51e2 0x1c1266 0x5208f) (l 0x530a5 0xc90a6 0x1000a6 0x1420a6 0x1900a6 0x11b180 0x15d180 0x1681ee) (l 0x1c2272 0x6308f 0x52099 0x68099 0x750d1 0x99119 0x8c0d1 0xa10d1)) (n (l 0xa1119 0x6e0a5 0x750a5 0xdc0ea 0x1130ea 0x1550ea 0x1a30ea 0xc0175) (l 0x11e9b9 0x1609b9 0x1ae9b9 0x2099b9 0x16ba27 0x1b9a27 0x214a27 0x1c5aab) (l 0x220aab 0x22db47 0xd0974 0xd099e 0xb64d0a3b 0xdd4d0a3b 0x6851dc2b 0x685c6abf) (l 0x6855fc43 0x685adc5d 0x1079e2 0xe3d6aa0f 0x83d6ac45 0x83e2fb71 0x148a66 0x1185c4a93) (l 0xd8974 0xd99b0 0xb651e9b3 0xe34d9ac1 0x10f9e2 0x1109e2 0x110a1e 0xb5dc7a21) (l 0x885b9c5f 0x152aa2 0x1185c5aa5 0x1a0b3e 0x1fbbf4 0xb651e9b5 0xe35609b5 0xdc9b0) (l 0x113a1e 0x1a3b3e 0x1febf4 0x11d9a5 0x15f9a5 0x4e51e9b7 0x4e5609b7 0xb5c9ca25) (l 0xc9990 0x64d6ca39 0x64dc6abd 0x1009fe 0x805c7ad3 0x118542b87 0xd19a0 0xda9b2)))
open T8 in private def ml1 : T8 := (n (n (l 0xb651e9b5 0xe35609b5 0xb5dc7a23 0xdce2fa23 0x1185c5aa7 0x11ba34 0xe3d6ca37 0x15dab8) (l 0x11855db8d 0xe3d68c61 0xdb9b2 0xe3d6ba25 0xd99a0 0xdc9a0 0xdc9b2 0x110a0e) (l 0x113a0e 0x113a20 0x155a92 0x155aa4 0x1a3b2e 0x1a3b40 0x1febf6 0xd1992) (l 0xd2992 0xdb1a5 0xdc1a5 0xdc1b7 0x11e1b8 0x1601b8 0x1ae1b8 0x2091b8) (l 0x112213 0x113213 0x113225 0x16b226 0x1b9226 0x214226 0x154297 0x155297) (l 0x1552a9 0x1c52aa 0x2202aa 0x1a3345 0x22d346 0x1fe3fb 0x80d00b 0x100f00b) (l 0x1805820 0xf80184d 0x141f051 0x2c1f057 0x1c1f053 0xf82c80d 0xf82d811 0x847876) (l 0x10004853 0x1002c80f 0x1002d813 0x204787c 0x27c040b4 0x27c5d00e 0x27c6101a 0x27c6602e)) (n (l 0x27c5e012 0x27c6201e 0x27c67032 0x3404f838 0x1080a85b 0x50508bc 0x28462020 0x28467034) (l 0x2846803a 0x28c6803c 0x64c52974 0x5fd1b9e2 0x8e4c69e2 0xb44f6a66 0xaf4c6a66 0x8f1079b0) (l 0xa4d6b21e 0xb6155a32 0x1181f2b80 0x804d023a 0x89d1d1a0 0x804d923c 0xb44c82bc 0xaed691fe) (l 0xa14d02be 0xb44d02be 0xaad5f1a0 0xa15072d4 0xaed072d4 0xa14d92c0 0xb44d92c0 0xa156b220) (l 0xb6142a34 0xb6155a34 0xe1941357 0xe194136d 0x839b8385 0xe2190a92 0xe2149357 0xe214936d) (l 0xd1cd935c 0x8d1ba385 0xe3190ab8 0xe315c36d 0xe3990ace 0xe39abace 0x1109ebab8 0x1181ebb82) (l 0xb611b297 0xb6555239 0x8e5a3375 0xd195eb8d 0xd19c7ad3 0xff15ec43 0xff1acc5d 0xff169c45) (l 0xff22fb6f 0x1185fe387 0xc07816 0x1409818 0xc0781c 0x5c608f2 0x64790c3 0x1f8f2)) (n (l 0x2c878f4 0x5c608f4 0x747a0c5 0x3d067831 0x478f4 0x1f8f4 0x5c608f8 0x1f8f8) (l 0x32c8302b 0x6841f9a6 0xcc4b8ae 0x28c288ae 0xe44c8ae 0x2942b8ae 0x2845904d 0x2942b8b2) (l 0x28c5c051 0xbc60095 0x3005084d 0xcc60097 0x30051851 0xe460099 0x30052857 0x43c098f6) (l 0x7c628f6 0xcc4b8f6 0xcc678f6 0xe4688f6 0x208f6 0x43c7d00f 0x6c618fa 0xbc668fa) (l 0xe4688fa 0x208fa 0xbc66900 0xe468900 0xbc66908 0xcc67908 0xe468908 0x3cd4169) (l 0x3d0b1d7 0x3d4d25b 0xec5a099 0x2942c8b4 0x10c5a09b 0x358b4 0xd44b8ba 0x14c518ba) (l 0x8461063 0xd461097 0x14c610a3 0xec61099 0x30852859 0x29466059 0x3441d8fc 0x218fc) (l 0x3441d902 0xd46790a 0xec6890a 0x9f043 0x6e466964 0x284d2964 0x54d5169 0x6a8219a1)) (n (l 0x64cd506b 0x89c669d2 0x550c1d7 0x86021a0f 0x8611b86b 0xb352b1d7 0xaad2b0c3 0xaac66a56) (l 0x2854ba56 0x554e25b 0xa7021a93 0xd1c66af2 0xf462099 0x3105285b 0x368c4 0x3385285b) (l 0xf46890c 0xf468916 0x63940 0xf468940 0xa0045 0x6e467966 0x28cd2966 0x6b0229a1) (l 0x64cd606d 0x89c679d4 0x28d099d4 0x86822a0f 0x8690086d 0x8691b86d 0xb352c1d7 0xaac67a58) (l 0x28d4ba58 0x1154f293 0xa7836a85 0xa7836ad1 0xd1c67af4 0xff467baa 0x115fbbf0 0x5a0dc8d1) (l 0x294b41a5 0x759138d1 0x75852a13 0x969558d1 0x2952d297 0xbd9a38d1 0xeb1fe8d1 0xdc974) (l 0xdc9b0 0x29cd29b0 0x1139e2 0x113a1e 0x878d0a3b 0x113a32 0x155a66 0x155a90) (l 0x155aa2 0xa88d0abf 0xb5507aa2 0x155ab6 0xb5507ab6 0x155acc 0x6855facc 0xb04d9acc)) (n (l 0x1a3b3e 0xcf8d0b5b 0xdc507b3e 0xa4dc4b3e 0xa95c5b3e 0x1a3b52 0xa4dc4b52 0xa95c5b52) (l 0xe254ab52 0x1a3b68 0x685adb68 0xa4dc4b68 0xe2d52b68 0xe2d53b68 0x1a3b80 0x685adb80) (l 0xdc507b80 0x6cdaeb80 0xdcd10b80 0x1febf4 0xd062dbf4 0x1fec08 0xd062dc08 0x1fec1e) (l 0xd062dc1e 0x1fec36 0x83e13c36 0xd062dc36 0x116da1c36 0x1fec50 0xa9620c50 0x104cdac50) (l 0x10a511c50 0x110553c50 0x4e4d01b7 0xd29b2 0x109a20 0x64d10239 0x8811d9a3 0x109a34) (l 0x4e512a34 0x89ca4a34 0x64d492bd 0xb4d00a92 0x64d522bd 0xb4d00aa4 0xa915f9a3 0xb5552211) (l 0xb6552237 0x14bab8 0x4e554ab8 0xb4d00ab8 0xaad5c149 0x14bace 0x4e554ace 0x64d5eace) (l 0xaaca4ace 0xafcd1ace 0xa15a0387 0xe25a0295 0xd01c6abb 0xd01c7ad1 0xa15aa387 0x525a3b54)) (n (l 0xe3d68b54 0xa15b5387 0x525a3b6a 0xe254ab6a 0x64dacb82 0x805c136f 0xe08d1b5b 0xdc5c1211) (l 0xdd51bb82 0x1185fb385 0x1405c17b8e1e664c6305a0fab66308c1 0x238880db91e98a 0xfab651c440198db99f1b8 0x20080280338e 0xe3d6ca39 0xb8c457a5f6300c1) (l 0x1771e836308c1 0x3610817a3918c04c299578c0d196921e42ccf9c38a3 0x71e1f4bf80f46e420682d7 0x54528a257aafdb938d 0x1771e31a308c1 0x1771e67d6c8c1 0x42e3c048a41467e48b2d7 0x2e67d6c0c1) (l 0x17342b6084ad7 0x42e3cc98a35b06ce302c1 0x38f32605409ad914a2887aa3d 0x101771e64c0a8135b229451109 0x81c81771e64c0a8130a61f56c8a5 0x1771e3196c8c1 0x3ea858c0331c4b3e 0x1c787d5a484866444) (l 0xb82f71e1f56ca855a4848d0909 0x100a02ee3cc981502614c3ead9 0x1c81771e64c0a8135b029451109 0x3ea85198a599f460 0x170840bdc79930fab6142909 0x1785350ab05b920f8c06286dabc 0x2e15db918124ae362fabb 0x1705e16829ad80ae421609a4442dc8d0acc) (l 0x1f5428cc3c7181c4b68 0x5e1f56c23547868630aaa 0x401005006 0x2017012318c90141d67b409b8e2128f510460 0x188e396aacc 0x324634fda3d44d18169942 0x1920283416c8bc 0x173da04dc70bd5806855bc60) (l 0xb9a402804cfd8bd284b00d0a0035eade30a26 0x1771c83c84aaa 0x2e0505281371eb64600bd4004263023d 0xe3d6cc61 0x5c0a0135b2800fd9426b86bda9aaa 0x2e318c901414a04dc7ad9 0xb99202804dc7a392126345ead7 0x17066318c9014130294bf81371eb0630109) (l 0x100b8070126480a0a5 0x170420cc038090b6d6441b8e8c28dcf58eb12c5f548aaa 0xb8c457a57e300c1 0x84038a357a4e5b938d 0x401005192 0x20170a464c5285a01ee3a30014 0x1732629409b8e8c2050fdaaa 0x2e296309fb546adc87168362b6560109)) (n (l 0xb8a52ea04dc74610287ecd0aab2d0b0084226 0x5dc71680786c555109 0x200802852b8e 0xc98a5027180d99b8 0x2e318c98a5026e3c0a2aa 0xa02e318c98a502603dc7814 0x3902e5a0d88d1 0x4010050a5) (l 0x104001264c520eb36442067200 0x4202429193148e3cd8200 0x2101264d6cb8f360599008a3 0x1080910ab651c38f36059969082 0x4201c290a4272e3dae200 0x4201c42b8f218b5d191fb 0x3262916c200 0x1080701318042ad8476a14d8238) (l 0xbc60582145429233c6631b92bc 0xb8338c02156c2c1362885ba238 0x10040151802daaa 0x23038a264b651c23d 0x522644e46d2d7 0x522644e46d23d 0x7214a30201078b65552d3 0x8c0e291d23d) (l 0x1c817078b04d22216e4685b4b8d 0x401005460 0x2e0cc03ad5366339c6917 0xb8333271856caa519c4311e8a3 0x230a857580f1c69a0 0x16c90e0785d55caa2 0xe40bc615b28e01e44054a83d1d23d 0x4010052d9) (l 0x100401416dc69a0 0x4615b0e34d09b8 0x4010052aa 0xb8330a429230ad8714b351ab882cc214d0b8d 0x3902e148c9c615b0aad909390a20f03e38e 0x80200a 0x20811807580606a05568809 0x4012302d900ce3852992) (l 0x2016aa9c4ac95a67146e8a4 0x4012302d9554019c71a0 0xcad90a664d1e8a3 0x18d181c4b80 0x2080b641a81571e308d00a3 0x41016c81571e308d08a3 0xbad988ad71a9963 0x10048c0b6555006) (l 0x100b716b451e8a121c6341c109 0x10048c0b655538e 0x1718c04d5500771e294d8193 0x201718c04d55007012e3c52814 0x20091816caaa 0x4012302d9 0x170260be3038f712294ababd5ae80506909 0x200918155006) (l 0x4012302aa 0x2c1d644e3683e9b8 0x802460 0x100b8c6027185c700914aaa803814 0xb8091d2e2d1c01521c635502bd 0xb8338c2e38622365aa01c870d17f8b055e192 0x820009146aac61015 0x8c2a14873ac07834560b8d)) (n (l 0x40116c809 0x2016b65c700602a0d4298a3 0x271845119371a6c0b40a5 0x2008b65550d1 0x40116caaa 0xab8a2198439c04366e68491e8a5 0x5c098190b00be30ad90fa55c512ab21c5a0eb0d1 0x4e309571443308723d424dcc52a5b) (l 0x118428b880568046db6f 0x580d01e04c0c82f8c2b643e957144145559b8 0x8022d9 0x100b85a14a64804814 0x2e16819a375ae4390717d 0x402e31809aaa14ae3c04814 0x4011550a3 0x4615b06855f1b8) (l 0x8022aa 0x8020a3 0x20170b51856c2ab3ac289c7009 0x9aab472374c9a26 0x1004 0x2716e38054607128e052816 0x4e2dc70148c0e251c0a503206d1e859 0x53895b2b445281747a340c8845) (l 0xa0296881747a67dc68d1 0x138b8c0b6565ad314864cc8816 0x5716b640b82f47a340cf8cd 0x571628e303895a62902000f 0x12aa71c02851c60 0x9c703d14a314d629e35468106193 0x95538e01518452816 0x15c58398c205d1c19218c63c22990) (l 0xae2e308404706496980f47a114c88fb 0x155500a8c205d1c1925a603cdc045 0x283907a05230ad301e07dc48d1 0x1475c6102e8e007ac103ee2442b8d 0x147583907a052308174706496980f58207d4f389 0x14758148c205d1c2d301eb040f966710e18b938d 0x16309b9188215c4a7f 0x1630c1203e4cc42b87) (l 0x4aa9c700a8c22956c992 0x52819036b64c9859 0x716b541cc6114a80506845 0x55aa0f6308a5402a440fb89 0x57160280bad933e8f5008d1 0x4aa9c700a8c22956ca3d5826908ba01 0x9c5b8e07a2956c99301e8f4d5045 0x51d60523081747003d60ad303e340d0b89) (l 0x156a83d440294dca01 0x50291844113337234169b89 0x12aa71c028518a5 0x9c5b8e147184520835b264cc8816 0x8c21146838d 0x2b8b71c0e6308a407620d6c99157810817845 0xae2c052d902e67d008d1 0x5554e3a308835b205c1797533e7ec6838d) (l 0xa28e308a432607dc6ac1 0x9c5b8e8c2290aea3114e5f9ac845 0x15c5ad5147184aea3103e05c17a911a033d428fb 0x95aa5751882105ea70678fa 0x15c5ad50731845205701eb64c9845 0x57171842bad933e8046e97f28245d5fa9e 0x2554e38050a3 0x1c70a5402f5c07c60)))
open T8 in private def ml2 : T8 := (n (n (l 0x2554e38050a5 0x2554e3805460 0x851200 0xe16e3082124b048a4385 0x4aa9c700a 0x4e2dc70c601e10017c607125fc50845 0x12aa71d18051992 0x138b71c3180784005f181c48a54005fcc9845) (l 0x10e74000e01d0d0 0x4aa9c7460 0xae2c0b8c601e0be3099208ab4d1c38d 0x782f544e20688fa 0x58c2311698fb1a20e1c683d 0x4aa9c7192188b650710c21c330c68d1 0x2554e385199203eb4d6cb89 0x4aa9c70445a6b65c40fb0720ec0a38d) (l 0x3c20238322af4872a2 0x3ac07aa44700ed5e908 0x25aa02e308a303e1691bb89 0x12aa71c28c52992 0x4e2dc700f14a64d6c845 0x95538e1462946883c 0x12aa71c28c52b89 0xae2c2046150ac8426bfc47a1155d0fb) (l 0x2b8b18c03c2002f8c2a159084d2fee24688387f88f4d8045 0xae2c2046150ac8426ad91a0ae815845 0x71603c17c6107ae21498d1 0x5716b540580f8c2a159084d5b2a4c68045 0x4aa9c70a3 0x4aa9c70a5 0x4e2c05c611ba80542b2109ab6452389 0x9c580b8c28054284d5b2e21498d1) (l 0x95538e 0x51801c8a568cff16921a6740d10b2d870e0791c859 0x434ce81920e70e11462a3911c31806abc 0x5181c480a14a345691aa42cb61c381e 0x1ea1a674b6222844188fd0ff83a6e2af0c5992 0x9c7c60712028528d1 0x71e3416c845 0x14221a48b6d54d090d) (l 0x9c78101a0b651c20001e2085e9a470e8f4b92d2 0xa07c5eb87372461a327f 0x15c781f88a87d0dad7 0x4aa8052d903e0840ba0001e2085e8a170e8f08c2d2 0x12e3d6c82140264c51a3d 0x38f14ab640ba0101e5ccd983b 0x271f181c480a14ab611c859 0x163000a14a3411c80f08a7fc42841) (l 0x3adc780f08a7fc20083 0x57163adc7c607120280a0a51a08e407845 0x75c601a08e4078172fed196b883 0xae2e303891a08e4078172fe0eda32d71042148b8fb 0x2e3083801c8796a21841c6491c882 0x180514a0508681f 0x38f8c23454283b 0x1b8f017184028d1) (l 0x38f8c23410a03f 0x8c28edc59b9 0xe3083b3248ee14221036438c6b8b 0x71f18468045 0xdc7c611a003d1dad7 0xdc780b8c201452992 0xe3c0bc6114a64cd0ad7 0x4615b06851da92)) (n (l 0x1c7c6114a64cd0a210368ec1db8b 0x371e02e3082114a64d1380e5569601e9b8 0xb38e71d2024aa41a884 0x63402903c 0x1b8f017184028a5 0x6e3c2046100a3405200f 0x71e3401da21032a915f83c 0x61641f18d1ba050d00ce) (l 0x38f01600e30805 0x6b600a8d014a89cb400f 0xe3c05c610083400dace46a0ec1e2ab 0x38f017184020d04420640dace4768d41d83c 0x11844242826620d661d2 0x38f8c23410c043 0x1b8f017184680a5 0x371f1846805346a89c2b00f) (l 0x371e02e308d0 0xc68a27 0xdc7c6121627d06acd 0x31a3083c4308ec5283b146fd1c1993 0x6e3c05c61 0xc614a8711dbf467c8cdb8993 0x71e02d6b8a53608ec61993 0x11d181a32d80868e50c234) (l 0xc05b4643c04c0d2394308395cb8d 0x46071283941b70 0x318c0e01dad8036fd04232e6e26495cabc 0xdc780b1a229407004 0x1b8f0163445280e 0x38c03445280f438a916c193 0xdc7a2601e2091cabc 0x634410809) (l 0x371e02c688a5 0x6e342c90b8b6afcbf81b 0x1629028004 0x38f1a28056c83b 0x6e3c058d1 0x1c601a02956c04c0705a0e9212344ae4d9b8d 0xdc780b14ab6007038 0x38f016340528395ae6c91d993) (l 0xc0d9331071162d2d3 0xa50363080a008 0x2c68039440649c683c 0x38f0163401cad7712aed1b97f 0x2fc0602805a 0xe300a55b0039139182d0e3442346 0x118092884470dd15f3703a0d140999c 0xe300d001c89d1d97271a0544245a3a46491cabc) (l 0x1b8f0162956c00e 0xc6800f344e3409838 0xdc780b14ab61c6815 0xe300d014ab6007b8d07a7517a038 0x1b8f0162956c38d 0x371e02c52ad8 0x6e3c058a5076b5cc9838 0x606da30bb70e6e4b427f) (l 0x1b8f5ae06cfd9b313e428dc883 0x396baaa3420541f1644000f50e36f70e6e46d882 0x71eb64d0843 0xdc780b14a0396b993 0x371eb64070bb02a06cc690e68c7edc3a3d 0xe3d6c80e8828000a98d2311688523d 0x71e3416c843 0x6e3d6c8a1012430d0a3d)) (n (l 0x3142024b31b9 0x71805280e24a89cb00cc468b48fd972 0x6e3c058a5 0x6341c4a3b0362edc6838 0xe3c058d05ae8ec1c83c 0x1656b85a88a52085450 0xe3c058a40b2b616b81f086afd1ab8d 0xdc780b0b2b616b815) (l 0x18595820140dabf71a33e2d97f 0x2cac100a06d5fb8d0ac00c6e8cf 0xc2cad844e159c6851554dd1c497f 0x2cad8442158b205b71ae2dba3893a47506717f 0x371e02c072d8 0x371e1656c81b2fe15a2da3d 0x71e3416c83f 0x6e3c0580e) (l 0x371e02d6c2d7 0x6e3c05ad8 0xdc780b 0x371eb616b8a51a21680dc61 0x71e0ed6c2d714a345a3218670870bf8c27e88ce30015 0x6e3d6b9a44762946884c0b410c61c61 0xb611db3a0871805a234 0xb619c0430682d1f80766e2ae4c92bc) (l 0x371eb616b8a51a20f8bf85a 0x1da3b340b490c2710b68e421abe 0x1b8f5ae3453885b32410d5fc61 0x6e3d6c2d71a20f8bfa710b664942043 0xe3dfe20e324afcc8c61 0x6e3d6c2d714a3441f058 0x6e3d6c2d714a3441f461 0xdc7ad85ae29468c61) (l 0x1b8f5b0b5c528d1 0xd0f1a007c08507809 0x6e3e30a1e0367484fa8341a210fd883 0x1b8f5b0b5c52c61 0x5a03e3d07b10f 0x1b8f5b0b5c52843 0x38f1848e44fc455aa0145a189 0xdc7ad714a06d1c89a57911507809) (l 0x6e3d6c2d714a27e2dabb 0x6285a3809 0x371eb616b8a5 0x371eb5cc940f07a8dc21b8c4027fd5d8d1 0x1b8f3240607ec5b43480468009 0x71eb5c60a19 0x1920b68dc0c02e40257829a18 0x1b8f5b0b5cc901a) (l 0x371eb5c5219218405c350d1 0x371eb5cc908303634100809 0xdc7ad70360d5078cf 0x371eb616b992 0x2d814815c2182e430ce1c685a 0x371eb616b843 0x1b8f5b0b5d070d1 0x6e3d6b8522188dcbd2ba) (l 0xdc7ad85ae83a2d809 0x66882c81b68ce34bf05a 0x6681a3809 0x371eb616ba0e 0x1b8f5b0b5e2d809 0x6e3d6c2d7 0xb60b438d2304e4c98a5 0x1b8f5b116dc6809)) (n (l 0x3014b6113b4671a1680a9a0 0xe3d6c0d02d0d11c69333422951ac61 0x6e3d6c34671a054d08a5 0xd6c2278bee342d0570b2dd1c597f 0xd13b8d326b051c8a1 0x1c7ad83c6599c693910a8ecd0c61 0x371eb622db8d 0x689cd0009) (l 0xdc7a278b6e302d1a0 0x371eb60d0c6114a73867009 0x3014e316704839c3313f992 0xa01c89d671d21b605555943 0x371eb622d85a 0x6e3d13c5b7182900a1a0 0x6e3d6c45b 0x371eb62308a5) (l 0x371eb6230809 0x6e3d6c461 0x60296c2275a916a300a5 0x372342afa2f23b 0x89d60c5c42064d5e18c 0x689e2d118148165c69a0 0xa5b089c261668b47485238d22c68442aaa 0x6e3d6c38d) (l 0xdc7ad8 0x18390866805a9aa34cce1c399b 0x183918668068a3a34cce1c3815 0x6e3d6b9d3 0x1b8f440024d08a5 0x1c7ad900a8e8d08572185c46da3d 0x6e3d13009 0x371e89a2d9a0) (l 0x1b8f44d16cdc0a5 0x371e89a2d9b8 0x6e3c75c5b0366e542a7e 0x6e3d1345b 0x38f0180396c8eb4251040445a1a01308523d 0x5aed70d08a43f4dbcd12d2 0xdc7a26 0x6e3da3009) (l 0xdc7809 0xdc78a5 0x1b8f 0x7f8fc05a2bf324625c4c61 0x1a260122940701a 0xd1300914a028dc2d2 0x1a260120e44c17f5a628630a37 0x314a0e41d81b47ab4e30ad9716114ba9a0) (l 0x371184229a1 0x606e30b8b08aaf468189 0x3012ea9073fd 0x18e7013185c5a383164314f2bd 0x6024dc0a18c24312c1a1 0x602450aab 0x344c02452845 0x11300914a00e30a00) (l 0x6898048a5 0x3013185c590c53c28c50a85 0x914800e30a00 0x1a26013185c58a1 0x6b5c048a48c2e2c50045 0xd130098c2e2c26389 0x44c290b30bd068374191b9 0x689804c61)) (n (l 0xc04ad95a2644c984584a284b8a9e 0x30122916cad15a6e2c1f045 0xd13009 0x71842284316a26533b8d 0x18088c2e2c229925a62d51c034 0xd1346114ae2c1f045 0x689a30b8b07c07c362d85a616886a1e19e27c51991 0x6b551b8c643c7f94e17f) (l 0x5ab185c583e03e8dc2d0c621a30c0c005 0xc85bfd 0xd132205b0054d010c4b428c6701b 0x689a30b8b06ab602d1a05084312d386 0xdfe8d1 0x230b8b03e16887a9d 0x1a268c2295c58445b08042d10d 0x689a308a57160f96c29e) (l 0x8c2e2c1aa9f 0x118452835470319002d37f810cd003c5386a949191 0xe308a57161b01aa3802a801513fc14610cd00d1 0x1f2380b40556984305c3415ea9c 0x52aa2360635c610e 0x8c28e0633f4538644c683c524e301d992 0x38c22941aa3802a801513fc14606dfa1b0538634d00d1 0xe308a507c0d51c015400a899f3fc41c28c0dbf4360a70c69a0) (l 0x344d18452b8b07c1690010d 0x8c26855f043 0x11848725a3425a0d20d1 0x689a308a57160f82d200 0x1a268c2295c583e 0x11841f9a1 0x344d18452b8b 0x1130088c23755590a02a8011b9927f4038bf83d) (l 0x6aac5080f 0x1a268c2295002d8 0xd1346114a801fe239 0x44d18555815176dbd2d1fb 0xd5598d47aaf5ba883 0x689a308a5400ff08c1a0 0x38c2e290027f2e45d44fb8d 0x373880dd62145f) (l 0x44d185558152302edb79fb 0x1c6114ae290043c4fe5c8bab8d 0xd1346114a801fe03d 0x344caad0003c 0x880e20421335a60396ca5a4aca591b239 0x44d18452aab02a800070d02303311c1a0 0x354a06cb22010766c5ba919 0x689a308a5) (l 0x230acf71657c21a0e43c1b022231 0x4615a2e2c428436da1115e1a0 0x1c72d75aa022308a4400aa80a043 0x629cfd05b0308f4c9884 0xd1337155657c5aa31 0xeb8c2e20428357f8dd4bf239 0xc75c61714adcb20a1102a14bab8d 0x689a30a00) (l 0xd13461716051fe043 0x344d185c5814 0xaa3d5b26782d97f 0x2850300b829a3610816d5da9c 0x1184219a1 0x1a268c2e2dfe043 0x38c2e2c29b8c20c6b8bd80f 0x1c61148805c5bfc032308098a20a6b64bf9a0)) (n (l 0x306a06cd08cf 0xe309a141c4392d00f 0x1c6171614c1f0d920c341c400f 0x344d185c5bfc 0x38c229100aa402aff56c9a0 0x1ad58c22908505a21c5912d1255b25fcd0aa2 0x38c2e2c1f0d01b214c8300f 0x689a30b8b) (l 0x6aacd000f 0x7141642d1254708dd68a56 0x1a268c2ff0d005a 0x1a265562d4afa31 0x344d185fe1a0 0x1c61556e0c9f80f 0x344d1842d239 0x8808ea2fa3d) (l 0x1a268c21691d00f 0x1b738c2805c51750b404c5123a076164d8c5f 0xd13461342168bfa3d 0x344d185fe05a 0x38e44c022308a4402aacba8855b22e52b38d 0x1c722601118452201556130b33fa34216d6ca56 0x689a30bfc 0x689a309a0) (l 0x689a3085a 0xd13461 0x5a29582c01a 0x344c169552000366700783e 0x7180360155542940c0c352516cd81ed 0x68982d1a0 0x7180360155541605281a 0x6b44d0b890360ecf690b) (l 0x344c8e1c481b01c50c850bc33a59215992 0x68982d2aa 0xd1305a 0x30102940a01b 0x344caa8529ed 0x1698a518a33cd61ec3220194f005 0xd658a519e048e682e58316cf619170e1b01a804 0x6899550a5) (l 0x689955043 0x1a26 0xc52ad8 0xc52992 0x6295688a3 0xc52a00 0x18a5 0x18a3) (l 0xd2c009 0x69596c085 0xd2b2d8 0xd2b014 0x38e888d0ca4ad0 0x1a56 0x3 0x4) (l 0x6 0x8 0x2940db8f0a51850b059 0x14a0bd1db8f7171850d21418c2855f820 0x71f1850f0213a8208fd885 0x14a06d6c01444ce3c29461 0x14a0bd6c23b71f181c480e 0x52ad84406c8c6918)) (n (l 0xa505eb601ead771f181c4abe 0x1ead771e03c228c570e3451cabc 0x2f712318bd97f18aa4a2dabb 0xa507ab5dc7b8901ed190f285 0x14ab600a2d771f181c480f57e680bd97d0428cd0e346 0x10c5a26711442ad3 0xa55b00516bb8f025181c480f57e68026845 0x899c78128c0e240784d02e5fda30d00768e4410a1) (l 0x52ad807a899c78128c0e2407abf340134108174b0260bfb46 0x2940a053 0x5282f5b00516bb8f68c6810d460712a49c3845 0x2956c0145aee3da31a0439181c480f57e8cc1097b 0xa54acb600a226 0x14ab600a2271051848c292 0xa51a0e215e1a0 0x15538e) (l 0x6c0290a4042e3d00193 0x51200 0x8628af5 0x861ba59 0x7dc0a59 0x860f9d5 0x84eac1f 0x85b49d5) (l 0x7da9967 0x85a9967 0x7d5b967 0x8cc0f967 0x8cc10967 0x3603195501771e294c9813 0x87815 0x4018428d55815) (l 0x77ce7033 0x58019971 0x588b8835 0xa948b833 0x4208b835 0x67835 0x8486aa3 0x7d0f90d) (l 0x588af815 0x42082815 0x3005e815 0x3ac42815 0x1001e815 0xf41f013 0xcc0ae 0x3502e) (l 0x12b01a 0x3001a 0xae00e 0x4100e 0x2c00e 0x116c7eb3b 0x1586e0b5 0xf021) (l 0x108c5 0x84869b1 0x8486b3f 0x6a010967 0x20053 0x116d9d8fb 0x19035 0xf8c5)) (n (l 0xf816 0x7c86bf5 0x9015 0x5004c 0x9004c 0xbd04c 0x1f051 0x1f053) (l 0xe816 0xc01d 0xc017 0x980a 0xd048b833 0x88419917 0x8841a917 0x1000a8a371e3096c9a1) (l 0x85669d5 0x43010b8f10ab5cfda32 0x291c79165ae084fc8a3 0x401463400a8c2 0xabad 0xaaf7 0xaa5b 0xa9d7) (l 0xa969 0x9f0ae 0xc4076 0x97076 0x8100e 0x3007487d 0xa816 0x7015) (l 0xd015 0x3742a8ae 0xd00b 0x700b 0x600b 0xd084434916daa90d 0x4600f8bd68c6e53fb87 0x28dc7a0147ab6410993) (l 0x2d95542963000a 0x7cbf8bd23089d552bb 0x23d5b28e8d090c1b6e3c2b971 0x1ba96913a58348e3e3084d1ce77cd0b8c 0x1138bd70e9fda0b46 0x44e03cdc11817ae1e2fa7f 0x52ad802889c6625801ee3e301a0 0x11380f476dd08c38717b17c90a7f) (l 0xdd02889c0797f71f180d0abf 0x52ad802889c07b8f8c0e24d0918 0x14a9596c014 0x2941781547689a30b8f 0x6ea565b00551338e 0x29417ad802ab5dc7c6068c0e149192 0x2952b2d8 0x2d907ae3cd08d1) (l 0xbd6cb8b02e67c680cd 0xb640a2d771e05c0680f104684d2012400285c3b46 0x2d95aeaa80b80f342801a9b6f6b85085d9fb 0x14ab640a22671e6855e192 0xa55b20516bb8f712684c9b46 0x51c7882266599ae1fa 0x5b28995501701e685a9b5c400dbcfd942 0xa54ac0511338f)))
open T8 in private def ml3 : T8 := (n (n (l 0x12d2d9029100c923d400509a3084 0x14b4404b020899a365a6af5c4085 0x4b4a596c8146e7101498174b003c4113346c6491ead3284af45dc61 0x515b81701e5d56983b06b1853fb8d 0x12d2965b20511338e4b0690078823da8d8d0992 0x280486c8bc 0x14a9580a226 0x146e483c6816201e33892c60468b48fda00) (l 0x2952b014 0x14a959c79a0 0x52a56 0xa571e0516c461 0xa571e0516c2d708468100045 0x52b8f028b61130173400852c0982fe8cd0e0d1 0x14ae3c0a2d8 0x38952298417845) (l 0xa571e0516b8d1 0x295c7814 0x52b8f 0x52ad8 0xa56e70d842c5f 0xa5 0x99 0x7b1856b8d1) (l 0x2dc615ae340d038f 0xa46144c6811895d 0x148c2898d02d8 0x29185131a0 0x8c2b5cd0b8f 0x29185132d8 0x2309392eaa940b90c2ccb64c98ce066a14b80a3 0x5230a26) (l 0xb7185139a0 0x5230aaa 0xa461 0x44ce3cae95f19843228231 0x2d771e0850c1d5 0x71e0ed6c845 0x46044caa8af8ce0660d4c62d8 0x8c0aa8418573421106dad91985c5a323d) (l 0x51132aa 0xa226 0x142baaa86dabf3182bd1cb46 0x28039551a0 0x5042b7057875108239 0x1401caa96c346 0x50072aa 0x51559a0) (l 0xa00e 0x51551a0 0x14554e356c1d5 0xa2aa 0x14 0xe 0x12 0x10f) (l 0x1d7 0x25b 0x2f7 0x3ad 0x16 0xa 0x41 0x5b)) (n (l 0x53 0x3d 0x59 0x192 0x284 0x320 0x138 0x200) (l 0x7d 0x4c 0xe8 0xe3d6c9a0 0xaa9c6a26 0x15538d 0x1552d7 0x2aa) (l 0x38b 0x441 0x292 0x3f 0x2b6 0xd1 0x51 0x57) (l 0x20e 0x1a0 0x1e2 0x174 0x11338d 0x89a30a39 0x226 0x2d7) (l 0x38d 0x461 0 0 0 0 0 0) z z z) z z z z z z)

open T8 in private def multiLits : T8 := n ml0 ml1 ml2 ml3 z z z z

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

open T8 in private def ad0 : T8 := (n (n (l 0xa20dd65c0b829018d88db7185124898cc89520000b3be2a0991313bc38813094a89968a98001cc19706241321dd344ea5d82802e0a42780f3ba031b248e4c2d00d65884a1448688191796304a1b0b45180b4c1e06c8119974028148421a01acb10e9200a9c1400f05e0a40002c24b0b829072311488bb1088bb0c8441201045e 0xc36867b812e26173c0c3a4bb2cc7c601fb403585b053333363aeb345945509b152660759114140643a68300d98bcb4c9e03cf089912d4a19a419da58a6477c000670100729507805cc9e03c24c5ee2900002c0b8292d4513014168b4d2569c6775544c128670231401e2601cacfe08dd120336920e109826ba4c8201f998b20e 0xb2d03ae9522a81e965223008980b82909e03cc0c3a401fbe42109912d4a1cd06cc5e2051a2e8051e32c65a60f22f7009984d9f985c148422ce078903210a90d82a0b18d00d66782d9e22d5409ce00b002b985c4b91b44499ee4507a7886806b3382a0047e4600107a4471533a58c6806b0b6788047608be00ed6701e06e13005 0x3230016450642382d04533e2700f15a433881b8ce010b86438a4f8df21082780f2683662f0862383305985cf8c843403585b3c45a8b481da18e70058295cc2e25c976224cf7540298046cc9e03cb302f3e38b16c2b48eba721332c64580ab34b8be0b02e7c76993c1400f012195417094b549980fac8a0f4b5d2e8b591982e0a 0xa0057548990622913005cee8281304e980990f6b2cc2ecf8c8e0bc2780f312f4078478b65c33201278b602c3585a02e0bc001df1500a42780f03c23c4bd29c008a8b49f191c078092d8246da00bc361632d3078092c6c047da472e3b0812386e2864b6f402345d00a08c0768394f81734c017132e2fa383706d13a2345d00a0d 0x8a9049d825f2a8478d2002078d18fa0de078478202285230ce0040a041fa0f923c2792a819fdd84096d8d6095c3150eda49912e501183c545a4129e20521806cc9f46d01adb885cdd202b9405408f1a05b28b62a00005009e48f03c790048a433dc9f4e2f8074468404a608bb292013c93623c4b50780f51bc2d80b0d608422a 0xa6806b01318c216ceebf10797ab228d9d98f8c4c3c5c2403f388a0078fa042591e804c8256e53190f50bcf0896a76d44c64bb489d5a51a6094709a72959df38082adb4bb1340a05cc2e0a43002f09e03c06371221301185fb2c02e306e774c4bd01e122321980251622634825281e5ac23820a4d02f0c038c1b8e93d1632d307 0x4676aa3108c0394f8174026b0041e915223131818749438a09802e3868e3e300fd733684f01e086812e225ac3a11c9a02d6380841801789925299a7c09802e4a6320a12a498a0206d05213c07912268367217cb7183713242d63813a3e42106005e0981e019891130cc690151640374c171898a1b81701e44632450a24099cec) (l 0xf7a604c258922013463e804a641e81110d065c44b5b862d61d11c0e09a0f1150250c3311c608286e324b229b589a312fc21b42780f16bf4e8d9be4323c2e7c66008e0bc211dd340526b24513800591810968c7d191a64548dc70f9828b44d3ac3c42a2d2094338293e3300471032100f3ba680a0d441379a2785872974146bca 0x800094ef8a812a5311c60a404e6ecb031eb228bae69a0c02ecb31f1c5cc8b4f16333a055be44c0c40977116b08e1b42780f0b606017979a4db00409e26200662ea22612944504c0c848884b03049a31f46465569914358e2621f31e561d11c0e02d0017c967141c60c44143719229cc0eb24d02801e2609cad7f6e225f69a206 0x4c454228091f645c7abf40e526a02834d42950000802922ff04fe77914a84441022e26624027b00ef6c2d324d3649e07a0c1e11c0caad43c4e222a04a2662444c718591b96eab0841ee33e607592601400f29264396cb581813405c3004705e564201489e2452646708a808002013ce26a813b9dd4101dc4f114c7a08886e3a6 0xc1e3d13c007032ab50f132cf98f2b4681d04e0e02d009239dd30391321e680466ad73148d98bc7c84209e03c4c01719aed2e92990987d8232f480a3c0165107a028b278130e9025c6e444385e604556f24eb0f10a8080250ce2e62908e2064201e4d5b35d66e2efa1313201616800b882296c04c38c050e78b8c9660b228324 0xbc24c5003ccccdc0f025ee72ee34542538001de42905403c23951f4171253853acb80a8c557183dafd80dc1400f2d2511f026a814090bd65b4d30298201e8494f051711e511a3c284e0e03689d04845d0f6114648988a809003ff5170a5480a7d361375ea272df6029b0297346e040a4d6522a007f6fa0505d0474f02f4b4d9 0xa0d380aac4d60a9d31270287ec06e27c0b84f01e6a42255ace0d11361f00f0e1550a70de01ce55215010136004f8078378d955002bc5eea904cdae6470b6060178498a0079a9ccb4468e47d05854e45c0f0f12b796e0f8270be2c0252a150101ca26cf8b3e01e3d05caa2e5c8ade5b87289c20adcde01ce54ab4e2f7b6047030 0xa758a8080250ce2e6290c011c40c8403ce8f84a226cf8b3e01e3da5bcf49742d400e6cde767c207394e84dde9c4e513582bb06e9431b89f2e747d1a61f00f009291000ef82a02019c008645203c06b6e21730e57800f07c0fa02b75cc950780e099ceb99b42780f352eea78d3b88a15e40de627c1688043ce02b3040055e2b12 0x121078f79ee015f9cc19800ae65a02e0742104711a000a9e23302427cb444d87c03c005738a0980b405c0e84208e234f8dbcf517026c1a666232039b378173e3f9d51360ad5b129d198d384d7b9d90cb8a18dc4f81d08e798f2b2d01707010830000af67e2f3a4ed0787995d4b52274ba300825e540d6fdc070ae9422a7917d5) (l 0xf08f2e46a4507d130f10a8b4867103719c3c23cb891903a23833059b8be992c298227d006a643ca4495897e1002fd01f1808a3c3f741486008e3662f1f21082780f13005c005402501941638fa34c3e01e3d63c6b4c6a0f206f03a2747c84213e44731300d40e7f28b9b662f00250586bad698d384d7311431b89f00153e09ea 0x31b68a3c9d00103c68c7d06f11a2e80501e11e46cd408c0394f817327d006ae2f8107e01fa0f923c2792a819fe681b40e802bce405967615b49c18d698af6037142ec2a189493225c8700c1ee1a388a09d11e5cc2181e03d4fa0de2345d00a23321015d52078479ab1cc1ffe1d11c1684791a0860780f53e83787e24202baa40 0x3a4434f1710e1bc285ad1c0e04e827ed2c40b8d69218212c0c1207ab463e8c8caad3228789c4df3e63cac3a2381c05a1b264382df137b9a1791093e8c8d326844a6b02b14e66208286e1b4083c16daa2613c46044c6064503d4fa3232ab4c8a1e871305ae05a684e60b7d29589db141660c872f09a312fc202cf135b5afc99d9 0xb4124c3ee13f46f017f9542709365ccadc344e89660b228135e9c50d229f10271a8bd2a302a4980e5017d9e8518260152ad3183d5452417b817994e4c015049c5fe9b2e8a9c981972307b01b81079bc14360bbc1afa609c6705d6cc02800450014c872d96b1760604d001aad7e24a4c82e709fbd30962b4804d18fa1323847a 0x2b76ab10f1015418184c5b0f00022998f40a022e1529f611400d8c0b96983c1b801a8988b04ea12951acc48718602266b41400f0035051ef1f000413ee0c2e213f48d13e4a562d6270701b44e8aa0de078b701b27b53d8aec5981eb4d1282c9cddb42400a0ce045364297a94f5a341385a0636ea5cd304022806a643cd09900b 0x300a003956bf238d9820a6438a5b06265cc52180178f908413c0789802e0a3b077778a0355df4262644253a3e4210fb002cba144bc17a8121515cd8f7869ae7141301680b88d22a6c5f6088a72d3746602e6b46cb98bbd4c6ee40c3cf727a92860c2c0c1c5324d9010354065147c0a50e13e6de5ad262c4a364c010807803a81 0x3c086aa3e5016004b6388468a56f0a16b138380b4024da2740ed15e84c7bc2400a022191e981d65db49924f1ad3b2c43e511a0b5874138380b40a48a5b0130e31e2e2444c4f031059350ab4bc0445396d40a84522000391151548201046e145e2e26278d6804ac5cbb915cbe07e5cc0501607a425209a818a04ba0649b8ce5b0 0x6b285155c6050fd80dc4f817052046280300bc5d84f01e026a0ba822a663d001eae178831b5c682028280c5980f1bb546074ec47f5860062e17979a051459f00a8081ed9262801e024a072822aa0a0295395170205e4be04c0cb9183d80dccabc0cae4a021400f0230c02f014504140d57bd3e04d5028f596d34c0a63d010525) (l 0x955a863713e0a408cb40e03001d08411c2c105c05d41b5b70aa2c43a48de0783e09b1a202c1400f0238a09802e16c05541750594135064e2b93e0819194249cabd128294345960aa832bd9b70f4a063e8c029eede45c04be28a141714e73781e0f826c80da60f01350554ae4f82bc92729424100ce006f4571213771129d69c2 0xaaf6422a7917d5a758a8080250ce48663996190f07c1f540cfc0cec55afcc5c6897aa4d8552185c5404033821148e4935d8180502d7eb9a0628ec54db8ce0ca990e24a2483bb548a4300472f142f1f21082780f13005c07541857d12e5374f9a1251680b80cdca0a066664bdc9ea40cbc0cacf92511266a6c7a82b514eb4e135 0x8134032ae339b44e99176e15406c9f846f03c1f04d8d1282eda0283386626c175964afa4597ea0b15361f54c1330f9a0088cfeb020ddf29f24a2a2c95f0943459601330a2234cb048d3968048454ae2f746827057dbec9d2e11197a42c53ee81a1856d85bf89fa415764eecb157ba7d93ea81fda86f11b89f020ff701c2ba53c 0x55afc3a11c321cb623452b16b138380b44d42ad2f01114e5b502a1148800244454552080991b8a94f1ad226604b6126bb0300a040985030696f8c1e5719c1bd83470a43002f1f21082780f13005c27b77da00ae60c2828f78f8162b9059320b2fdc445c43f293f45b11a27c94ac5ac4e0e02d0f92cbf71117e527e8b65ac5d81 0x389282308df689fd8653013c7c8470c00a40b80f0840bc5cc1d506d41c5b70aa0364fc23781e0f826c6894176d01419c08c1b507541c57c95f28b24a1a2cb330a2234c1f57bd3e04d5028f596d34c0a63d0106853c086b53e5016164da27422857a1316d09002833869388f4d8a6493c6b43cdb07184513c4481308905828019 0xaba93ce83c3cc8b35a901b193a5d19bc0f1372de08cbd23de9f74526c56dc27eade45898a3e9d228f60d7db9dee9f64a1c446e27cf30107bcaaf6422a4eb1501004a19c0f00d6c3928b6d100026c2a103fb74cf8035716461f0876fa22877d9d06a262796c119c540403384124926bb0300a05afc1a9903321c1a78a0d842ae3 0x78f7859a06e6730660cc4d82eb2c95f48b2ed4537058dfa80f0f729b0f174be68cc450119fd6041b04a8aafc4536ca5dbe89d29bab2063796085231085451f0e8643804b62344f92958b589c1c05a0b3573a06de3e8d30f80789494880077c150100ce036b0367166950780909b48bde72597317e516cb58bb0302684e99169d 0xe3c7f073d7828252c320e2c3d14757fa070e0706291c1025d0348917bad7ed16ad13e0c7ae021506fe2d500812d28c8b44911ce3f4aea5fc81bdb32c22dfc416765217a2b0dcab468b6ccb81609465740b449101bb83340b54b290fd1fac50306bd1586a5a2c24668228fbabf51669a2d9059321f04c5cc4da2743e09ea1210) (l 0x72612d40085adbfe954740dfe491302517bfd4fa0fd0a4045bd993b0dc3f58b3b5e8ac3b2ad3032e109a8b743310adfd4031d23f884c57500281a44f9981220f6416c95c008525027014911d02969fb5752d00ac248ac1526c03eb0c8f400b67f20b3bb1b114a4a4a04a440cf004a4254b6ab7e82818394bd807d6191e811ba0 0xdf08f6a720766075e7f5405ec8fc0272319012c29675e1281d5b08500216b7af1c4f7f97d4fa19b03e0ac549b0103147c92244c1d626299075c0f44f8319709582b409976820080560c9aa03a76bc56989a7c18d5060a80400cfb85aa07462e5039f09a9d27d8c110b00736535525a98802e9202dfc4262d785aafb00e5d81a0 0x1e1a06589ac4900c01188aba11c05bd924c4140aaf061e83861c94b42c30d4896a6aa4bbb853ec030cd5151c06600cfc81c2044262ba801c317d4fa01f05612440d222d5efd1523b48086c0d0b2e10a651d70ad07a27c18c2d50a14c2c4266c20c1dfb68200e0d5040eeca7a1980edd85a54bfa8621fa6d400b67f43e440691 0xf831e061d228d521b2864a6231d481044418852491e38862f1b5741d66d0401c18e4079e14528c9fc0c6ad13a41681e58e00047e963485046e1584781c9f73682008290c6ad23a4129d409c8ba504218bc6509ebf06d8c61486a72078e19803103c5d0cc54962ca0751d150107750f340d224f00118aa7e9fa0c4628be8367f2 0x5a9ab2752d641866800c66d032b7605d2c99695808148c604426283d0e7ea64a8040c5e48a0850823893d64183d646b22427a54d17680441c9937e81429acc4487fb01eba7af214bb0c3753e8367f20a9d8bbb713f204ad68efa078fa488b579588925956029a847a1a4b84b5fa075c41aa0342e6ca8d83d3264c793c6ad3134 0xcb91260603014c14081803b851178a134aa2c4d9ad3c0f44f831864a44033b89c9a84bd4a96520bc50926ab7e8fd628183130ac00a5568d16800686d094f6e0a4b2d5516020039624880952d5d482b20cac411048a11e8190036d9c2293a7c82cf68656b2a40f8c39004652ae8087835414f4018fd14842c3285e183df03db35 0x610ba8a801f8476015098c43a163d052d16b5fab4c4d3e0c7818748a3708c43957ed4169d000681e5ca1357421847f073d782808a00503488723346054a412158664a1740fbd0b25091a5e62a7c3500016c1f611400169308e4334048b291515a685807e300ce04007d607ce855445f62b0500ed2f39825552b4b4c2a65ea2f7 0x5012967d6451526c007ee98f3959c214d7a4fe81000c1742886701200ee1445e217fc1f9b3e668815048130ac337401f8f44f1710bd4441564e73364fd2bf9665b04a4026ce7f0130532cd52b004140976cfe4167763622949494c948819e00b935212a5e689aadfa0a060e52cfac8a0b1b9f9690a46b8ccd3f59279a3620485) (l 0xb55967e952c207a1a481b473e551dd403001da6aa3959b6094800dd051d6e01cf5e025821140d22040b7062f705173d4fd66e0fa14cb662b05afc4c2b4c0caa3665f2080e5512f855543280c5a769e608bc4023134c917b62b02018abd9241552e75c41a85440ffd9e20807e07c2ac8aade7681fd88c110ce9107ffe10348801 0xec2528437092a10cc242842f08ea10ac23284271887e9b51b3dd0aba0846555696b4a5a4a2b1b9020f80c5a6306c4256b1e00bf46d17e0aca1b5a4200b6106da3ad1907ca0aae8a8302fc082e17f62155133594c309ae34446e334048130ac34351515a4228e25984133245868486aca03f88bd5a0a1314249aaec468083015b 0x82698267826593e04c704c30eca256c795097ed387c025d825b8259825782558253a14597a2f14269544ad0251824f86250936191424b86350926189424786150916181424385f50906179423f85d508f6171423b85b508e61694237859508d6161423385752bb62ba8463045f045b04570453044f044b04470443043f096a10 0x482b382b1b494157c156da620aae0aa60a9e0a960a8e1b8150caa0ab50a7e2b1429d8ab50a6e2a942998a950a5e2a1538453aa868a652c36532898cf514cb35414ad99285d66eb4351505cd8527052315fb0a3e0a360a2e0a260a1e0a160a0e0a0609fe187613ec47284f711aa13cc13bc13ac139c1d209c609be201426d826b 0x18f68028c5b405462da00a5b6cff52d767f2969b3f544cd9f8a172c171c170c16fc16eceda899120ef50b6e0b660b5e0b5652d05a7612a044168c167c166c165c164c9e35a7659c2a00ec3c53405205c0784205e2e659ec2c782c5b344161c160c596ccd52c7667a857f68e82bdb4641e02bb9a2184a15cd0c20ade0ad6ced69 0x8d6196c195c5fec3298327832583238321831f831d831b831989ac9af03c0f030c5e0c560c4e0c460c3e78b4b95e2d2d578b4b14beda928bdd861b179bc35177b0c2e2eb6184c183df160e6cb9da46a5c6fd2fd2c30583038b7d860305ff05fb05f705f305ef05eb05e705e30c9b193789e26177c176c175c174c173c31ed015 0x36006c343be80cdb19b6a4217f61a0c19fc19ec126c33b8339b0b419bc19acfd3bafbac333b235af0331b2c49130c4197df53e418dbd0bd0bf0bf0bf0b317632ec65d989b30f6b4aad0ab3aaccab2aac8ab1aac4b316b0acc5ac0ab1aac4ab0aac0aafaabca616cc1dab6aad2ab2aac2965aaeafd6fd6016cc0d83db07b78d7 0xdae78d43699e250d9e7854d0d8b7bb4ed3b4d0340d036cdb36cda2da2ccfd8d7b1af6d56d5612ec25d84bb54b54b54b0d961ab61b1cdba86c336ea34edb450d7e6d5420db68a1aec1adc1acc1abd90233b666ec35583538ccdbfc8b859178fa0d460d3e0d36845197b32b664ecc8d8697069318fb1a3775067d868f068b001b0) (l 0xeb685543aba1550ea60e9e845542508afa484543a5b4c07470743418a1cfdef20b5b681cede02075ef9362065f41022e4a839ba645fe8399839783958393a0350e46809438fa0150e368015da4ffae6876507170713070f0f40e160e0e0e060dfe0df60dee0de60dde0dd67b94373b682b0be13d6a212d184fa0dc60dbe0db60 0xd501a10060ffe2381fec1fdc1fcc1fbd27a9800fd60fce0fc60fbe0fb6d819d20fae0fa60f9e0f960f8e0f860f7e0f760f6e0f660f5e0f560f4e0f460f3e0f360f2e8e143c983c783c583c3a335d009931e41e0d172877f077b458a6714456b24e907771683305821401dcc1dbc1dacf328714ac41d9d0cabb883b1a1650ebe0 0x8a34c0a45444f844d844b844984478385462dde8445b364221ce22d95822110610fe10f610ee10e6279252af349b2f5421bc21ac219c218c217c216c215d3ba88534e6a98a109e1096108e1052648421841f841d841bb48420cdec1e9420bca9041588a5c284138411840f840d840badc0813080f4b6a202d2d288074b2bae20 0x5764e84a984a793a094b09470943093f093b09370933092f092b09270923091f091b09170913090f090b090728c8481a09423fd74047d847b8479b1d423bc23ad00211ce11c611be55508db08d708d308cf6349fb58b21312acb3e5092119683d29a84638461845f845db4d58ba116e1166529666a05422bd872d1108ab08a70 0x5d14b2d2cacad9ac84a31b0cb1c2947502c740254e226ea62002c19e2a7127ac0050eaff90e227d5c2c90008fa8400300827d5939650577165351356bd944d3af751346133e82163884cd84cb84c984c7aee51316130e8a175abe0bad44c184bf84bd84bb84b984b784b584b394e4fea12c65d96fae4284af9501b4d15095b09 0x5cad8eaffabb42fd0040052fc135e24d7760a6af92beaa337824a762d2aa5602a54630122503039806722e66081547a5145851d94775147c53169663088cc1abd357d49e974c406023d8cfb5392a0ba10c23f839ebc9ed67c5d8008262efe5147e96522931cfaa81a44c1d6277eac5ee89acd5b35bb6ab5fcfca642cfeb41ad5 0x61d8af970906d9751a44a1000339155471a1432e905137605d4580d5a86a010a83918b58bf88087555b2e075045414505953c50c1ba20952e563a1580494c04762be5c351a44a06003391554720fc381c2ab17f1d09008008eaab65bb0a08a828a2ba7b94fe58093fc7fd44db8026e813944d98302fc3c94db7347609aaf01f0 0x4ca78aa32a273c272d395114d3556509c70081612b0be347af06a82ca169c8584f49082ea800c61a6a656ec0ba5932d2b0114829d6a8aaa80ab57c85405f0e915018e2fa70a0ea9feaa1a80818bc910e610409a4d50c5477dd5504541653e553c54f544f4270d0f20a057aaa48c1507290f4ac4df93850414c43a63a40ea7aff) (l 0x7ca5d5050199615d0210aebaa0ca04a8b293b527d4561242e0952a8aba7a13e62e549d529d44f784f59454279c0ef9a5975abaf0aa770f027d82f293ca4804f1a57587d136b422ca8a277c798d5b363cd3db2ee9f289db09d7138a59a0034d44e9a5334b7b7052596aa8b01145aa7eaa02d18b03aa44b05641940b46abb2a29a 0x273bc8a0284ca85abc6a1c016590053a88415849134544154f55abd5150600107557fd40233a8d2b31e8462190101a2a31bd4a12a8b078943802ab200a651904410f55abde851ab0a9550500b35bc71f0a55600942c1aa0105b5060bf0e31410b493550654fd508d54f5220199f8ba8a97d772612d4109f76f051952e500cbc1 0x3aab4a8609fb50806d6801a9bd4d40e8ba4a922c1d245e84e551e5551432d56555556af32d418027f60f8a0133568218083351f0792191245ff8298851a59b966a571d5ef5371656518c2a034a09a00922f4054a2c0023570e285eaaa2aaab1d144541015013ba3524181e3477e738e8a1ac40a320d2a64a0b073312c008e049 0xa0b444a920a050382a190a61a87161d5fd06205018e313fef889c2ca78af1ad5ea1294c4254db730d4427ca848a1c00e3d6a6d6162bdea19ab2b440c65d61678a0209c0212102d5d5d262aa12145855617584b0085310755c548c528bc66db8207c17f06ac84f57b37a2a2a2da90c44286b10ad555e4dc856a882aa6a8035447 0xdc33bab46b2aa946e82cbea31d7ab052549450d9de440a620e284db142e89118a844408fd8015781428a131b3e13aabeaaa28a48446f83116b48507af64654755786aec52151de1f8a0d284ca2200e6a5eb2a2343570d7102868aada9880a95060042a034a2215e1880a96207031613f160ac2650386d70fa860a18aaaaaab28 0xb2254be01e5099449551d6b68c65996521a3356cd6b02aa4a8165aad7501c399ae289503ca24aa8eb5b4287c632ccb50945d45217a158af18f0f1d2a9cb9f22f74ed0b898c554fa38dd63953c56f159cd4097b6018016156b2dacbca3bab64c214c05841a878a2129c0a1223753c563c58fd64059cd403f7e16a655afd115321 0x6f1ad5e51083f54cfac7551dd493598d400a3f16cac10a8270883b42d569f52b166f59c55fc517fd1258bdc1416cb6a1ae10c0304408350ed43c50f9440500b3816ca0488dd4f158f163d58f964058ed673500fd6753955f85147640b146e0ad4d6d81c1466df8a528a2f18c8a4324260a2b0ba851397a0a231b581cd7109eb1 0xc82c5b50070dadf655886caae2c4c9b0438a5b28a431d5e461585138440024f1ad5e41fe84261bcaa99f58eaa3ba926b31aa5ed53f81d6162ab4bbd2064072264341ee50754c74aa3da01584910e5581562ae2ae4835110102abc2d96d401888b0b140e1b5beca1b2ab8bac23354f416ca132a844e161d540948c2b4a2708800)) (n (l 0xd8bd1d2202a16294c0385036046d6296c1a286ca8920fca42455b426a9cef229ca1a2a32a995e81a28b0d416f050140c284a01ad5e3570d20e551b514ae56d0a536bea7606051d51df78cd7dc70a41f94850804a1916bfd987d0dc318b1bac72a78ade2b39a812e16281c149eb4064214961584914a53d0291cb157157241aeb 0xf3553943450dd51950cd61514de099bd0c81909ed5038a12830a152a8cb7187c58c5628aa491c36c887a8048354db702041a8e47551dd493598d220816857e1451f20d36a72aefc7ad0a6b058b451de2c2a299dbf1eb425a0a95066c28db7098ae22d50b4853182c514be4055d22a4ab0aa062f754d4535d81068aadaa88a999 0x551952f531538bf0300e3c0088a836b4b2201a10ec48c4256a67bce6aa72a32b17b86eaadaab8a652abe84f513a5792a4b7b00e298a898c432b0d5554558e0152198838c035011542557556af43d4db721545264a8a6a9284c8190a7f2bc8c8429ec29dc64a320aea91029ccf6a81c6c541b50b155a53f9501558c03d8701055 0x1ca4aca519e4b3a2c2eaf5abe5ac09e0058aad280732132080b08f05e0d594a82891700be8071e06c6866058a172ab4a60a1516551444025000d03c1442dd81748543b52cd8de3aa7579cee80aa04a19aa8ea92ce6b17bc35874a8e2ac0ab0a89eaf86f4039218462846230391418131261e0a8038316d00686cd8a4843fa128 0x729668eaa38ab92c42afaaa480f96800b08a50ddb8297a16750f57525aaa0c142a00890445896441c2eca85498547a8202c473e2b40616253591528795f252a0b7aa20a1b2d46060034215634102ec88043a8d2b1390cc8a51b3b32d2c48662aeac1ab2b019d0a8aaed457556150506dd9c5aac3296d456d69f52594a8540a6c 0xca8c3b830d4551b67427088280768a16612d58af99f167e5a0162378c5ff5d16235048a9f066a2a6d14ade0b6744304e11078fd3569582444afb2996b6642720e556550085eada22d5a1aa6aeaa4eab52eca854b9655061152477c5e54012405eada20a072a1fae86330582a6356aeaaca844549d56a508907e092a0498c5729 0xa80c83a5535666520155e4084402a418829536b0111b1b2e2c5da1074a1fa8c483f5616fc146a542b054714fc1445bd4b347d62455add9a51ad5c671a9575571d675598d4a34814ff5a055f8536b0382aac873872a91ad65aa61eac0678a85aa221b42bc18100a8dae2e421aad2a01177c0c23caaa3ab6ac10a80aa70bea8e2c 0x142a02aed3e2bfbe2adc49840030632aa8f01ad6a67bce8a782b0630a58d6fc518da94f80800600018cb0eac3ca67b832e615454880600cdb1588de3477c83f47d62450f5c040ab3050b18a3c950255eab5a99a8cc4ae0f2501113a8bc82558c17f82e0893d45ed2804052ab5aa048bd2d6ad13ac285e5ad701a56a67bab6a2e) (l 0x19e855f8e22ceaa6ac1428b08585524d6b5ad55550cd1df179124a85208295634142ec88043a81390cc0f160a365acaa7e1e4a2129262c1832a11728d5ac6b40288ea952adca67a0a576b4020e2365ebcad207cab228ad1e4a4995060eab558d564538867a585052a022921506cbdad4fca1faacea6725992b0b3e0c64d40004 0xa41d2ad0a66a01d01c3981ca9a09530b1406dc0679280bb111b4a0b945659b42bc18100a804dc5ca324b528bbe882a3eaaa3aa0aae2aac60854290414a016c546b589151c58bdcdb708800aad4c33e0ae49428180c0313194ba59f167e5a0160a52902b1c65abb82c04255ad472410f160a6d889360d6354a956e501014a8ac3 0xfec655394038cd01c189074a131de05aa22004468a8c90be8f25d0d5358151f55695638bdebaca80ad31e0eb0aac4b402a54ab72adea1d281c8cd29ab8026620c5a546210ca410da9b581c159eacb0e9407d86cb019e4a02a4191725a54122ef8541cd1f5891554700764eb907e132fe1d6b470a8464f2534539c59d5460705 0x7352ce946e00b576d464a852b4b05d51aa46bd6f50ce345c9a62a53a8e5a5eb112d04a942a52ab62acea652ad7f4a02d5dc039a32ab62adea652c5ee922a02ae33aa6c1a04bd1b6aa91a8a2f44aa06a11d0aae5acf2a8999d4a3b3d4d0418ab9c31d45942b5c632d5eb3fa8e85e849a8a887c6d4a75502167c8d810072441e32 0x959152e58d9240ae716051856a3cf82d200e2250f956c501d1a480e0adb1cc341060a04a5a10062355b94742f42594d3404a37d4c850e1542294abe23609c470f1907e2ea55156af88b44d514549145c4aa394ea0940562f7b49a48cc5c10045280a56304b7a8baa344e707400ca2250f9528508c3e8a752a16b4548176e5fc1 0x5b900b58bdcc3536b6622cfc15d68abdc92faa6100a4e33b5c1909c02a110030531e38dd12aa26a89ca2828a4a2a2af8a79289ea28a848dc51a8a7a59ed67c59f567e59fd432bcaedeb7e0e80ab038ae2c44a1f2a52a3a370511a8ae721ee23a9a685718622e85abf6f42b7c6fa990ab52aa2a39aa8e03284cbf89da17114eb3 0x3614b775b92435dd9460a1b2a35872a05a4555b659a14a3360aa38108a55fd546957053d8430a6505139208aff510509baa29967c164a394722d84c85218f117fc64515717bee884e18ea6528afb0af7000230bc10814aa520a659f02bcdfd0d953736510dbd992a652b9000157ad68a2ff8aef040309463429ab697fa470b73 0xa11ae459529879e11bca198030381f4bb623cd241790bbe8eac00a2228aebba27501523e092a18289c8580081ab6cb108c22900608ad2ca96450510a011b1114c2061e320fc18520d53500c08454aff29eea695cd4fe458aad285ca1f0ca439882ab6a99ab784b4a160e5694a247ba80bb0f9c216551795201980620242a28b0) (l 0xaaa8fbda15d4e0504b41ad08b82ade9008db1f70061f8bc30d5465ae1177058572a262aeaa090898c5e155f55b54e00b2a0103e4168eaf9256365329088a232892a972ae4a19021172c04a7ba812fa99502ad663ad54a6136a2d29f0ab0002048a096845a1544317bd1ea31a12b45ab00abfa820745453118e8b3facdaa51daa 0x272e886108963571d2efa9bac5354d557955e9406da244058011ba8b0f0043580c11df56940c107e0e29500c9313e551c55afc10236b17b8108c16045321192862aafa8ca8cc5be25d54045e01615caad48d651f16ad6d50216a2c42a32a161654d05039163a4020582d48d651f16d5b51586136a01328abad00a1200250aa2c 0x1aac72b4d62728a0abb2854ac8e641fab2a811101caefe80442c5d1923f977e4b7284fb0e02dac6aa272866bda8043e5200e944405488d0c886aca6004d106d71ca8b1309ca282a64aad2d640c107e542c22728b057178408480139ad0a046cfe559507ca796d116a181140ebca9fee0c00252089d6802480f94420545714644 0x8e905759684570ce4a51db4a512984fa8bcbc025f15b201a862406209889de9488db07fa8643450b1b2daab3a3f951824fa502118a990e1117bea5ad2a27aea719a8d145c54d543e2c0a540ae5038e62875c98a6523d1403a2d447512553154c9575500c0aac12eb2a294272bbc5ed433e4c28d87ca40ef16d52982da8043777 0x4e904659006bab005f1c0a480c017c0b1f1405f02429403514742f443967621ea32a01d6f45ab6c8bf28d04c8c45dd4654b4adb03323b4b57c52630614918cc801c85a5a1955471951ae95e51625ab5bd4c801c85a5a1945e598ef2080635adcfe50eb17b81c0e0323881faa01008122885a2568a504886231e55855a5150e50 0x73a474ac42a18e0948c86d01e9aa048a492b14f85185358ce87d04e55f012284aa2c9cb42860030f1907eb7aab0a8ef9b0a94013b6155ff42c8c952b8cef0ad1eab5fa52ae5acfaa51a32a11ce5525145d69b5b9563d4222464085b54e3110136d6d4072ad895e5859ecad605a55f11e2480b10e3a314e324d6b54238157316b 0xb57f0e8dfdf1801d1289011b28441a08850b33050a2e2b08b4023f4922847656afe1d1bdb5d955b51f2e196ac0a94a40a1eaaa8a4295e15064165e8e946151895435511587514142a7089043858ccb5f42cac3a10c0c28fe5a08b82188645bd2dc872aaa906981ac060ac2a3bfa152d4d24d53ec218e30b4a198c43834b5a12d 0x4e1d9b3e6bb9e2bc60d742211855e957c59282821d06825e825a2b160414c281442021a6a8e51387cac846b02eaeae96150212f84791e2217c25586d17cb3b3a29eae0ec28fa6558b37061f47a8a1e9bab12a8ef8657157b00754d16ac442e8a706e2141428b8aa0ab08b7923f4219214030f5b17a9a04d5243859f8eb52a9ea) (l 0x74504145a18742185f1429d97c7484b24242e2a82b1171d2a8aa19f1801d218167e37101c9057108535041418069557554e4c024d05021505575c13062415298f054d4cf700815b6114f2535d2f4a25a5ab1e06da38c0e056a162a26b52ad5f4a0ac586b167670ca62e2a0716d50566d2069412c22a408f12d4ab5aad8a16284 0xd943a2454190d0055b18d51f516a64d958156117704888825370622ecca7d450f57d56bfc094a04a50194868738fd45b5175589518a3cae92859f532a40a11d44af42d2cb71a114a3bb15c289110af38b4c02ae8a9e2ed463978a433a6314ead735169edc93540894285430afab18a8615c561d4e2ded4169636bf8957b05a39 0x74a802485c556af14957d58e958e540d50405415545e5030613f6030477c315415432504ff8602e29d954942298aaa8eb5fc261229c514c5ad8960f5be68fab02b23a0cc32a62ab2b4d2465c4216ae938112df45b51ae8d25c6260555c5b824444129b86f1450f5f554850ab6070030c817a884685c0066302a34aa96ac7a8a4 0x2faaaeaa8c2250391c28b6ac4a8885750b5f09aadb23a56415724757c72e3501c08540342d28044d58e558b53e56b2d5e4071136054645ff9112071534408a0a8440b251ad467f90e374cc29c6192866ab8ad30b4baad5e9f2ec66dba60a98aaa8eae29f0ab0a8646d9c5280b63d412c22b0ca132c70ac4ac87b62f205ea31ac 0x59114dc196a67b857b1506528dfbb496766cc3e8be28a1ea22b2cb4e285ca17aa3be9ea906c92806ba2aa8e922bb0b452946167d65655ab1526508f43542de4b115c8a44d50107105b993d550d692d7b565545b780040006d540d6780086197904500dc4ec5e1540564945d51991fae3d0b6b2c4a2d9c75634a16c69386eae39 0x2ec5109e723ad4eaa82b2aa0219337d0caac52d230a5c13400a0e2fae698a5030560b9542d47819eeb13d30c556af8c12837d2f4010061930c14655170ee495a58a0b830c28b74d002800c717ef38f972680c2c4655e495a45bf8615c8a16f66805502800c717d72cff76294de42ddc0010b541940045602001878ce552e569b 0x4aa3a04d52022dd6808c354c6613001870259145c78ce7717c885709450f6295880deaa8ab2aa02395431708206544e5a58c50d847e7808e4109cb2318a1c6b439c462979442e2d82019538828af4c782c0a67b8653e56494f3511692d7c557943365958e552d4685477c06521ada12feb22a8c2a31a8ccaa62b1ea18a994b24 0xc2e55d16a25a854f25551e1309191d3aa298b9f0b9b0085610a0a2e5c2e4c4b16a51eba7092ad28fb8860d171a10d48584f40d94695065462c043a8e5530ca6564b0514386ca2b3ab24a342ad5f450be4808cc4c92ae696ac36501015a854be1ac5930018e2fc2669237d72c94c4022940a0ac92a66a9e2ba45a57186495ce2) (l 0x18a92bb2b45a947a98c8c5255aa56f352cc0232a37d2a686746ea1756010c92ba80d943753850ba736c4cd44e51415bf76554027a2ef8992590c3650102e8c152f86b164c0060c6ae2fb14ac62f148f96a5552d58e562955345c2808030c98254456514f453cc666d8189428306d26117046bb845c5f90c2f5ff91ba0e959e52 0xcc5d79de332a03002c7a8a5015717c24540b51ad4abcba8f50c4a8b011261930190d0a31a8daa3c2f6534d7d5878a1008378cbc591d649519bd475919c9b2ea7992c9090d8ac5abbc0cd99500825c5f49d5e5576d68d528c3550b3d775abd6ab5bd5423dcca5a241088c41b15925418a329677a29a6a4551e01d2ae85e159154 0xc2aaa4b21a1a54065482946167a06b222d56a33ab2aa1114965d3414b1423e8d5cb7c2d64a2a2a040102eec2edc34a65d4e25cc20714eac514bdabf850943e5449d7055b959b53dd64350c14b745f0c317660c559a50380301259b20a3139741e2f16aa2c0432636a8d0a31a8284195ae078a440832ed47351e1467f51d59753 0x46fc4ad64a417297c671494718df803a9251b682c536dcc363816a85eb5961300e312a2f0c020e342aa9e70620466178c19898c2180114a0514292c909fc07ea893b10aba25c564c0a099c5719c130d6b1b24a1028c5808409516c42ada826330abfa85aafe05df90670fd574428a94cdc0f010aaeab328dca67ba54b25abbca 0x517a621bebd52d945e79ac6d58bcb020c8d46385d52f53dd64c4adab8be0900a1eab52d86aa0a844137a952e510eb25b154322f1c07292d56ca0604955f95aa074af9a5ca09d62b622dc4b319d0b7028c6f42a58a21d60b61ae460982453b816ca25aace2ef46395b64866ea0b942c557556584c038c4a8058a584f8a04814c7 0x38060030a0fdbaaf1b7ca75adbca337833b108c641f87cacaa8acd28a4726dbac018e109005464150154657c163250cd92ae33a68a21c3aa9aa8275c2d96a493f554754903c2d001600c0855309412d06b7fa974a0b07e59f96795bf94b9538f604ec5eb97e16eaefa961409d990dab0415ba9c80492ae82cd988b395800122c 0x2b38a07aa089a159d50588cab068daac4a726cd1f33dd0026cab928a6f98c8a107d28d2a3ca8bdf351f4aa90ea4904ac18024a0125254d94135049dca010145088305854cf77c16630456c95501451f2cff06c8a0063038584a342aae8bc59ad66e569149257aa720124aba008652ca4a33f8ac37145ed82dddbea05acc4bba1 0xaa4ea120d45582d68bc1321f8e1fea8efac05095f2598145365a8a3e9ba8269b2886a4aa70a11826ba5b354b209a18d05bb46577239029806136504eb95b3152432aad0af0896c5c335643428e1f80029988592431843ad84b1020c14685d8b6a1da45c21c1217c602b675799526a4100c2525477c0f532940e511d43232eacd) (l 0x72864e4580a120d4559ad6eab32acfe49beaa712c44a67bfc4128129aeed92cc6a2a8a3e0b2adaa114ed42310a98b672a74a09a72a21d7ab6829c6e3d1ad54025a7900bef34ea2fac2f9cc72c9c9a2722390122b0511544350f5453ccf070352256c451a962c1b8b2cace0b5ca94c008c32b451ad6662c1b8a65ac86a013915e 0x3af96d153c894a92042e53491619a8bff72817f65d50bf741c3402fcd2923d3e514291b559850136462b52a8202a0e0a3ca818941724308b822f06b01823be902898b410322de96e5c5024564b59ad6cb5ba8a66820e47c3a046298c18848ad9402b32864060c9a8c64f41519002c339486518d34639e28122b35add62c1bea6 0x883c7c338460eaa02830abb200f783a84ca9da826013898a26a864665485559142add463322a401967c80674d5aba5754d028c034a8a10568a82a882bb9f0e0ea7f1405147ca4046342e003319d559d5ab5b895fc2b83f880307538becb37ac46a013aa4ad42a76a09d76ae33912b3228cca39ce4a3cad2cad2a8054654e944 0x9fd5c536dd3e5a31460b828f2394255040ed02a0681388128c13152860788371816209cf85aa16aa53114b4425a221cd2218301c81a8128dc20591aa44a9c8a7961aa5aa122895b2945ad1ab42ad08a9f2807f68abf0a8e78a1ea728a3e9e28873baa90b12aa7aa09d80b69aa2412a7a98697748caa04a392a84611669519027 0xbd8f5b45512733dd536d54c8712b248012045a0b33a904b4f06d533ace4a46ac04449669530d48415f60104e0540494a65559a4a6a2ce0a62051563d4ba1c6b57820b454cf75dd0d6b33a846b39291aad4aa06abba2254e458aa940175190692cb4a012e87fa8b2a306d13f8d888959c159b54096735a3d555b45512754d5df1 0x2b0924cea07291aa422988a791da8a2b4d6c7aa24e0c28cfeae29b6e692824a8013e54594537cc8151846463c38066d7287c159990517645f01a0c7a884159cda9cc0e590a0619b51e147d567d5637402223b51ad6f82eeb9b405ec2359c95a95a40011085d1025b15460f85953951fea36266d6731080a29c15615695555568 0xa47a81cab756d94db7ae9443692a92a28fa7ea118054f554153e504d3d510ec15b5152211111a9711a1a144eaf62beb8d4221995685533473cc601cb662c35ac711643aad2ad72abc1117c19f58a11884cc1158303423b503948455995a9589d73a84e0c33555a66d0a848acfaee58c2f1881856e711c62828c270a2ac7aad5e 0xeb5cad74b5daa2eb098a6f9870c2949059dd5af547d46e54f17847425021c9556140f9a114990e8c604531860a46b4822a40bcb086068a3d79a430fc822812b9e471ab0c34964a504d0c3b28448151b5186e39768228c89ae10c1909c02a11003041fbf2a7203d7aed4d45622a06a452a37e176f9411ca972848143e67530d72) (l 0x5a95955a8c0e596aa3290694a8063e2d36ab3ab54a0910a80a09a7ea21d86b6b2a84682000d1415474071dcaea564db09056bd4ead72520a1bd41810143450552bcb2b3a0f968159451b15c5f6a951853a08705150d0c82906ab578689409a25e173e83b51b902284d547d48a5390472d3cb115b856e5467f5754db70915b2d6 0x5618061c8150bb97c20800251c10d28680de824518a314ca0ad90b2aa3992b29b056c5402313c01bc8ca585272fa086a29be666a35d6fc9a25dfd6ba86258dc0c476ee8015dd9618a72aa60aa2a847b215f4310cd12ad8b1b25795415c3140279108d647a922a7f08d56e16c059dd54b59815fb5b3947e59a543ac905147d9e5 0x454d45602d84b61a886fb5aab29031ac319c318c0100a45300c0c5f148619292906fc738644c2f409365328122915a4d6955a5968d504c0275795b3513d40365550e5b6968f5551dbd518b61b5c5354566955416015143d475515443b256dc568818a29309110a0492e20b48ad72a74aa102f918424b2a81400012652062ba4e 0x5402b2a930ab726fd467f09148ad80b612d86a21025c50516d48313d5955b695135551d86584c533351be8e740226f5fb80313a5e186aa32d7089655dc1617ba914ad9afe40056d95ab5908040209aad5ca03ac80a090bf64ba9503ad6d452f55b0b332cfab632908a43aad8ad82b0cb3035a008110cf1c24549854d94ca048a 0xe086836c1a11d2a7a0aea2c08a56cd4385751860e81c28e6df429b62baaaf2a24e8aa9d083825a930018d6ab8bedb2870b86028d9c43a0c1c259d55954db76ad494509148ad80adb2fe59d5220d9a87c020321355bdd4ca5572c80a04bda2b6a2db0aa62904a42290eb50aad8ad7a83443842a9d05e14a00590344b162274245 0x2b0ed002020147e5b50f20805300c5558e5b37967b5dcb311ce23a51d0b8e172a2537aedc5fa00cda54a003744f6b1d055500f302e544a0c6f6eca59fb409691540a0b0ab6cae2fb40ab42dbaa2b2b30a88ad76a6dba90a21c62aa4a827662dbea0908c22e900c0f520c7690857f8c7ace8a011637e2cc6812d6aa6728c76ea8 0xd0125e65050717c3004039f6998c8b2f2a7ac643864185657cc1245298aa5300c26815831fc1f0080a3ed0aad2a8928a6a2a2ac4adba8a58959b6e4900201b32aadaa92a21c64aa5282766adc0a1108c32082925e29c109559036a8c7b407e31ddbb290df842936b3fa924aba2b72b0ea871230a2aaa14a8da8c7325ea3e2755 0x35394236d2916b6ea91ab70a920aa7ada4b72af46ba2582042504ceab562e18a2b20e9439510158c5008c58eeab22ce8b55a93ca4e2934adaaae4a47ad00a01278224a3a28d8a120c81b10e8a862861b6dbc6b56e5c765b594380dcbf910a5d102bac2568055d55b856e94df5030620004d7ac3aa0e50e2879232a003744f8b1) (l 0xf6d549a55f15c0500866db5b796e255595aa5a1148c52394915aad57756e94524108c920b288631c70aa8282769adccb213c8c9773080221a8f4a0205658aac3d7f407aa1e2b4cadb3b1ea38a1c9d2a192605d6da8fe2c0049c61f1a65147c52c647908fe91095b78a49649100067116b6ab72adc2aeab41ab52abb2858b3d45 0xc2a2b28aea2aaf863300638bef9ec82ed1ce8064baba658828e0022795bc02c07b56f54d651f15e559d7641768655a5c4030ea4512c49470e990ca70ca36568040b01ed49456f555e559d42c5a0a29a9ea39ed07f30b3fdc64fb7d5850a8ad8d00c8387409800c6f555c602a0eba58e326df9038137e490a1527d5c856f9451 0xd1ab8ce29dd0aafac1eaa9a8876badd4b410cb78a39a6592a92daca440e652319f002c1253057dc1ed6af5e9d4bc8040f6adc2982870473a65555ef197ed88963ac0a7a0c2ba722515bd5829362a32ecea07951c91d065ba2e7048a589598c248802094391d41d1b1966581474a8d035a1d685449d5948fafe0c61266dea8caf 0x482ac2b1f2aaca09db2b762d455229b4ae8a4306658020cc772c6b8e18c40504fa948bc532050914fad44b51ad48a0136d4a81f4b31a32a1ca9d3bce167292b5ea514a8a21740808a2f5090f5af95f61b6a0d0661a50256a7eaaf48128a293eb6d2b9cbd025114ca048a7d6a4508aaaa01f8d0ab62906e0a807472c78aaa2826 0x706759740c45abc24542b522d4ca339c338c337c3f0627548ca71070ea15a915d3696110e172ac358a3e9a2dfc09897a8cdb0cd72aeaaaab16ac32876b752807e3e1295a0965b49c1da0400315568caa2ca75a9dab4428d88561240797982dcae1aa0de632894debc61466986679575d8cfac6a520c03ba95c6704b4aab3a887 0x3500d642656095c7503848a98a8c47e8419c9aeaa6dbb82a982e289c31a9462350a19ad5e75a865856a97a8c6ba217b40c23a0532ba0588cf3706a757b8ea9c11659483c2c1ce1c2e55ba549a527157e570578822cad819d5a0946419aa311e22d5e8dab7ca398a3f2fa77833a71d40230a8d9b3a0bda19de29953050dd7ab4d 0x544304ef05b8d04aae08057f036a8d0b2041a0e12d46818d9fc30be23890cff2ea9764742d2532848a8d6a551b14e024aa521595b6d6d8567957657255c85e013640310c480d433edcd07e04c19ee6e961ace01b8d99c1629945522540a857394de514e7a5585562e0adaeb472ac4b3bac24aab28876d2ddaa31b954955b8949 0xe618b6a2f284c2a94a151a2e0383f003010344c4228d0f1884092326dd60c510ff46ba2471a13d5abf14b3a0d12a95c7500a4ea21071440a8082d96c8e91124570542987014e3a9c0c2d4a956016ec526d5785e9505814eda5147e440d8900025cb5a396425719c2372ab68aa1292cb5aab02ae1ab88a1924b25595569463b7)) (n (l 0xf759d96e55b1d443005220ab31005fe86c2045b8158e5cd15ba75cac45677aa88c0c1d4a3214a947baa2eb63adbcd8cea538542304d96b4fab943b11d6be031aadd33357ad62e566f829fcf512de6a181b8416b99a88119c5679acd6b372cdea5184601ceb8a1396ab02be0998baa2e2be7d6a0357588922b6b0800d5cd0e805 0xb33fa674b7dabe28194672859ea20461d4a7d4fb59e96e95b95467f559493321ea15c0d4ca296e5581518cdb718d96a28fa54aba2e4621846397fd606595836a81eaf2b0ad4abba0ac060031999eaa7d2f5ea9951c92faa605311f45bdd5e653015442cc83d46b53a89a09e2a3e7ba9f8b37ace4a518853e56b12a02a1d43c54 0xaf4dcaa3be019096d1518ee5508bc2ac42a02b6a4aa9b002d01eb5395882ae061c5b9162a584557f4acac2c6f0092c385007344c29b0d4dcacce5bed5c75108100ccec040d1a9905810b3b243eaf62b360aa856018dc952aa12a4c2e22a6c00b4e50ce5bed442a9abc0aca2834b435f90259dabb052b261484aa0cadc3115728 0xa308d7c5745403b35443248e6840a04080ba54eb502f688087786917f0766866706bec54003d12ab2b262581a6162a58455d251a363ab65bac2c04d41256617f50b01358cb0a91679401cd130b31204859b03d1f49597da8e49441f8a036e62504ac1ca10fe05f459810e49665f6a7d0333807151c14ea1cab6c23ed67a519ff 0x5a8ec495a0afdf25e80962af06e0d426a1408007709087c07e55805dba000550a842aec68f85879cb133ea85aa55f05e79ce3b65daa8592ccaa71285000c027bd5ba274a096fa288cab37e57e05883b13c48f2513b60339265e2a36e01aad6fc5081880c654eb1d370a2a88ccc460368ea09449178ad433f150159cd67759e14 0xb9d48f51f02d26449002c62ca001295c095fd70a13227790f80cb62d1285a954d159fd6ac535570156050d273909f931a40d5d2c02093b0662c1ab772dd4b55ad58a3a26e0dd26a175800421460be5598642a8811875073aa9617584540029c1198928d230f8e84afe5c20afd288c8ad49da9d68a2550a9daa4ea2320c76fd29 0x3008d2dba288a097ed3ae559d8814d60eb510300404b94d21b4a34bc3dba52b6c2db8b1fadbcd8cfc53cd64e5b75406724d7f5b5d72310c234cb7aa319253656485f0915fc896ab24341665477a991436ae32bfc169dda4807720b0033185eeb2e5c2ac28608a34addd2a30163b9401c4809711475dddaa6bae06a9002c0b4 0x5bac3aaccabb8a14069fa6630860d05857d67a541d4f2da8322a7523c10b44bd15ca06069d8564ccee505829034dd4607153e0040d330183af7dd2c6d67a5bc54fe517fc23c93bc4afa9758000692101d14a8aad582542a8cfee4a98619a600e20c0103331187518056416b2536d70751f3c637aa9b6fcf39c76cbb550b24c94) (l 0xc4aac96315e1500c7e55187920a0de2962c8a0101a3262b29052c943b576150a01000844ba3058b5781403be95c250415ba864633887c729442ac2958950060ea20aa85adf2b6da8866d2a14168bd63e1cb5425454214c410c2c42a180ecd8d430f4e952dbabde0f453495924cc96403aa341e2802c20574afa858a91142de0a 0x2558008200eaa540b40319988c3a879ad54e1542d5115471467f0cae2a214d1b9676ec3e4ec73d5b232eab3a9b6fa985846d72550415e290492c52b12ab5f8c77daa659057956ff5b8572310c2374906e3aaa40328927123a2af2adb6b132cce8b35e8885042342b182c4aa590ab1cbc48e7aa07101aca230ea220a010f350d2 0xe1ac61abec4546ad86abae841013c539146a99335b896695b1a0ca7eadcea033918a599e28175610b7af443715922c89f91a150730c02091a9ee91486fa9079c64a60ac4ead1abd0bdeae90786c6a58efdbc7999ddb7d5c554060b85a70202f24e4518428186e2fd30071060080eea8454051e3c0873c0694d086a381c4bc108 0x97830887542d0461e6b5538551154ab19ff92d8545c1665d4dcacf447229caa22ae22a91291874b4514547b453d7fa144c4114aa9ce899d84e14dd58796235af15785087d6f5a98de01a0ac2dd44053f0c221ad61d90a8a6a43aa168232b55385511519fc1e47a218ea68daa38a3938bca9442174de15e29ffe3b251153a51ac 0x8759b14d6948558579c2cc3754461d445541f5dfa88d59357a14035a1d3b566962658a95ca5371400302a2558a55e75362efd566b35a57d793435ccff28d6f290a6f23cb6eea3c7704ab0cbbe40020c583955a5b014202cc36d4f258a573311875134272a88aa2cb442d18a51846f12195c855bd6a63780682b0b751014fc1ea 0xac4c34fbb9476d8c74a2d72b34ae70eaa1182511754716420ffa96a3ba50953f589d62a565d5ec500c6bd93e57f8e2a8b49b91402a8140ba51980fa549566ad4288aa35dc0fa0a0e136dfc05e180c6555ea59b5106e6280649a5d7035118dd115561d3c8891549500b7461d1bc8002b8ab333c08c3a89a1145465467f4f1572c 0x25bc74c069e2230d56959c50d7f0343d9158473fc349aac84005054f09456bad76a2705fb3fe306872c12a36a8e2a3ca8d2c24ac326e937a5454002fa963538d4e451187531a58c954258b547cf7654f34761a158a962858c547312b20b22d5d153c95863bab8b46d6dac5a5c81f006115596d0ee820782b331182a1195e7134 0xe90a85fc8a229d0ac92664b201d5722725520cd5507df2557d595557dc7c2acbb56f32522d04a28aad1a9daa912d36b4fa8cfeb96482e281d14b17a326262988a0fa7911968d5f353cc6239f4f782d0e7d31d5d98419916f3518f07528922aa62c06ab5fdd5b38af8addaa033f8a82fd964836e55d3584df2a01e16b9188611d) (l 0xa472b38af8aad7e25372c32115e82628e8b38333aaea3e05a28eaf30ed5a6d467fbcc905ad954451dd7828322302333211146c99bc0d8f034a5829a1b1631dc7c2f0168f30ed519fc0dda56a361db723d10d83258a7fb894deb38bcd97f8735e3aa51c6ea21e8e0c5f89e3226171406ab4b00c326622bc88cb46a29e4df45648 0x54f50cf6cca81db89d4237828072310c23b0a45a55e4b3ce90a41baaa0138036add929d5e369db18da30a707a846cf2be6a01ddea21d6413622ac01b3e8397520d9b08c5114a34716935c1d58458314985e9161ce0ae2c54005a3514be8ac91641d0b723a65480750d972c0aafbef03dd308a7d3075cabc754a38e141246aa98 0xad153b14303141b7eccc4652ea912d32b4ea947e5224d40a7f4ce354940edc54b79ade7d98dbb128ab5fdd580ce4b282483765422198ad4539188788a847796895f7500fc95450ad59cd750c2d4a362546dbb2ae0f508ed3e423e143006b1b6661d7c7436bc86006785925a80531ca0622c52896da575d5aa126b09b10b852ce 0xaff1d75168d20280c69862c0c0f0acea9a9569991a88cccc7cf3b97c95d316403aa744c4200d48d511a6adaabf0a6df894dcb1776c52e1aa518e49355495bf525156bfe95722562d40fd93ca5da010371cc9bdea64abc807d525a957e54f3309a562646a714cd874370c1a7c277cab16a31e1aadd21a55655864003be4b5adfa 0x7390122d85b296e2b7ca0d2d0d7e409676aec14e008b04d486a7aa9f2b432812ec12895836e7c2cacc9540211cd8b632b2ea49ac0c4e2aa0d2b3cb902aa8ac62e1eb912826094d97cc4e9692a9f29666c6a16edca2801b966e1ce0ea288119818f163a58dd47cf8c94f05629912d2eabea6297a32796c3e91717382b6bf2d0f4 0x8fe6a077c02256d3abf8a018209580db9f6b942824c80449358103ada66f5b2559a555d450fc6141d56857235641423d0b1eb892e4aa0988477dc9c97f5608ddf0263c596146edbb1405aec90dd704bec028dd31e7b193c2414ea373cbe28546c14c251587d23619b0242faabe2aa2e29789282aa222db6be624cd5215a61483 0xdac7ebc80674ffabcca573c847c206b1bd6f3d059fe723ab85872292d62eacaa8188d14aa5b895df56a8b0095526d6131e5306ac40c60169e650f85730358e28481bceb894c155fd402614b4956a53154784870d866c090bfaaa2f8aa8d6b8e30c11d4e1500995ae58b44ad6ca7aed6f5950d606f187347967a6cf859257981d 0xf53996765972e60b98ad76a091bde8395c5fc6972852755e35ca5467f118118f9ebd6f72b4aad62c02a018278bae54b3a2d9cacfa9244396af255c508105000007a820a6f299439572d5cbd68d5ae94fc508f82d5ac00a01e52a4156d49c57894332a1081d4001242c98a7fa81492b54b5692952a70a79297c981455000626b1) (l 0xfa71b5cb966605815951ad189f0e43bb4c90982c89e14681bee6115207846f2b80b02ad27925300c0119b6e1634250abcad41328bc8b972abaa61b4eb99f46a37e1c3b02e2400858a8152e54bd53053cb70858c596921201153293bacb97315a396bb59a83e05a7459faa80a83be840c20501be64f14be4082954000aa2b128d 0xb796511615f495caa635e8a9a84146ddda1c59f6878dab2b222e5cae1fb32b8e2cf2b69ab48b8f2c82a7befc7501fefe55a3d133b11fac94a10ffc5b1581972f5cb541338906f42924030907e0ab4380c9fa82696f5037637fc7b6c6fd95856251c6be82b8d47c1c58b428880ad24a04be3cb092e58accae5ea33faf5be4a11 0x8855b8bf8facf2b69a8cfe52a071040ccdba57d147cf30c42b0ab48ab5f846d5ae38a7fb9e8905519973251509aae201905d0a26205b14f15b800da0b3c460e54454e0e969aa8a83c56f2cfc1fcaacac88a33bac2a0524cd5355fcb539911192428f9e4198d39074b4d5722f1cce3ea7f2c90a0dfe5ca8db8e077a48f94a22ae 0x88ccc147cfc7d6795b4d5a4519fcc3009faac82b246f00d1640503c5468480c2012c1ad9558a5961798326291ca6aa99acf2b69a8cfe162a554d14f2cea4d401047827817365ca568c044d959f00601219ef16caac52b1eb0ba82ca65277599ae6cb49ad80a0d22eb1d13049065077d080c68c20503ad5415cd57365d196c051 0x75d71f519ffd54c3010d910328323335cd96935b01423075c0249974108870a20d0561b0a30a9f82e01218955017d353ca329cc3335f514b0b60283464d025a9547299a9e5a80be9a9e530c4b940c2d8a4600a489aa0eb6281485c40634b5a9545ff329722dd2a7aa6112f04ab168c3ab0490254196935025f98252a0e208199 0x68f415656500e44a33faf5beca00ab68b04ae3eb31b4ea163495041982e64ad6a824b0520deb5308061104d1235a618384c29a9943b540266ab9bae70b4aad84a11800b98aa04af504906f52964031c1ef21534004949e6a40592566559390f3b438c528341586c28c2a851844382c3b21510eaa6a42305a1e583c90254196b3 0xf01d6825b715ad520cac57c5522dd2c1ea01b44b92ae70a09ae6d40253d514b150760f9592564752a95f056857245cdd4e22a0ec0ea90951c360050f4bd75242825be590c94b272fac870b800017b3089c2a74a015007da93d5794dd16c5000bf29fea7504648663b42a140212a18253a8560f2e7a5b563e0922d0f2dbb5cd55 0xde10653c51f3be4d8407c438c901a2c89f91a15073e369f29e59e7c99843e21c0685c2f2679984e2538555071f3ecafd843930db450b0bd60df9fef03aedca041925e793429ed2101c3e621578034a98038a540ea8300403a8230ac00085a23c3cb9e9382a85acb8a87a8c728508d915ced47233f8a663d3d41016ca41cd9451) (l 0x998460a788cf5d467a40f690656494b1462c864e347541bf67963e3e558e274aca0104aecaa9a8f4b1461c28119169dea70547c0e236a7d959da84452cf40f8f650b4ced43279a96150b59717285cd9467f3bd3f8ae1f956ab7abbcbbc0ae52d965f57cc532b54b0050438c9a8040682b2bf57054e151a96b2850422644acfc4 0x2b157751f10f5b0a128a9411c21600d18947aac7c4e00133d5cbd73351c5ea756ca59950f89f1625fd52b15da66eae1f906920cfe210ad56ed610568d41384cb7500b48b932e72ac108c08520df254c80658052fda43d2c511941954620aaa9ab786480d164468f114658a0e2b1d4a560e15a90760fa676a42f838820032bda5 0x65aca86294014561a61f5b3b086a848077dc3569561e5cf545238cc7da93d6555087f2a5a116de56bd738536dc67f7f94230255d952b55f356917275ce94130a057298c2c0870f450080d3315b014e2538146b582150a010059312a3e23a17b68284a06180d05b53287aa9e8a9c00267ab9f2e7eba02d3ab652846835b755ae5 0x611816a0b262d47c4742f6d03eb28186388a0d00c1943dd40a59fae80ba0ae84b4fad98a2187d413a156df56c14ae57d15a65ca173b508c0a5648842cca871bbdc4d1849472c7a4aaa850c38e1a9b6ed23aa0b4f71128a3e1f157e5f3d5108a58483d1a02d96a7b2cbca0d250080a3e25e50f5b5cd63840f2b12a7659f2e82b 0x156e542959228c5900ea9d1310aa43847218ef574561451e92aeb8a052cb028c1ed0506f14b1a4754068c99d8f2d3fca6038fc180e65169ef2690563dd4d333f5541f1615ea7ded387ce95c55b8cdb72c087071d81a30c39546e53281234050b1c42015e9412112e96130c960a41bb6afaaac5a6569d729504f3c56cb7cb09a8 0x53e55115495b156c35b197325c5172310c230414ff4391d010fe53fa4f1567efabb57bc0209f51d6a7e4c5aa805bd4038e2dccb76addca09b017415bc17f308ea8624a21a37efc1b84c281b561aa8850940e5b055c85b1173053f551ca21e8afcb8c986aeecaedaa8aba0352b1b2975adaac4abd08ed6324fa9e24762a4c2303 0x6c7cd7f0246151759d165e514362d3445b39413902b47a1ade4bf99fee3ea0855029905d0a396db1cf6918545d66e42d34451cae641dba4011fdbba16ef58e152ac729a7d54023b1272a15fcc280e7c815a36455803148bc02cd0d6f25fcc727a2659507516bf3f7683f9f9b1395405ac72591c288ccc1b4381705729514544d 0x2310c2305962057754321f6b0b1280449921a4ac4342368155054191508a7450082c6d080a8595040b8a51830a606b02304d412c5a39545a506a14543947f40b258596d6420202fd403013445b39688024f6312aa13b32e96baba16ef5bb567e4322824b96f4a8fc81e521072f810005715f851f28ed50aaa200961a6ee85d3d) (l 0x3804e0e7f2f2a39ec39dc39cc0eeefb5d3565651cde1537fd63ded1e54816e447fec735852dd08bb1a84a9cae76b9188611832a7bac0aa2c04247015d5301854d603049108a972804426abc0d1a8ddb1cce455588078b500e5504c5a9a3536522aa6808047aa807e247aa9a09e11a09e10baab578e630f9e332b99520fa54f9f 0x4561e8b40bfa902811d8368462fcaee140110d9d6c45a301624a58d973b506d22aac1a608ab013463b3103ddc2faa7a0f42faab0a90c74b54d43a0328462fabf12fe8f408148638041229a38a167bd420d7c597965c597566359954438d55be3d05a568c05899157b5f017b8475a2b5496af408140da5356615d35665598d4c3 0xba8822643b36aa41bac903c47714142fab2c0d2554a916a054f15405a8d6a25bed7635add54554a94f6000d554023189c36b9ab28c49c1414644a842a1aa87aa1cbae284697a5d757605d857625c0d637501bc8352897515d4d451fb657435520cd2bc40514fad44a771275d516de5a1540eb0d34a53d95990c0cb77c28543bd 0x2a17575d6556af4bd75c58e9482f485019de55225412290701941d4900c447d58d40a26c59bd71a630949331c820c00c1eb112bbc7ad63050503a1c837e2ead719b51880a108543575d5d817625bed4035b2826e456d575a57e0500020203d80014c51d067195f8566adaaf15825265ad96e459dd28aa57a3d8996bdaeaaa20b 0x891abc00ebab07fa847d38b95eb509885298bf0eaa46b0e00a024bf083032f52c5caa4395c6cd7305d595ca542569f5c7d482405072090af580026272a126cf070ab0cf70ea8007994749afc2ac2090141c8242bd272a0507479dc65aa3a2ce174e2fcabe440a2fe2d3f20a883f0aab10b15a80494872b821f8d210a480623c4 0xc6a41cdd6a6546d4067d654263a2a872a22b932be4a290203190976052414c3b7ab72bf3a0910f9b1895debf32a2150e8f0048812d81898c0e9b3640988728fc78081ad46b8c1e007c4057930c14630aa918a290bd472dec500970ab8652a8663108a56d141c396b8fa8052351d10e00a024a190e9760003131c8244051b551c 0x55833150758cd54f339582c2603874d5d2544972756954924036f5c455a455a9df372d49151d4e8655035f4a20d0058e3648ed79a7d087e5586501c388204868376bb52edaa0e1d2504809028de28708ed4238f1263648e943800ceb10ea3374a8121d3e2b9b22b72b8e163023e96254af003ac7e55841943241720ae9ea9b2e 0x82206b1d5e0289319044a07af1c28ca3912e57801d63f2ac450a67aa14afaac58afbad129a751f76eaa9a2aaa79a0a09ec8004c75151254556aa5ca95f658e5512f2515fe5a05767530847515d914c8f0ca040a0f009520eb8c1ea58e54837a21c44641a4cb0486aa6b2ca63aacca028f80161a58f158e706c7a07926582594) (l 0x5164056501c052996e028d0071b92c8eaebae56a480f3952ba8bf5a3b97f0033a075bad345711353855d457b54f2712c78a480623c48816f4438b0552e500a0a98844a12e506b78156228542548267fb86a5701221745236550647eaf72d759e480d61d5c801328f94be00cf9d0eb37d49914f6270d4ae47eadb3f3075e3555a 0x553d6748320e0b40d14e728ebb4109154c206a031298b4b39a01c7801d63f0c344162e5389a40828651c64a6c2991fc161110ac692aec6a9536750988c2a34a8dad60afe2bfab1fa846b5395092d49a52e57685da9443148285256ac50616dc649076a2144c40a0125d5b6480a0317647431c7347803f0d154315c058dd62a53 0x5024aa7c5eaca01c6eabbc2936aeeae62b8019240019451d966c10dac42b43086090d915f9f09d007e3404119544b32af9ac78b212920188f100257a1934ca2ca43d971a0268b45901855736e298a0d1e022711aacbe10ed32f2ac8ab496798ec70ec30c4b000ebf20c96839ca06a031298bcd0c37803f22e54415fb58f94d85 0x844b51954743a0e8b21089c02d453941a56044d65fa291c2a8324757d96bacf2416b12aa0896838006beb505094e5fa55601f91828a4d754495fd58d15ff50988eaaa9e01200951dc546951c5ac9732590545308daf55a9c124e2baaa218e7595db1606597d3bc65148ca1fa9c0a3f6c68414b1228ecf7d087e1aca88a84c471 0xa41d35eaab2b8c29ec0000a1255e58c62008d702343b5dbd2efeb2a2b86037f15bc8bb02e84a541e21207e56485bd0502b3eb2128049805a554bf5db9451f188110cbb2a219675d5dc168c50d3ed5f62040e9a8900d76d82b062abbd2d7aa93ab2a8c656c111a890eb09909d3eaa3b4c119114900c47897a1965d42521f0b8d0 0xa4a887bbaeeaa31d9d56056996c8537568e562acb8b8fa8ee70443fd201b9fd0ffb8083b8d7d6e6ad1c6f5688067b1a946a60168e10cfc159065d348bb9aee4b5ead9068d63ac76fbc3acc9a32aa25200808370580921212c76d8100286e152556b9bd2efeb8c2ba4001f41293aaaf900b24bef4240274067824f60286697ee4 0x85f726f95c3534c230d032a43765d2150b710d80a510d35087b1a7500c34acc5209fc90eeb0d426809167559946c06588e90842438057cd64b500e8f4b12846897f8a3fd4fea0243473968e56629a20d3af108992b8aa41585e8b1a90f09a2ceab3286588e9084243805a3d2c4a11acae067cb6b2eac67002b872c092b5bd3ab 0x3a421090e05633a3d2c6a067eeeafa2c98a01ea8b55201570e58146fe55adc026f2d1c9a75b256c655855655c817785dd94732eaed0a10aa450fa8d40907717f4480ed90300a410541a8d1aeaac02b8ea3c0d9e187562964438c1617aa3bfc3becd3aaf4877bb960ef310c190d718056054777bf34cd28e0268bd200b2885d19) (l 0xa085320a4152286a0f0b2d0acb032c48702a067b46e42e78629178c880b0be52cff542e2722806fd6d24017a1afd1ce8b3f50f07175b2e9094d42b8bf0d042dc09a6b0b3826ae303d6b49adb0b31aa1f9a96aa42db6bc1784a8a5a05b05751528869a843d8d42902813d16aebc34acc62a1611fc91469480d4268b42acea1962 0x64a9c28469a35e1d78a5e2d72c50c966605db1650500ce2a72dbea7738b51e2e429330cd543410ce2579470ab4921b9388bfba1ad712a1b6ff64f5adbaacc337553170a1c0a3c4c010f05e215a0508d4baa176d35504525ebc22f06b2f28f0f268bc3ab205c550054029c0f5adb0aed2f15cc54b5b6d70956814855a8abbaa3e 0x1d70cb27a11d32059974318d1840080c0e3058d72ae2a02edf6005bb8230323960f1f0f1b18c99866eab328684a8877ff098f57b9409528198674ab328684a9cb3f84bd27b94094cc33a55994342548e50a6aee06435cda550e712df7c5005d715c814e43f0aa92ba7c2a9a6d628242272298579433296b788c034cab56ba5aa 0x450dc9cb5d3d79426cb4f0234d3af14bc5af1abc7aa12bf953836057cd6e05e0d5a61fcbf3c455a8504af088c7e69a35269cfa4ad43442dc27f215592baca844e751e56a39396b2c2aa0f2759cb19ad2ab6ae50ae1a80cf04acb6a19cc8a09ece33f963c548c4ea795adc33832ee0b9e32239ea0b2d05b354531e4610dac2301 0x6a1b37654697445b11696558d3954f57755ded5d351e6e461e4a578962ad120999172a520bdc550b5590799a1001477d575576d7fa54a266948ea1c18ac224b8b0424a1d0a4d2a720ac9ab156f0aca4b27ae86b61ad074aaa78a611d050600b13654f178b5e3978f5ca1403fba7c959867ca1a08c5248531e5e88ce752036210 0xdcaadaba7498441e8e4294e54d8286843899287c021031685592104acabb2bb8a051e057794fe1d0638930c846ca5c500e301a10a2ffe87a19dc5208cd3fe46424e542d63c3ab77148233440b7fea28d4943a0af3844a955fe262b089fda4a01a23e504b698aa35880489479fa73561479da525ab843212b5abea6638a0e4427 0x26001e95565759654009a515001e579d5710ac44a67b800b3368044122405410498f2abdeaf8a800368730ac3cab6aa0a932e1d51e9e000e34552c9b424c0006d0814a4516046340d8747bdeba187c92565a3687bd427dbb00e1322a158e66dfb72b00aa544e548059ead828059180d1c12a1c49d4b81e890d47a58fa4f02c 0x5268200482b5c1ca31909e0907a98daf5ed795552d5103d0a052a25d415bc5558006c8734750d119000b9be6b6ad42d6c08bb88ee08652eae459d150e7575d8200172a8badaf46e24646f163e56f8202b44b0213c8743110e23e55409714819fc5a90615599d6e30ce485717e08598140398d56af24905b64b3bdacccaaf2515)) (n (l 0xdd8bb62f445c0873a00119605bb975d50c8c86915af5eb84d2395412d5085bef2bc62ce8a13fb47921bb55496cb5b417655aa92c3faf955b196c7561157b5109a64d103dd901eb61eae268d7aad8a431824b0b294c5f6f15745b4176550889429854307291cbcade2970108ab0821ea99b496aba89e35609921bc5003e4b163e 0x5db8798f6744aa002d01c46a836d05dcb0a3d8c3d7c2ca54c0285aac8826c01599c4c72000e004e2b90802bdcb87c960802443005e084b8fcde65075c384cea222525931658596943e1c0021c62c88323d6e5515436700a932c36b2f2844124dab312813ee2fcac9635ed5475d8d78555ed4a8a9d2d48b692ea4b0f2c3eaffa 0x39295dae83119a599537ac8852579c5e6d413382b28b4cb2bc16256f429c05596b8587005063031685592605840beabcca7f25c3e4a9319c4700686fea1b38054855265818b42ac90817d579965c3e4a340c824c0d9c02efea63a48d47b59bf7981473689f9c5851409fb40cea38e66599d64c50e01f1e8555961c0141880aa6 0x50335a8709415ec50280e20255ed2b4bab2c44a61b8d5219c98b33ab32a715071aa2cb8ae02aa6aefa96ab578051043888c12f93cf3cbafab6ea1940d0f6f002f3300436e9ae140a3641a009c99a43633ca4a402a0f27a9527546b96d751558c4ae2af3f5e79548551979b5910a52f3abce2ce2ba928386f9532d323928806e 0x888950526c5281cae0f7b0f774dcabdabf0a6a2b85089b550c94165a1a86d03dccf02830221004351c6ace697aa64b68acb4af92a2403272c28b34ac1cb332807097b141c406babab80baaa88407000cc491825e85421d805f4649935548559d5d3d815b85e69741534e6b580d5ec5d4d44ac1b753179f55abcc80079d510c 0xb00498c9c16f396143e595884351c728803e92469aaa74badac4ab34ae02a92286742045fd57b12c2b460103e084a495014c5a67d346c01395801c8af24b282658010bc3861a11758b150e0f08323e0a45fb8cb31689c124f2b372c5eb35a80604ff40a0110810051452b1cfd482f86594d7222f4b6ea857b970fdacb497d524 0x1c52a49d4aafc2bfca04f8c4f355abc82e7f5e3558d5e9d40670c836a61a016d2e917d0f8378096c4c6b00ab463dfdc32004e6b182bf0a0516a5d8d5f750281026d541817805819b7951e5bf958434082940c104300100cfa0a5003711484036819127decb018178058211f350283c259575e58b1418004b1d7261dc44846403 0x51b0aca92598c54950c468001d912c7c58805332a98b18a8660515d5d8966650584961104e4c4407718320092ec0831a2ceea21bccd408048d3c550576259c170854ad4a3a1092f6052d1b9ab022d32ad13d95b169014a02b3e9965b68bc30016b68c1639aa20048134629208b162c66a4107c38fa43c222fc1246cb2d2ce4a0) (l 0x88997f1620ca1a15392b158f9b0443407f03210087cba3e466fca8388414c62a4bb2ac66a0b1b85d8941c3f2a010181783cd7ad5477fa95ea97ac59c94fe3469a240960ffea5447f27258198f0eafe32d0e8455aa8efc2803f4285d9013f4aa46b1f2620370720300b4298ae5241139050a94e6006ca9b061918551f1e17bf91 0x95c0d086a9bd76555494cff088a5864e31eb4856025d1d6445b8e1f59dd520597d40cfc0d7175c8c444201c58b3f28664d1334e02d32a125699d2ab94b195bd1187115c55268b724b095a42df8f5e896585c0a13f97df47aa12a42aded6eb5b796e65eb0011c9412750d0a7aa1c9714364104dd66b58ab68d4b4a81abab0086e 0x122498a30eb56ac52681ba705699509ad2aa8d2806037496e55b816e75df169d4013d4e20880920774da908802b8918fa70c9e3e8ca32eceb3aaa301f3e1b50ffb0d761b10a54c96522425e37ca1a29b5d6253d915a487228de425721353a1d18214b4d2d7d76b507bc025a528529043e9117fd62b44e591c076021948436015 0xa71c48b3e2b8afd8ac54b3faa4ab18ad06a19cc8a0678871188403c9d7955ea156afdcce49333ad04b8b10547909453ea9e4882ec81b29e43ebcd9bb806215a541b3b040899968153c821745200ae8e14802a8a8912a2aca36fdd8a882c255917015aed4404bc97550e4862805a2743d00530fab42c8cb5e56bf5c28c72b5869 0x78151db6018c13200beff14e2894044f98008d0407db9280f586c085522c0ae1850d086a9c16745da95575af15638d8772135589d5aeeea016da8126543d7645460df0343b0b4d27117665db1770508808a932c30a0f399ef09af8cea940fdf8ce214ee0fb36ac665450fddd402d9cc2deadf0343aebb3ab88bb32ed8b0c2a4c 0x167950d8b5026d8d1b601f7c0fbf368e87a86c1b5764461bfa97df4daa48fbb0c9e57052e4c58fd67e533de3a57ad5c5f81d7b85859409f20b609ee1a586167055656c05bb976e58ed49a06e9c65a65430a8fab4cbf942e109539270710b0daf405c15775b09708543d453722adeb55194580eea58c568350cdc5f75d6e55bb1 0xa6d2955682542d0ceb1e4109a14dd58c31c06c50968359a15b6630c701b140589550ac738815a271f77f9c32a5725851c10fc3056aa1541acbaab51905be00ae9c4111a74952ad4ca0099f16fa3b6a69f64a8117de4e03627aaa12d06b2ea85696a0e08360057188b7c015826255ca13e2a15a4639c40b422b44f499f940179d 0xb13d55096835810890f218893e50d909a8fd349497548b499c870b2ba006b0fcf526b7c0158d3b56dc7e5802b92d06743c4ab9410ad231ce2054a8ac2d08ad13ce8b3ca808a117b963f59354cf79457955ea167e58e96165dcc802acaf5ab8be21c470331e4f8a3f1cd4a00ce44524c088962b5087052185096a0d882b00d228) (l 0x8f46a2617114bc02cdb9771500f643d580270a200482246580c0bc01444911898e42c4cd2c590c284b52a243620ac0348a29b4a82584d47f189601400ee9288e791888b50b0e6489a8fdf24c1fb654fe7c5713c7eba83597553390eba006b768df005601ccd3a4415d0966509d967c500df476d4d3ec95022fbd72595801bc1 0xaa3d8a90af28dbefca825a27931667500c01f8516c289aae0e01144c92ca7422bf2a0c0f222435020149553954653507925e4a6c929a8701422b875844d2b48a377b0af2bf2a09689e82509fcae498a0c1f954484421006a14b552141d700e6750b1f985ead42859cd2755abe7f5a8d265a08191183c6a52586d403da2a06485 0x16338a56a34a541c74b14e3b8d2a59a17b35974f7b574d7b55d715ef5859403ccaf58a698181325c51b2aa3505285896c007f0144997b122c9405087ac6c4e2abcab24a21686234089640276b4955595a056b2c432357cc2508a294d795a115f95060791125403502014955394d41e4519653250bca91aaa01a8a11f33ac2b4b 0x50d091036fcf2b43ad10aaf11750550deaa4499a5c43946846cb41a9b6e1b1475a9102a9334356438a968151a0856918e712ad06ad13ebabdd2f70bdbabe0b0eab05c3eaf98d8f198389d57735901403e1b0c2ebcd2f5aa71df15d4504876bbc52e0d30fa226b4d2da176e5dc1774507000cdc1bc64a21ca0c3406c9e155b551 0xe3180c24d5c1701ef541b71fd66dfd165ef14b367dd9477ca29f70b3b2d0aa163cd4b25aee66a14b508b100a72ad5f4186ca095465a8e734a552a50c93fac660e0320195577d58615d55d7942279b4fa79b5eb964e502b4d18e1cce0e1c44699606ab28a950fe77205f1238a8c2cae8154ca2a9113de99a1cb21a3cbc82815a9 0x81d68e2baf0d2b3f8f4412626b43ac72b45a866a4083db32b84ab40b162d08a01800040fc03f599c4961a50aab3fcccca0eb9ec1feefbd04e9b0028765490038b1c2d14a19e60a1d1b25edd633520a51b75120cc2e10acfaf70bc6282601e10072b28e0ef231c4a155c57f14187446916aaa48a1d6534892a0804541c1fe61fd 0x46f17a55e4541314c4cb5323fd554a023c404d7d6022c403c3f2010e01067d56b056a5507da2aa8c4960805aaa5a15000717c2d48d75329ec200eac5480196e56a147ff9140b86ad390a7b1aa41aec00020c517235027eb950504801e5cc959e5520f31c2007c72827c5289494a372bd12844a21a6a10f63c0bf8a3fd0ffb404 0x3974728d4406ccba0df69621a3c8a002f0eaa001062eb932e4eb062d528d39c87b1e4500c1abd0013f1ad8d5aa28170051ab4c22e30b816d0af1aa04bd50822252a9d22c9e453f57c540020ad8dc1f83d00fd704322150b69170d5121deab3aaf1a8093368a51a202ec0b68540cf8c1688500e3d5a3d4331a99b28746dd54829) (l 0xd52806d32f2ca09944f6000050194502e00a464ad95c2902362eacba2eb013e4b02e21f510806a8cbd54804d9e750082404ba40579943a374aa414a6058d4ce567554928660cab8b708dfaf50a01b48bca2826417355aa4846e2035ab5b29ec000f62050f02920cdd5c2006a414a37cbd3af26a098e6b36b952c006355ca407c 0x66a51c35eb17c358cf98504cc20f384509d82580a34406a910273a0a9bbc02b41641050f2292090d6955ced548294e5d4138b17bc43c0cc8e4e11c25ead4b201f86ad4a805165011e9500d4035b1e83a6d4a890f09412f52bf0065556ae079c63d4431aad1ab212d28b9d2b44af42e76a1d1bc50e370f033520a52e2dc2382b 0x48071bf1143a0d466b708a521e3d6b19b52adfab88b9f2f5abcca826690ce385a414037a01174dab5f11412eb05206601466a957874544229012e4dffc358cde55050107f9c64549259205e097de550a142c72056241222d2cb9e2bd4b9ea8746f9438dc3c0cda85520a51c35eb1798504cc3c1a807c45ef0d52825ea5cf561e 0x14b2a16d62b56b8aa890f1576051704963572e54b0082155af08ba17154a63572e585154017df5e2ce4d5101ac10a69bd8a2e32f5b116c55b211d7951b3503b74731f5cb94828a05c3dc63158e5025eb55a3525834ba21599628b2c15744bfae944c7d0d5d7321ea84252a9d018ed2a8093378a51a91569750b1c03816272e2d 0xa19d76b53a8473f4c929d540f5121430824050ee22c8fd4696032bd8b1d6f40194e9b58ad5af8aa47aaf16bc103b6a880d60850653d8afb2809b258aa956aa40dc5d62e32a366a414502e1ee56ab1912c1a5e38a032d6658a9b95ead74a263abaef6a841ec62b1cbe71925b8d5164f629fa8d2c0655000823adb83f07a01fa00 0x5ab82aa464a5a71433aad6bd5108263d5a55403530e62de0af4ace0a2400343012724137f3920900a558be4482ba15b7718000212204809098126d057a2157d502878012558afe30418a0cecaa898f5b2974ee04829eaf7a800717f537315d34394275e428c7018107b942a55b9691509d4155240311e200481340d2cb242d34 0x18017c54f43aebd71df51c04d1a156255ac48c27c553c4f12eea8f43c6b90abaeae42f5c9ab77d470134348d41708a2dadee7665a2aa955c8055aad5641f153d06975e2ba545d258e697c95c2541342dd984c127d5c295f05bd55067a615a959617fa858f60a9e875d7ae3e2a4d35400a7352af82d52a267c06042aa606b802b 0xa4ee316b711be06877d7815ad8cd00578340448824880315ad14ba6f840fcc5ada6a10f847e9a987f0fabdcab910ea9a550567f520b6c97cc504d430b2245ac155e9ae4022c8b23d0f8abaeb191ad40fec8f51d6691a82e1145b5bdc8c8f8a9e834baf1e4ae12a24bd74bd01895c85402d914f66acdc6555975b88a61ac48c22) (l 0x27ad42a19858ea2288710290400159a7fa8224e018ac864110b2232836109b4a01a12a21aa9250e76baadb4a1f1b201038ee350d64f5a8543346df5320b6d57cf5108c6b05ab96c2524826b9a0969d56116215440053895b6d62852c8d7a0d01108c465904302e690de1ced6452e07a0d3a0147221901698500db35f3542209a 0x9855620054fc30442883382400c100d8201235815695951698555841012334015e089315a14822702a9403425477002fd102df5b36800f8f557e2268b3a89c1202b220964211045580902347af2aae9b6093c402ec411c02dc85201660c8b82d110e9664090fc304419e205bebd0fb3518df75131df6504b44f1628072f2c90b 0xe02693911a42e190565d4904a1b649ab411b98ae972750186170d8a469564a72115d8ea0a302da65d510728d4529541975ca95cf5ee1583852f9eb87ae16ae62aa366b5ca80bb00b736080598327e022ee2fadf6504f2aafbabd400846e9da6a002b38b94290530442295628827aa95088942985430422ac22de73a3942255ea 0x51fc57ed6337255d45d397bd5ea541374f460100b1a8d8a7594061bf815df457592661246545a9943320b670d44b872fa6b89aea86ad756478aa614c3a8a8e2f18577d15e14b1a2ba4af4abc41c04d2475a7d40396184aa17f95a84432e61915aa8fdabf4adbae1ebd22d68b5eade4bd18851b417220ae0dd352b5e2ba0af5a8 0xfcb25ad46a11c65463f615a278b977350cf4609c0403a2d6515a9948333a9344217d69b85ff947eacd38b50d01122092203b817a8fd6b43d2adf1ea32ab6ea843f1faf2aa8d220beac127a9107a0adf1e957311fa920ab34d72ba179c5afd421f08c5c1ee969f1d0f7378470b44ad48beb2f74a31d66942426a456a43d450a8a 0x88031c942b4417a9ce97508894083982f411083795553953f6ab47d9c628833e56a49101762c82a91ae4b72af26b2ead42b20aadc2c8d7a0d01102f51962016f513ff8e5f180120d620ce20c67e55b0500a2402f520a84e83a52403122ffa5d6ce372b456201425fc419c90074b20ad15ff0acd3a682bdd8b97ad7ca4c12ffab 0x2e4e62c85ec56d2ec155eb865569769921eab549c2ce486561c50f9688008f432b39004391a48aa13fc5c10bb45041dd11f5cb5aae05915807f67ae546d146a294878ecacb58cfe09f54b8a2fb2b8cab30a833e1ab55258626adeae1eb8aae34be12cb4b56286651889c6a7a8268d5b255b44961b3509aa6eb862e28ad3aadc0 0x1474ab10c04ec2be4af7a8e47013442fc6a10830047241fc9ba858e351da56d14de9b3441eda82ca5e8175ae62a10fa1e9a642e08ada05e6bad54e40eb6d926ad007f5f2a70b0960a1984a1701d9aad42b643f2a99428be1a586d5668b7c2807315b295b44961b350a2d82ba83c857ca9c2861e0a07e4961a836aab6598ad4c8) (l 0xe5d5abd4330490930689156363f8b08ada5c0486954248484b01964e5542434a1faa306d919ce456423c243da50a8ddac66e7aea6baa2d6ebe1af5eb2dad5aa19964138c9c6a828468e5c71463f6d4031b24255311d2ac4301270a42a7655d857c95ef51cbc41c04d19956c551b4422c99a6d5009f6cc0b9258210e0d3e42517 0xaa8b302d64a19a0413a0aaaa39a4d452caaa20029cd2dd8a2025e51aa8724f159253c00503f50501e2920028dbae4153b500cf2bdc5699276a2e1b74016c9f70eb64560b3de73217df5823c0880ee37c7c175048ca4820196b0553b5bcb5cae25bb96ef5e8d7dd5087c1394e3ca11c7ebe0a8c611f914d2e2f9c6a9288690558 0x5885efc9508cbefb8d55504e9321af8aa318c512e2fe78bf42cc2b59a86671aaca41a514034ea214e009e6bd4226a4067a3651e199a804405e8abd2ddab1b28f02146cc96fe0289c5440382ad60782c48d9412427c426c8ca0899930a55e8d37055124259097032adc24605f7d52ae9b8bf7a2e6eb49844e3f81443167ac73c2 0x87c4adc233dfb0066ab50b1ee3717ca37b2e72b49804e38b3ea15048e557524a455659896b450ce95500fca504ea2d110d5875aa0d02920188c6a251522d4c215e668210d09fa9049b7467ba7ea2eae515ee014067c224781104383b842ad252d687d15be27eaf51a05b996e85087ea64380715db50e8d02dd8a10fe64943dcc 0xbcd7325200c4ae42b56aa4758a826b55a6943807c018e6c5513411372916033c012ce5758a8e147866aa11a9d4405ecbadaaf8b77accea91b2a93356c1482890eb11c28f009d310a480624e6b11086459036068435615d4aac42c8c1e11c2c442191640d81a10d4c42d6e885b9195d90220680d919642cc36a6b00da9229cad1 0xc17625f3d6f39aa90063160e5049daae48a2195941e46aa8dd6ac306a1c0475ae14061beb572b30a1b1be51b51229180c41254195c29c9681504eb159b97605f357335200c52824ecd72252176778035d5b29baa9daa8caa4a80d31189124999d59cc25001879637520d34ab9fa9e04410e00a48cbf5a827619b575759357a15 0xd796ae5af951cfca112a866b351482691d70a163e7ea31849732c9aca8bd42dfebd7aee640190508b4a8c92e50b7d29065a5ad14be578aa72896a71a84c0d902006dbb62546417265891088a7d2eaa792ba532b888b51c152c81b3b061481140ad3ea8912a31eaaffeb6a4018d5c9557650d95c2c600a28056354d99504e7159 0x13d4b5ab0e00a752b7daa0a83648c811512ce8a9031a25c5b5708296ace01361662be104753380a765f1b955ea9b7e431ca9f8e601c689716d5c20a5a825065858f09e16875add4cf725920ab70a1314d51cc235d20c10bdb2186de95caa5d422088e0c85f91f53110608c2110ef639829b5354f2098b5ea9c8a1322ff54e925) (l 0x81cc7e2d06552088844b51c656594a4ea0b82b14b8d0254951945ca94e8f0995cab2ab29cf4b17fec4b7a08831d2f6b5c2da01cd8a509504884d5c008325a00c21f9b703b571959352920e55c158a5c6812a3a3c40f0995cab2ab9e2a5465162ff7c540879ebb02a475d2c075c2da17d559d9412776b952cb8b5b28a3e01a254 0x563135ab158d513175368d5f55b296b059ed7d35d917bf5cfd48032cb302aaca28f84c66562ff0c827c99697ae5cb9523af94e35d28a44390542452e00c49336b5f6170020c886dad09297c3504c865be65602a19b01be121438204a88586ac82b43a3c0053c2504f633bad5ab3c2caebd5adfaad02e78a401935cad4b35c2c1 0x4e531d6a6701f55f4d7645147c22079b1b01d789ab1ab9d75e29c639a0896844406b729414d8fcac0a9ab1ca83a695444211394a292ac00718d55494bc5b094f3a1d6a15af567a5d915c4fab1472e2150e0b3a671586ad9002092c945aab80d1925a8544bd8a2a25af8ab5eacf4ba02a546615c4f048117295b251a0618fcac1 0x26336bb990066141398962ff00c92ae028247291d78bd9b0165c5ec17305edd702540b02a1b2064caa6e2f195ea8e6b41cb524d0fcac0aa2b1ea856dda6950308924e5ae346e9426b291755839ea25af967b54a8ccab89eaaa84c66965b5ebd7a330ac5fe8163c346514e5eb832e02b5dab529114d42b009716a418369086932 0xc54481404122499c2669708c50615658186e24790144b9232ceca643b15844b0db450f364e2a243603ad8f5af947301ceb15556501c62f849a21f6433cb400a444250e62b68a3f2b0558555590542b5596463769a540523d51109474c4b8e62b68a61d60039562ae555158f51394be576bb117933cea359f176655615c4f55d4 0x21319d59797b254880413f48c49064436d6849ea1c2c650cb645594db71082414824108105099ee03bc03ac6aa93d41262283800c14835b3eb632815855d0ca832c05c7116ab789a6555965d5ec55c5fd4dc157e1413dbd7dc5f0facbb3af84bdc2e84a4019957355b55a0c3630ab98ae06a3f191530eaf59f147300ab2a1319 0x2259262a08968035c4401e60b1c934b416e164be12c9315bd403ac0d711007982c7018d0ad90a156832c258bd5c5f00824c31f958aab0ac9acfca1115b543761307304fe2cf2d6ab402cbebd9ae14bb990066d582573d5b75a0c3630ea11ccd70554c90d351089450e8f00146d96830d8c32e64b822d60b3ea8fc64955751cc1 0x2112990e090285a0a644f754ebc5ae976e00a8595612844a091261e6142d0ea0417301d0ab62299eed3ae88ae2fe3858f536a55fb5dc96605ed17d95da97c55d15480338b8c036310b402f96a09e84a4e1835cd14be590b270db5c4a925126887d90d72d02f9632d6eab722202ceacaad05b849ae8cc875654934b407819eede) (l 0xe013233aaeb25a6d4db71115c2844964dab642d0abb72b18aa9cfaa643d7cab537c4a0a26a8069a52490b28c870a1755a5ca29695524550eb442d2cb63acc6bdbaba6addad061b18b5cdd7095ad9486d95e58cb41ad94aaf2bd5a7d59c4930285951683642b3a8c852ca084a8bfd208d4015a0831ca545004e54dc44568a7013 0xabe216aa35473f02718ac7500b1cdce83b0c9c310a82ac4170b5025ebf504807726603fc03ec4626692c0ab22d8ea439c438c1921be01a6449266971545b2555478d949457eac167811001470da4236f5683c2d403f6916655ee5480342b8c03631ab9cad0abe828845241aed6865648260228b692e00f73382f966ab7885b4c 0xa01148c6c32701b1895639493332d78b862e74bb82f74b43ab44130156a35b00041d5ca4b81102b550a3997640c12c0b7d38059cb11763ad3882234e9755ca14f234cf2764ae90609daece50ad550b601be49828158444c879b0cd82b64aedeb67aa39e1dee6e5b1155478d94439494877ab9443ac112fa2f2aeca92c7014081 0x5963d87cb22768968984a8207fa1408549d42306ab20ee1fa22237acaed0b952f3583159000fbee043cc1eee7e5cf15a9488a0896017856a125c5a82da36900684394d64e590a14237140c4b95f19c02080974cd1249708c4b02928440052e2df2d0601f81c6654dc529ad90a01a93814281897102dd34cab7cb4199ef3e2d9c 0xa332b88a3fa06011a3be416f3a82604aeb8a011a003a10a864883bb8255c1abaa26e250803ababa481371a8d4528d1978c88045cffa8428089aee5640440d7aaacc658f96f82810f10ff10fb10f70b8450a206a178021668ef1571d43b57915fa57fd563f51413531423d6d401f403f91d41644ca0e2840b9dae7cba02978aad 0xc90a015895b74780ee64c02807a8eea1d2826655f9d4630c811ad96b056007a10a02264010e4990025df0ab31f35021e1701fa450a200859a3bd15ca50f95e757f564a558e905fad54f5d79402b4cf705914ad98beba8273b2d9ca01a54a118b3c2302d4533e2d6cbd3008d8204442c0c0bc084e880dae4cc4568d50080e2e50 0xc255b31418678c8839f6541303540210a1f5320a4532c1214827ad6a7421d7976d5af0942443687ec78d8a50ed8026ba6e8a859ec01b4441ec6a178c88d1801e81173c8b01ac96ab1d22bf62fb0a09818a95a9661900c54a0b2cd518da6a9208879042bcb612f4c6e5408f8321e044009b2d40a467105ef96885e980eafb0e42 0x8d99d51991de9c2d3ef9e56d1500d2d5b254b30c967297eb223a4ae98036d2611159300ed8445c27fc58b67aaa4b37ac2ea04b805960302f00981cb4d28c61328248220088999c5801921a340542862d33e99c56795806d4b95a846b312d0aacb0bc282fa982482543659e16d0500d2c504c56b162d9ca59864b35401754a518)) (n (l 0xe2884c90d1efab424c4ac62b38a449db4aed4ada02b50a96655505f53049062872aa6a8c7c22fe0a28fbd8d755b25a516d8504ba8ae9d26011a142da0a19059172da2a09820b502d76b3dada6a01a5ea5110d84475316b84167567007aa5ca49b416705f15403d96356015aa854fd92e2912379e840111f56ab8416656702008 0xad2ae30ba32f8ca91844736b2d7cb51a80741ad08bf9a82609a9a6cb50246491e52225ea9d65f5281db11204cb58a0488503a5a397d55147ec854100c29d5555744508bc596b82269c0228a533c8f329a8eb0b12d08d8b6a1dcae5e535046a6716481de9c2c41f00bccab72c257022560bd56883edda5ce2be32a82e6a0884c 0xf92a682f23a2a4026853158440a9362ba4ae36abea877b9cd7f50c9632b86d9a8676d2d96b4b280533538d7044d3804514a6791cae6151a923a802ce248012edca90154aad1f201d84da82c5ae179cccba98243182120f50f16e459f55485df14899862ff5d7595b2b2210a3e46a7a56975b6d5dac13b99a81018face8bc22b4 0xb7b150c4916df25fd6775f2d62cf9cd355088152605432590ae1b6aa19db8b66ad30a816cd74b508fc4a0982ca0104b7b606056c2f4c938dfa226e68d3448275028118260aaa68a682f23a4a4025f96765f295a14c561102a4c02864b1d5c36d1433b6d6cc5a5d5b25d2971c5049e412ded8181346894344826502809828b3aa 0x6b616e113b5a5a82eaa3d864e001d81391ae3ca04b80522dbe41102a539b00ac128647b56c954311a070e785b394336d15b65d317cc5a656dd50ca6ca8904c175b655c04a8843ab92faad8850456c275048fa287ebc4a9a0f715ec54312feb4aa46ba514437012faad8850456c275048fa287ebc4afecbee2829bb5d4d00d844 0x956841154499ec8d31d9600a9618655adc8ab88a9a3f544b6b3fd52b584b0a453c143a7839fff83ae10a456ffac00aff28b8708a51ca57155d45c5d5d75b6bd208a1b24452c021a451c87fbe8ba5ae98ba6aea0b49d14a0922860b50005b001fd1126555b0b7111d972b02021bb6956c444fcb8a5b10322223c842edc51b089 0xe06319029e490a4caab804d57b845bc612d84ae27a3485c1eea67520b22d67e14c87c70b80315902d32acd08b381a7486c95702143014c25fe95c4f70108480171a32fafa8d838b2e94928b508847b6a80cefcca31ec4a025a0104e9251c94bcabf2008e888b18d2c8af88ada615c0979e1bc8093ab54020da50b9f9816fe5d6 0xead95a2275a8845ccdd0084065d2c1cae02281000421852b745982a2d664cb9028f9f1eadbeafda80a69d8c6d570318c854f247e17009cb06a8a83f1ce31c5989421f9995ee72597020ec35a31432e27a55b0abfc4d0a035a04ac192465334c394cadb0a01031404084de72a7817009ab3d20181f35ac005e12f0eca5381312a) (l 0x8b93aee4bf0af6ca236c46f22fe113e44521d4e0a398bfe8e500818a31ed6b0129fee41c157ef536dc82e01501bd2488609d28a5908f765022d011dd555c136a814ca17d65029362fa2b8a26c50281028a9428154717e99522f6429334f2941a25e80a398be8ab9eb512b41f6809788bb805b72853b18eab029d85c7d6955025 0x45bfea005b93ac16a33f808ee48a037a29cad62ff47d3feb8810a174c914fff829493dd28b8a3963957857285ca572d5f8569452c846021b95afb2b53add8b922a147ed57022ccf148c59602888555b81bcb96ab949116a229c8b95b055b042515e0696f3006b5143848cdff5869467f000d408c39630df6460d35a8c452e9e4 0x658bfdcb5cf95ea5440b80585017d049a423024da15413ec2814b5d5d15f5942ac00066455208100890e85755c0f52eeeb73a8648f006ca0d3727a2b42a8efb13df26686a40abd2a02da0108c08f4c2e27bfeb380d8370c8d5ca544539172b60ab606fb108c64450207e0c151d1146445040e02288502c40ea2905b421a41147 0xd2bce2843f492dd4a11881b5cbbfd4f2e27b3406804cd722705029432fa6abfa5806c1034010c464d2ea68900c260463d772daaa1f0314c63224a8ba068095a9c050005e31d59a68820c1a064acd573d5bd522f7d52cf1402688a4129acae35713ce05cab382814a194f25ea2b76a1c10a07fba4801a554f0684b931d9552d69 0x9d4a39828fbedd23b193a843f0990eaf36356d0500a0423442887db5a217d4506801b90bd639b69640530dc2fa054324007a780ee147512325d494429209d853ed544232ead003faec285ab155d208a20d5809420faed374b3153b193289ff5da0b54a4a456f3007b5143848ce03587960c519fc5c482b202bcab95afcab83ae 0x91a3514a48222b45016aaf1013721e8f64c5ab2ca12b813721e8f64c5a85aa56565948ac08351446702a8cfeecabb4a517a8a8b879d6685f0154e7000dd731a9d88fd4b3942e5ab98afcea41de6c72da2a0944864812780ee568a8804cd01a9ec9154467d8328a8a555c5d7103b2a16a7a1a4114119b532a11d7685c1eeb3259 0xb19a8002a98b08df88dd996ff815ee014000d2020446dcf3a8cde8aec81dc32a7408091306841794514daf591b30ebbb756f363d7261dc28b0c91e00236e0ae0e845006d28c2363540a7570536a2ea80442c62b2ea0920d23692b16a46bccb2a24ad1452c68b022d4447d316b83291ab32ca469d852922913d8c3b18ddcc0106 0x5ac03752f602c80e02aeb2533dda2cd1f1a93782396238eaf1014669eca8348d5400154c5971fc4af700a186740809c45027644d50704b1cacca8beb931701458648f0706c7a84af43280469dc28c2219bcd91520ed4510b89ea1a7569c508f7f518815ed7a8943107a14204000283d0a5aff54f3ad7888e181c014669ea2fae) (l 0x945b8a0568821ed17df522ddcb6fadd4a6db91d712897754cc8e9b825aca473cfe199546fc1a52a2807836fd314a030981e733a717d1f429eeec590b0c53bea781703059e899e514a0528d524b82ae1ae64bb02fc0b55accab1aa8002a820263959959d0d22e4226dd60d3d95f797e25a356bd4f42a718a02812869010235de 0xe16a05a4f261b7e880ee2e000d1ea05290508c1e79416f25c1d5c4f08925734fad68005240a09547d006945db19353cd658b96ae6cb832c9eb78ad1ea05009388f5914636b332b744812cc7a1716523ce61966aa8aa170f5aa3a9775250ea0944478c8b6c1c57c98f57aa928811daecb6e291df2eea4a22507108edba4234e0e 0xc000aa6feb9a2e70b5f2669405df0a952ddaa88007560b029482b1ea61cd57e351cca01dca25402f7ed523ee241026944f70ee6909d8501204466c257f2047cd87adc6ca280283061c23de43ffdb58e96425f717e556517ce490247d748b7d70a33428090265559450477d22df5539d3301ae47533499e3546395c551055ec5b 0x45001d00ca6a47a23f6af11baa31b45f74a2fb4e70003b312caea16dad53bceba82e07f4a053bb4aad6f862d10be4282d21420eeab45164aa83564b5e55693cd973a5ced7815eb95a211c516f552590c0a2163f553801c55412fda2ccc7d7e028082cb4c47e0164a5cd5441d92aa0c5a4fad5ce5404369258d96805dc180404f 0xb55da14974510600b6aa62955f2d6135032d25d1186151447091213794bd92818ee249f8483d56a0cd6ec45d38452915aff6afb05955010fa1f12fa920b12076ec1802d14c012e8126d26bca2803e480c956ee2b36c9d802ad90b0cbe082db4f672594c2a303da512b202a33b5391c2f705981eec8ff9080002a8a1717c04b69 0x42851283000cb7d05775611508c7ebd705e51804622022793a9a423d35a83351fa8bca4611334805fbb7ad52a63fc1ebb2a8006807305c9d490b88f49126b5066a3f5179400340c366459a161852311b009d91302fd34921708ad52a337907702c0483abac2ea4112a170e611b002f3e17bec721b005fa395757335aa15f2241 0x1a6c38b1026c500b1cb848d145c536292eb3150ea8c053005da05bb4e2803e29a20caabc328cdeea2ff59d808bafd63593efcea90bf53adfeaa0b99ee4961639667fb945d5aba42924c2d4ac8483b9169d5709121b0ec85450d21a5799c6a92e93ac7c4d4bd2542801e6140e75d35190762bf4d4290771a9c5974e714b3562c6 0x319466006bbe9ac28a4101a1a44e1ada9f8798472049057871cac2add90dac34a3000d355aca212e88e4e1234518ee8a009a107d7e822c66f1f1e9af32a075a9c1d453b0ed39d5217f440383601130b869443b328a7865db96ef59554c30ceaaa0aee2011e86035abae066a43518802681a6819ec38a487c32bcaaa29cf99a28) (l 0xac34542ac28be9a814319466006ba037d0ab4f032a0b8e42c84136950686919344e9af5551900aef5b500f28a7165d39d5bceb4490a108d0a8eca6c5d611034a014701a6caeb2aa8c074ff659314fe57026e71ab00aea4b4e2985d5ca154b21040e765c01c50ca1a2a790d28e4e517a840d193348e82922320aeb1baabb6a814 0x2a55cb8b5919bf955e91624503bd1d10f8029e9a85d6e4002358896556aecefc6242466821403740236c058bab900006e0917a3a58dd4915bb80002a84ea91d63ac02f321e384e816732c2f42a8d6c31f41c7dd547af9597bf5c517915c4d401f57812274d46a0082da400108658a076f2a014b6ecb85608ec95572ad38b570f 0xd2dd561855993908ed54c1444a0c010d80800010c71452079bbe299ef5eaef6a107e4eb332e10b5328a1f2f2bbaa71a0d1d808bad96d23990473a8aa47a65549e08ea544287c80a98004846a00e0080040f3402f33da5041d04800371cf0de4053d342fb102000b84a225f69410741248dc841963fc000551c5f03addd921773 0xc781513349952909f5cade0b54aecebb0a82bb08b84f81ae16b359a54b251d5155385ab04283e4a610e852d2af96195df14927804124b12473cc2a903ff38284023941ca3e0f05ee292430f0e51e89410f65f54e0ed091f8337532794b72b30b3080e010f40ab891d9963fc2a8ef28061955f8f32dd0a090603d812007baad72 0xf5155440b662c14d90080040a014a998c208203824a6328cc01074007bea71881467f4297e4a0d0e20001c39064d4fc541cc8705959aa67b8248857725dd540ab9960387f8550c23d2a091ec090040d04bc2a190483004802068ac95ad184d62eb83012f439b010c40063ea07fa41dfd4a0041ee1d9aa39fa593ce8933dd384f 0x8382010849d2400f54a41b58b5d2b56b78ad54a163cd4a6128b2ceaaab1c4b270c50a187a819bfc961276014a0480e37251d9613121c512e0ab8abbd2df6b30a987542d5c30b0d1522a59082376b4405048d43cb4da964a2d05298410425d6285505c1c524a017c96c2742a3901a2c864dbadf35309492838045d64d4fc541fd 0xcc4abf0601d890b03bd74c00f6595006dd1552153720c583975f502be328cc010b59463c9711e32c35aa140931bfb44420700e7df8a7574929ac81383a815b194a49330042d24bef814057621538102c8dc19ef610723e6bd12ec2a412225dd9402034590c99a4e9d73c125b7c0a495c71047dea56885428320ac3c2a89e56aa 0x52a087a8ba0cd674b1008e53da8e2a51010b4974499c1a1a037f04bc1a809e841fd62ad6fafaa37b0d3d069c00b7fa50b1ebc5cce1cb322ffaa20ec74d800e9fee0128b4eb44ea20c00692b2cb0bfc2825b396a95494d7fa5b09400375873c02ce02c62594ccbdc009f8aa000717e515d293c2825869b881952b314d0206820e) (l 0xd00075224eea3d43e4087a22201562597e0bb3bf1892135f79404f49d5d6a841f3e00035024e6019c080153644a8409378aa00024c5ea11a665024efc4b3e25e0ed073152824120087b91619ba612c841ef32235eb179d5073f1e56eb19fe6c55e13e224d638b58d24a511c24f33e25e754fc024ec56a0169c08c10ce957162c 0x5d61cf00b380b1b4a12ca7a5cd14947a20566a739a59b85961a7a237e54251631fe685250e68f70cbd494183dd825927f250a20475927b672b422a1024b2a8001c5f01adf6b64832f362cf6b33ac400c779d2d5abcd2d789b88ba014e31fc06b73254b17020055adc10b410f642dd3a857ce556a0e58417615027d3356635049 0x1ad16a357587f076746ae3a82dbacd7fc3ac2610ec7196ae510b66174ba824fc7f88997e55afd5163d0a036c361e357f1f635f2e20a3babc40357a8016c58a027bc128469757d141c0246800ec60b20129356497150abac5703936457314b8104840001bc02ff804049958d88798517ac5e69412776a5a090c8485398a29730 0xa8504b868027100001080ed85c5162a510d66a00da8b1ec5088241ed62202fbc328c49c4f0b090529163d6bc2abaca190e43390e2b035b417845a1909269555937ab9eae9af48bd2ac241d94300b5a695bb161a7d552c708904c356e8560f025b3d4120f0af97e57955678f32ee62d5014d89d7e6504d60a007a8b1e95e0d432 0xdea51ae540335163e4bc62826ac508bb00e188a807205c1d43e640a297600908e22a19ab1472643e2ab8ba88614104458f8ac02bceab3c7b96c7524d70a017a4105b75e2e32b382824201672039bc5a96551411018e62bb2bd52f56ae1a10e3aa711d42d801dea9962953b900c26079b3ce1d5ea5ec8a6b45007d7255d65e9d7 0x311cd84b16520d62a643e34b8e28242261c4ebb120251d9d8abaaa2185041032698d17f3501171e5c3d6dc5af55163ecb1d2c0ca090855021d3fdecc5e8959e720af9a80cfb42ec4a021a81cb56c33c2985270442252e109c479004203b8171c504803fbc7282e80b5ac45762c34eb09843b1d05ae1442d985d42bf9d92b182f 0xb92a80cc3177941f214104077f1a5008701d60e42613bea03eebc53eba957201eeab24b8ac55d62b81c9ba2bb8a21082420077cc87c71493270ee2bac2e04120346bc08474a67bc68bf9ad9aa022db6a0bef1e5af57a35458fb290aa043bd0a8d87c56065a481c03fd8a416dd889d8166b151c870c594061dc8fcfc9570c50f8 0x25659895c2929b305f8500b8ab402827ae5d49072a264aa3493cacf0bc72c74bc62f22b9fa881b5cbcdd707595954c094181a50782406d550aa002975e415baf945349c5ac1aa4aa8e56555530250606b0b38051c8e265055aa65ab880d41c02be803f07dbc78e220184c25c1d5d62b92abac571bda580393745c315dc500d4a) (l 0x8550d11641c80d193b390ca8f5422f7651eb6707c0c09f95fc5120ad7693484279c5e15c88bfc3e212a71068bfd3aa67bcc628574c6c5260b9a214737a3a812f862e88bd32881bcf140c5551f436a2861bb55440f5cb1cadc5b11cab8a89800c3cc0b789519ac5bb04a7d0a793878d72059c921474a8b1fb5e5576d5d9d7130f 0x5e6d40b37b25ecd763ac9532fc75fc995ab72ac205078540cdcfaa1412351d2adc161164b083901a2c864dbb4dd2507fb612ab32c7f855298581571559f55fd5120f62d269084f7294b2615834f88b71fd5219125d0aac19068dfd86b62ab26c55016d6d90003810f08f568f51f1bb36ac7807c8600009f94482b5da484f7296 0xec02eec3805cd8a2e5aa01ed8c1e44b9229389e162aed8090003c3325d2b1ea99ef3f2cfaa8b1fe50315fd708d7c6e50b099e6e0b592d80b61ad8ab8babf6bb52f30a031b722e4cb93aba794514865ca5a1546338adc8531622a30ac05079fae0c046d05c89599d544abc1a7a9ae573a266927e59f5416f79358ed7915e5979a 0xc37fcd3951dd876e967edd095f9b3546ae86a4aec50ad4963af68a10fac49ad1580014fad48a39e7aa0b9bce2e84ae3a99efe98e68a5ed16815d49a32dc07497d324d1bf034d8554a2d136284aa349ca2c80bc92daca41de6e52e1aa01035483a9040daf567c5cb54db401b1512b75d805d1879000bda2e51d8eeaadc8bd4b20 0x5777323f508b2fd54aac51c644b3c561fe50cb7b069084f589e9adc0d11641c962a83464c057513a6b6294323f5a497763141f0301fe5120ad669084fa096e03a6a40a24ce2f0aca2d1bf2596a0fcab71574caae9305ede81402febc9088f6241b92b6bade6e5ae1ca09039492f1e5566c545ac40d60302755258e1a92da92 0x497b95f3543311e6551b417274d12df12db069fa2aceeabf1a6254bb65f2951e4132cb11e1ca50a0b9a481922d8aae9a90291bf5b81a26284b5c5174da92c25a6ec170ae823d646adcc22c76584dc96c75bcbbeaf1aed4bcc280c6dc4a8f20996588f0e52850a6d49611a802f8722e691edb3c068c9e48afe2a274d63c18a24 0x115bd4f6b6a2605bc894180061c060c05fda514d7a0542c740b1012980677312cf2a2506002422061c060c05fda51c24c4b492d02a163eeca3378002b1522de60c3bd0ab98a29882f54a807d3531732c259814602944eb1394c347ad0cbd1baebe992641eeca0c3bd0aa268dfec66900df7995e5d7a05032db6d4d2e7ae24a29 0x1a36be514800a992c906e9ae30b70a830a4902be65065198038068db996630ca83806bd8cc3c0cb2fd48cbdd295cadd2328994dc2911400f40366a818b71c019d1c9c2283464cd20356da84601da2b0a83800a996ab5bc56f25bcdd150515ce5c5140ad89718ca330064d9e957e2c410d158101594aa62c25981677512830012) (l 0x77d793ce54f30b157096883aa954287504492f07ac0391a868b982f5d70919507552a850ea08925e025067b08393885068b219325e60f7d21bcd27506594bc0492ef259fdbad041c037692eb32c9114aa372a4b9d52ad5aaefac72aff31651a990a8c0120196f615ac732cc84f8215507bcdd55717ed15cb9652197495dd514c 0x57dc3048907ac020d013992845d657854531d9e4ad84f456c25b557a3e97b55f157cd7a65026d0c9a5d7520f025c716e5507140455c9e72650c838ce56735eea6591e4448198296b744bdc7026e1230b400e0ae1040316bd96f37594195023ddc8ec7a979b5e88a6e9ad7ebd1a8588b2478ec03d62148d71c1c9c4283464e095 0x16426bd6af0abbfa8840951d90932049091c4b1ba5422d16424bd62efcbd6212019701933f6a3b09c004d38496321d84e1c3909497d91212291801e697df2f136507d516422bd5ad6cb29e16b7e2d68b7ea82422d1721018f2489c759c2c38a0e01c340a742c51e1234593b0050e4eb820e82c539a969252e76b54ade6eca9e4 0x2e7eb6f2818e904538081ab7a29c4d1971e640260e26064915b0a017195d65804cc72245b78b2557ed7837a153a560eec508d40b5b7140bf46c420bd7a8c5e24bfd8601c039e817686ab9443b00b780cfb0438ca7107642403360bd624ab1cc810a80046ffd3008f0b1d4135b2a05dfeb86aa873b585572c5be56da502dd9495 0xc66e15034ded14b3a028c5c0085b8e898b8ae24687276088b9e197ae22ba4a819ec640229e7eacf2165016d44809cf543213ac4516432bd9adfca51700b61bd45709800c94c8ddc46545d1d4f21313015b04e1ab942a47a02dfaa065acf2155ec94e1541651015b00b90a114ce4376d55c130f328261689141c0260eda0f1b77 0x1ab587792e88b80ae6ab812f1cbc42e84ac1e80a4b2d05ed951e413236564019958e9df57817c3260032185e357875d2542b592ad802486a876195b92b0a523b669e1ab5d226501a70e40184c6cdfbbbcab61bd44c0060588f27509686572f07ac0d1b49595959e42ea36f80412892f154590d28a602fa5f78473e510850b782 0x7375c116e55038d97551643cbc82f14a0a28ec7f5403dc29e60556297174148fd8c58ec27001d056436316425c8fe206501f7712d7c28c98a0c6c430ab5b92cb4542249ba142b5bd1662f1d1561f5b9140df65c54590eaf1ea09aee6cf21a5edd789538f68c101aa670386cbe696b992c8ced01aac10ce3d3315ed39e28058c0 0xad654b6000d78e2476cd3c3d40601a73c6ab61bd44c0060588f2035cb432b6410f581a3670b82ab3c8716505d3946df189328528911643eba2a8a6039a5f78e743524deab7b285ab41b9940e74763fca09ee5502017c54e265ca066d63a33d6d25349a64194f09524549ea163e086416400d5582a7140bc2971850b1672f9d19) (l 0x4315bd149a530aee48b0f57342d8282347235b5b4941c5d2bce2830b54a860b79a824203463086d082db31592c09b7b406ab04338c49b0b405c081f6c16da3fb10867445263e7f121dcab5f0d3262831b10daad6e4b18c5a8a01d19413618ec7fd423b9b3cb9d739505f70eaf18bdd281d6e0cba42a2613490b96f6505974e50 0x5f714ee46c1c041f20403521952b154a880269132b114899385df8654406242297b8a015a043a4a80b4043b7da824019c1648e7ba7d6ab8be0cdb35a8c6105a110adc99192a724d6073cb61ad56bf02ae2bf5a8a3f7aae3caaa3e3ab87ae20b7d286432506962c50eb40a848e804a8168459fd402746a7b6b542360e53ea5aa9 0x6cc6b6fac780594c6a04a26901c6a18a09088d7f942266c729104499114a6255f901b301b77b8a352fc432b95a8800cb213c99d808740540338247ab335e6a53202026356b04d298d7724587ab9a9410133701c6820e8242235ca4111264ff2e6c9a948201098952644ccd3528d404195a9581001964d2213c0db80d98997a6a 0x1d65889c744e203049072f90a09fa043a39a87be5d3541c1c8979ef28807f96185036ded95aa3e2af7ad22a912269e2696de149a389a1922406ec19aa4541005de90aaa04103be0ab8bf50abd5805cb5dc2f6ebdeaf84a0a5a053a4e090deeea19aca8177b50ab25f7aa0a5a4cfc103a105bde0994922d8e6759a149a4862844 0x82145aeb372e9cba4a990143c02006385351f42c34a079a6c08a5332faaa0902d012e80cf01086d08ac0e897e455d57ef5147c2b7be57dd5ec541e560f4c50c8e4365bfd4223948124932006e969712cdaa0ea8c4355085d3619e21b5719696840065bd81836221a7b3825cb5dcaf70bdf2f82be1a829e8156866b7b2b5ead9 0x66c5e89451fd8ce159d6ca2d5d533cf949ad81c5dea72203ad087d088d6a8f6abe6a4901c472a089bfb2bbd59801dee1ce388ef985cdcb6c2838390079b1608cd8446850e012d850707200f362c4dca111a643845e8466d5c6bd1640884d5c092c38ceacb42615dcae56617592e3571118c729044cf969341f0a2493226a6209 0xb9140153f8b02f05f95451f75844ad99694b0164e0126b0b09a82a6b3c6294738997c35043dd49403a6a886ff507d4821bab8896af3d5bb97f435289b589b391156001ac0d789b1a5e01bf0441d8200d45deb012935f434f0e2c32a075bdd2b547cd6955a955eac020f8a3dec42e5a5f90f2615ef17c15f11415b421b7b75ee1 0x6f1d467ff09435708dd4be724c537af94a19f95424510d6aa1e2dfea6926fe26f60296af0351c6545a88675af81c02de8ab33e15083d084d038ebcd5ca038e937708be8c5f4428d43604dcd183bf59b17c457c5072b7e294656500fc4a090854b95088d44504400ce038680549b79c75762b1eb90305838089d7cef050addef5)) (n (l 0xb5f317cd505dd0957ab514e00bb6a806b653887ab4caa44af654837183dac9c78457545790d7e2553d6f65f8d685511809086d063d00cb2b2ba8096845ef96be3aed6b9200e39405eca103bbead664e2c4e1c912af14ca845ef96a157d66a0c7a0e9b7b2d0cbf1a88c04843680418f404b422f7cb5b41743575e59595d493270 0xbb56a25a2d57e43c9a140dd89cf8cb746105c97e544b312f5546d003e6e267571905ca8d503f67d021b421f401f19bc85467bfceb342afc27365307d0a001fba3568f51a8d8a01b73026c56541a8bf28c5272e1e5c67f2726ce9e429cbea1fc8a015a24ec46341a7d0f9093d572f75572d4989fb57e942337c35f056705f097c 0xc987012405dddb0405eab7bac4aa089b9d28362a0884ebc4ead13b88fbb0b575ef75274e044d3703c33a36c8ac11593a3046ecdeb216337b6c9ac11588008dd7f966e58cd82405ba33fd9ebe7a99ee166cff7d196b75477dc146c2b0c9c742abeabfea785f79623a4c23b6e4500827015c1d5547189e4265c1943e5280a62f55 0x8243014345741ee28d88b16f8504cd00f5d50fd767505ddf31402a7ad4549dd89db8355032e64ab719c32ab97ae04b0e6157d940bd89c434a2988ee45bb96f751cf9c5f294003412b75956a9d5243bd56be4b47111a8889422f3a3d8f8d638504cd6f93382766037e918112f75247606ad0528216e7ea07a6a8fdab5e96e0442 0x75c7943304816b3ba9008d94c250d95d07bca3622e5be9413b403d7d441505fdf39422011d892a725592b86428bb56785b854d958ed5839016425f794895773565c7543300814b3b29008d54c150d55d07baa3622d5be54137403d79440505edf354124e28650dac62a2f49336e5d8a8130e5381b0ae94b8bae9ab1fae32a04a 0x87322c781d9570985092df4a216c03d8047624aa135b2524c0396bbd4c2d21d9128c350dd412b3be38b18ae9ab8d2cd6b212c7ab7700c5741efa8d88bd6fb504fd00c4259e141837585c7d433d81423222fc0a402375f3d433592ee5cb073a4957dca3b006392ac952ca28970c8510800e5ae2536964158f16435f7d48957735 0x52d80184c23c55c26113887d6fb5c09403db46097152d80184c23c13887d5c04b8c096b25e0b9612543b006392a5d5002144208f95c8a4f0c6e29128c450e1450f30d22c9df998fd3971b590d567700ddcd6563e5c814330c81ab22acf2ae82fc5050d061df85480470b192fc0b3628d88c1403d854435f41442e2a5b0030981 0x783960c3af9272cb289c2e4d6962058fd7215d994395c0d6fb5c4d7064b0a4f1ce7053bf541477732011cac66ba7ae38b418d88c5403d894445f457a351480783962be2988c3d6964e58fd7215d9949c2e4c4d61e59c56ea5bed430d868a1fed72c73da11f8f2dfaa0a3bd1a9008e57d158cd74f5c71403d89452222804ff771) (l 0x6a8b263062e8b205d4571e5a0c0361f4aa492c557685048d88cd403f4d76451196ff5053d1c93db12889eb9c074cc07dabe403fd3d09e9b5b50cd2e3d2a4a10212881c13cf245b039e2796cf173a5d9d6565a0c6c464be928256b7019e1f9aa075b0d582f5d5fc143a53c17ba8141a1427340236fe5052de91403d8d46222a80 0x7002c02a032375d4d720510b8bf21a9008f57015579d4c5832831b11aa806242faab7f2846c3e9d4320abbaf2e4aa19ecca4900bd6a8130c0d05f1247b039e6500e02636c001d70fdb4914a64f8c074cb502bfbb540362ab05924b165cf976953817005054df9146c468a01ecaa23afa8a1904d87d32904224f7c71a4b88119c 0xed80838994ac227f630513f701d72488021825a97fa83816154ab00514ce95f2ab98806787642b0592486c46ea01abcfc193f34f48316f0504ec0b22ae4eb496198444361ed0a252e06a0afbd4a9008fd7d752c8c4524fbd94a09957ccb14e33e527d603b627ce02069795febb0a827b259b98858e4eaa926c6b713ffc37fa98 0x42308824230480562500b1e8e940e027b4f25e2a295c001f92cd8572850cd6a5e2b691b964c44ca813425db56834976f8a8c5c7eab5b887b24941aa077d0caa47852c4ea3b09c00472362385dcc80608a01c80bd52fb0a0b1bb42ed2a6112d4a01b0c03809bdcb18f2a1415a2655fea15fbdab60328266c193ff47802bd0140 0x7f22236fc010379d561a8e5b9b17b951cbb91422dabcee1d2aaa5612bd28a08fa091a11b216485dad4902e8188c6a0097c6a07bbfeae44bba2866018a442312836b095b0692a042b9811282ef68504c2a39751b774da93ca082c15050fc25f5eb16f450c940f025940b580a0a01274364f02280e7f7e6c5b79472d0abb181d68 0x12b41392aeeea1992482ab03e010285e43d5185a214131cf1028566c0936c117464006aa50b0f42946f6aa4ee15b0d4144c2bd728240f7aa96c35f29dcadc8aaf394273603c10206822e847b020012f256c008ba508c430e0237e012cee2010a29504164a80038138be160a43d0a51bdaa9304d188a0fbed4ff05a6e77b2df6a 0xb046da4cc251aa173ae480e8a123f5a957ce51905d1a304ddb39544370a8954001e314486546a50dc8f2d505101d0133412f427f7b75ecd41eb41134923e7bd4eb57835e095465eeade0567258042c54cd4554483423844e4b5014dec14a1987e539ac847e07f20a81d027369b5a8151a5043def5472ee7533dd53b8e195d614 0xc2450fd13a9caacd52cda0a69aac2e02b02c010016d9cd51c3d45f11b240534cf45a0acda3d57568a1d84e220b20aa3c5f0042b29304ab97beae2006001bd99655d74454085f5a3eb6829dcbf0a3a94ed554012c34da880e8196d7c010aca40a3a08fb39afe794aef6a09da001b3ba829e8cfed1804a3b3d50e7004d0cf5c5bc) (l 0xfce775288e205f2d5dfd433052d38a2467fb4d760544d5d2e4858eab85288600f5f5b494f21d2a854850c86f8f42bf53e5566a27f9e8b494f9402fcaeb847e8516a28a0438a5040216915a4b352874ba56a856b90c82e81d1d2e7e55ba82684ffbb96715573c24b5205050def54227919fdea5a2bd9af64bdc2f06a00da019c4 0xe570cf72c9a4e3952ec8a99079e5f5fc9413342398af06a19b8dfc52ff8a019aa9508c40dd824a2798246420daca39bcb040197e0512c047cdcbe0a819e83ae92402b4157415341334b397af02a19a652229ec7702143cf32229e80a82b2d45108014554081ec5087929743b96a8026942c3a04a6d385f0042b2939a922504bd 0x7dd16575ef15632e00a21e76042b95f25424773650ccfcb3facac0abd28c526124a0515d73062ab0b80840510100b0be123f25424764b5cd977a51cb9a942c04dd3828ec3a4c3a4e0b572b042188daa4fb14b4697905288206915b0a49511562b7028a6768a0fbd4b5d7b95ee17be5c1540303def2c0dde0cb94a82b6827684a 0xf7e106010d01528daa7e86ab55aa3fbf2f98b322faeb44af0565754caa4795832b18ff13f2d8765a2b8ae2545efd41b752b50afd0c91800cfcb3facac0abd28c1352290419f4b26938a95946737c1381a01ab4a3187e7b116cc5066d06cd3f1145f378159c96cf22e06124a15327e534d1ac5a565a0d08e37051cb9354a2d947 0xf8d27e928f6f0b64bb3e9f0f67a3c9e0ee4ae6a424646ca6278a605865e651571b315e4bd561072dacaf4a894775644d5416fd524a39a82d02d06520e9b216a96432128cd12a3333a88ad6a035020312a74b9c9c251bce1958e128d664984982a72b45c6558a5cac10ab020e72c191aa830ad357394e6b290ef51a2cc52caa7d 0x458265dc504ca142892825529011a84aa122846a112856e83ca157a0ea854e838a14fa0da852e834a24ba0e2c76a0c2c06a0c280c81757854185290e0514a418155023e05144304d46304d5430414a30417525039753503940e503540c588c08516804a94604286f680ea1d6c04551002ae86a012d3000557c000a51fdf9087d 0x536dc2c385fa1819b8285f188540a89640666abe28aeb995f756895291e19ad89fd843409200e6814553af24b99aafebc90d6030e3d51df0b1afab85e59990fb3aec61c7ad2a9fefa9e22b6d2c94a1e3a20fa51b02b9b2847bfa886e9afcca001ac12f00ac3a862abd285aabe285cabea85aa0985aa09858bb9a856bd9a0a94a 0x525c795187e20294680fc032dc515629ce8cc50c9403798e538a63ab4018aa8c2926b494c64708e937eb525bc86801847c0095002bb42c76a15a9172404fba80c42a158cd7a5d4957b5d9d541724b7000326baa49ec7b7ab4779c142f8c42a0544b20333515d6beabe2ad0fccafbabefaf245fd7335a917b651cd1403580c38d) (l 0x6c64a928220175a957e6508827420be821f408f7d15e794c940718c560acea1080ab0631c0596a45ce945940c281e749858801578aebe8621f794f3f8140050d0d717d275d1ac06043a05e8579c502dd06ed0b01eba10dbf5adc0a1afa045be92f3aa64a638220155a8d4022fad0810ba043be7af38a0aab1ca4d5b40106fc2a 0x4a2b88195a9562c592141faeb4a7651f9e4a5f3e85293e54fc0f7819506d64c24003d604d876b5c794095af574301bec91eaaf40bccab84ea9990e13a8186806a1a7a1603e342277db537540371a86d6fdeb64281de82aa04bb5dafc6b611e56d4ac70c943419d5f328b480e01bed62bec2804a1a5a0e1a111a049bea2f3ea52 0xac68b3157ca1cab89e038c20f987e92848a07dc93ada576c52b81a9a1d2876a27f84cfc16bf558ec9503cd0596bc58bfec55e8142b74025058d0b2d031d072d71bc2c7a6c30f9dbf542c3409b422b7a15f954255fbd418b40159294b206548ddfc2a07cd53af10aa9e1548bd887be217e152f807ac09b0ed6b8f289fe3cadad6 0xec584fa4bf4ad68bcfa844b532834a93a20d0043207dca8a079036a528c0e380c18fbeb5a281c209909275a1c06042e450dbd33dc7cd81aa3b461fa4a93a0915487b8870fa55b22dea9336a51f9582c14b8ae28acd69c1aa90ac061e0befab8be11ad68a073c753214ccc00aefefcda940e5a4b5a2ed4b6c2ee09ce478a949e3 0x2cbcfd0579e4b902d421f48810c575fd441ea868f550c8c89ffe0b2812a16faa9911662b85d3f9af043fb56201f287ce80a0a2bc0b76a848b89dc87eeaa51656b9622f2c0554085c8558c4e1d7cbf1a94b34bca31003081dc0828a52bcf9fbc40650fcd50bb580873d14ab4628a539c1569409b62e3ebeaae0c740702c75e596 0x37a45fa17e952c191297e84c0c588a62bed294bb4bab4f163f8947c407ed91296e940372955018b88a868298e1990009d18051c318b115579ce40816d90a0babb584406505cd0b6db257d041e28bbffaaf9ca67bf2804c0644224e04af243ff6cd5a8ae5e2e9cc867f45066d01551c72c087d04d644b79d757105030078d6a2f 0xeb500e6c5f8d4b36514320f7ab1abc1f02c16a9220a5c6bb8a838b0d20fd419f9cc9048fe6cd5642f54a152b7515536801114c745aa1fa883ec82884a03bfa7920302f06b26a5f9151dfd117d156497735dc14120f3aeea880a169a3fa95006fbcd07e04c8754b07dab91298632025ba1c3887c0b09c46f2342cc50b4db0d436 0x50e15ea14cb284183051df800212a21c5b69aaa422d18840096cd565af5aa1168fa1550fe6a8efee6bbb2c2619281ca1625e5118d116d6089ffa3afa8ab94cc90bf62806193e9565575296a8841f34be48000b10fc156454224808201823be112800a91d6ab5d2fd2a09dd574324e455e89563cc2858975445f44575729191d7) (l 0x42a534c363a877864020080026e8b502886eb0868114cf208589d4afdabf9a080b19851f57a431d81ff502900400ab20c7d5630ed4163d40c2d03cdbb966319fc93321fb443fa0605e3b1568e5aa07a832e85fe81cb38299ee1626156c88ce88deac7ef52ce4b5f5d403ff56d2506fd2083fef38a192f9202b550897a259ab66 0x137b722868bd0ab07f7af44a536c7720816380cc01867273d00848eb35fc141201f8949305d5d83616040411c433d5868795bcab100082442744319d82fe8a0c00204ca18ba191a91d72b5f2fdaa11045432982b30a3954fe759ed4dc84752cbc21407fc3eaa05200990002ba52ed6ac003b50c2d03cda08535c363acf7863ee 0x43b95fd97f55044d33df62062ae650b008adbab7c2d86219b88a94df0dc6967e15ad9681855717f2dfeb652d9ca073a13ba1cfbd92f66a1b28c7a35004db6541db4f210da00a8f2b7f55895e0fb14667f4bb500439e8714672750082fad403fd29e6090cd1df30fe45fc562ffdf177b56312aa927fa2fe6bd8ad90a085a109a 0x2fe6b792826b6fae04b61878ef76bf3ae26a2c0147512c2b50696e3de14330c6db4940f3428343ab7b65edd7fb504844682ea8917d7d2a33229d6e18122c70dfd77e5e055a35895e0fb9466048a112600300439e87146727505f3ed5715ebd519fe6a61fccb17fd2463001ff17e350f864012539d810a71b6a0658c1e72ba926 0x4318d0040580c2db5eed42a5071444b65550794a7d81d5006d2cf339bacd6a12fb5100832a0dfa193a0c2cf4a91b0887b03e6e09426529ee3f11300196129e6a70e0a177ef03a0bb9f42f6aa1c2ff0a53bca32c20229f8b7f509959a524b700003e3a0d542a539864341f62ca8b6da83c6ff4a08fa16043f4c607cae37dbab7d 0xf34030709800c000d8ad4b07faa1c05075ca50194e07eabfbac27f9854aae2de5c0d6ce5ed97f950e94b07dcb702f72a540d070b05c4a53fc870180680b17fa5f8940319015aa24e10a9a0160032c7c84c32747f750081ca639494d8b2b2832b6ea84c6e85c6f07540d5113df8d67238901d6a2094c83d68046c9e82a320c917 0x244150e9962b47257aba81ce81f6f48bfe28060164b04838a0e5a5b2a0c8d0dd649ed9364542c02cb66adc4b8b287582ae82be87f68e40b942359e96d55b5d4a85905703fd06dd0a3dff1404b5f854161b2145503fd4541411c84a155e5c165c1ab416515147a72a0e149454503fc1950d7d5d0f1003135406b4415449c02341 0xca047a57b68d2addc6543c49ed687ead440702001735009b50ba707fb872b11286c6e02b80281ca21a874cb944a592b7a8077a075a081ac9610f8bbe67b89aa27a83ca0e9a207a01a83fef58bf32815fd32f66bff2802e80619a24e1101dd0c847680ea20a888a095a173a272f64a009a19898a0ea839e8816804bd2affaa018) (l 0x683868536f78a0cab38a2b280decfa8aea15f8100a2d6a1457519fc05512ad1136cf21581da9704a069e00a8d7f92951b0c3ffb28e5ac73aadb2a07db01fe604288aa212f70a0a200b9a885dcec8565023e12c425242e8227acda8581215821f8ff17f25d656734a01dadcc2a2e139413505159abdc2810a232884ad1395130a 0xa01f5ca01fa105a59a24f2ea844247403b46209676a06944c51136116f5034f41376ff5090d24379f280420507ed107dacb25820358446742076ce5392896689568a6d339ea1400340397141397a822b256dc00f34107411b436520d584ae17cdc2a1ca869e951f075813b6fde4ac1950c9dc656ce40f2880e88aeb2583a6821 0xb152702d6a25b25feaa19828682f6db6a08ba0e7a153be02801e8026a4588164427444c98cf09401b418246013ff50e1435f436b543652d9aaa992b54d83fcaffab59288feb086810289042c4eed7ff524e8202c021e1ad04a548c67b846aa128041210ab2583fed9c82c02030846ce6a235b71b4d844af44b7683d4a800efd2 0x85f0140e52c109a9abc4294ccb5434592b709c811edb915dac00b40319fc94d81c9e374aa24fd15adc225095415564b4bf6101a237a1a5b72a80ca1a9b99c4f87b3c90cd40f5c88506804043420f4731c044dc006791243e50b01524bb68d60e2ce61912dd952f606b8e2aa6c1df6b8a2dc2b742a59b0fad104d9cd492c58152 0x4fc028e84aa127a19af6eb6229c000ad26d008e9040b50f4dc1543ef6e8505bd0096d55046d0b00f2e3ca20ba0e9a021a233a155a21a804b01c883925796a9a0039676516d483f8f9098640097ff5dcd15370542a66cb5416178391722f88a67b929b03904eb31ce8b2f29c891354c3662a26d01c24767f16a5c4138190e216e 0x7280e5829bea540036c4558bb196e55f1d5d0136833bed468788a011a027be12dd8a0bfa1d2db2b75282ee808b6ba824682512f0817205107d03541db42b343db445508946e6424d6d42d5b6d411f42c03eb8fa883683ae88d6855e888a09ae958e45e8d3831020d0006d0c507ea5c2127d4bdfa91805fd0b16da56e3ec25fd9 0xab0762aff8a001ab12c65b12804e2386956082f5ca95430e3ec35f7429c470d2ac589632bb001107eb95105542996300b7b332a56ffaaf84aa5397010854fc043c75b094cf758bb1949b4009a172db8b75282ee808b6bac5ffd92802ef82b76282fe874b6ca85811bd04e0ea1fba091a13a829e84ae812f22a2a761754b7fe49 0x54b6bcad83e550597560a1e243a14295470c0a74f81ea0fda082ec6ac52b3ea00dace2ae8788480627e0a012f39664508d50ded58d40a35d511d414f4157412037a0126d3aaab520d57e2b12bc1fea8cc3208199d408790a67bb183cec4571742e040c506d6d284afec651ccbe19e988005ecf058d5089201aee046d0a588a56) (l 0x35742b5081d07cd019c021a2ff6b71282768596f90a25a847cd5f71432137a29b213f8e81427500fb6a163a25282422135a21be54455849a0a17d419ff89642d8ca020b648e2040e1dd5d5f6ebe2a8586864b7028266854a05ec34f429507fd07ad12540209099d0cdd8a8e56c1f5a82cb3a39e50915e402830d06868cbf5929 0x75f6d7ce54adec85b315c84e82041e34f320f489c57da9553154f0c9eb900400569e6017bedaf9ca0babe6dffd90be15e85782020b08eb2e2033ea557042e49e1222280287966bf0ac2411d75601e8475b057706c4a0bada16cc505d5d8dc19525c84da6fffb856dbc135321fd304bc80a14275b914f300bdceb00ad05143f34 0xa11061405f4c1500cd0cf7aa49014d0185ba749212804a555d0c1d05c1122d72085d94afe2b75e8d7b2fe38216c972008b297e2070a081d7563a10c054a14a82ab422d4c0316df5019c1652fd7bb50b4d050d135402091cf82b73a80868c4bd1342b489e0064d3a00cba12582b17788eae42f98083c1bae64271768bed402b7c 0x2e674850299507d59ca5ba91fb58b18b12d5720040918ab186552dfc72e4859eb662ac58082d9155f2660dae0884c021e2e95a52e0bae00a7a006d9205bafecb177f681a9468866522bc20530c74155b704bfd7cb5ffd7cc54300baa56e4b3b3ef1403b6e850d9d0bd42174a25103d8300ad04888a1c2dc6b732829685b689e 0x8284368416945a41573156f00aef8ab5d7452cf5c65221eb1625aae410b5184e20ed40c789c58b3fc5229fde500d6cf50c07b5f60ab58cae8a7d483d576d4665707d461567221f552930018e2f809e80ae9b7e1ead469461307214a602ba4e2a2898eee300dd23d7db5fd95238bbeff500fd00edf2d52b706d7a557cc2b5015d 0x3de9969a39cae8731e4058bd32d50ac8a92907ea0d7da1720fc0eba9d50aea95098e37e0ca07a8006dc4be6ab108125211574c1944959d1750949642c1cfd53a650b15e4566b3920494184e730651256e46ccb292c85839c50ffd57ce50e16ec5713d067aab29fa4be9afc2a027a023be7a85c6ddaa0ca830a205a0a9a1b7a1 0xa02ba1130b22b524225c95d03ac105b896a758fd6115018df1d6bae8a03abd3abe616ad68b39204970643a0c5583a81c0414c3b89793001d68551b569d496767e7a832a18a843e841ef72bfb2f70a207a65bf1505fb09936afb8a28a809685ceddca0d2881e88ab75a836e872b76a82ae8041259971020b536a71a7908102c50 0x155b791d05db16019806ef685c871ab49502002e9cc5d1218931f7280ce80cef8cae73c95321d6b7019d7606daaad6aa5009d925494a3e5929bf06853bbc2351d02c230df2eac5e0140e04a8264dca025ae3786db0177d980aa35a8b8e17280a6834a209a109a005be7a80cf842822b72280403f412232dd8b77a82b685d6fa2) (l 0xdd019d04260195d050c1721ccc6d37ee074d29836a209a6db80cf0eb95ae9baa882ac8a5180d74d0ac384f5aa54ac187e04c006d002df3d41e57cdc6fea140ef89624769a89cab93ee008e9d0f680434964bc80ad5c72afeae567a03cb09976804000b69af6cbcb273985a822e8a1e55ed1aac1855dc95b80c0fd474172bc3ac 0x51057c66f0dc9771514d6c852b26db94e55f101350657d05014df0d5a2f02166b5b017be5ff949ac61f0a544bf41d505cd40b02bb82b7ca0afa7978c4e158f113bf810d4a853d06a18d6a05b846a162a50007d4710eebc15b156d3513957246a810b87b5f6aab0a18010a032958b02133a081b5104d4adc6d53983529e8e6200 0xa690a567ce8aaed5a80fcab64566dc3af407a1e1854a1d0acbb48561d3c8b097745059d717c38508ed44840e061b5528296ee6a0aba0a7a0b5a071a23781efe02ad6e2128cdfed299ef757d9808a1aa868a1d9a151be2a80ce001a2c28a522086d542dc6b41a0057cc5fcf8407b7bf50a944c341e5012da61772515d512152e2 0xe15ab064706f5f8cbf8515eacdc1528086ca515542d5c0d43876e75dd179ac1875c5fe8ec25809c1a986ad2c2659082725851bd46e5507d2005478ca6425e86a1c3ab11e4236e1c2847684ebed617a860a84a03ddbad258e1d6b05034d036d2b4e730380ad18aac325aa96d63728f4e38a888e1b2e60a1d1b5921c93d00a943 0x9de6be6adc603fb47a866b5ba180e142b508ed077d131d11dd0a141f50797cd50882c682ee843e029a823eb5016d15d7d30580c299504856a263a0fa8f005ed4100fa0e1d016d00cd058497f5af28a2ba844385e6bc9d70f51fd030c894ca8aaa21c0d7435030bfa7450aaba1ac658548b3cad982d52b5ee2d5d14a12e45679c 0x7d25016dde115bb610aa55c2e4802abd57c7a1bd48af01dde49408dbaa004b842a9570b19979aa0100141800fe809e864015da6551dfdcd41bd8dea0bbb44e14a8e8c497d227a85ab712dceb54aeac70ba11b160b289ca17295b7624b7baa67b00ee6a02bad13a05809e8cde0528086de70345296723043504852a3a2a602ea8 0x22f5cbe1a231b0ae94adf03a2f2ae0740431da4555ad76bc3af1ebd7282febd4054d097c4c766f484aaad40f77d6576bc3aafab0b5138152874ccc7051e1f465144d029c16728a28da382831e0bda0a5bb9a82d699efe6a829e82ee843e8128d49aa4b6a37a9feff6007754f42ba95bf20806000bb4caa3bf2404f506d523b89 0x8af9ad6e021a02bad32827c2bf301b5a7515cf606a2aace8008e4a1652c4ee16a95cb5cebe9280b695c74e28705163c029b0a0aaad2232c2d56b08826993aa0b57aa7f8a872aad55cf0915f3f6978f5e297db5689fe955adf945f954cf738ec25fad7ae5131d0a141f51c1bd6192b860e1423b447741e53a7c7f40b1b882be61)) (n (l 0x37bcaee00856b65f19440f2710a8b6d2844a3982e68606885680ce8046299fd942c52bae2ba6e297795aa9401b6224c03fc5e150dea6bffbc87051e1e2cf1cd0e0acf783a8705519f3253451514c4944f59d153ad08d8b6a1c0777925060d23e550915f3f854857013dc58de070522bd46015868a9960ade6be6adc603fa1984 0xed280f690430f417f439b43b5091d08dd0e150c046a21ba090dd7c2554888b796f83a2ad05bb2e101411cc14d4fa55ea079d68a889ec1cf616112886682f6a855d748c073430b439743a5090d08cd00f84a39035618021f7043e10aca656070d642f5ea1aaf00011d2bbeb197f259554aed8b7fe0981074218ecf095fbd4034d 0x748502ae52bc60436b856e2515545750e8d0f5424f423f406b4e9fde57db50c5d1156f95f11405f4960a2b7baa6bb717c3a5ecd0c04aa21fa1ca8b0b20af8aa5107ad061d0c825737b2c2c505260921228876845637c2d042226f51c95c5f739061165575e9a1cc14d7aaee15019d00878a496f200bdfbaa03ba0d5a157a01fb 0xea04ba039d7c1d8266f968ba80f70244415eb0086aa68d280b68486814be2a92c01cd07d474628bee2d34717ce60acb7228043b5430b5b80de8467305f7e3281068096fbaa043a5909d4265110d0c6d1496f85062d10f661d2b040b52bce39811071410471ddca246ef6053b2f8e9009365b548001a681728e839989a8126c08 0x7ea850a225af96b5b81368b6a4e1cc431ea2850a225a062b44db701dd00ea5e2ca086c0e04a81f5bc940834121b6c1350f143b5be940537df5023d348646849683268c69a49c399f22fc2bf12fe0a027bef2811684ea223a03fa610796f15063d14b256c4b8a2bde56d48a84b51d02178c2d88ae6216019818b7c00e5a0a0c5d 0x2dfca2b2df8a0cdbdc282432b482055a03fa0170ef8cc95d31751655a621c86d573a88d6b66f060113a53f8d7f2538811e8386858e832ef6ea010c9d1cb647409aa5cab21432116811185d59611cc8795095cafbab754b92c2be8088c162916b325c6545d5b4955c42a2946e072abeb800609a236fc8e809f4af9936d80c69e7 0xa7d1a688222d59e8b0180ab4605fc56d1505d61857439865601fa055b8b0255a28a300ac42fe1515d6fd50bd5f301bdc654a3700f24a15a8106b8bf51a145546245885e3ab64a8643401980befc4a04da2badfaa17abe6041ab5f827cb540858a22ba0cfbdca84432f492e9029d03de69145383531115ff15fb2a5e2d28b8a25 0x4a210814322c28443350482aa01043e3e1030a30ac30b515a84055a085c001a45a1856181cc81850696cf4583c057b016039a79e02b5eaa20afa064b2d6a3021d10b8be7329a574938582c11adeca049a01ee943216a80c68346866688b6fc6a04fa5144bc4b038f840c28358c0b0c2d45398089c112d8cb062f4569d0073650) (l 0xd5aa850e7b3d4114372158dc797b35e50097ab93c924b2891c99ef72afe2a087a19a656b7024dfa97e451f1502610cd57259f844a2711082cc757b754086492091155f3cc8c44ff84c7229e4482287e24738118de4537110da433e42984322a29842221a827ba52887fe83ca51031c20f147d04862a310754721328c42451484 0x65813959d140a77f2503fdfed40d77015409b6f2fa778089a0326b58bffac5f957e4534a25224110ad6e075a0bef235c5d41034023ea864f2595096134a692418c030d2c03c2c9141077b65b4141148224d4061a580c24a0b920302f06b00db4b350ac51df0c8073a01a614b030eb4f00d347c407ed2806250d0443d64461345 0x9ea11ca55b229c61442269a19ffd422081a09040d00ae485851bd0d0b5d60c1cc2c0872e05068049b8aa87cb882e4abfa2822e9e6293886feb440f78bffdb5131d008247f534a85625944f64a0a1ae63eb891886148ac49271dd0a04da023a3f2804a2312c1072e357311a01a164a82a8b04aca57438edb60226d92a34015565 0xd6bf2140ad99ca06bb6b2e185707122c0baa291459f054d6d9d0a9fd7fb5808056aa2f0954837e093a01ff17b358898562e178c8482a160c5fe0900cd221c316aa9c480d34665bdd6495fed612d9348a5d2c998b6ce4101774a96083973a9300183148bc472018bfcf3fe55a3095496532091a0903fd04ae432b108fc6ac90c8 0xc0057a0b1bda2960e68589c588c53a9cbe3f02620480e020ee46ab2bc85c6f8c96572c168b660251bd06124918a25f32904ad6e222c30257608ac587c34ae4037a044de0176add2b519602c3683975a82069302c2e0183ba8cc28ac622f9349664221acc662ff048d24ae5e2a9948e592013c8c414b403432824e82a69c28f65 0xd2a0351845120154dd11764815eb64120157dcdaf25dc6f5752bc41201575d6679c84402e339dfe22ac30257608acdb0dd474a9e97c2826686756a8e4120168ce5f2c128db4a8130c2f88e24b9202dd058d098352dd0a343d8434a2 0 0) z z z z z z) z)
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
private def c3_ok : checkRange allData 4 12 (BR.at allData 0 25) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c4_ok : checkRange allData 4 16 (BR.at allData 0 91) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c5_ok : checkRange allData 4 20 (BR.at allData 0 174) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c6_ok : checkRange allData 4 24 (BR.at allData 0 521) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c7_ok : checkRange allData 2 28 (BR.at allData 1 531) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c8_ok : checkRange allData 4 30 (BR.at allData 2 533) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c9_ok : checkRange allData 4 34 (BR.at allData 3 372) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c10_ok : checkRange allData 4 38 (BR.at allData 4 306) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c11_ok : checkRange allData 3 42 (BR.at allData 4 566) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c12_ok : checkRange allData 4 45 (BR.at allData 5 968) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c13_ok : checkRange allData 4 49 (BR.at allData 6 673) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c14_ok : checkRange allData 3 53 (BR.at allData 7 565) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c15_ok : checkRange allData 4 56 (BR.at allData 9 477) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c16_ok : checkRange allData 3 60 (BR.at allData 11 201) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c17_ok : checkRange allData 4 63 (BR.at allData 12 645) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c18_ok : checkRange allData 4 67 (BR.at allData 13 455) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c19_ok : checkRange allData 4 71 (BR.at allData 14 185) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c20_ok : checkRange allData 4 75 (BR.at allData 14 874) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c21_ok : checkRange allData 4 79 (BR.at allData 15 841) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c22_ok : checkRange allData 4 83 (BR.at allData 20 596) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c23_ok : checkRange allData 4 87 (BR.at allData 20 970) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c24_ok : checkRange allData 4 91 (BR.at allData 21 462) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c25_ok : checkRange allData 4 95 (BR.at allData 23 124) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c26_ok : checkRange allData 4 99 (BR.at allData 24 174) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c27_ok : checkRange allData 2 103 (BR.at allData 25 221) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c28_ok : checkRange allData 1 105 (BR.at allData 27 339) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c29_ok : checkRange allData 3 106 (BR.at allData 28 476) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c30_ok : checkRange allData 4 109 (BR.at allData 31 173) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c31_ok : checkRange allData 3 113 (BR.at allData 31 708) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c32_ok : checkRange allData 3 116 (BR.at allData 32 699) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c33_ok : checkRange allData 4 119 (BR.at allData 34 246) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c34_ok : checkRange allData 4 123 (BR.at allData 35 235) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c35_ok : checkRange allData 4 127 (BR.at allData 35 616) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c36_ok : checkRange allData 3 131 (BR.at allData 37 573) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c37_ok : checkRange allData 4 134 (BR.at allData 38 573) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c38_ok : checkRange allData 4 138 (BR.at allData 40 369) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c39_ok : checkRange allData 4 142 (BR.at allData 41 227) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c40_ok : checkRange allData 4 146 (BR.at allData 41 824) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c41_ok : checkRange allData 4 150 (BR.at allData 41 943) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c42_ok : checkRange allData 4 154 (BR.at allData 42 39) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c43_ok : checkRange allData 4 158 (BR.at allData 42 103) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c44_ok : checkRange allData 4 162 (BR.at allData 42 167) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c45_ok : checkRange allData 4 166 (BR.at allData 42 272) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c46_ok : checkRange allData 4 170 (BR.at allData 42 392) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c47_ok : checkRange allData 4 174 (BR.at allData 42 512) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c48_ok : checkRange allData 4 178 (BR.at allData 42 632) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c49_ok : checkRange allData 4 182 (BR.at allData 42 678) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c50_ok : checkRange allData 4 186 (BR.at allData 42 728) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c51_ok : checkRange allData 4 190 (BR.at allData 42 786) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c52_ok : checkRange allData 4 194 (BR.at allData 42 850) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c53_ok : checkRange allData 4 198 (BR.at allData 42 917) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c54_ok : checkRange allData 4 202 (BR.at allData 42 963) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c55_ok : checkRange allData 4 206 (BR.at allData 42 1022) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c56_ok : checkRange allData 4 210 (BR.at allData 43 60) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c57_ok : checkRange allData 4 214 (BR.at allData 43 105) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c58_ok : checkRange allData 4 218 (BR.at allData 43 183) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c59_ok : checkRange allData 4 222 (BR.at allData 43 260) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c60_ok : checkRange allData 4 226 (BR.at allData 43 324) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c61_ok : checkRange allData 4 230 (BR.at allData 43 387) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c62_ok : checkRange allData 4 234 (BR.at allData 43 445) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c63_ok : checkRange allData 4 238 (BR.at allData 43 497) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c64_ok : checkRange allData 4 242 (BR.at allData 43 552) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c65_ok : checkRange allData 4 246 (BR.at allData 43 646) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c66_ok : checkRange allData 4 250 (BR.at allData 43 766) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c67_ok : checkRange allData 4 254 (BR.at allData 43 837) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c68_ok : checkRange allData 4 258 (BR.at allData 43 880) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c69_ok : checkRange allData 4 262 (BR.at allData 43 941) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c70_ok : checkRange allData 4 266 (BR.at allData 43 986) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c71_ok : checkRange allData 4 270 (BR.at allData 44 20) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c72_ok : checkRange allData 4 274 (BR.at allData 44 81) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c73_ok : checkRange allData 4 278 (BR.at allData 44 122) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c74_ok : checkRange allData 4 282 (BR.at allData 44 175) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c75_ok : checkRange allData 4 286 (BR.at allData 44 249) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c76_ok : checkRange allData 4 290 (BR.at allData 44 310) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c77_ok : checkRange allData 4 294 (BR.at allData 44 351) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c78_ok : checkRange allData 4 298 (BR.at allData 44 395) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c79_ok : checkRange allData 4 302 (BR.at allData 44 445) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c80_ok : checkRange allData 4 306 (BR.at allData 44 493) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c81_ok : checkRange allData 4 310 (BR.at allData 44 557) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c82_ok : checkRange allData 4 314 (BR.at allData 44 615) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c83_ok : checkRange allData 4 318 (BR.at allData 44 676) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c84_ok : checkRange allData 4 322 (BR.at allData 44 728) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c85_ok : checkRange allData 4 326 (BR.at allData 44 773) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c86_ok : checkRange allData 4 330 (BR.at allData 44 821) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c87_ok : checkRange allData 4 334 (BR.at allData 44 937) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c88_ok : checkRange allData 4 338 (BR.at allData 45 29) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c89_ok : checkRange allData 4 342 (BR.at allData 45 93) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c90_ok : checkRange allData 4 346 (BR.at allData 45 129) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c91_ok : checkRange allData 4 350 (BR.at allData 45 191) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c92_ok : checkRange allData 4 354 (BR.at allData 45 255) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c93_ok : checkRange allData 4 358 (BR.at allData 45 318) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c94_ok : checkRange allData 4 362 (BR.at allData 45 374) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c95_ok : checkRange allData 4 366 (BR.at allData 45 389) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c96_ok : checkRange allData 4 370 (BR.at allData 45 461) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c97_ok : checkRange allData 4 374 (BR.at allData 45 523) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c98_ok : checkRange allData 4 378 (BR.at allData 45 582) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c99_ok : checkRange allData 4 382 (BR.at allData 45 662) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c100_ok : checkRange allData 4 386 (BR.at allData 45 736) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c101_ok : checkRange allData 4 390 (BR.at allData 45 778) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c102_ok : checkRange allData 4 394 (BR.at allData 45 822) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c103_ok : checkRange allData 4 398 (BR.at allData 45 886) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c104_ok : checkRange allData 4 402 (BR.at allData 45 950) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c105_ok : checkRange allData 4 406 (BR.at allData 45 1013) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c106_ok : checkRange allData 4 410 (BR.at allData 46 43) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c107_ok : checkRange allData 4 414 (BR.at allData 46 97) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c108_ok : checkRange allData 4 418 (BR.at allData 46 97) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c109_ok : checkRange allData 4 422 (BR.at allData 46 165) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c110_ok : checkRange allData 4 426 (BR.at allData 46 223) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c111_ok : checkRange allData 4 430 (BR.at allData 46 279) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c112_ok : checkRange allData 4 434 (BR.at allData 46 359) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c113_ok : checkRange allData 4 438 (BR.at allData 46 415) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c114_ok : checkRange allData 4 442 (BR.at allData 46 472) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c115_ok : checkRange allData 4 446 (BR.at allData 46 532) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c116_ok : checkRange allData 4 450 (BR.at allData 46 580) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c117_ok : checkRange allData 4 454 (BR.at allData 46 592) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c118_ok : checkRange allData 4 458 (BR.at allData 46 629) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c119_ok : checkRange allData 4 462 (BR.at allData 46 682) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c120_ok : checkRange allData 4 466 (BR.at allData 46 738) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c121_ok : checkRange allData 4 470 (BR.at allData 46 789) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c122_ok : checkRange allData 4 474 (BR.at allData 46 850) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c123_ok : checkRange allData 4 478 (BR.at allData 46 913) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c124_ok : checkRange allData 4 482 (BR.at allData 46 971) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c125_ok : checkRange allData 4 486 (BR.at allData 47 4) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c126_ok : checkRange allData 4 490 (BR.at allData 47 66) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c127_ok : checkRange allData 4 494 (BR.at allData 47 123) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c128_ok : checkRange allData 4 498 (BR.at allData 47 184) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c129_ok : checkRange allData 4 502 (BR.at allData 47 244) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c130_ok : checkRange allData 4 506 (BR.at allData 47 298) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c131_ok : checkRange allData 4 510 (BR.at allData 47 358) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c132_ok : checkRange allData 4 514 (BR.at allData 47 417) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c133_ok : checkRange allData 4 518 (BR.at allData 47 494) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c134_ok : checkRange allData 4 522 (BR.at allData 47 613) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c135_ok : checkRange allData 4 526 (BR.at allData 47 668) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c136_ok : checkRange allData 4 530 (BR.at allData 47 725) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c137_ok : checkRange allData 4 534 (BR.at allData 47 779) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c138_ok : checkRange allData 4 538 (BR.at allData 47 828) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c139_ok : checkRange allData 4 542 (BR.at allData 47 848) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c140_ok : checkRange allData 4 546 (BR.at allData 47 868) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c141_ok : checkRange allData 4 550 (BR.at allData 47 878) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c142_ok : checkRange allData 4 554 (BR.at allData 47 908) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c143_ok : checkRange allData 4 558 (BR.at allData 47 938) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c144_ok : checkRange allData 4 562 (BR.at allData 48 20) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c145_ok : checkRange allData 4 566 (BR.at allData 48 76) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c146_ok : checkRange allData 4 570 (BR.at allData 48 138) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c147_ok : checkRange allData 4 574 (BR.at allData 48 216) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c148_ok : checkRange allData 4 578 (BR.at allData 48 280) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c149_ok : checkRange allData 4 582 (BR.at allData 48 339) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c150_ok : checkRange allData 4 586 (BR.at allData 48 395) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c151_ok : checkRange allData 4 590 (BR.at allData 48 512) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c152_ok : checkRange allData 4 594 (BR.at allData 48 590) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c153_ok : checkRange allData 4 598 (BR.at allData 48 643) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c154_ok : checkRange allData 4 602 (BR.at allData 48 729) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c155_ok : checkRange allData 4 606 (BR.at allData 48 797) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c156_ok : checkRange allData 4 610 (BR.at allData 48 870) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c157_ok : checkRange allData 4 614 (BR.at allData 48 968) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c158_ok : checkRange allData 4 618 (BR.at allData 49 50) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c159_ok : checkRange allData 4 622 (BR.at allData 49 133) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c160_ok : checkRange allData 4 626 (BR.at allData 49 192) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c161_ok : checkRange allData 4 630 (BR.at allData 49 243) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c162_ok : checkRange allData 4 634 (BR.at allData 49 293) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c163_ok : checkRange allData 4 638 (BR.at allData 49 382) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c164_ok : checkRange allData 4 642 (BR.at allData 49 450) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c165_ok : checkRange allData 4 646 (BR.at allData 49 528) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c166_ok : checkRange allData 4 650 (BR.at allData 49 592) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c167_ok : checkRange allData 4 654 (BR.at allData 49 656) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c168_ok : checkRange allData 4 658 (BR.at allData 49 720) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c169_ok : checkRange allData 4 662 (BR.at allData 49 781) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c170_ok : checkRange allData 4 666 (BR.at allData 49 840) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c171_ok : checkRange allData 4 670 (BR.at allData 49 913) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c172_ok : checkRange allData 4 674 (BR.at allData 49 972) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c173_ok : checkRange allData 4 678 (BR.at allData 50 6) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c174_ok : checkRange allData 4 682 (BR.at allData 50 107) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c175_ok : checkRange allData 4 686 (BR.at allData 50 166) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c176_ok : checkRange allData 4 690 (BR.at allData 50 227) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c177_ok : checkRange allData 4 694 (BR.at allData 50 281) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c178_ok : checkRange allData 4 698 (BR.at allData 50 334) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c179_ok : checkRange allData 4 702 (BR.at allData 50 398) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c180_ok : checkRange allData 4 706 (BR.at allData 50 456) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c181_ok : checkRange allData 4 710 (BR.at allData 50 545) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c182_ok : checkRange allData 4 714 (BR.at allData 50 609) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c183_ok : checkRange allData 4 718 (BR.at allData 50 665) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c184_ok : checkRange allData 4 722 (BR.at allData 50 720) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c185_ok : checkRange allData 4 726 (BR.at allData 50 784) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c186_ok : checkRange allData 4 730 (BR.at allData 50 837) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c187_ok : checkRange allData 4 734 (BR.at allData 50 906) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c188_ok : checkRange allData 4 738 (BR.at allData 50 970) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c189_ok : checkRange allData 4 742 (BR.at allData 51 19) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c190_ok : checkRange allData 4 746 (BR.at allData 51 77) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c191_ok : checkRange allData 4 750 (BR.at allData 51 132) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c192_ok : checkRange allData 4 754 (BR.at allData 51 190) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c193_ok : checkRange allData 4 758 (BR.at allData 51 251) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c194_ok : checkRange allData 4 762 (BR.at allData 51 306) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c195_ok : checkRange allData 4 766 (BR.at allData 51 358) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c196_ok : checkRange allData 4 770 (BR.at allData 51 419) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c197_ok : checkRange allData 4 774 (BR.at allData 51 480) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c198_ok : checkRange allData 4 778 (BR.at allData 51 541) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c199_ok : checkRange allData 4 782 (BR.at allData 51 602) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c200_ok : checkRange allData 4 786 (BR.at allData 51 658) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c201_ok : checkRange allData 4 790 (BR.at allData 51 719) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c202_ok : checkRange allData 4 794 (BR.at allData 51 783) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c203_ok : checkRange allData 4 798 (BR.at allData 51 847) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c204_ok : checkRange allData 4 802 (BR.at allData 51 911) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c205_ok : checkRange allData 4 806 (BR.at allData 51 970) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c206_ok : checkRange allData 4 810 (BR.at allData 52 7) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c207_ok : checkRange allData 4 814 (BR.at allData 52 58) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c208_ok : checkRange allData 4 818 (BR.at allData 52 128) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c209_ok : checkRange allData 4 822 (BR.at allData 52 186) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c210_ok : checkRange allData 4 826 (BR.at allData 52 250) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c211_ok : checkRange allData 4 830 (BR.at allData 52 332) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c212_ok : checkRange allData 4 834 (BR.at allData 52 410) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c213_ok : checkRange allData 4 838 (BR.at allData 52 468) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c214_ok : checkRange allData 4 842 (BR.at allData 52 560) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c215_ok : checkRange allData 4 846 (BR.at allData 56 287) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c216_ok : checkRange allData 4 850 (BR.at allData 56 797) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c217_ok : checkRange allData 4 854 (BR.at allData 57 14) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c218_ok : checkRange allData 4 858 (BR.at allData 57 282) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c219_ok : checkRange allData 4 862 (BR.at allData 58 65) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c220_ok : checkRange allData 3 866 (BR.at allData 59 238) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c221_ok : checkRange allData 4 869 (BR.at allData 60 486) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c222_ok : checkRange allData 2 873 (BR.at allData 60 855) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c223_ok : checkRange allData 4 875 (BR.at allData 67 931) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c224_ok : checkRange allData 4 879 (BR.at allData 68 249) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c225_ok : checkRange allData 4 883 (BR.at allData 68 784) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c226_ok : checkRange allData 2 887 (BR.at allData 69 747) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c227_ok : checkRange allData 4 889 (BR.at allData 74 976) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c228_ok : checkRange allData 3 893 (BR.at allData 78 744) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c229_ok : checkRange allData 3 896 (BR.at allData 79 781) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c230_ok : checkRange allData 2 899 (BR.at allData 81 487) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c231_ok : checkRange allData 3 901 (BR.at allData 83 199) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c232_ok : checkRange allData 4 904 (BR.at allData 84 765) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c233_ok : checkRange allData 4 908 (BR.at allData 84 971) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c234_ok : checkRange allData 3 912 (BR.at allData 85 187) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c235_ok : checkRange allData 4 915 (BR.at allData 89 42) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c236_ok : checkRange allData 3 919 (BR.at allData 89 310) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c237_ok : checkRange allData 4 922 (BR.at allData 92 123) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c238_ok : checkRange allData 2 926 (BR.at allData 92 366) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c239_ok : checkRange allData 3 928 (BR.at allData 96 877) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c240_ok : checkRange allData 3 931 (BR.at allData 98 285) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c241_ok : checkRange allData 4 934 (BR.at allData 100 233) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c242_ok : checkRange allData 4 938 (BR.at allData 101 184) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c243_ok : checkRange allData 2 942 (BR.at allData 101 441) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c244_ok : checkRange allData 2 944 (BR.at allData 103 518) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c245_ok : checkRange allData 3 946 (BR.at allData 104 502) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c246_ok : checkRange allData 1 949 (BR.at allData 105 983) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c247_ok : checkRange allData 2 950 (BR.at allData 106 1001) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c248_ok : checkRange allData 1 952 (BR.at allData 110 732) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c249_ok : checkRange allData 2 953 (BR.at allData 112 732) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c250_ok : checkRange allData 4 955 (BR.at allData 113 928) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c251_ok : checkRange allData 2 959 (BR.at allData 114 197) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c252_ok : checkRange allData 3 961 (BR.at allData 117 3) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c253_ok : checkRange allData 1 964 (BR.at allData 118 345) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c254_ok : checkRange allData 4 965 (BR.at allData 119 328) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c255_ok : checkRange allData 2 969 (BR.at allData 119 871) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c256_ok : checkRange allData 4 971 (BR.at allData 122 732) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c257_ok : checkRange allData 2 975 (BR.at allData 123 881) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c258_ok : checkRange allData 3 977 (BR.at allData 125 998) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c259_ok : checkRange allData 1 980 (BR.at allData 126 975) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c260_ok : checkRange allData 4 981 (BR.at allData 128 228) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c261_ok : checkRange allData 4 985 (BR.at allData 129 74) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c262_ok : checkRange allData 2 989 (BR.at allData 131 802) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c263_ok : checkRange allData 4 991 (BR.at allData 133 165) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c264_ok : checkRange allData 4 995 (BR.at allData 133 861) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c265_ok : checkRange allData 2 999 (BR.at allData 134 447) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c266_ok : checkRange allData 4 1001 (BR.at allData 136 184) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c267_ok : checkRange allData 4 1005 (BR.at allData 136 565) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c268_ok : checkRange allData 2 1009 (BR.at allData 137 267) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c269_ok : checkRange allData 3 1011 (BR.at allData 140 108) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c270_ok : checkRange allData 4 1014 (BR.at allData 141 284) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c271_ok : checkRange allData 4 1018 (BR.at allData 142 45) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c272_ok : checkRange allData 1 1022 (BR.at allData 142 1018) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c273_ok : checkRange allData 4 1023 (BR.at allData 145 522) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c274_ok : checkRange allData 2 1027 (BR.at allData 146 420) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c275_ok : checkRange allData 2 1029 (BR.at allData 148 172) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c276_ok : checkRange allData 3 1031 (BR.at allData 149 470) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c277_ok : checkRange allData 4 1034 (BR.at allData 150 1001) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c278_ok : checkRange allData 2 1038 (BR.at allData 151 548) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c279_ok : checkRange allData 4 1040 (BR.at allData 152 906) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c280_ok : checkRange allData 4 1044 (BR.at allData 157 280) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c281_ok : checkRange allData 4 1048 (BR.at allData 158 310) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c282_ok : checkRange allData 1 1052 (BR.at allData 158 818) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c283_ok : checkRange allData 1 1053 (BR.at allData 161 377) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c284_ok : checkRange allData 1 1054 (BR.at allData 162 520) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c285_ok : checkRange allData 2 1055 (BR.at allData 163 564) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c286_ok : checkRange allData 4 1057 (BR.at allData 164 1004) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c287_ok : checkRange allData 1 1061 (BR.at allData 165 866) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c288_ok : checkRange allData 4 1062 (BR.at allData 167 482) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c289_ok : checkRange allData 4 1066 (BR.at allData 167 894) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c290_ok : checkRange allData 4 1070 (BR.at allData 168 613) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c291_ok : checkRange allData 4 1074 (BR.at allData 169 784) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c292_ok : checkRange allData 2 1078 (BR.at allData 170 189) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c293_ok : checkRange allData 4 1080 (BR.at allData 171 521) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c294_ok : checkRange allData 2 1084 (BR.at allData 171 784) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c295_ok : checkRange allData 4 1086 (BR.at allData 173 232) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c296_ok : checkRange allData 3 1090 (BR.at allData 173 677) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c297_ok : checkRange allData 4 1093 (BR.at allData 174 728) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c298_ok : checkRange allData 4 1097 (BR.at allData 176 865) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c299_ok : checkRange allData 2 1101 (BR.at allData 177 284) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c300_ok : checkRange allData 2 1103 (BR.at allData 178 889) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c301_ok : checkRange allData 4 1105 (BR.at allData 180 255) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c302_ok : checkRange allData 4 1109 (BR.at allData 181 291) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c303_ok : checkRange allData 3 1113 (BR.at allData 181 652) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c304_ok : checkRange allData 1 1116 (BR.at allData 183 593) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c305_ok : checkRange allData 4 1117 (BR.at allData 185 231) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c306_ok : checkRange allData 4 1121 (BR.at allData 186 1001) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c307_ok : checkRange allData 2 1125 (BR.at allData 188 305) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c308_ok : checkRange allData 4 1127 (BR.at allData 189 853) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c309_ok : checkRange allData 4 1131 (BR.at allData 190 46) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c310_ok : checkRange allData 2 1135 (BR.at allData 190 600) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c311_ok : checkRange allData 4 1137 (BR.at allData 194 805) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c312_ok : checkRange allData 4 1141 (BR.at allData 195 1009) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c313_ok : checkRange allData 3 1145 (BR.at allData 196 901) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c314_ok : checkRange allData 4 1148 (BR.at allData 198 181) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c315_ok : checkRange allData 3 1152 (BR.at allData 198 546) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c316_ok : checkRange allData 4 1155 (BR.at allData 201 72) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c317_ok : checkRange allData 1 1159 (BR.at allData 201 641) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c318_ok : checkRange allData 4 1160 (BR.at allData 202 960) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c319_ok : checkRange allData 1 1164 (BR.at allData 203 725) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c320_ok : checkRange allData 3 1165 (BR.at allData 208 803) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c321_ok : checkRange allData 2 1168 (BR.at allData 210 736) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c322_ok : checkRange allData 2 1170 (BR.at allData 212 354) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c323_ok : checkRange allData 2 1172 (BR.at allData 213 763) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c324_ok : checkRange allData 3 1174 (BR.at allData 214 742) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c325_ok : checkRange allData 4 1177 (BR.at allData 215 1013) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c326_ok : checkRange allData 3 1181 (BR.at allData 216 954) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c327_ok : checkRange allData 1 1184 (BR.at allData 218 744) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c328_ok : checkRange allData 4 1185 (BR.at allData 220 863) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c329_ok : checkRange allData 1 1189 (BR.at allData 221 868) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c330_ok : checkRange allData 4 1190 (BR.at allData 223 456) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c331_ok : checkRange allData 1 1194 (BR.at allData 224 388) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c332_ok : checkRange allData 4 1195 (BR.at allData 226 475) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c333_ok : checkRange allData 2 1199 (BR.at allData 227 114) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c334_ok : checkRange allData 3 1201 (BR.at allData 228 91) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c335_ok : checkRange allData 2 1204 (BR.at allData 230 29) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c336_ok : checkRange allData 3 1206 (BR.at allData 232 385) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c337_ok : checkRange allData 4 1209 (BR.at allData 233 770) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c338_ok : checkRange allData 1 1213 (BR.at allData 235 653) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c339_ok : checkRange allData 4 1214 (BR.at allData 236 860) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c340_ok : checkRange allData 4 1218 (BR.at allData 237 862) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c341_ok : checkRange allData 1 1222 (BR.at allData 238 610) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c342_ok : checkRange allData 2 1223 (BR.at allData 239 943) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c343_ok : checkRange allData 4 1225 (BR.at allData 241 21) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c344_ok : checkRange allData 2 1229 (BR.at allData 243 119) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c345_ok : checkRange allData 2 1231 (BR.at allData 244 1007) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c346_ok : checkRange allData 1 1233 (BR.at allData 246 235) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c347_ok : checkRange allData 2 1234 (BR.at allData 247 350) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c348_ok : checkRange allData 4 1236 (BR.at allData 248 343) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c349_ok : checkRange allData 2 1240 (BR.at allData 250 794) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c350_ok : checkRange allData 2 1242 (BR.at allData 251 781) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c351_ok : checkRange allData 3 1244 (BR.at allData 252 826) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c352_ok : checkRange allData 2 1247 (BR.at allData 254 287) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c353_ok : checkRange allData 3 1249 (BR.at allData 255 493) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c354_ok : checkRange allData 3 1252 (BR.at allData 257 466) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c355_ok : checkRange allData 3 1255 (BR.at allData 258 683) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c356_ok : checkRange allData 3 1258 (BR.at allData 260 508) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c357_ok : checkRange allData 1 1261 (BR.at allData 262 280) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c358_ok : checkRange allData 4 1262 (BR.at allData 263 317) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c359_ok : checkRange allData 4 1266 (BR.at allData 264 203) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c360_ok : checkRange allData 1 1270 (BR.at allData 264 550) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c361_ok : checkRange allData 2 1271 (BR.at allData 266 375) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c362_ok : checkRange allData 2 1273 (BR.at allData 267 834) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c363_ok : checkRange allData 2 1275 (BR.at allData 268 837) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c364_ok : checkRange allData 3 1277 (BR.at allData 270 303) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c365_ok : checkRange allData 3 1280 (BR.at allData 273 315) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c366_ok : checkRange allData 3 1283 (BR.at allData 274 957) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c367_ok : checkRange allData 4 1286 (BR.at allData 276 291) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c368_ok : checkRange allData 4 1290 (BR.at allData 277 13) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c369_ok : checkRange allData 2 1294 (BR.at allData 277 1022) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c370_ok : checkRange allData 4 1296 (BR.at allData 281 31) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c371_ok : checkRange allData 4 1300 (BR.at allData 281 827) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c372_ok : checkRange allData 1 1304 (BR.at allData 282 515) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c373_ok : checkRange allData 3 1305 (BR.at allData 283 630) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c374_ok : checkRange allData 1 1308 (BR.at allData 285 756) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c375_ok : checkRange allData 2 1309 (BR.at allData 287 286) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c376_ok : checkRange allData 4 1311 (BR.at allData 290 196) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c377_ok : checkRange allData 4 1315 (BR.at allData 291 560) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c378_ok : checkRange allData 4 1319 (BR.at allData 292 231) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c379_ok : checkRange allData 4 1323 (BR.at allData 292 935) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c380_ok : checkRange allData 1 1327 (BR.at allData 293 397) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c381_ok : checkRange allData 4 1328 (BR.at allData 295 336) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c382_ok : checkRange allData 4 1332 (BR.at allData 296 9) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c383_ok : checkRange allData 2 1336 (BR.at allData 299 248) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c384_ok : checkRange allData 4 1338 (BR.at allData 301 774) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c385_ok : checkRange allData 4 1342 (BR.at allData 303 172) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c386_ok : checkRange allData 2 1346 (BR.at allData 303 804) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c387_ok : checkRange allData 4 1348 (BR.at allData 305 151) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c388_ok : checkRange allData 4 1352 (BR.at allData 306 218) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c389_ok : checkRange allData 4 1356 (BR.at allData 306 936) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c390_ok : checkRange allData 3 1360 (BR.at allData 307 933) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c391_ok : checkRange allData 3 1363 (BR.at allData 308 938) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c392_ok : checkRange allData 2 1366 (BR.at allData 310 227) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c393_ok : checkRange allData 2 1368 (BR.at allData 311 344) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c394_ok : checkRange allData 4 1370 (BR.at allData 312 650) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c395_ok : checkRange allData 4 1374 (BR.at allData 316 23) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c396_ok : checkRange allData 4 1378 (BR.at allData 318 627) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c397_ok : checkRange allData 2 1382 (BR.at allData 319 685) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c398_ok : checkRange allData 1 1384 (BR.at allData 320 861) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c399_ok : checkRange allData 1 1385 (BR.at allData 322 36) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c400_ok : checkRange allData 3 1386 (BR.at allData 323 813) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c401_ok : checkRange allData 2 1389 (BR.at allData 325 313) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c402_ok : checkRange allData 1 1391 (BR.at allData 327 8) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c403_ok : checkRange allData 2 1392 (BR.at allData 327 1022) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c404_ok : checkRange allData 2 1394 (BR.at allData 329 61) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c405_ok : checkRange allData 3 1396 (BR.at allData 330 308) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c406_ok : checkRange allData 4 1399 (BR.at allData 331 939) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c407_ok : checkRange allData 3 1403 (BR.at allData 332 223) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c408_ok : checkRange allData 4 1406 (BR.at allData 333 835) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c409_ok : checkRange allData 3 1410 (BR.at allData 334 742) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c410_ok : checkRange allData 4 1413 (BR.at allData 335 947) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c411_ok : checkRange allData 4 1417 (BR.at allData 337 321) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c412_ok : checkRange allData 4 1421 (BR.at allData 339 790) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c413_ok : checkRange allData 4 1425 (BR.at allData 340 234) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c414_ok : checkRange allData 4 1429 (BR.at allData 340 324) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c415_ok : checkRange allData 4 1433 (BR.at allData 340 413) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c416_ok : checkRange allData 4 1437 (BR.at allData 340 501) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c417_ok : checkRange allData 4 1441 (BR.at allData 340 606) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c418_ok : checkRange allData 4 1445 (BR.at allData 340 695) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c419_ok : checkRange allData 4 1449 (BR.at allData 340 786) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c420_ok : checkRange allData 4 1453 (BR.at allData 340 866) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c421_ok : checkRange allData 4 1457 (BR.at allData 340 913) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c422_ok : checkRange allData 4 1461 (BR.at allData 340 949) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c423_ok : checkRange allData 4 1465 (BR.at allData 341 16) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c424_ok : checkRange allData 4 1469 (BR.at allData 341 119) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c425_ok : checkRange allData 4 1473 (BR.at allData 341 227) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c426_ok : checkRange allData 4 1477 (BR.at allData 341 304) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c427_ok : checkRange allData 4 1481 (BR.at allData 341 398) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c428_ok : checkRange allData 4 1485 (BR.at allData 341 500) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c429_ok : checkRange allData 4 1489 (BR.at allData 341 615) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c430_ok : checkRange allData 4 1493 (BR.at allData 341 731) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c431_ok : checkRange allData 4 1497 (BR.at allData 341 851) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c432_ok : checkRange allData 4 1501 (BR.at allData 341 907) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c433_ok : checkRange allData 4 1505 (BR.at allData 342 6) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c434_ok : checkRange allData 4 1509 (BR.at allData 342 109) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c435_ok : checkRange allData 4 1513 (BR.at allData 343 779) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c436_ok : checkRange allData 4 1517 (BR.at allData 344 81) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c437_ok : checkRange allData 1 1521 (BR.at allData 345 281) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c438_ok : checkRange allData 1 1522 (BR.at allData 346 308) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c439_ok : checkRange allData 4 1523 (BR.at allData 348 207) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c440_ok : checkRange allData 4 1527 (BR.at allData 350 253) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c441_ok : checkRange allData 2 1531 (BR.at allData 350 925) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c442_ok : checkRange allData 3 1533 (BR.at allData 352 62) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c443_ok : checkRange allData 4 1536 (BR.at allData 353 638) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c444_ok : checkRange allData 3 1540 (BR.at allData 353 929) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c445_ok : checkRange allData 2 1543 (BR.at allData 355 468) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c446_ok : checkRange allData 2 1545 (BR.at allData 356 660) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c447_ok : checkRange allData 2 1547 (BR.at allData 357 1005) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c448_ok : checkRange allData 2 1549 (BR.at allData 358 1018) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c449_ok : checkRange allData 3 1551 (BR.at allData 361 314) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c450_ok : checkRange allData 1 1554 (BR.at allData 363 389) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c451_ok : checkRange allData 3 1555 (BR.at allData 364 582) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c452_ok : checkRange allData 4 1558 (BR.at allData 367 492) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c453_ok : checkRange allData 2 1562 (BR.at allData 368 620) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c454_ok : checkRange allData 4 1564 (BR.at allData 370 243) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c455_ok : checkRange allData 1 1568 (BR.at allData 372 974) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c456_ok : checkRange allData 2 1569 (BR.at allData 374 96) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c457_ok : checkRange allData 4 1571 (BR.at allData 377 320) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c458_ok : checkRange allData 2 1575 (BR.at allData 378 21) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c459_ok : checkRange allData 2 1577 (BR.at allData 384 780) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c460_ok : checkRange allData 3 1579 (BR.at allData 385 791) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c461_ok : checkRange allData 2 1582 (BR.at allData 387 302) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c462_ok : checkRange allData 1 1584 (BR.at allData 388 486) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c463_ok : checkRange allData 3 1585 (BR.at allData 389 526) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c464_ok : checkRange allData 4 1588 (BR.at allData 391 214) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c465_ok : checkRange allData 4 1592 (BR.at allData 391 985) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c466_ok : checkRange allData 4 1596 (BR.at allData 392 53) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c467_ok : checkRange allData 4 1600 (BR.at allData 392 214) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c468_ok : checkRange allData 4 1604 (BR.at allData 392 319) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c469_ok : checkRange allData 4 1608 (BR.at allData 392 391) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c470_ok : checkRange allData 2 1612 (BR.at allData 392 583) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c471_ok : checkRange allData 4 1614 (BR.at allData 394 224) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c472_ok : checkRange allData 4 1618 (BR.at allData 394 901) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c473_ok : checkRange allData 4 1622 (BR.at allData 394 1004) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c474_ok : checkRange allData 4 1626 (BR.at allData 395 71) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c475_ok : checkRange allData 3 1630 (BR.at allData 395 528) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c476_ok : checkRange allData 2 1633 (BR.at allData 396 613) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 4 0 0 0 h c0_ok
  have h := step 4 4 0 0 h c1_ok
  have h := step 4 8 0 0 h c2_ok
  have h := step 4 12 0 25 h c3_ok
  have h := step 4 16 0 91 h c4_ok
  have h := step 4 20 0 174 h c5_ok
  have h := step 4 24 0 521 h c6_ok
  have h := step 2 28 1 531 h c7_ok
  have h := step 4 30 2 533 h c8_ok
  have h := step 4 34 3 372 h c9_ok
  have h := step 4 38 4 306 h c10_ok
  have h := step 3 42 4 566 h c11_ok
  have h := step 4 45 5 968 h c12_ok
  have h := step 4 49 6 673 h c13_ok
  have h := step 3 53 7 565 h c14_ok
  have h := step 4 56 9 477 h c15_ok
  have h := step 3 60 11 201 h c16_ok
  have h := step 4 63 12 645 h c17_ok
  have h := step 4 67 13 455 h c18_ok
  have h := step 4 71 14 185 h c19_ok
  have h := step 4 75 14 874 h c20_ok
  have h := step 4 79 15 841 h c21_ok
  have h := step 4 83 20 596 h c22_ok
  have h := step 4 87 20 970 h c23_ok
  have h := step 4 91 21 462 h c24_ok
  have h := step 4 95 23 124 h c25_ok
  have h := step 4 99 24 174 h c26_ok
  have h := step 2 103 25 221 h c27_ok
  have h := step 1 105 27 339 h c28_ok
  have h := step 3 106 28 476 h c29_ok
  have h := step 4 109 31 173 h c30_ok
  have h := step 3 113 31 708 h c31_ok
  have h := step 3 116 32 699 h c32_ok
  have h := step 4 119 34 246 h c33_ok
  have h := step 4 123 35 235 h c34_ok
  have h := step 4 127 35 616 h c35_ok
  have h := step 3 131 37 573 h c36_ok
  have h := step 4 134 38 573 h c37_ok
  have h := step 4 138 40 369 h c38_ok
  have h := step 4 142 41 227 h c39_ok
  have h := step 4 146 41 824 h c40_ok
  have h := step 4 150 41 943 h c41_ok
  have h := step 4 154 42 39 h c42_ok
  have h := step 4 158 42 103 h c43_ok
  have h := step 4 162 42 167 h c44_ok
  have h := step 4 166 42 272 h c45_ok
  have h := step 4 170 42 392 h c46_ok
  have h := step 4 174 42 512 h c47_ok
  have h := step 4 178 42 632 h c48_ok
  have h := step 4 182 42 678 h c49_ok
  have h := step 4 186 42 728 h c50_ok
  have h := step 4 190 42 786 h c51_ok
  have h := step 4 194 42 850 h c52_ok
  have h := step 4 198 42 917 h c53_ok
  have h := step 4 202 42 963 h c54_ok
  have h := step 4 206 42 1022 h c55_ok
  have h := step 4 210 43 60 h c56_ok
  have h := step 4 214 43 105 h c57_ok
  have h := step 4 218 43 183 h c58_ok
  have h := step 4 222 43 260 h c59_ok
  have h := step 4 226 43 324 h c60_ok
  have h := step 4 230 43 387 h c61_ok
  have h := step 4 234 43 445 h c62_ok
  have h := step 4 238 43 497 h c63_ok
  have h := step 4 242 43 552 h c64_ok
  have h := step 4 246 43 646 h c65_ok
  have h := step 4 250 43 766 h c66_ok
  have h := step 4 254 43 837 h c67_ok
  have h := step 4 258 43 880 h c68_ok
  have h := step 4 262 43 941 h c69_ok
  have h := step 4 266 43 986 h c70_ok
  have h := step 4 270 44 20 h c71_ok
  have h := step 4 274 44 81 h c72_ok
  have h := step 4 278 44 122 h c73_ok
  have h := step 4 282 44 175 h c74_ok
  have h := step 4 286 44 249 h c75_ok
  have h := step 4 290 44 310 h c76_ok
  have h := step 4 294 44 351 h c77_ok
  have h := step 4 298 44 395 h c78_ok
  have h := step 4 302 44 445 h c79_ok
  have h := step 4 306 44 493 h c80_ok
  have h := step 4 310 44 557 h c81_ok
  have h := step 4 314 44 615 h c82_ok
  have h := step 4 318 44 676 h c83_ok
  have h := step 4 322 44 728 h c84_ok
  have h := step 4 326 44 773 h c85_ok
  have h := step 4 330 44 821 h c86_ok
  have h := step 4 334 44 937 h c87_ok
  have h := step 4 338 45 29 h c88_ok
  have h := step 4 342 45 93 h c89_ok
  have h := step 4 346 45 129 h c90_ok
  have h := step 4 350 45 191 h c91_ok
  have h := step 4 354 45 255 h c92_ok
  have h := step 4 358 45 318 h c93_ok
  have h := step 4 362 45 374 h c94_ok
  have h := step 4 366 45 389 h c95_ok
  have h := step 4 370 45 461 h c96_ok
  have h := step 4 374 45 523 h c97_ok
  have h := step 4 378 45 582 h c98_ok
  have h := step 4 382 45 662 h c99_ok
  have h := step 4 386 45 736 h c100_ok
  have h := step 4 390 45 778 h c101_ok
  have h := step 4 394 45 822 h c102_ok
  have h := step 4 398 45 886 h c103_ok
  have h := step 4 402 45 950 h c104_ok
  have h := step 4 406 45 1013 h c105_ok
  have h := step 4 410 46 43 h c106_ok
  have h := step 4 414 46 97 h c107_ok
  have h := step 4 418 46 97 h c108_ok
  have h := step 4 422 46 165 h c109_ok
  have h := step 4 426 46 223 h c110_ok
  have h := step 4 430 46 279 h c111_ok
  have h := step 4 434 46 359 h c112_ok
  have h := step 4 438 46 415 h c113_ok
  have h := step 4 442 46 472 h c114_ok
  have h := step 4 446 46 532 h c115_ok
  have h := step 4 450 46 580 h c116_ok
  have h := step 4 454 46 592 h c117_ok
  have h := step 4 458 46 629 h c118_ok
  have h := step 4 462 46 682 h c119_ok
  have h := step 4 466 46 738 h c120_ok
  have h := step 4 470 46 789 h c121_ok
  have h := step 4 474 46 850 h c122_ok
  have h := step 4 478 46 913 h c123_ok
  have h := step 4 482 46 971 h c124_ok
  have h := step 4 486 47 4 h c125_ok
  have h := step 4 490 47 66 h c126_ok
  have h := step 4 494 47 123 h c127_ok
  have h := step 4 498 47 184 h c128_ok
  have h := step 4 502 47 244 h c129_ok
  have h := step 4 506 47 298 h c130_ok
  have h := step 4 510 47 358 h c131_ok
  have h := step 4 514 47 417 h c132_ok
  have h := step 4 518 47 494 h c133_ok
  have h := step 4 522 47 613 h c134_ok
  have h := step 4 526 47 668 h c135_ok
  have h := step 4 530 47 725 h c136_ok
  have h := step 4 534 47 779 h c137_ok
  have h := step 4 538 47 828 h c138_ok
  have h := step 4 542 47 848 h c139_ok
  have h := step 4 546 47 868 h c140_ok
  have h := step 4 550 47 878 h c141_ok
  have h := step 4 554 47 908 h c142_ok
  have h := step 4 558 47 938 h c143_ok
  have h := step 4 562 48 20 h c144_ok
  have h := step 4 566 48 76 h c145_ok
  have h := step 4 570 48 138 h c146_ok
  have h := step 4 574 48 216 h c147_ok
  have h := step 4 578 48 280 h c148_ok
  have h := step 4 582 48 339 h c149_ok
  have h := step 4 586 48 395 h c150_ok
  have h := step 4 590 48 512 h c151_ok
  have h := step 4 594 48 590 h c152_ok
  have h := step 4 598 48 643 h c153_ok
  have h := step 4 602 48 729 h c154_ok
  have h := step 4 606 48 797 h c155_ok
  have h := step 4 610 48 870 h c156_ok
  have h := step 4 614 48 968 h c157_ok
  have h := step 4 618 49 50 h c158_ok
  have h := step 4 622 49 133 h c159_ok
  have h := step 4 626 49 192 h c160_ok
  have h := step 4 630 49 243 h c161_ok
  have h := step 4 634 49 293 h c162_ok
  have h := step 4 638 49 382 h c163_ok
  have h := step 4 642 49 450 h c164_ok
  have h := step 4 646 49 528 h c165_ok
  have h := step 4 650 49 592 h c166_ok
  have h := step 4 654 49 656 h c167_ok
  have h := step 4 658 49 720 h c168_ok
  have h := step 4 662 49 781 h c169_ok
  have h := step 4 666 49 840 h c170_ok
  have h := step 4 670 49 913 h c171_ok
  have h := step 4 674 49 972 h c172_ok
  have h := step 4 678 50 6 h c173_ok
  have h := step 4 682 50 107 h c174_ok
  have h := step 4 686 50 166 h c175_ok
  have h := step 4 690 50 227 h c176_ok
  have h := step 4 694 50 281 h c177_ok
  have h := step 4 698 50 334 h c178_ok
  have h := step 4 702 50 398 h c179_ok
  have h := step 4 706 50 456 h c180_ok
  have h := step 4 710 50 545 h c181_ok
  have h := step 4 714 50 609 h c182_ok
  have h := step 4 718 50 665 h c183_ok
  have h := step 4 722 50 720 h c184_ok
  have h := step 4 726 50 784 h c185_ok
  have h := step 4 730 50 837 h c186_ok
  have h := step 4 734 50 906 h c187_ok
  have h := step 4 738 50 970 h c188_ok
  have h := step 4 742 51 19 h c189_ok
  have h := step 4 746 51 77 h c190_ok
  have h := step 4 750 51 132 h c191_ok
  have h := step 4 754 51 190 h c192_ok
  have h := step 4 758 51 251 h c193_ok
  have h := step 4 762 51 306 h c194_ok
  have h := step 4 766 51 358 h c195_ok
  have h := step 4 770 51 419 h c196_ok
  have h := step 4 774 51 480 h c197_ok
  have h := step 4 778 51 541 h c198_ok
  have h := step 4 782 51 602 h c199_ok
  have h := step 4 786 51 658 h c200_ok
  have h := step 4 790 51 719 h c201_ok
  have h := step 4 794 51 783 h c202_ok
  have h := step 4 798 51 847 h c203_ok
  have h := step 4 802 51 911 h c204_ok
  have h := step 4 806 51 970 h c205_ok
  have h := step 4 810 52 7 h c206_ok
  have h := step 4 814 52 58 h c207_ok
  have h := step 4 818 52 128 h c208_ok
  have h := step 4 822 52 186 h c209_ok
  have h := step 4 826 52 250 h c210_ok
  have h := step 4 830 52 332 h c211_ok
  have h := step 4 834 52 410 h c212_ok
  have h := step 4 838 52 468 h c213_ok
  have h := step 4 842 52 560 h c214_ok
  have h := step 4 846 56 287 h c215_ok
  have h := step 4 850 56 797 h c216_ok
  have h := step 4 854 57 14 h c217_ok
  have h := step 4 858 57 282 h c218_ok
  have h := step 4 862 58 65 h c219_ok
  have h := step 3 866 59 238 h c220_ok
  have h := step 4 869 60 486 h c221_ok
  have h := step 2 873 60 855 h c222_ok
  have h := step 4 875 67 931 h c223_ok
  have h := step 4 879 68 249 h c224_ok
  have h := step 4 883 68 784 h c225_ok
  have h := step 2 887 69 747 h c226_ok
  have h := step 4 889 74 976 h c227_ok
  have h := step 3 893 78 744 h c228_ok
  have h := step 3 896 79 781 h c229_ok
  have h := step 2 899 81 487 h c230_ok
  have h := step 3 901 83 199 h c231_ok
  have h := step 4 904 84 765 h c232_ok
  have h := step 4 908 84 971 h c233_ok
  have h := step 3 912 85 187 h c234_ok
  have h := step 4 915 89 42 h c235_ok
  have h := step 3 919 89 310 h c236_ok
  have h := step 4 922 92 123 h c237_ok
  have h := step 2 926 92 366 h c238_ok
  have h := step 3 928 96 877 h c239_ok
  have h := step 3 931 98 285 h c240_ok
  have h := step 4 934 100 233 h c241_ok
  have h := step 4 938 101 184 h c242_ok
  have h := step 2 942 101 441 h c243_ok
  have h := step 2 944 103 518 h c244_ok
  have h := step 3 946 104 502 h c245_ok
  have h := step 1 949 105 983 h c246_ok
  have h := step 2 950 106 1001 h c247_ok
  have h := step 1 952 110 732 h c248_ok
  have h := step 2 953 112 732 h c249_ok
  have h := step 4 955 113 928 h c250_ok
  have h := step 2 959 114 197 h c251_ok
  have h := step 3 961 117 3 h c252_ok
  have h := step 1 964 118 345 h c253_ok
  have h := step 4 965 119 328 h c254_ok
  have h := step 2 969 119 871 h c255_ok
  have h := step 4 971 122 732 h c256_ok
  have h := step 2 975 123 881 h c257_ok
  have h := step 3 977 125 998 h c258_ok
  have h := step 1 980 126 975 h c259_ok
  have h := step 4 981 128 228 h c260_ok
  have h := step 4 985 129 74 h c261_ok
  have h := step 2 989 131 802 h c262_ok
  have h := step 4 991 133 165 h c263_ok
  have h := step 4 995 133 861 h c264_ok
  have h := step 2 999 134 447 h c265_ok
  have h := step 4 1001 136 184 h c266_ok
  have h := step 4 1005 136 565 h c267_ok
  have h := step 2 1009 137 267 h c268_ok
  have h := step 3 1011 140 108 h c269_ok
  have h := step 4 1014 141 284 h c270_ok
  have h := step 4 1018 142 45 h c271_ok
  have h := step 1 1022 142 1018 h c272_ok
  have h := step 4 1023 145 522 h c273_ok
  have h := step 2 1027 146 420 h c274_ok
  have h := step 2 1029 148 172 h c275_ok
  have h := step 3 1031 149 470 h c276_ok
  have h := step 4 1034 150 1001 h c277_ok
  have h := step 2 1038 151 548 h c278_ok
  have h := step 4 1040 152 906 h c279_ok
  have h := step 4 1044 157 280 h c280_ok
  have h := step 4 1048 158 310 h c281_ok
  have h := step 1 1052 158 818 h c282_ok
  have h := step 1 1053 161 377 h c283_ok
  have h := step 1 1054 162 520 h c284_ok
  have h := step 2 1055 163 564 h c285_ok
  have h := step 4 1057 164 1004 h c286_ok
  have h := step 1 1061 165 866 h c287_ok
  have h := step 4 1062 167 482 h c288_ok
  have h := step 4 1066 167 894 h c289_ok
  have h := step 4 1070 168 613 h c290_ok
  have h := step 4 1074 169 784 h c291_ok
  have h := step 2 1078 170 189 h c292_ok
  have h := step 4 1080 171 521 h c293_ok
  have h := step 2 1084 171 784 h c294_ok
  have h := step 4 1086 173 232 h c295_ok
  have h := step 3 1090 173 677 h c296_ok
  have h := step 4 1093 174 728 h c297_ok
  have h := step 4 1097 176 865 h c298_ok
  have h := step 2 1101 177 284 h c299_ok
  have h := step 2 1103 178 889 h c300_ok
  have h := step 4 1105 180 255 h c301_ok
  have h := step 4 1109 181 291 h c302_ok
  have h := step 3 1113 181 652 h c303_ok
  have h := step 1 1116 183 593 h c304_ok
  have h := step 4 1117 185 231 h c305_ok
  have h := step 4 1121 186 1001 h c306_ok
  have h := step 2 1125 188 305 h c307_ok
  have h := step 4 1127 189 853 h c308_ok
  have h := step 4 1131 190 46 h c309_ok
  have h := step 2 1135 190 600 h c310_ok
  have h := step 4 1137 194 805 h c311_ok
  have h := step 4 1141 195 1009 h c312_ok
  have h := step 3 1145 196 901 h c313_ok
  have h := step 4 1148 198 181 h c314_ok
  have h := step 3 1152 198 546 h c315_ok
  have h := step 4 1155 201 72 h c316_ok
  have h := step 1 1159 201 641 h c317_ok
  have h := step 4 1160 202 960 h c318_ok
  have h := step 1 1164 203 725 h c319_ok
  have h := step 3 1165 208 803 h c320_ok
  have h := step 2 1168 210 736 h c321_ok
  have h := step 2 1170 212 354 h c322_ok
  have h := step 2 1172 213 763 h c323_ok
  have h := step 3 1174 214 742 h c324_ok
  have h := step 4 1177 215 1013 h c325_ok
  have h := step 3 1181 216 954 h c326_ok
  have h := step 1 1184 218 744 h c327_ok
  have h := step 4 1185 220 863 h c328_ok
  have h := step 1 1189 221 868 h c329_ok
  have h := step 4 1190 223 456 h c330_ok
  have h := step 1 1194 224 388 h c331_ok
  have h := step 4 1195 226 475 h c332_ok
  have h := step 2 1199 227 114 h c333_ok
  have h := step 3 1201 228 91 h c334_ok
  have h := step 2 1204 230 29 h c335_ok
  have h := step 3 1206 232 385 h c336_ok
  have h := step 4 1209 233 770 h c337_ok
  have h := step 1 1213 235 653 h c338_ok
  have h := step 4 1214 236 860 h c339_ok
  have h := step 4 1218 237 862 h c340_ok
  have h := step 1 1222 238 610 h c341_ok
  have h := step 2 1223 239 943 h c342_ok
  have h := step 4 1225 241 21 h c343_ok
  have h := step 2 1229 243 119 h c344_ok
  have h := step 2 1231 244 1007 h c345_ok
  have h := step 1 1233 246 235 h c346_ok
  have h := step 2 1234 247 350 h c347_ok
  have h := step 4 1236 248 343 h c348_ok
  have h := step 2 1240 250 794 h c349_ok
  have h := step 2 1242 251 781 h c350_ok
  have h := step 3 1244 252 826 h c351_ok
  have h := step 2 1247 254 287 h c352_ok
  have h := step 3 1249 255 493 h c353_ok
  have h := step 3 1252 257 466 h c354_ok
  have h := step 3 1255 258 683 h c355_ok
  have h := step 3 1258 260 508 h c356_ok
  have h := step 1 1261 262 280 h c357_ok
  have h := step 4 1262 263 317 h c358_ok
  have h := step 4 1266 264 203 h c359_ok
  have h := step 1 1270 264 550 h c360_ok
  have h := step 2 1271 266 375 h c361_ok
  have h := step 2 1273 267 834 h c362_ok
  have h := step 2 1275 268 837 h c363_ok
  have h := step 3 1277 270 303 h c364_ok
  have h := step 3 1280 273 315 h c365_ok
  have h := step 3 1283 274 957 h c366_ok
  have h := step 4 1286 276 291 h c367_ok
  have h := step 4 1290 277 13 h c368_ok
  have h := step 2 1294 277 1022 h c369_ok
  have h := step 4 1296 281 31 h c370_ok
  have h := step 4 1300 281 827 h c371_ok
  have h := step 1 1304 282 515 h c372_ok
  have h := step 3 1305 283 630 h c373_ok
  have h := step 1 1308 285 756 h c374_ok
  have h := step 2 1309 287 286 h c375_ok
  have h := step 4 1311 290 196 h c376_ok
  have h := step 4 1315 291 560 h c377_ok
  have h := step 4 1319 292 231 h c378_ok
  have h := step 4 1323 292 935 h c379_ok
  have h := step 1 1327 293 397 h c380_ok
  have h := step 4 1328 295 336 h c381_ok
  have h := step 4 1332 296 9 h c382_ok
  have h := step 2 1336 299 248 h c383_ok
  have h := step 4 1338 301 774 h c384_ok
  have h := step 4 1342 303 172 h c385_ok
  have h := step 2 1346 303 804 h c386_ok
  have h := step 4 1348 305 151 h c387_ok
  have h := step 4 1352 306 218 h c388_ok
  have h := step 4 1356 306 936 h c389_ok
  have h := step 3 1360 307 933 h c390_ok
  have h := step 3 1363 308 938 h c391_ok
  have h := step 2 1366 310 227 h c392_ok
  have h := step 2 1368 311 344 h c393_ok
  have h := step 4 1370 312 650 h c394_ok
  have h := step 4 1374 316 23 h c395_ok
  have h := step 4 1378 318 627 h c396_ok
  have h := step 2 1382 319 685 h c397_ok
  have h := step 1 1384 320 861 h c398_ok
  have h := step 1 1385 322 36 h c399_ok
  have h := step 3 1386 323 813 h c400_ok
  have h := step 2 1389 325 313 h c401_ok
  have h := step 1 1391 327 8 h c402_ok
  have h := step 2 1392 327 1022 h c403_ok
  have h := step 2 1394 329 61 h c404_ok
  have h := step 3 1396 330 308 h c405_ok
  have h := step 4 1399 331 939 h c406_ok
  have h := step 3 1403 332 223 h c407_ok
  have h := step 4 1406 333 835 h c408_ok
  have h := step 3 1410 334 742 h c409_ok
  have h := step 4 1413 335 947 h c410_ok
  have h := step 4 1417 337 321 h c411_ok
  have h := step 4 1421 339 790 h c412_ok
  have h := step 4 1425 340 234 h c413_ok
  have h := step 4 1429 340 324 h c414_ok
  have h := step 4 1433 340 413 h c415_ok
  have h := step 4 1437 340 501 h c416_ok
  have h := step 4 1441 340 606 h c417_ok
  have h := step 4 1445 340 695 h c418_ok
  have h := step 4 1449 340 786 h c419_ok
  have h := step 4 1453 340 866 h c420_ok
  have h := step 4 1457 340 913 h c421_ok
  have h := step 4 1461 340 949 h c422_ok
  have h := step 4 1465 341 16 h c423_ok
  have h := step 4 1469 341 119 h c424_ok
  have h := step 4 1473 341 227 h c425_ok
  have h := step 4 1477 341 304 h c426_ok
  have h := step 4 1481 341 398 h c427_ok
  have h := step 4 1485 341 500 h c428_ok
  have h := step 4 1489 341 615 h c429_ok
  have h := step 4 1493 341 731 h c430_ok
  have h := step 4 1497 341 851 h c431_ok
  have h := step 4 1501 341 907 h c432_ok
  have h := step 4 1505 342 6 h c433_ok
  have h := step 4 1509 342 109 h c434_ok
  have h := step 4 1513 343 779 h c435_ok
  have h := step 4 1517 344 81 h c436_ok
  have h := step 1 1521 345 281 h c437_ok
  have h := step 1 1522 346 308 h c438_ok
  have h := step 4 1523 348 207 h c439_ok
  have h := step 4 1527 350 253 h c440_ok
  have h := step 2 1531 350 925 h c441_ok
  have h := step 3 1533 352 62 h c442_ok
  have h := step 4 1536 353 638 h c443_ok
  have h := step 3 1540 353 929 h c444_ok
  have h := step 2 1543 355 468 h c445_ok
  have h := step 2 1545 356 660 h c446_ok
  have h := step 2 1547 357 1005 h c447_ok
  have h := step 2 1549 358 1018 h c448_ok
  have h := step 3 1551 361 314 h c449_ok
  have h := step 1 1554 363 389 h c450_ok
  have h := step 3 1555 364 582 h c451_ok
  have h := step 4 1558 367 492 h c452_ok
  have h := step 2 1562 368 620 h c453_ok
  have h := step 4 1564 370 243 h c454_ok
  have h := step 1 1568 372 974 h c455_ok
  have h := step 2 1569 374 96 h c456_ok
  have h := step 4 1571 377 320 h c457_ok
  have h := step 2 1575 378 21 h c458_ok
  have h := step 2 1577 384 780 h c459_ok
  have h := step 3 1579 385 791 h c460_ok
  have h := step 2 1582 387 302 h c461_ok
  have h := step 1 1584 388 486 h c462_ok
  have h := step 3 1585 389 526 h c463_ok
  have h := step 4 1588 391 214 h c464_ok
  have h := step 4 1592 391 985 h c465_ok
  have h := step 4 1596 392 53 h c466_ok
  have h := step 4 1600 392 214 h c467_ok
  have h := step 4 1604 392 319 h c468_ok
  have h := step 4 1608 392 391 h c469_ok
  have h := step 2 1612 392 583 h c470_ok
  have h := step 4 1614 394 224 h c471_ok
  have h := step 4 1618 394 901 h c472_ok
  have h := step 4 1622 394 1004 h c473_ok
  have h := step 4 1626 395 71 h c474_ok
  have h := step 3 1630 395 528 h c475_ok
  have h := step 2 1633 396 613 h c476_ok
  have hlast := h 1634 (by omega)
  have hzero : multiLits.get 9 1634 = 0 := by decide +kernel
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

end OMA.E107S112B9FFF

open OMA.E107S112B9FFF in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H3_R1_H2_R1_H4_R1.H2 := by
  intro g hp hno5 hno6 hj44 hj53 hc hy0 hy1 hy2 hy3 hy4 hy5 hy6
  exact core_false hp hno5 hno6 hj44 hj53 ⟨hc 1 (by decide) (by decide), hc 2 (by decide) (by decide), hc 3 (by decide) (by decide), hc 4 (by decide) (by decide), hc 5 (by decide) (by decide), hc 6 (by decide) (by decide), hc 7 (by decide) (by decide), hc 8 (by decide) (by decide), hc 9 (by decide) (by decide), hc 10 (by decide) (by decide), hc 11 (by decide) (by decide), hc 12 (by decide) (by decide), hc 13 (by decide) (by decide), hc 14 (by decide) (by decide), hy0, hy1, hy2, hy3, hy4, hy5, hy6⟩
