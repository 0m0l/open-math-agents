import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H4_R1
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H4.R1.H2.
The checker and its soundness lemmas are adapted from the merged proof of the sibling step
R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R2.H1 in lefttosolve2/open-math-agents.
The certificate data were regenerated for this step from a CaDiCaL LRAT proof.
-/

namespace OMA.E107S112A9FFF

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
  g 0 1 15 = true ∧ g 0 2 15 = true ∧ g 0 3 15 = true ∧ g 0 4 15 = true ∧ g 0 5 15 = true ∧ g 0 6 15 = true ∧ g 0 7 15 = true ∧ g 0 8 15 = true ∧ g 0 9 15 = true ∧ g 0 10 15 = true ∧ g 0 11 15 = true ∧ g 0 12 15 = true ∧ g 0 13 15 = true ∧ g 0 14 15 = true ∧ g 5 6 7 = true ∧ g 6 7 8 = false ∧ g 7 8 9 = false ∧ g 8 9 10 = true ∧ g 5 6 9 = false ∧ g 6 9 10 = false ∧ g 4 5 7 = false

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
private def origPacked : T8 := (n (n (l 0x93695e26ca78b92e99e012349a0049a6802569a414508e4ca57804d1a6a4ca568936962e4ca58b93695ed6c9b788e915a64ca569a7aaf3639457808d5a6a4ba568a7eaf798f9ade92e95e29facde86915a64ca57b0491a6a4ba5696366af18e9acd0495a698e9abd 0x4a4d1e12846375326d9c01569a9b69e2d8f9ace5b66de24da56993695f239467893299ec4569de052b7be1ba2490048e6a1a42699b69e311756234a0d15e6da7bc04d5a6a2a35695326d5e2935788a915a56d9c788a50de001349a93699ee4ca68b048da6801249a 0x8ae99e16e8d7c93695a16d9b7c5b631ee1ba3485b62df21a256993299e229436882915a61a3569008da6a1a42355362d5c1347894ed25616e9b8d63e6af96e8d7b5322d9d6d9c8b9ba9ef64da68c93699f205412308d1a690524130051a698e9abc5b6f1e14c8b57 0x872892609135804d2b793b4978829049434acde004da69051413116b3784acdef82e852424adef8690da403569a536715cabcdef008d26a4da6784a1195e29457886e8d262a4369936a6f16d9b8c8688d260a2569414d04834adef004ebbc4abcde116b7be4ca56b 0x4eb791836575baf5e0014ade0052bbc4569bd86508e219437893695ad4d9c6787289214d9b675b671ee1ca48b8728d223ba67887691b21ca3494f125e0149cde9369a2d3d697c4e1195c24acde832852a4ea9bd83c52ac4abdef87e52b61a95695366d5d6ecd7b 0x87e52b24d957c4a0d1592c465b87691a26ea7cd5bb35e23a956983c52b60916780492b7a0a12599b65e321ba468052b3781abcde41d584a0ca1290091a6801259a46098dc34abde460915a29356882e848d18345600d1a691834258f2922e394568864c9a20ba139 0x46090d64fa9de5322d5a3da48b5ba75ee3da46c63e6af61f3ade4ad19620a35695362d5a0ca2390d19e263ba4688fa9235183457a7eaf3a194268004d62401359a461589d3b465893aa7344569bc93a96360f114a46d64dc459bcd8650da14d8b5c5ba31f5081435 0x42048d4123589876892108145686e89221da48b87e637a6d978b8b299e10814259baaf361da49c4ed19e21ca46b82455e209156804d2b352b493706b37bd2b593706af7bd1b26378b6922e2da34804ab7be3fa9de08eb7bc0123af87c92b61925788ba91b4012aef) (l 0x8f251ad4e8c6d8fa91b61a32698f691ac34abcd87cd2b51b562782e84d619427893aa6f13c495b93a9af4459bde4f5a5ee0ca1495baf630134aef8a50d620a415963e6b351b46374ed69e11846374ad28e11b4a37115a7364ea59b4ada4e13d5a8b5362d9e1ca468 0x932966e0a15694ada4de2da46b87c8aba1923688288d64012349460915e4ea68d8b25a2c234aef004962424abde0048d2a2ca4688b291ac2467898b2922c12acde8faa7356e9d7c8f695a0023ade0eb37be3ca46b5ba71f63ca4685baf1f60ca1394b5216d4d8c5b 0x48da261da48c876522d4e9d675362df26fa7de536319e1ea49b4f125613c495749d18d52b56374b119621da9bc86e99e21da49b424515a1ea9cd9b25e2e4da56c86e88dd2c46384f119e13c465892e55a21da56982449612c59384f631ec459cde93255ed4d9c5b 0x5baf2341348bc4f16a2e1f42ac45d18963ca57b4f1a5ee4ea68b8bd2b7a3ba5784204c961f43ab00d2af00235899369af24d957b86508d62946784722cd60ca49b53a31f57fbcde4b62cde1ca28b63e6af21da34853a35ee4c967b53a35f21da3494a118d52c4837 0x5fef7394e8d6c048de256fbdce8bceb794e8d6b8f2926d6fce8d93ea73a3ea6bd5bf7a2e6ea78d87cd2b81257898f2522c013acd87ceb356fde8c008eaf23ea49b93ea6f909347842451e21935788f69a311b362793696f11b4a27116af793c5a7b832896e0ba14a 0x4ad68de1d424a83a85351826578a54da20f124a0492bbe0ba2494f521722ba3488ae8d240123ae82e8d261923788be92353d485b8b28d222ea48d08d2b7a09412883c52b20a23588a515a023acde87cab360a21584208c560da123832848d6fcd8ea7eaf362da678 0x115a6b84569ad115a6b04569ab0d15a6824569a0515a6804569a45c98d52b39578faa6f62b36788ae91a12b397886891a62ea6bd4b0e5e0012acd87c8eba1f24ae004ab7a0ca5694b569ee2a43688b651b20da1294f1216e2da48c8a8cd242349cd8f6926d2c5a7b 0x4b0d16e1da34c53b356d3c567b4fd59ee09124842491e13d5b7c42c64d61ea9bd93a96f54d9b5c93696320a123982848d13c4a8b4ed29e10c4a588284d260a12498284da60a13590492b341468cd4ed295d2b49570566f3414abcd115abbc456ade115ab344569af) (l 0x8768d2d0b165787a5af60f119e5be79e24ea56987e52ba1f92ac4acd15a1ca34b536f19d2b483753631ee0da49b83a867508145787ea77a1da24987e55aa1f92ab4b124de1ea49d430655e1ca49b9be9f364fa67d41c588d0b195742c655a1ca56986e48dd2b4638 0x5be6e364fa59b86508da4b95788650d612c8b378768a2e2da3689be5f7845abcd8ae8de24fa68c005277917462346d24dd2c69384eda5e12d693c87d12b52b463783689a21f64ad00d9e261f64ac0119e2402678983685a60ca16982845a50914165baf5f14ebd7c 0x93e96312d697c8728dae1ca3688ee95a23ca6788724e2e1fa9ce53a72363da57887d0eb63ca58b93a97361f43ac8bd2b352d693b8a919e21a42498b28da21da36c4b0d96e3da67887d2b7a3f4ade4b1a4ee2ca67b8768dae1ba3688768e2e1fa34887d0aad0a1234 0x92bbc023aef8a4d9e20ba2394f26d5d3c9b468fa5a360ea139864d5a23ea56b83c44e92b4a678f651ae3d968c83684e61f3abc4b521720a416946da49d3d5a6b4f569ed1c562746d649e4fa5bc8b56af20ea25d83684d60ba1374f569e21a42684b5a5ed3c5a78 0x8328e6e0935784ed255d3c497b93ea7361f434a46d189c346bde008eb3517362546cd95c013abc868d1a63ea46c46cd9612d465883688ed6d8c784b5196e0dc23b8fa52360ea239461189e4c956b865096219325893219ee0ca1480d5a2f23ca68b828c9612d465c 0x8acd5a60ea1238ea51a52c9b578768a6c13adef8f69af21da2684f525e21a32580095e263da4688f251a03abdef4b1216e3da48c8f25a2e1d939c460d89e19327887ce7796fcdbe8f651a20da2394f531a24facde83284d20f134a464d1e13d9c464f66d196fbcde 0x4f559f012abef9365a302349de4b26d182468de004a6f96e9b7d4b0eda23eabcd8bcd2b82abcde00d277a4d967c8bcd2b52c5a784a158dd0735124f519ee2ea9cd4b16a2e2ca38b835cab22ca34b53af1b52c398b8fa92716e9c8d8ba9a354d68578b4ceae2c3569 0x8b29a2e0ca29b82495e12b5a78115ef7a09437883a92762d946b091a2f40129de8368492295378414504a4e968d83a8924024ade8b69a320db12a092af352c4b6893eaf360ba12483a89296fbe8d8b915ac0124af83a84911924788688da62ea49b82e84a62fa68d) (l 0x4b56a2e5da68b4b569e22963788b68e2c2348bd4f22d5c2347898b65a2e2fa9de93255e0234acd0aaf7bc234abc5ba76312d398b8b4da2e3da68b4b4eda23fabde83289262ca49b4b671194d9c688b28d252d3c688feb37a0ca3490ab37bc2346894b66d192d9c68 0x4b4e5ed6e9d788f6a6f20f123a87699e21f2ade4f519712b497882e95a412abcf092af3e1f2abc4b1a9ee0a41264ad195d2b4a378ba91b012abde4b0e5ee3fa9ce8faa6f21ca6788290964246bde8b691b13c465b4b525e12d39784f5196d2c497887c92b20da569 0x8ba9af21f234a8b69af11b29588bea6f56fbd8e83c44a8012abc 0 0 0 0 0) z z z z) z z z z z z z)

open T8 in
private def pktPacked : T8 := (n (l 0x2af023f68de578d3459257b7bcd567868bd014978be8bcd15690568126702ad246723570235bcde578b04af02ac01ae4abc46782568013468bc019f019a04ad357c1567014f357801ac3469013501ad014a4abd013f78de149a78bd01ab357b234978cd05674acd349a256923673568678b012378bc25670145356945783567 0xadf0acf0abf89ad89ac235a124502ab2459568d02ae049a3489126849bd258925786bcd235b03ae03ac68be01252abd5abd237825ab257c5abc124a78ce8cde234814af134a015934670136014819af468b013a0578358b124989ab68cd349b457b5bcd024f01242468148b18bd056f04ac04ae49bc146902459bcd23692345 0x3ad349c1acd69bd67de0cdf8cdf34af12573457237b5acd134f1345345c8bde2abc3acd034f2acd58bc3458169f1adf2abf2adf29af029f01291abf78cf38bc0249478b04690169016f01460126178f1478068f048f018f016848bc02370357067f468c57bd012a678c06af03ab016a19bc057b358c259b0234359b23560aef 0x356b3479578c578e39bd8bcf4ade46bd03af249a468d249c369a4adf0bdf249b57cd359a3589bcdf4568134807df48bd24ad24ab23ab23ae23ad012f235824af23af126923681abd 0 0 0 0) z z z z z z z)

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

private def initPktList : List Nat := [0x4567, 0x4569, 0x469a, 0x489a, 0x5679, 0x569a, 0x5789, 0x579a, 0x589a, 0x6789, 0x679a, 0x689a, 0x456a, 0x4579, 0x457a]

private def buildInit (s : Clause) : List Nat → Option Clause
  | [] => some s
  | q :: qs => bindOpt (applyPktQuad s q) fun s' => buildInit s' qs

private def rawInit : Option Clause :=
  bindOpt (addLit (0, 0) (tri 0 1 15) true) fun s =>
  bindOpt (addLit s (tri 0 2 15) true) fun s =>
  bindOpt (addLit s (tri 0 3 15) true) fun s =>
  bindOpt (addLit s (tri 0 4 15) true) fun s =>
  bindOpt (addLit s (tri 0 5 15) true) fun s =>
  bindOpt (addLit s (tri 0 6 15) true) fun s =>
  bindOpt (addLit s (tri 0 7 15) true) fun s =>
  bindOpt (addLit s (tri 0 8 15) true) fun s =>
  bindOpt (addLit s (tri 0 9 15) true) fun s =>
  bindOpt (addLit s (tri 0 10 15) true) fun s =>
  bindOpt (addLit s (tri 0 11 15) true) fun s =>
  bindOpt (addLit s (tri 0 12 15) true) fun s =>
  bindOpt (addLit s (tri 0 13 15) true) fun s =>
  bindOpt (addLit s (tri 0 14 15) true) fun s =>
  bindOpt (addLit s (tri 5 6 7) true) fun s =>
  bindOpt (addLit s (tri 6 7 8) false) fun s =>
  bindOpt (addLit s (tri 7 8 9) false) fun s =>
  bindOpt (addLit s (tri 8 9 10) true) fun s =>
  bindOpt (addLit s (tri 5 6 9) false) fun s =>
  bindOpt (addLit s (tri 6 9 10) false) fun s =>
  bindOpt (addLit s (tri 4 5 7) false) fun s =>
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
    refine bindOpt_sound (addLit_sound hm hs ((val_tri g 4 5 7 (by decide) (by decide)).trans ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)) fun s hs => ?_
    exact buildInit_sound hp hm initPktList s hs
  unfold initState
  cases h : rawInit with
  | none => rw [h] at hraw; exact hraw.elim
  | some s' => rw [h] at hraw; exact hraw

open T8 in private def ml0 : T8 := (n (n (l 0xee 0xde 0xec 0x136 0x11a 0x144 0x126 0x134) (l 0x46 0xc6 0x10e 0x23 0x25 0x27 0x29 0xd0) (l 0x1b9 0x227 0x2ab 0x347 0x3fd 0x142 0x23c 0x2c0) (l 0x412 0xe6 0xe8 0x1a5 0x2d6 0x428 0x213 0x38a) (l 0x440 0x297 0x45a 0x1a7 0x221 0x215 0x2a5 0x299) (l 0x335 0x341 0x200805453845 0x5a0b65c6a3b 0xf11e7c437aa0176230c82d9 0x110107c0185d0351326b8c92d9 0x44041f0061740d4379ae 0x809af) (l 0x44041f05c00c2e85e2d9540af1c7192 0x8d0035072b64c8b8f 0x20260287905c00c2e85e2d9 0x170030ba178b615038e 0x1311e7c55006f3242f4452d9 0x2008028550f2 0x80200a1548e0f8b8e32429cce006 0x80988f154a816c9f110864853814) (l 0x10040142a96c83e 0x10044388e5dc09a14f03451806 0x10040142a96c38e 0xe80529a438a816903e146018312bb 0x103c42ccd90e20e5b0e3cc9abc14c0e40305c 0x2008028150aa 0x742e4d433671c28c030623e20e55e460 0x11a0172fd8d433671c828c90a300c188f8a7506a1701cabc)) (n (l 0x9aa0350b65c70a7324051472bc 0x80200a156b64c3b8e 0x8051a847428d68044 0x10040142ac392d9 0x10040142ad6c38e 0x4d502165a429c0a2bb 0x10040142ad6c0a7 0x2008028152d8) (l 0x4cd429a470f402d014 0x40100502a 0x80200a 0x44322b4dc6c61 0x1cf03371c7acf7c60 0x40105c38e19833820460 0x2008b64220aa 0x802c2218171c80051c60) (l 0x8d80210c46a8c98a3 0xe16c8440a2e315caa0 0x40116c844 0x8022d9 0x4011c7044 0x80238e 0x25b01111cc6031c8610b236 0x401022192) (l 0x802044 0x1004 0x102f52428568900 0x82208f52463c50ad1 0x4110c9460 0x4110c92d9 0x822192 0x822460) (l 0x118542b8d 0x1044 0x252428568862 0x235c6a168acd3ae7f93f2bc 0x51816c992 0xa302d9 0x28c08e4c7062 0xe8081fe3f4e0dc2b6e) (l 0xa30192 0xa30284 0x1460 0x464853ad8 0x1192 0x2 0x395 0x29e3003d) (l 0xa78c0e3d1cabc3068580721a35c8700a8bd 0x5431045 0x14f180c92d8 0xa78c02f568814 0xa78c0649c68bd 0x8e03601f35c6742189b 0x11eb644fa0070e2f02238f 0x14f180c938d) (l 0x53c60 0x53ad44308ed1cb842820b8ce38d 0x29cc938f 0x29cc9014 0x230b8e02a2f53ab8d 0x14e6485ead8 0x29cc90bd 0x29cc92d8)) (n (l 0xa7 0x192 0x182 0x190 0x239 0x2bd 0x1c68445725f41703b 0x504048b5) (l 0x5d80f 0x6682f 0x7ba9d 0x2f402813 0x21018 0xa008 0x2101a 0x1e815) (l 0x22020 0x22821 0x66043 0x820bd 0x6bd6c905 0x41630aa1 0x31844 0x310a3) (l 0x31200 0x31320 0x1b7200 0x23038c 0x1f04d 0x2d0cd0a1 0x804d023a 0xe3190ab8) (l 0x22fb6f 0x4821 0x3f88581b 0x3f861819 0x1f8fe 0x1508ff 0x2f4098f6 0x20900) (l 0x21902 0xecd5099 0x22904 0xd706f 0x149aa0 0xa80baab9 0x605502bb 0x169a01) (l 0x460 0x284 0x38d 0x2be 0x18e 0x1a1 0x38f 0x2d8) (l 0x237 0x5e814 0xbd 0x3d 0x45 0x63 0xa3 0x23a)) (n (l 0x52 0x2a0 0xff 0x43 0 0 0 0) z z z z z z z) z z z z)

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

open T8 in private def ad0 : T8 := (n (n (l 0x4c44662c458e73f20c15ca44f2330c3588160040881a8d1435c021d0ac4c67144a281a03309003c1080c04a0a6030ac0102cb25a2eb1600c81e8010a80308e28552c90580f012d62b90e00e01a0acf183180b14bf58c7c40c5f2c73e1072f565138bc59c4d26176b30964a24965124904723114f80ef9de3ba770ed9da3b2760 0x62c03583d0821500611c70ba612251030f80e03c018050619c5e2b11f0091147a0178340d479c5a87d0663b05a00b0f8798349e50722cc09009013998e0098e90a991ca54f7008301600300a0102b019088d89f0070332ca05f331908f8108b20242c00780200a345d3191b80b1f33403e01c0a6110280401800c2b036002d97 0x289b41101403c5047704911a055a30040260126865946df230b002012100c3028a7b84422c625606c7b4f610d6eb1600c81e8030b015c26b74c47d6646490608b0827f2803b404000212c284fc5adfd41f882b289b01a82308e074021e916a00406b028f1015f3340a86720139a73e02e0a40e066b61830184b255341a4cc5d 0x211cfc1f70167d8fa9f402a4559f82c81444e830cbf9829c06b9806133938d24d291a0a38a00ed01000088b0a13f002b428a0041400e06a08c0e9f23e23bc3e8b80220ac0c94304a510000183e00500f1411dc124f79a18559651b7461423dc2d008041ac4010270d40445a87d16e0cca20b428609428b009420101064a00006 0x90c8210d22506c004641ac2d009052100090ba01e0080c94b056528a494801623c5c8391661558240e8391906b02a024321f834804b47e83f059a38691902d0907e42d00109615c06b0eb4880ae6438140b9461830982c23289719cd3020410cd6c22701ae6110195938c86528150d869351009450222d07e05c019215903e0b 0xf03095cb2542a9c4dc6f2060014490004f323ade45380404104c0141ce9a2467301b88f85d8161031185b0262f0478800021b826821804241ff0f219003fe3fa134d4e32c3007c788172d35914bde00858641f1fc1761e6982002601f06a1a61716c5a6b20f38780300a00a3061d701ae62194aa522a1b08f8111fb0e2052a35 0xb090f501e1c00102f0f8540ab85c05655837802a0c821023aa801d480900220c1ea8004a495301600691e5485c839166048098557410b5c58004f511200240e82d0021682eb240910c9500d00c5220138a6643bd058bc5c677814f0420300822701a669331a8ad7f4600252961d725741b06d9c85ae659639028173333481c0c 0x903a3e0a688d1181261c12608408c1a3dc2b800003acc020b448822272d22190100002501308348864305040277890185014bde053c10b000f61240205e871122238110032ac82307e244560641287f0421c4041356090005167e00348804e180d35b101d46142820f3d27316022926438449c560488a414968788090bace396) (l 0x93d601ac40d541d85820138a65003002404d062fc44ed3a174c6452f7a00502e0104481cd8c0c51196060e134101980c64b462371d4d0723991e8a11681a0b456c5f0470a0026b3f85c358032d23200b481042170ad00b002052a3891f0b21f32c8be00a4e11584f0de06410811d5400e9c01284c060e01009c08411603a4800 0xfd0963e87e0f911609580000bd8ae8bd0114a92d15c07a1848e12c358c1079ec4120118b10c8fb2c0144a2baf05c282c1055a01602422400bc3e85d8c02c23e412b0a80015dfb015f2bc3f0060fb09011c2593186de400bc3e82e8c03237c82561500002580286ba03003d02cae09400e43209011c2589198cc2c36f34c1e709 0x30b9a914bc3c0187a00a00a6c68317e4460718384d04067797cca5c3c198c67626b07a0fc60804e30900f0040240605c0209903889c2682033bce05f3b9d08941902105206400c082440e067a9d8e84f802485e17024eae5581081c0230682b0e452ca500b11e04c5c8391663861900344c7020cb0e85d210b8b02f81d073b18 0x5ee060c2216160a25b02601460de2ae7800600081242580511fc2b15f02c0e84a8222b20d4119319080dbc3200610028724217b385003002404c2e2c5062fc88c0e36709a080cc04027139180f468329dcf045a06848809a1181302e14004d7823c400010433704d05a5980d1652c8325760f8260351030c801ee42172801f01 0x6d10413019003a0c7020c0690329d391e8cc5e210bc007b8573830080808db0028173630611606ce134101017e4464903819c473309acd27b3c1e4a58b50080005ac4a8511243f07b00ba4900b28080aa079c746e6919080a022392aebc5ee350028e07e3644a1fc388212d4020000c10745a4b41001fe5847f091814210aebc 0x60502e4a76321b8d8623f1ecf84120c57403c00010a610402da0a58e52e4660c106447e1719df3a9143c036481c78d85d75ac80e9c1b240e0a4e0128131d65d55d45d359958a4060258344e132c81441019ec61329f4f47b20002055b01f44b292cb405cd0a304684a03c1264f04207008c1a0ac0791240751441c4600103e00 0x280f04993c1081c0230682b00c1240b13c8040f808209870c3200701d4fa4217801c1808b60191484807802082297796f91cc73a1b057403c0100a0001780ad30816b2016d052c82130030a96a5c670c889c07d331085ccac580c406010689b58528d2e33b95afdb30a15d584e826412a091046ae2c2256d7697656010399986 0xbce4de672e33f4772e1c10b789b09c0c012891824060043433100f0e00086282e18805ea062684200138b038730603c4120ec290332040540898404a647cc4a26014dd33f06438b004f23b19cb8cec3373d114bedc5f5ec63164303203003ec8b84c02f02e48a0684c6b27302d48a06e0d0acd44d003002084016667628c11a1) (l 0x303642c33af32f2af22f1aeb3f9719f12cc2e230c80639b8f6683f1e4fa4045b890a12e04c16001d44a44041206aa12386117cd30068a8e4202c9856001f3630be2e01d44cc334433b359b48b7ee980604024188078192839060e80cc0c51a4098a7b82c1c81203a010628c405c1c5a680c101c180841e391d89adf817050580 0x90d0e61c675064048148040c42e8b0c1e1c00102e20e418038740660053a02c1c809008314170c421840c4d00706021042911d8f44d6f05021038730601d4888788120bc8bdc125f0761481990202a264188946181da26b1b81d22f01ca0e13fc20dfc5c80a80b10206e9386959d44cc22f42c140b7e610230b01314cc872180 0x49d0de753f91e86b01c504e30900f00413cd6b3481205e218878680454120d25c43e0f3050f37822224c3a240bb05f073ba821a008150fac5a244425620a20e28250352cf2cc870187d21c08406811dd01050809d360ec359e8800ae33a26b98103abb98110560042e48641fcde7c202287e83e41eab78c710c3184d809b0c12 0x256d2304b4026a7f841bf8b90000747260190800940151310969005ec2686e04a42d2cc068b28230a0544130b9618a5e212f41f40881183415801dcb0f024a121028218e9ed5c865104800ba9c080ca2e0474070600cc0f9791301cc4ccba5e08404c35340c0c21c4d89c0865c7123ff8a1e23200c144140f1b1777002356316 0x73bd628a1d81e002018d58c59a4428d677023d900d4015c4e645043005c09e80e220588180000d00017d132148888251301cc1392662202c4202d88181800b677c0282e6896870863a609e27923ff8d03b8287858250c321a4403f87114342b0c0140202059d8768080140278900962ff308640402403e8806a4960329b5fa90 0x44022f0452f14d7158a48203bcf0f64c874b08e01c5c54313008014040778022f862ff6cd73ba0210eae1c5cc08811834158010101914ba7219c42e647439900140250157d2052840130760107058b88390600e225c4c8506000c21c4d843323a91ffc82024170c52184488183000e1cc42941fc9ade4919017cb8f840a5717c 0x40f55afc680861a2d300c5c0f064c6308810a00afe7a25902a32c48b060373000f064f7263fa70009e010c345a631827b20728bca2c0c04cefe1048a82ea2786f05c5131940b683a240bb03b03c0e7141921bc1cb4985705a4002ea0b285842ba5e87d76b202244bf020f8e8001640442384c940071711590267d05547964205 0x4933198ce0ea0a4c4a2412150701e004c03669c904154f714ce000c10c345a631864c200406502946140022c5f418126429030133658160b6746060000a5b30a01805f4b9a1c630780136697c12ad1af0245ce6be4b54f63f103d78202a8ffe770041388200c1360c0670750080a43100f0e3008a60319a3303c009f04055025) (l 0x87119d0cc8654042816bb1dcad7e3221eb249832d38b8783b2c031703c19318c523b002032804bc900d7b3a901d7820928403b008304755c5818d148180998586711009402001006196174261d197ee1402007c4389c19a1e0ecd9802601f040a504547ff00f45984050091703c19310c345a6318840150257e302112990a40c 0xdab0c6101b10d68a44604b8cf0240d4a9804cc29801380f58ffeb90e00b08b878132d3a0b81e0c98c69a002042814bd10154145f4ad7e8150b4ebbb8610140243c0446ac880063901140c50254015f0826a04072210058042816b0c10a0d2b086082911800c1801a121c6303ffc481c841132ce295677302320020120c403c17 0x22cb2775a95bc601689871a02783189f0a80f007fd5d72191b04600000c66d130e18c4f8d013c1500ce430280c2808e3703e1e408c4807007009f082aaa7b8d00094165719c70429aa631944060108d011022002f441050354115060590020de9f63080554731906e12601aa60d0a60460118c8200a840130760100dc8d2d0a0 0x84680881904540e52700c31818c008a12380a01f50f89400a41ed0f487a1158c81e50f09401b04f18800a1e408fb20b29ece1c01c62c270a960c19c1d41dd280270417583146240ce430614047a0fc2c7645963aa3191c0020a424ee300c1a14c08fb21839c6f501e008248e8a322d48cc7343921c5278c40230260006580c1 0x80ea0e2822a0238900e00e0138f02806004ce3fc832a297a82e0515318ce2020201e80884418816a002828bf10695a63048f0a404828c510ad7299028a2000e4c02018b8cc20d0f40042208400504940950900f0046388e8d20381f04304021fd0fcb1a09c150010431785c0731d849de61d00a14c08c632cfc4175719c12004 0x1b40082225328923322110a2048821d2902190048f842a1d0a50031e1b672111446a9911a80b41401601350bff7320d10800944cf48d5d7218160b6004908d10824d013c254900130003041d05102c28c94ef42900091f06a0e800a540b0511aa6e6a31a8088168280da48601285fe9190804d55d7319900a84640ccf204739 0x30231c8c679051400500d41b504940c5055402501140d5ca91d2480708a0b56482649930c66400081a00e15010de31cb23d5665703000013047238f282462423a4502352d5b24499930c60e5918bdafd2c0201c2a1e565704378c0078645a90845216828324088225004e8c2f7908d1162c022986b05b02c099e9500c480e4c0 0xc3184a20cde41268861e4c78a990407941bf1303900249924bcc3a0241d81e073048409ccf432010814390110a60464118d0203a800a01a80aa09a81aa072838acf33048c2494989201c32e4544687c05d75cbcb0d7091551865ac5ab5c940d03c0aa35810de334fc33c81003c0ec0480c07301049de61d003399e80c8440285) (l 0x10050a60461003e00aae37b6400929dc6a201c1428a044fa9304f24a08133207050c3e7c58e002802a8bbf272c30580001a38be142ce10818ce40286c0a9a24130c0619900084424806a0b2818a0ba81ea072816a0ea93a89c48609b50e0481349d326513080c0685eb930d709742a2f608617f9802080ef92c89559612035 0x48442882ea0ca81ea0f29629fa160b34340feb26801078358d4c4615e8ae456a2b11742ad1306d8013a32a91306d054a8f9281781509a80a81406d32400aa17fb4c028790231c01f01df1201c01c42c300060a74532295148944146b14058008a12441b0b71f967f12c090fab50c5df289488509e9915de7241a603be4a24e02 0xc1280c8b8cd8001b6c0a9e740bfcd001058d430f8042828aaf3978201291b84a6a40026706d11b0803742f119b702d13502cd0a00194fef1686d08a3640bfd3e47028d82c2a284500416d20521a02e00960b0b240416368c08505140d5717ef36981701df14ce000c0086004c15514bc0a14c08c1466cf8c63488e0080619900 0xc061ac6a16641b066c05011298110232cfc6a98c6990280c280ca042820a0aa81aa0fa8706d05ba5e0de2a36d88013e126080021542a06e34009810cd3268f180cacdb812c520240382884f92996c80267ccf0fd096374118dc14c0900e12801c22c150a57719b42d536054f3a07c6c817f854058a0142105a88060810020861 0x805009c150518682f9690d18a70621942f53464514a036a0905d406501d409502d420501b6011d12a1bc1788243159a42781c0bb402ec04d807b00b6da34454cd081205e43c4e91b1a435c9418d0165077c4e0a828c020682e91502e5460c30970262745eb10cf20b0081c01d8202e1098308302f81d0120ec0f039804200101 0xc8c9785125a6e62d60c00fd908133e5819c1212e1936f8a925a4786a8912fc083f2c0ce090a4cca5a634a29803b6a31241928c846600dd98ea02354033662b814a0438e8110350841bc06d41c7008080a009826a0e298ca5603c388290c558c192cc444e0c346126900003e0241b81300bd815b02761b008d982807d9808bf4a 0xf0307a0b3088bbfc9996b581ec68bd58142661072d2936f9aa0406a403144cf0a08804e335841e010703f040024f3110bd0097519a80a20a8998141541e82cc2209188096c11d850441323500801382a0501b010c0c508d42ff06945dfd38086d2300009865c5f3b802068084145055426507941059881101a065124c015841 0xc2acd904415a1b4110818580301811006c138518680314245083cb61180099c8e40fc00b0914097070360f36eb1a8ac3626c09b9af3f3a4e6c0341e066073559350cd4662709301c04b03382404624c080607b65ec0d79ae1aae93068a90cc16c0b004a899ec72686b4900310400a03601b0a30d0099c61800c5049423509142) (l 0xda46ca36122471009ec7a0a4101b50f335d4d83591aab682a01382a0ca6cc1e8a70627c6082812e1b0e30786a20102983aae3781055059b47d9826210180948c0004ca31071425508142150494d34692328370d1427034024a1078a0189f1864b314848a08a9a084a2bc8887b0aa1a8d58880cf4818580301810d76eb5613515 0x1c850a2e793820c021079a80d8041ea03c310020061181b00929040d50a542a5031422507d42359d070a2200a6f706a406008a8e42753812acfcd984e420cdf5b136e4dcdb1f99bc8b00f03317826c1ba91203408d5ad7087db2f6e6b8db0d56e160d1521982c80c00b504144cf6101b18e2f8100057340dc479ce0009159b68 0x1a81b9bd1143e67aa3d11e69cad581b01b87923c50805682e79e08884e7781de8ee4370b038c0cc820238303b506c13851868057659029508140d5083c02460523f01c0d808a46000131a02980c1081ca07a9242a50ad4235091415527076282075a3a96ec3a56e872b5600d6742c58c70e74732dc872a3911c6a761103896e0 0x7107ea1009410202c0000a0021529641350914255e00620ee6fc179090fc4e96460f62bc2a81104e60c3ed214551322b30483b3741a822111283890fa4999183e538c05b7700260c47e0381b1199f08f747b2448e204008c09879eb41096641177ec3008a6030523402a503d49212a82ca64383ea1029442c504541b508577c 0x3ca11a826a16a858b3a0882b842d031b2b0160944344290040038be460823f01c0d857084a711e99c442125810083a3cc8a20c9054e41500a8328822388283460c400fc940073249c0ad45df0d80bed4342b0a0180202059d840d02038002013050090b141453085ca0f283aa12a846a132a04bd34050c44011fe95c1fc8506f 0x828048444214283aa7908142e52e029128025ed405889a2280411245984ea12284aa0eab9844522099e3258a443d21cb82390728a805406c28e6630580c1a8a50ca0680308d78544352189c82a01506536606c4086801629c05d5c5f8583f1430c00405007c1c061ac6310c814c5c011023d20016098280880426534850a0fa8 0x60fa843e0300215012a187c100640f32cfb304c140a4321105942b54083ca17a852a8ba5585d11644c3f36d881b309c801f14e20e826e39c2c03c019dba0cd1c53886064d152198d4c464b854b9e04d1ce19c2601b3ca4729c30155133c900884480d2700804557083000f2843e063b34510e00d805679b4645002a187c32059 0x20260a03832a18a844aa7b82830905042460d20e032360028907941f50cd42050a9480178749819746f93908300f3e08ccf0e8096374748a91ce326670483a0c0d4c198b184711b581e94d30a611a48ca2007b7810f2e33871ce30401ba4f09d0e91ce0b599c1205e0dac36794919a2c240890c27208a2308de394e19c21b20a) (l 0x7347d1ecd60d162716e1d00a9a120f428f2e40741d2606df35405405851560203761582e8b182866b06142b553dc8c0d8133c53018013883804884520985aa643a759841c868a91065420508d428509d429506d44a23a8f62bcbc8550d409c06b6b70e84d4570ab3641105681b07c2389030308b03e1876197405d44cf30c0c7 0x9244de1cc36c400083131306e340028ca8e11234452600c4101cf12252b19224cc4dee15c0100039c380e6854398242b83133c2d508d41e509162f70d951837b719cb0a34817282a8d600e1605c00d04334c9a3c60180cacc3254c858a0148832a0da85cbbf21272474b2307b0582bc088270aa1903a07610821458e730481e0 0x793fdc040b8ab47b8dea117824284c4b83803a5242274c9489c0386716e088a5512947b342463322aa8e812d53a048e90d95797154b2582b970d62019900d563407aa599460d08a07ca24396054ae10d8d9100d1188c99d9d13a0428750441284ad1c300d7211a870a291d80f28643c03ea111cc12398052749322282006224a 0xe5fc5cb9780e6d9475c709e9e5016d6f22a2b85e5f3a6380e709720d86704808002b3cc8a7584b57549583904c25892b52539e748f0d417c4dc86d00d82a0a3329d414a0c4538952d38102f230a898a2e2802a2a2812e1d0f42a82cda300944d514d4585ac88cb51177d9019ff59319c545471c925a4465573cee0a6a877ad6f 0x9131315490d01b2a84f44c10183006e0c358dc300c4d5bc804a29a8b0a32288ca2a2a9eec138b249e2189a1310220345501103a0058b0b71189409768c4d5009421f8906778e4579c82232f9722a055c942785f036546196e16720a3e50550cc006219a7e1d66e201288ea262894b79505c0c3a8eb9d01e63289784133025e99 0xa2ca9a7e412a03e39601e9c72e95c04fbbc4d3079c1edd6614778c1f710c20764de42d7bcc22f790b9ef217bae4028902067f83c17151cf3102ca9ade21a481846bcc0173fbe1100a6a86fcc81614d6f1cf007606930840e99a9e89920d825a804a2a282dfbd0475497c3319140474c904b2e304f500547ff2883bb1415be7dc 0x2294ed27480a5165482a678e433f048b0d48a2a01c880420098419cec0b2a86f820185569f108a534026e20915d40208a82403810502e2805c2fc70e10629ca80c4673414e15c45c748a18ea85c3132f9710d3c43512e219ff301354015677f9a09aa00ab39ee004d500959bf98a6e84c533fd3642ca9a9e9aa1654d6f4d1002 0xc0062807ea0a0315f6f40e2540431a818a6a7864522118843f79c0a66e205679d44027190ca662d18cce111c82492e613f49f270dfac365832a1e2e60521eded107f69ea0c999fc13134f13efee5059553bef22a07d798f042f7328352816a067f50dc869ea5007fc4a9c02d45552abeb2352804e5993ee69909863329208c40) (l 0x10b3cbe72cdcf2f10c81ee098092662093fde620198805b210efb27b7c26543a5bc3159a451901aafc793c3ca066201ca01fcc67289a88c4b241108e412019ca250201637281fe2100812ed1805454ea0c25968c460319e39a2290718149544fd0832ac43ea226c945434f950943c0837c9637f93153b4678326ca2827200df9 0x44f242cce5f20907bc25f2f1cc20c8a99543e120900818e427ab9eec032c40c22133be020900816e30797bed13a031aa4412407b84033b05e50495475d107a775017a9101cd401f56802fee7833d023dbb84c9a448e143701b79c612719c8658f756dc9221088840e72c80412410c97ee3d64108b63 0 0 0 0 0 0)) z z z z z z z)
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
private def c3_ok : checkRange allData 4 12 (BR.at allData 0 11) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c4_ok : checkRange allData 4 16 (BR.at allData 0 44) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c5_ok : checkRange allData 4 20 (BR.at allData 0 88) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c6_ok : checkRange allData 4 24 (BR.at allData 0 117) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c7_ok : checkRange allData 4 28 (BR.at allData 0 165) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c8_ok : checkRange allData 4 32 (BR.at allData 0 213) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c9_ok : checkRange allData 4 36 (BR.at allData 0 273) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c10_ok : checkRange allData 4 40 (BR.at allData 0 355) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c11_ok : checkRange allData 4 44 (BR.at allData 0 492) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c12_ok : checkRange allData 4 48 (BR.at allData 0 1010) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c13_ok : checkRange allData 2 52 (BR.at allData 1 917) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c14_ok : checkRange allData 3 54 (BR.at allData 3 743) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c15_ok : checkRange allData 4 57 (BR.at allData 4 1020) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c16_ok : checkRange allData 1 61 (BR.at allData 5 941) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c17_ok : checkRange allData 4 62 (BR.at allData 8 212) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c18_ok : checkRange allData 4 66 (BR.at allData 10 390) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c19_ok : checkRange allData 1 70 (BR.at allData 11 366) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c20_ok : checkRange allData 3 71 (BR.at allData 12 551) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c21_ok : checkRange allData 1 74 (BR.at allData 13 918) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c22_ok : checkRange allData 4 75 (BR.at allData 15 25) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c23_ok : checkRange allData 4 79 (BR.at allData 16 385) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c24_ok : checkRange allData 2 83 (BR.at allData 18 123) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c25_ok : checkRange allData 3 85 (BR.at allData 19 389) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c26_ok : checkRange allData 2 88 (BR.at allData 20 822) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c27_ok : checkRange allData 3 90 (BR.at allData 22 574) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c28_ok : checkRange allData 3 93 (BR.at allData 23 706) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c29_ok : checkRange allData 4 96 (BR.at allData 25 301) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c30_ok : checkRange allData 1 100 (BR.at allData 26 300) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c31_ok : checkRange allData 4 101 (BR.at allData 27 956) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c32_ok : checkRange allData 2 105 (BR.at allData 30 840) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c33_ok : checkRange allData 1 107 (BR.at allData 32 327) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c34_ok : checkRange allData 1 108 (BR.at allData 33 943) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c35_ok : checkRange allData 1 109 (BR.at allData 35 743) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c36_ok : checkRange allData 3 110 (BR.at allData 36 720) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c37_ok : checkRange allData 2 113 (BR.at allData 38 42) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c38_ok : checkRange allData 2 115 (BR.at allData 40 211) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c39_ok : checkRange allData 3 117 (BR.at allData 41 592) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c40_ok : checkRange allData 2 120 (BR.at allData 43 10) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c41_ok : checkRange allData 2 122 (BR.at allData 44 115) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c42_ok : checkRange allData 2 124 (BR.at allData 45 739) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c43_ok : checkRange allData 1 126 (BR.at allData 46 753) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c44_ok : checkRange allData 2 127 (BR.at allData 47 754) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c45_ok : checkRange allData 4 129 (BR.at allData 49 221) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c46_ok : checkRange allData 4 133 (BR.at allData 50 142) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c47_ok : checkRange allData 4 137 (BR.at allData 50 372) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c48_ok : checkRange allData 4 141 (BR.at allData 50 437) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c49_ok : checkRange allData 4 145 (BR.at allData 50 462) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c50_ok : checkRange allData 4 149 (BR.at allData 50 518) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c51_ok : checkRange allData 4 153 (BR.at allData 50 581) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c52_ok : checkRange allData 4 157 (BR.at allData 50 628) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c53_ok : checkRange allData 4 161 (BR.at allData 50 695) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c54_ok : checkRange allData 4 165 (BR.at allData 50 773) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c55_ok : checkRange allData 4 169 (BR.at allData 50 831) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c56_ok : checkRange allData 4 173 (BR.at allData 50 893) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c57_ok : checkRange allData 4 177 (BR.at allData 54 560) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c58_ok : checkRange allData 4 181 (BR.at allData 54 690) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c59_ok : checkRange allData 2 185 (BR.at allData 54 903) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c60_ok : checkRange allData 4 187 (BR.at allData 56 406) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c61_ok : checkRange allData 4 191 (BR.at allData 56 878) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c62_ok : checkRange allData 2 195 (BR.at allData 57 527) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 4 0 0 0 h c0_ok
  have h := step 4 4 0 0 h c1_ok
  have h := step 4 8 0 0 h c2_ok
  have h := step 4 12 0 11 h c3_ok
  have h := step 4 16 0 44 h c4_ok
  have h := step 4 20 0 88 h c5_ok
  have h := step 4 24 0 117 h c6_ok
  have h := step 4 28 0 165 h c7_ok
  have h := step 4 32 0 213 h c8_ok
  have h := step 4 36 0 273 h c9_ok
  have h := step 4 40 0 355 h c10_ok
  have h := step 4 44 0 492 h c11_ok
  have h := step 4 48 0 1010 h c12_ok
  have h := step 2 52 1 917 h c13_ok
  have h := step 3 54 3 743 h c14_ok
  have h := step 4 57 4 1020 h c15_ok
  have h := step 1 61 5 941 h c16_ok
  have h := step 4 62 8 212 h c17_ok
  have h := step 4 66 10 390 h c18_ok
  have h := step 1 70 11 366 h c19_ok
  have h := step 3 71 12 551 h c20_ok
  have h := step 1 74 13 918 h c21_ok
  have h := step 4 75 15 25 h c22_ok
  have h := step 4 79 16 385 h c23_ok
  have h := step 2 83 18 123 h c24_ok
  have h := step 3 85 19 389 h c25_ok
  have h := step 2 88 20 822 h c26_ok
  have h := step 3 90 22 574 h c27_ok
  have h := step 3 93 23 706 h c28_ok
  have h := step 4 96 25 301 h c29_ok
  have h := step 1 100 26 300 h c30_ok
  have h := step 4 101 27 956 h c31_ok
  have h := step 2 105 30 840 h c32_ok
  have h := step 1 107 32 327 h c33_ok
  have h := step 1 108 33 943 h c34_ok
  have h := step 1 109 35 743 h c35_ok
  have h := step 3 110 36 720 h c36_ok
  have h := step 2 113 38 42 h c37_ok
  have h := step 2 115 40 211 h c38_ok
  have h := step 3 117 41 592 h c39_ok
  have h := step 2 120 43 10 h c40_ok
  have h := step 2 122 44 115 h c41_ok
  have h := step 2 124 45 739 h c42_ok
  have h := step 1 126 46 753 h c43_ok
  have h := step 2 127 47 754 h c44_ok
  have h := step 4 129 49 221 h c45_ok
  have h := step 4 133 50 142 h c46_ok
  have h := step 4 137 50 372 h c47_ok
  have h := step 4 141 50 437 h c48_ok
  have h := step 4 145 50 462 h c49_ok
  have h := step 4 149 50 518 h c50_ok
  have h := step 4 153 50 581 h c51_ok
  have h := step 4 157 50 628 h c52_ok
  have h := step 4 161 50 695 h c53_ok
  have h := step 4 165 50 773 h c54_ok
  have h := step 4 169 50 831 h c55_ok
  have h := step 4 173 50 893 h c56_ok
  have h := step 4 177 54 560 h c57_ok
  have h := step 4 181 54 690 h c58_ok
  have h := step 2 185 54 903 h c59_ok
  have h := step 4 187 56 406 h c60_ok
  have h := step 4 191 56 878 h c61_ok
  have h := step 2 195 57 527 h c62_ok
  have hlast := h 196 (by omega)
  have hzero : multiLits.get 9 196 = 0 := by decide +kernel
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

end OMA.E107S112A9FFF

open OMA.E107S112A9FFF in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H4_R1.H2 := by
  intro g hp hno5 hno6 hj44 hj53 hc hy0 hy1 hy2 hy3 hy4 hy5 hy6
  exact core_false hp hno5 hno6 hj44 hj53 ⟨hc 1 (by decide) (by decide), hc 2 (by decide) (by decide), hc 3 (by decide) (by decide), hc 4 (by decide) (by decide), hc 5 (by decide) (by decide), hc 6 (by decide) (by decide), hc 7 (by decide) (by decide), hc 8 (by decide) (by decide), hc 9 (by decide) (by decide), hc 10 (by decide) (by decide), hc 11 (by decide) (by decide), hc 12 (by decide) (by decide), hc 13 (by decide) (by decide), hc 14 (by decide) (by decide), hy0, hy1, hy2, hy3, hy4, hy5, hy6⟩
