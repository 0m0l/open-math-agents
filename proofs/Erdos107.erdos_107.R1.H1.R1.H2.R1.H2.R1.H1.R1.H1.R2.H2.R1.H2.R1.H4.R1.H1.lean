import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H4_R1
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

/-!
Bitset-based SubRup and mono5 proof certificate for Erdős Problem 107
step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R2.H2.R1.H2.R1.H4.R1.H1.
The checker and its soundness lemmas are adapted from the merged proof of the sibling step
R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H4.R2.H1 in lefttosolve2/open-math-agents.
The certificate data were regenerated for this step from a CaDiCaL LRAT proof.
-/

namespace OMA.E107S112A9FFT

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
  g 0 1 15 = true ∧ g 0 2 15 = true ∧ g 0 3 15 = true ∧ g 0 4 15 = true ∧ g 0 5 15 = true ∧ g 0 6 15 = true ∧ g 0 7 15 = true ∧ g 0 8 15 = true ∧ g 0 9 15 = true ∧ g 0 10 15 = true ∧ g 0 11 15 = true ∧ g 0 12 15 = true ∧ g 0 13 15 = true ∧ g 0 14 15 = true ∧ g 5 6 7 = true ∧ g 6 7 8 = false ∧ g 7 8 9 = false ∧ g 8 9 10 = true ∧ g 5 6 9 = false ∧ g 6 9 10 = false ∧ g 4 5 7 = true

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
private def origPacked : T8 := (n (n (l 0x55a6b001235a0048d160651342af37bd6d9c7b04d5a681569ad5b66e305acdef048d16a6da7bc4ed65e01569ae15af37a6ea7bd52da9e0015cde4a4d920015def4ed69e05abdef819448e9eabcd52da5e14b597885948d056bdef52d69e2065124a7eb37a9fabde 0x496ba1ba269048da6a0ca1598ed5268015bde0495a6a6ca78b055ab7a05312463a6af54b9a785ba6e354c5a8b0049268025def92d5e6801239a004916a1952484a518e21953480056b7a3b578a92d5e2856cdef16af379175624055a6ad8e9acd00d77bc1569af 0x4a4d91d193627531a9ed29473886948d8569acd8e551e18d9abc8a54d2001345a4ada4e0015acd4eda9e16e9c8d53169e13b697849d58d26da78b531a5ed4d697b83684962b579a004973519462797f6b3a5fa9deabf6f392937484ed69225ea9bd976a6f21ba569 0x52d59e14c6a788f15e29afbecdabfaf363b579a53165ec14569a63e6b794d697c00496b129463793d6b7a5edabc8ad52694d6a78abf2f78569bde8ee91e14b5a698ee95a00125ce4148c522a534687d6b7a3b548a97eaf796d8c7b5ba35ed2856374eda522052134 0x4ed1a2a1a5346a3e7379afbdce5f26e28569ade4ed59e002359a83a86b413469a53569e16d9b7c86895a63f56de9315e692c69386bf36fa3c578b97eb379afcebd4f169e14c59785b62df14c5a7b9b69e301acdef06af37a0a512601737be4ba5685b6722e9fabce 0x16b7bd4c6a8b048d1794c6b784f565ee1f55ae8694da4569cde15aaf3619523815a6f354c598b83286ae3ca47b87295a53b594783295ae0ba56882884d60761230048d780125bd004d2680135ce004eb7a3f5ade46518de1da2699315e2e4c579b97fab361a5246 0x93ea7792b5a7882d44991927480d6b37a0da1350d6b7bc25adef5bef7394d697887289a56ebc8d97aaf363c548a97aa735afbcde8ed52256ebd8c4244c916e9d7b4ed691e0f11ac86e95a20a12358ee95e003569a00496fa0ba12500491763ca56b4ada5224f56de 0x4b169e1192648424904d2b697887ceb7a3b5479464dca13c497b97eeb7a5ebacd9315a6c45acde87d16b54c9a7b8bd6b7a4c578a5316de14d59784ed652001569a83c46b90513245356a2c12348941448d0156acd04ab7be3ba6785bef37a0ca125829448e0a5124) (l 0x4649ce12b59788ad4e6a0ca1358f55e696fcdbe97f2b7805bcde9395a74045def83685654d6b788f15e6a3c549a8f5526a3b547a97f2af53b6a4846d58dc56acde4f165e14c69788f95a761a35698f295ec13459a4e1591e2ba568004abbe0a312583695ac0125af 0x4ee69e23c549b8f15225afdebc9769af17d9a8c87d6f361953788f5526e1b539a63aaf353c5a47976da721b52368f55e321ca56b4f169ee3da57b53565ee3ca578048d66a6ea7cd535aa2d3c694b5b26de0156aef06af7be3ca67b04ab3780123ae46098de2b5346 0x4f569e002569a53569ee1ca59b4a158d22ba4694f5a5f015adef4ad651e0a156987cceae0ea12593aa7362ca56b53669ed19234846498e16e9dbc464d8a20ba135868c9140135ac116b7be4f56ae4ed29e24da56b93d737a4d579a9355e2e4d579b4b5a4e14e9a8d 0x82944d91b5627004eb343acdef4651ca20da1ac00517380145ae82945196e9d8c5baf1f64ca59b93295ac2acdef53169a54d9a780491ab812345d5326de24d578c63ab2f57e9c8d86d4de57d9b8c8714e693c6a7b83c45681369ad04da6ae3b57895ba35f16ecd7b 0x9b2de2517562386a55a63ca59b008da696fde8b5bf7a323da9bc056b37a2953780491a6a3ca58b055a77a3da58b461589d6fbecd832848e0da3ac00496ae0da56c8fea77919243787cab7a0a41258b695ac125ade83b44963c548b46498dd09231483696b24da9bc 0x9baaf360da1459396b364f56ad86948d16ecd8ba7eaf364ea6bd93a96754d6c7897b2af54d5c78535662d4c698b87d6b34015cef0aaf7bc1246ab048d16c015aef8f55e2e5dc69a5f26a2e5fa9ce97aa6f25ca78b9729a6c67bcde16f37bc0235de04da6b8569abd 0x9769a6e0a13598b2962c23478908d1a68159bcd82851661f34ad410488c0125bc00ab37a3ca56882e84a401235908eb7be0da59b8288d160da25b00ab7be2c579a00496b401235d8b14e6a0c51264ed25e23b546a0eaf3783abdef8f695ae3c547a12af7bc145def 0x8ad4e252b56380056af13b469a048d1714c9b7a5356de01346ad535aa313d6c784f669ed3b6a4715a6af17d9a8b4f169223d548c8754e6d1b5a37008d6f517563487d6af25da69c048daad3c6a784f1ade13d6b78048d7793c564b4f1662d0716234ace51c13adef) (l 0x4917a2b547a4ad691d0934124ace5e119342845cd8923c547b4ad69200135ad87cd6b60c513683b44d40135de63eb3798fadce87689158faecd82945241235ae12af3792d697c461189d6fcd8e11677bd3d59784b1a4ee1c529a42448de1ca26b9729a2d7ebd9a 0x8b28dee3ca47887696712b563786e99e22934784ad64dd6d9b784ad64e0159bde535a9f22954788ae8d1d3c697b8f699ee09145886e88e412abcd4b1a52e0ea135096b3796fdebc83a95b60ea59d5bf3af60ca56842158480123af0048d7e2c549a8b695b22c539b 0x4244c9d3b9a48048d7353c597b5f6f22a3a54795f66e2a1c539b83c45701369acabef37a5fdabc8f55e28015bcd4f1ad225ed69a83c456c569abe15aaf7a5cb69a86d48e65db69a8ae8de26e97bd87695b18f9abe5b671e23da5784f569ed3d5a8b81448d16dbc78 0x93a95b64ea59b0052af0014aef8b5526a2a6379871491a1a524919f37be1c549b08d17392b473a8b5526d2b6a388768a6d09123486d49191b564753975e002349a93d6f790914238ad522a4d57bc82e89664f56bd5366a2d4d698b53a6e361b53468694d258d9bac 0x4b169222d539b8b54e691926348f151ad3d5b784ad25e13c5b788ed51a56e9d8b82e84d21f33ae004d6b801345e0d66f792c6948004dab63d547b82944d059bdef9be9f7859cdef8f551f04acdef4b1a5ed4c567846d249c0145cd5fa6a361a423500516f24da59b 0x8b695e01569cd8b695a22da58b8e551a21ca2398f699f22ca56883684d118362793aa6f60ea24a0096bbe2ea6bd8fa95b4359cde8faa7360ba2394b165e001245b46c991c01235c83695a20ca1248b69af21a23458a94d240124ad4248c5e06523481d84922c547a 0x4f269220f115d8654da21f56ad86d48e93d6a7c83c4d753c697882e85653d6a7841c548c1345894f159ed3b9a474ed69a528364787a96721ca56887695a21ea56d8328ead4d597c41d588e0a12398f69af14d6a7b4f5a52c1569bc8baa7353d694c8b2966e2ca578 0x5326e292b6a48049ab7a4d578a87d51aa4d58bc53a6a301349ab535ae324e57bd97ea6f97d9c8b87148e53c9a4b048e6b25dc69b4f269ed3d6a489b71e2a1f56de02af37867bdef4f1a5225b669a5bb35e0678bde4244d1d3c9b4a8f55ef0015abd4f1a9200235ad) (l 0x9395af4459bde82d45180159de4f5a5ee4da56c93695a24da78b93295a11b463793696711846374f565f14d5968535b2294d6c8b8b1526e1c529b8ad4e294d9b7a8714d241246ac97ea7361ca28b53a72341246ad9395e2a1b529a87151e42345de4ed1a261d546a 0x8f15a6e3d546b464dd212b36488f695b21ba2454ad1e2a0b5136004d6f40135ab46d649e0a5139464d91c035cde9329e2d5dac789355af17e9d8c00516f40146ad9bb5ef00145ad83b56f18fabde5ba71f60b52464b5a4f24e56cd93d5b3a4e59bd97ea6f51b5937 0x4b4e5ed1726348648d223c546a009737a2f3ade5726de12d59784b569e11b26378b55a6c0124af8b151ec0125de46490e13c5a4b8ad5e291926478b14d192b46788f6966c359def4b125ec0135be15af3bd2d69488fa9af63ca46b5fab2f57e9abd00eb37a4f5acd 0x8ae95e20914788ae95a63da68c048ebbe2a356987549252d697b872896d2c5b78096af794d9a7c8ba9674459cde539aa362ca38b8faa6f423acde8fea6fa6fabde93eb37a0ca12982e848e2f968b460991e0da1298b69a322da38b82544a107351241c944d3b5648 0x83c46b4678bcd86e8da63d579b9b2de293d9b7c8fd5e322a54798fd637a5fb69a5b2ade21ba23686948e41235be87e4eb61ca47b8b295ee1da5694f16a2d4d9b7c4f5662e3da47b4acd91d3d567c86e8de13c9b474f5592d6ebd78876966d2b395608d5a6a2da57b 0x86d526a0ba235424509e1c549a97b5af01345cd051ab781345ae531ae28015bef5366a311856378f151e61c537a87148d93d9c7b15ab7bc136acd9bb1e361f55ce048d6f0569ace008d6b01369bc15a73bd7eab8d8694de63f56ad9b6de30136ade4f669e25ed6ac 0x9769e2e0ca25882e852412349a0052b791845238b152293d469a4f11a2a1c534683b45728f9bde8b192692c563b87149e57d9c8a87149241345bc83b05721ca29b97a9af54d9b78535722c1345ce53165a01346ac83289656ebd7c86d51e509143786d49251b5a47 0x83149180acdef83285164d95688b28de14b5a684ed19e40146bd8ad4de61d529a8bd5b7a4da69b5ba75f24d569b8fd6f7a0ed14597f9b340145ac5fa6e354c6b7a52d69e64f569d0051af24e56ac82e89180145de52d65a24fa9bc8768a2e4da58b4b558ee1da249) (l 0x8b15e6d2c5a478b551f22c578a8ad4dea2d536a8f551aa3e578a4648d1e0951344f56d2035abcd87ceb361e547d9bb1ef63e547d4f129ee5ec9bd82d48d94c9a788f55a7056bcdf016f7bc3479ab8f551e8359bcd464d09d3d6c47004d1700135cd8294d1a0c5146 0x83a966e0ca139832966c0123ac8f56af23da568836848e0da59c93ea7362ba4680048e262f536a0048d6e2da36b82884a62f539a0049ab20a51298bd526a2da59b8b691ae0da1244b565ee2e549d8f5522a2e547d8ad4d264d5abc8ad51e53b478a8ad4da94e9d8c 0x55a6f62ca5698a4d5e23ba5698ae91e23ea59b4f26d9c123ade048eb353d5a4846cd89e1f34ab4b5a5321f326a8f5522e2f56ad08eaf792b46370aaf3793d497b8b15a6e4fa9ce8f96b363ea59d4ace9e23ea9bc4b16a2e3da47883a95ad2c3b568faaf360ea123 0x63a6af13c8b5787e4eae1f93ac86e88e21fa59d04eb37a0a12364ed69261da37b86e8da23da47c872962e0f12ac832916e1ca67b87695ad0716348328aae1da2398e591e20ea2ad83a8eb4023ade535b1ed2c5648535adf22ba3468284da5394678828496415abcd 0x15a6b7e1f56be9bade341236cd049a6ad3c5b4897ada693d5c7804daf7a5fa6bd97e9af0569aef5b6b1e21d536c048dab93dab7c4f5ad225fd69a15a737c01abcd00566ad3d9b8c4248d1d3f9a8c4f5a6300159ad832962e0ba16987d8aae0a1169420548d6e8c7d 0x86e91a41345de04d1aae5da68c04d26ba1ba349008d1694e5a8d8714de53d6a7b8f59e6a1f5cde049a6f00235cd83288d61da36915ab37e3a647904de6f21f56ac8714dec6789bc4f66dea3c579b15a6f3a5ec69a00566ba0f135c8728da401acde5fab6326ed78c 0x4ad68e21c526a4b66ce11c5a4787d5ab94d9c8b04d26f21ca46b87291a52d8b37052b3781349ac8ad5224125bcd87689ae2da39b4b1ace21da46b876926e1b52798754e6a5fa9bc46d651e1ba24604d26f41345bd4b22cde1da25904917794c9a8b9769a2e1b534a 0x97faaf21a62799395af00146ac93255a24f56be9395ab60ba14583285264c956b87289264eabcd93655ae4ca68b9769ef21f46ac5bf3a364ca58b9369a312b9a3887151e92b693753d6a361f55cd53169ac025bde4b5a4ed3c469a049b37a1c546b4acd1e17eac8d) (l 0x4e6b60da15b5ff36b97ebdac004d16e6fd7ce8f591e91b69278f55a6e3d59bc83144d12b79488f951ea0dc1354f5691d7ecdab4b11e2d6dac7b9355a717e9d8b93d5af01249bd1166f357ebd8a87549ee1d529b93566f119463892e55a21f45be00516f80145ab 0x4b5b1e22c546b4ad1a28235def831448d3d9c78464d9223da69b97e9b79185624004d2260da139864c9223f549a4f525e24f59de872892e3da59c8f551b0015adf832c4d53b5a798f95e752d478c8fd5b397fdeab4b51e28347bde4acdd291b36474b0e9211b3947 0x8b54da54f567800491722ca4690966f34259def096af360a52468b55a712b4a378bd2b792d5a7b8b14d260b534682d44920b51238b551ee1d53498b552292b6a478b551ea2d578a63a76f11b273982544912b368a8b14de92c368a8fd5b352d369a8b55e692c468a 0x8fea7392c398b4b0e5e00125bf8fea6f12d4c568b14daa2f535a4f66d1e6f9bde8b0d5ad2d6a484b569220ca23982948d91823458b655b12c397b93ea6f52d498b82e84920ba35946094d10856134b5662d3b46788ad51aa2da9bc4f169a60a91254ada9e12d6a78 0x4aaf0259bde8b291ed3c497893aa6f21f23ad5396a2d2c5b48539ae364fa9be5ba6f353d9a4b0049aba2e569d8ba95b62e546a4a118dc259cde4f559ee2c536997a9b364ea6cd8b25a2e3f56ae008ebbd4d687c53559f23c54698fd6b363ea56c4b1662e0ea59c 0x8a551a012478983c4aba2c957b8ae99e0123abc8f299e13d6c484ed255a3e549a87cd6ba1f34ae8bcdaba0ca1374f5315a0ca13487cd6ae1f535a004eb390912474b5a52d2b56488f255ae3d95684ad1a6845abcd4b16d1e2f56ce83b04952c4a7b8b15e2d2b4a78 0x87e4ab108234587e56b61da3788768da21ea56987aa73423459a83c56b63ca5698e951a529347882448e21ca37b8728dad3b69478768dac159cde87289661ca34b87299e20f13ac4f559321ea59d876962e3d958b4248de23a95698ae8da629536841d58d1075624 0x48daf93d69784f66de22f5bde8f55e701235ad97b5a713c698a83c4d6e3f579a87d5a68123589048da265eb69d8f552241239ad87295e20ca16987d8ab21f62ad87d8eac02358983c46758f9ace87291a01245894f26d5e1da38b4204d162ca35708d16261f92ab) (l 0x46da8de6cb79a96e9a68678cde83c6f7a3c648915e6b361a5269008d6ae3cb49a4716d1e0dc2358fd5f366db789008daae0f115e97f9af53d6b7c86d5e681236ad4b0d92917563563ebaf26db79c97a9a751b5a3686d4daa1cb36a97edab63c678a97f9ab66ea8cd 0x4b0e52d6dbc9a4f1652c1369af15a6f3e5c669b15a6b3e6c978b048daf26db79a8f1926c3479bc04db37a1f536a8f191e41239ae008d6f15dbc69048dab21d537c15a6f7e3b648a8758de867abcd5bab5e23d649b0d1e6f66fd78a8ed91e8569abf9ba9e360ba236 0x86d4d260da23553d6af61ba23493d6378145bde008d6b81469cd82e88d002348946158d14d9b8c86551a129367804d1a261ba4684f52df14d698c9b71e24569def9719a697dac8b9b71e2e6ed78b97f1ab40159ac4f5b1ee0ca23683b456a5ed69b97a9a6e1f539b 0x461588e1ca3494f129e21c534a08de6f52c9b384ad18e20ed3454b268e21cb29a4b668e21b647a8ae8d1459bcde86991e61ea46d872d268146bde86d51aa0ed25b83b456e1da268049a7781259de4b5a0f25e968d87a89641349ad04da7794eac8d53aae341346ae 0x52b364ea56c93a96724da78c8b28d156f8d7b04d16b52c593b4b1a0ed4d6b7a53571ed2d593b4b668ec146cde9319e2d18564797e9a2c015bce87151ee0ec25b8714d2e0ec15b5396e354ebc8d87d5b38025cef8b14e2d2d6b3887e56ba1ca49b87151aa195246 0x83a8528014ace87149ec0146ae00d1ab25fc9bd00916f92d7b3887d96b80346ae87d173804acde05173794d9b8a4f12a2d4f5d780051af804abcd4f5a1f14d9c56005277d1b49375be76392c8b365366d5a4da6bc9769e314c9b5686e89252d563c87d16b21f42ab 0x8f291a53d5c474f5a91c0136ac5feb37a6fc7de8f551e52c478a8f591f24f56cd004d1756f9c8b93e96720da1498b24dec14adef5356a713d4a789371e6a0da15c8314d192c9a3b0096f3e5d968c4f52a2d2c7b3a87689ee2d637963ab6f14e5b789355e720edabc 0x4f11a6c05acde8f951f17faecd46d189d2d478b0d6af781245ac531ae6918372345cd4923d64798f966f12c9a484b1e5211b69470516b7918344741cd08c1279ab004daad7fabde0051aad7fadce5fab6f13d5b4782e851803adef464d49d1b39274f529ec0135bc) (l 0x836c4d62d537a4b0da692d6c488b712693d4c9a8fd737a2f5cde83148d94e9d7c5356e314e6d8c86e89225d968b8fd67793d498b82e84e518352487289163ca4688f95ef57fdeac4f1adea3f56bd5faaf357fcead5faf2b64e5bcd4b5ad223e59bd8b151e65ec7bd 0x4f66d292b369a8f95af62e57bd86d5e2a3e56cd4f51e2a2b534a4b52e692d3b9a8b551a92b46894ed1e6a2d546c8b14d294e9a8b53a762d3c478a8b552314e6a8c4b51a6a5ed9bc4ad69e62d578c8f552f21d536a8b55ef11b27494f1ed2a1d537b4acda252b3679 0x8b691b00126ab4ad65211725348f6926e2ca3698b68ded3b5647095af352d3a7b8b69a712b564753559e20da6ac4b5691d2d6a478b151aa2e5acd83b6b352d3a9b4b525e12a45788b691ed1b29374ae691d2d4a7b4b525ed2b49564ad24dd2d5b478b551a52c6b39 0x4a8d5e13c6b584f159e11b29368b56af10823564f22d193c8b47095a3362da37841cd049083512420944e0da58b421144a2d456c93e966d2a453600492262da468095a2f63fa9bd8fea7354c567b4b4e62d6f9dbc8fe96752d5a8b97e6b7a2ca46b4b56d222da48b 0x4f62d1e0521248bcd6b52b39484b165ed2c5a7b9ba9ef23e578d4ace51a3ca69b0dab37a0ca359016737a3f59cd8fa96722e356b53559ee2e368d83a95b23ea6cd4b0da2e0cb1254b4f15a3facde04d6b3d2d9b568328a6e2ca39b0048ead2b3a47814848d2d3978 0x836892802abcd46ca8dd3d467c5316da22ea39b97e9af92c5b464b12d5a2ea59b8b95e292c6a788a94de12c4a788bd56ba2c54699369a2e2e548c53a722c0124ae9725a2d4e6c8d97e9b38235aef5315a2e2ea68d46098d22f56ae4b125e12c498b4b11a2c4568bc 0x8f655ad2c564b87ccab53c9b5642049152d8b47876896e3c968b8f95af13d9a4897faf362cb39a4b1ade22e579d4f569322e539a4f669322b53694f51e322c647a8b951e82345ae9396af62e5abd4f5a5213d784c87cab3424abde8b255ac124aef8b951b60ea239 0x53a76294d5b7c4fd6de0124bcd8f95274035adf049173a3f54ae53569f23ea46d8f951ae3e546c8f915b52d567c83a84d11835274ed15e13d5c4882844e63f5abc4f56d323e569c8fa9a752c394887ccaba5fabcd4f269e10412134b5592e0da2398fa96f23d956c)) (n (l 0x86e89652b3657056af7a09134882849160a1346872891c156cde872892012346c055a2f13b6945055af7812346a4248da20e13ad8344eb20c13ab8344ab20c12ab051a77812378904a73790c2a588f2926d4d8c7b8b28d222ca48b4f6716c1abcef5ba6e323ca68b 0x87295ee1da57883a85a61f63ac86e55e20da19b87695ee1f63ad420588e1d968b8764de20ea19d4f6315e0ca2384ace11e1ca38b87691a13d8c6787288e21f92ad4f22d9d0c19578ae8d221ea9bd04e6f78169bde4f5aa2e0e123504eaf361ca36887691e21da47b 0x4f26e281235bd8f963363f68cd048e6ae1f6abc4f1a51e5fa69c8ed9e2a6eb8cd9729e262cb4894fdaa721b525a19e27365eb8cd42459221f523657ef5a61db2394fe76313f698c87e9a7415bcde9beeb7a2f536b57f7ab13c9a8b8728d621d958b87d96b60da169 0x872cde41379ab86d8dea1fa6ae872ce691c5b3787d4df26fb7cd9bede321f536b8ed926a5ed6bd836c56a1ba235572ade20cb23583c6f3413bcde006af7a6ba7895b6adf21e539d4b4e5321b57898f99e2a0ed23657af5a61f536c04da6f65fbacd6366ef01239bd 0x8754e721f539a4acd92a1c536b8f69e2e1f53ad868cda61ca3788698da52b374997f1b3a0ec23604de6b12b36494204c921b5389048db380236ac00d73bc59abde008d7393d9a8b5fb36292c374a8bd4db41379cd04de6f40236ad048daf61f536d04deb391c6b37 0x966b40259ac00966ac02469a008de240159af0051e2401469a0051668013789004da6801359a004d62401269a004966801258997e9a361fc6de8718de81379ad8f1922e5fc6ab97b5aae5dc6ab15aaf7d5dbc9b8fd5e2e5fa69b97e9b363f578a87548d9091348 0x915a6823789d08da6b82369ad08da6b02369ab08d1a241469af051a6b81469ad051a6b01469ab049a6bc1269ae049a6b41269ac0491668056ade015a7780569bc015a6bc0569ae015a6b40569ac015a6ac04569a00d66b80359ad00d66ac03469a00966bc0259ae 0x115a6ac356aef0d5ab7c356ade0d5a7783569cd0d5a6f43569bc0d5a6bc3569ae0d5a6b43569ac0d5a6ac3469ae0d1a6b03469ab0d15a68256aef095ab782569de095a7342569bd095a6f02569af095a6b82569ad095a6b02569ab091a6b82469ad091a6b02469ab) (l 0x464d9e119347846499e11924784648de117452341d585107561341d584907452341d144867adef19eb37867abde19e6f34678acd19e26f457adef15eb37856acef15a6fbc456aef115ab78456acd115a7784569cd115a6f44569bc115a6bc4569ae115a6b44569ac 0x83c44ea0f113583c44a60f112483c448e0ea56983695a60ca56982e95a60a525982915a60a425982905660a3569828c5660a25698288d660a215982491e18f9acd63e6af58f9abc5bf79e16fae785be75e16e9d784e51de13945784a519e12945784a4d5e1194556 0x83c56f60f15bc83c56ba0f15ac83c56ae0f156a83c55a60f14ae83c52b60f14ac83c52ae0f145e83c51760f145c83c516e0f145a83c4eba0f13ad83c4eae0f135e83c4d6a0f134a83c4ab60f12ab83c497a0f125d83c49720f125b83c496a0f124a83c46ae0f114a 0x8a4d1a21f456a87cd5aa1d569a86989a61a546986915a61a436986909a61a3469868c9a61a24698688da619547886549e219526886515a219437886509e2193278864c9a219247886491a21924588648de219236883c737a0f1ade83c5aba0f15de83c573a0f15be 0x8ed15a63a45698e559e23945688bd5a6a2f369a8bcd66a2e569a8b699e22da5698b55a6a2d45698b4d5a62c57898b15a6a2c45698b0d5a62b57898ad5a6a2b35698aa55a62a54698a94da62a45698a90da62a34698a591e22945688a50de22943688a4d9e2293568 0x9769a6a5d969a9759a6a5ca69a93d5e264f569a9395e264e569a9371a6a4da5699355e264d569a932de264ca5699315e264c569a92e95a64b578992d5a6a4a95698fd5e263f569a8f95e263e569a8f71a6a3da5698f55e263d569a8f515a63c57898f15a6a3b569a 0x9b71eae6dc79b9b71e6a6db78a9b69eae6da79c9b69e6e6d978b9b29e6e6c978a97f9eb65fe7ac97f9eae5fe69a97f5eba5fd6ae97f1aba5fc69a97edaba5fb6ac97e9a765f66ae97b5eae5ed79c97b1eb65ec6ad97b1a765ec69b97ada725ea69c97a9a6a5db789 0x8a58de00345be00d16ba1ba26883689661d546b051a6f61d534a53ab6314e9dbc8768d261da34b82945661cb34a83a89a60ea15a46d68d14e698d93d6f36aedbcd86e8d1a4e58bd87a8dad4e5abd93963366ed7ab9bb5e726ed79b9bb5e6a6ec79d9bade766ea79d) (l 0x86d49a92c6a388ad8de4126bde4b56cf21ba3455beba712d463c8bd6af0146bcd051ab361cb37a9bedeb60cb24987d51ad6fbc784f52e721b523486548d14d5abc5396e300245de53d72281346bd86d51ea1d647a8764a2e0e919d8be56b60ed25986951e66d97bc 0x8728e6d2d683b87289a25ec6bd97aa2f22f95ae4acd9e20a523453a72f66ea8bd87551ee2f55bd051e6f65fd6bc875526e1d526a4b118e21da46c8b68e725ed78a5bab5f20d515a53975f21da3454b118dd2c6937876d1b22db39c87d6f7a2fb6be0096fbd2c5b38 0x4917360a1159535b26d4e5c8b47168d11c56348728d1a1f56bc0491af068adef02af7bc146bcf535ae281346bc46da4d12d463b97b5b357ebc9a051ef397dbc9a0096f397ebc8d8b1926c146bce87191ea0ec15a049b3be1e526a471651e6fa7cd87d49a80245ce 0x47119e16fbc8e055af361d956b87ea7792d5638932d5a04568cd87255a107451441d14d21f42ac115af7a2b638a87709ae1dc46b97f1b78126acd051b7be1a637993b1e261f54ce9371e261e549c97f9ab12c493b0491b361f52ac53971e11c5a3787551b0146cdf 0x91ab64e579d4b5e4f0016ade82e89a60da1474b51cf16eab8a46d1ce24e59bc5316a6e0a4235115aaf24e58ad83b05165cb69b4244de25f968b53d65ee0f11595bef5e0456adf5396a6e4f59bd5bef9e24d958b5be75f11845379396af24e568d93655b24fa6ce 0x86d49ea0c515b4b66cea2c634553d72352d483b93d5ef52b47388718de60ec26a0091ab8015ace5bab2f40246ac0096b396eac7d4b5a4dd2d9b3783a86b20ca24982e89264b679a0116f352d9a3c46d689d4b6a798bd9aba0ea1458bd4d1a5fe69c82e851e4f568d 0x8b14e294c5b890096f7c025bcd4611c8e4d679a9ba9e320ed16a4b1ece12b793853569ad2c9b3a8b54ef24d678a4b26cdc1269bd4b1e4e10b9a244b12ce2afdbde876eaf21f4bde008d16e4cb69a836c5167db8bc00516262f95ac82889652d7b3a5fa72292d7a38 0x87d16756f9d7b87148e23ca7894b0de2e4d56ac53d71e12b7a3887149ea1da25c8714e265fd69b9395a712c4a3b97f5a725fa69a0091af13e5d8c93e97793d458b87688d62daabc83b45ae1b634a539ae314f5d8a8650da004adef4b158e11947388adce24127bcd) (l 0x4f531e52b9a48051e6b21c579a87d51e21f349a08d66bd3c594745cd88e2c948b8754a703479be87591e52c47890d1e6b11947234f5722c45cdef87288d61da29c93a55a20ed24942448960dc15b837096e1c526b8370d6e1d579a8258de209634883b56b20ca69b 0x83584d4025adf4b26d221f529a4b1ed221ba47986e88dc1245bd04916b61b54695fb36691b47294711ca92c479a8f591ee6ed7ac0d1e6b41279bd4f5ad1e3e54795fe6b78347bcd005a6b60f135997e5a6a1a32790d1e6bd5ead78008d1743469ad87551e61f3cde 0x49e6ba1a5279049e6b23c679a83989720b91470051e683479ae82945a4346aef005a6b16f9b78465188e0e61359bf9f360a3145464d5195fde784b1ed291b3789460dc901279ad8f95e721d627983544e91b3a478f96af11b36574f2ad220b513a474e91d3dab47 0x4e7791935288f691a61ca27b83288ed1935784b119ee3d549c4b1a1ed2d7b4a46cdca52b479a00d6f780136be8ed9e681245be4f1ad1d7e9acd4f1a91e5eb79d8ed91e63f57bd4acde280136de04916b93c4b7982e84dd3c5b474b5e5313b6a798f95ab61f36ad 0x4f975220b51394f5ade93e5d7883144a53e5d7b63eb6fa0c51248b711e52d4c7982584912d3c798b71a6a0dc59a8371a6a1f2cde4b5b11e1dc3794b4f2694d6c9a8b70e6a0c513946d18a20da2498fd51aa9fdbce876891a3d54698f6922d4d598c82948e4013abc 0x49b362e549c8b5522d4e5d8c4f11e2c0346ad8b51e6a0d51240049ab51b69370d22f351b237863e773a2d978a875522509274883549ea2d578b8754de63e54898b59ef12d6b78835456d3c6b4a4b4da6e6ed78a8f55af11b37498b54ded7dab8c08de6ae6fd78e 0x4f671292c369b4208c511b27384f5ed293d8b4a8b14ded3b47894b1ad254d9c7a5f6b22a2d647a0049b793c9b7a8b58e6c246bcd8b54d294eadbc8b54d2c2346ad8b992713c497a83b44992d6b4953a75ea4c678a86d4de96ecd9a4b5ad1e2e53798b55eb25ed7ac 0x8b691e26f97de0d737be0c61254b5711e0a61258b291655d9c78004ab361a245901166bc0459ac8328d1a2d459b8b515a12945384b529e001245f8b10dee2d59bc82885162d53498bd51aa2b54784b52a6e0da35b0048d2a0541234f671e93d497a53671ee1e539c) (l 0x8bd4d294d568b8b68da53d56788b68d1a3f56bc00d6f3e0b61259bedf7909263482d49aa2b934887699e13f564801677be6ca7894b571e00126af87c8e691b26574f569a53b79488288da53c794b4b669e12d5b78092f7be0a24694b5a51e5f99de83c56762da345 0x4f1611e2da58c8be8e6e2da3598ae8d64239bef8b64e2c0123784fd59e20db35853d59ee2d368c8b65a2e2fa9de8769a322d456b8ad15a56f9bde4b56cda2f434a5356a6d2d4a8b8b69a2e2da59c42094d20a23488688d1a0da3584b0e5583568bd4b4ea2d3c467b 0x8bd4ef0045bcf46ce5e12b49364f66d5d2f593542d29e10b5678092b7be3f54ac4b5711a0f126a42499e14f5a9c53571a12d5c4808d1ab13d9c588b28d612d9c564ed611e2dc5688beb37a0f112a4a4d5212d3a788ee91a023abcd4f26de23b547882e91622ba358 0x8328e6c03acef8b8eaf60d85ac4b0e9e20d95ac4b565221936784b4e520356bde0048daa2b34788368d662d356b8b4eaf24e578d8acd5a12a34564b0ea6e3a946993d5eb52c3a8b824c4a0369cde0d5a2f22f356a8bcdeb6293458832cd613d5a7c4f6f1e02346ab 0x8328d222ca4788b255a22e548a8bd2b360641244608d180347894b12a2e2e546c8b1522e2f5acd8688da22ea59c82484e22c958b8689162294358095a37a3d947b8ba8e753d8b578b291a20c85ab00eaf360f123a9b65e322c379b4b0e9ed1b264846ca922093127 0x8eaf3e3e968d83a84a62e456d83a8490012ade8ba9a314e596d83a8d65085637092af3e2f54ae4ad69252c9b568ba91ae4ea56b93eaf362f967b4f5652e1a2359004ab3d2c9a784fa69ed2a45384f629ed4d9c788b952353d487b4b165212c6a4897aab362c4568 0x82949262a64798b966f60ea34508d1ab8045aef08d16b23e5abd012b3bc45abde8fd516a6e9acd8b94da40124ac9329a6d1d2a484f559221f2abc8bea7362ea56c095af7a0ba57853165ac24acde53966f11b26345be79e22e549a8b551ad3d467b4f525f13d487c 0x4f66d317e9a8c4f5e5322f579d8bd5a765fe69d4f62d30126aef4ad69a52b5a368b94da93d9b4808dabbe3ea49d8bd4eba3f5abd8b95e6a2c679a8b55e710724139bb1e6a5fe7bd5febaf57eac9d4f51e2d3d479b4b11a697ebc9d4b1a91d2b69475fe6b342479ae) (l 0x4a0d51e1a2239868c8e53c9b684f6715e3c958b4f671593d479c4f669f12c4b9a4f1e9213c6b9a8bd6f362c63790049b3a6eb7cd4b1ad1e2e547c4b0ee6a3e5bcd8fd5afa2f578d4b1ad280126be97eeb393a46788b96f352c6b488b95b353d794b97faaf52b6a39 0x8fd67392c3a4b004ebbe2ea48d8b2926e0a92354b6692c1235af004e6ba5ea6bc4f6711d3d9c4b87e56b01239af87e96b93b594646e68991b692687cc8d41235798f65ab21a32598fe5e2a1f32394b22d5d2c8b464b22d1d3d9b568f696323ea5bd4a1591e3b9478 0x8be4eb23b96784ee699e2a36784acd99d28366787ceaf62ea5bd8f29e2e1f32ab86889a62cb5788768af10b1a258bcd77a2d54bc87cdb7a1d648986d49a52d5b4c63ef7396fbd8e8fe96f52b35484b559312c9a4b4b1a92d3c6a4babb2f34235cde008daba3e59cd 0x4f16d192d467c4b519ee3ea46b4f16da25ea68d8fe9a313c4b568fe966e3ea56b4f125ad3c498b4f11a2d6e9cbd4f125623fa68b5766de24ea5bc93e96751b35274f5256e3d456b4f5711a3c456b4ad59e24fa5bc8f515b12c567b8fe96713d5c68a3eb37a3d967c 0x4b525f12d69780d66f3e1ba27887cd6761d3abc83a84f40235be008d6fe1f325b87ceaf25fe69b83a891402345e8fa5a2e0ea1398f255a118362483a92b53d496b82e88e11a355993deb781234ac004d2bc34adef8f69a2e1ca23b4f129a63f469a5be71e23da678 0x8f15eac1249ad82904d62f45ad87cc9690b3a258f52af21f324b46cdc921f35ac576f1e13b49588b50d2801346a83712b20d934a00d2bbc34acde8fd16ba3f459d8f115a63e4acd41d144e095234828c9163e548c8f95228159cef872891a1ca35a4b1a5e20ca15b 0x12d784c82d4a692d9a4c82a44d92c784a4b66d292d798a4b669f12d9b7a83b09701249be83b0d721b52354b1e6292c9b7a4b26d292b488a4ade12a5fc69b82e48d58f9bde536722a0d523a 0) z z) z z z z z z)

open T8 in
private def pktPacked : T8 := (n (l 0x79ab79ad6abd1abd015f89ac68de69bc347989bd347b5abc245b13462479adef156a9bcd23572459235c23486bcd69ab013a378b12343567156968bd0aef8bcd7bcd127989cd015a478b237968bc78cd247823780acf89ab78bd235b89de2359123589bc01256acdabcd013478bc01230abd0124acdebcdeabde01350acd3478 0x2abd245d245a134712672349125f78ab378a126856cd89bf69ac8bcf69cdcdef035f789b019f019a8bde3467034735692568256b235d12781acd269b05bd014556bc48cd69bd234759bd56de469b48bd79ac3578345a678b0568259b236748bc23698acd15af478c02359bde235a79de135f5bde89ad245c1479137968cd2346 0x247b4abd13599abd56be78ad345b9acd89be569c4bcd5bcd15688cde0256347c569b12692569278a478d25df2469acef79bc35cf78bf14af56ce1259346a56bd79cd369c456802360234067f0abf13afacdf235f245e235e237b4acd2acdbdef01468abd024579bd59bc0137369b69ad378934573acd356b012a0367378c2356 0x38bd15cd679b69af356a678c56ad69ae68ac0cdf0def789c15ab025f01690136457801af3abc24585acd5abd236a246a239b3489478a12360bcdabdf7acd59cd347a279b014a46ad125b6aef49ac024768be01ab256789ae89cf56ac016f19af2345467b58bc4678359a34690adf345905672457bcdf245612458abc1378278b 0x256a05bf05af056a05698adf1acf15cf39bd089f0cef48ad48ac356c67ac5bdf35ef09af06af016a35ac035a8cdf16af023a01ae459b4abc247c39ad25ab234b139f1239abef345e2368378d1249278c49bd134f35df46cd123789ce12469bdf89df46bc8cef67bd1258345c1247125a5aef259f145b4789469a2467159a8bdf 0x234c6abc258b25ae468d239a489b234a39bc0257356f25ac78de568f249a389d6bce36bc059d279a379a26df256d9cde359b012736ad125629ae238a7ade124f0246146f8ade05ac49ab3bcd5bceabce159f126a5cef59de146a15bc25bf014738bc025945af46ab346b49ad468c345d678d56ae567b4569369a36782789269a 0x67ad59af59ae59ac56af569e567c4689456a2689259a258915670bdf0bcf09bf069f05df05cf059f059a056f04af0467045f03af034f02af024f014f013f012f16cd379b389b36ce68af136b68ab68cf9bcf18af018a2bcd069a358c368c012802381bdf15bf01561369036801ac01ad2abc02ab35bf269d34af0ade237c3568 0x246b29df236b147879ae356d36cd05cd246c5cde569d2468359d134549cd1abc06ce06ef7bce145f014806df0357357b023736df5ade36cf459c29af24af46bd25cf25bd38ac05ad679d246f9cdf25af1456015703450457568d125c9bce78be7bde5ace5acf38ad26ac15ac789d468b38cd149a147a679c09ef015945ef89af) (l 0x78cf49bc359c345628bf238b05ab025b239f268b269c126b456b5def9ade349b39ae1adf023f489d46ac467d59ef8def259d47bf178b348b145e346804560356369f08cf36ac089d08df349a039a3abd078b045a025a259c578b23581257468a49af06bf478e1357056d679f06cf136737bc24897abd789a9abc7abc78ac1238 0x5be12480bef0279237a247a248a289b346c57bd4abf257b5adf5abf14ab124b58bd249d34ae09df139a239d159b27bc35af46af046f047f145a135a68ce 0 0 0 0 0 0) z z z z z z)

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

private def initPktList : List Nat := [0x4567, 0x5679, 0x569a, 0x5789, 0x579a, 0x589a, 0x6789, 0x679a, 0x689a]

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
  bindOpt (addLit s (tri 4 5 7) true) fun s =>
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

open T8 in private def ml0 : T8 := (n (n (l 0xe0 0xee 0xde 0xec 0x136 0x128 0x11a 0x144) (l 0x126 0x6f 0x4608210d0d0973248d8482d8 0x118208f20863140486d12e6805a890 0x415a0b65c6a3b 0xf884111c23404a9e0da2d4c82d9 0x8259c04aba16a5a1c7b8c 0x104682d9476afcf6b8d) (l 0x1830822a84705c08618445810088310682d9 0x410862616c09b 0x208610200556c38e 0x1a30611160404184402ab604d0865a486230192 0x2008118208aa1e4018218f4 0x208c600c1096c8ce326e39c6a3b 0x10463006084308062d946c338c9b8c 0x630c20185fcc999e) (l 0xf88a2474e395f1a0 0x52104030425b0024c938e 0x72104872d919c7acf6b8d 0x82b646738f 0x80200a0822a879006 0x208ce2c790075b26a8c0843 0x20ad91a07b5c69a0 0x10790073606b0c9a00) (l 0x415a4291c6b8e 0x82b6500b8f 0x809c7900746e8685285b 0x40a4d41a014604c1aabe 0x100408c10479aa200cb64c7992 0x8020411e6018c99ff020291c738d 0x11a000c0d4c6814 0x11aa538680031815780d42db8c) (l 0x8020410543cc032d930264cff85b 0x100a082a68031930b45fc6338c 0x823ccc99ff0b4319c6b8e 0x416c1a8a5 0x208c10415216534a710d0065b06482db8e 0x4010230410542387ca16534cd90c29c00cb60c905b 0x100a0823cc032d80b404c52b8e 0x40a5fe21641cb60cf01306ae3dc6236) (l 0x8230411e60182d0a518ce3dc6460 0x10040141041508e1e60196c192 0x21f1350a782d8a50680315e2d1 0x8209a801216d6c8a5076e351d1ed 0x40823ccc98a40a47fdc738d 0x809c20a9a358a780385b30264cbeb8c 0x20081182088e42c8694f0070b68e5c78a5 0x1013a163586800385b5b0678c997f) (l 0x88590d1930a48dcba2ba 0x413401f0f68d0324a40622d9 0x1004014058150aa 0x2008118208ab0b60196c992 0x4010230410542ac2d806 0x2008028208ab0b601d6c992 0x4010050410542ac2dad9 0x10040141045585b00eb611c8a5)) (n (l 0x10c1841156b60538a446ed5c51b8e 0x80200a0820a85585b 0x100401410479aa23541696c806 0x20080280b02a 0x205216c03011 0x10040140582dad9 0x100408c10455a0e3401b14e1aa4308690b29a66c16d6c006 0x20080280b05b) (l 0x401005016 0x5c048a45b201867192 0x2eea010885012290030352eae34841f9372e390fbfc 0x2452006146af8fcb8e2905892c460 0x12b641a8a322ce3d1a201 0x5ccf8c1 0x2e0245200619c7e5c682a7d866d49a0e 0x12b641a8a31e6e3d1a201) (l 0x17042024520351465d5c6b8e41e806122d5 0x2d92eae35c72d4 0x405c0e8620b62156c806 0x148b65c6992 0x170662916cb8d33e7fc798cf 0x200805c2dad971a28dc7034 0x2ee3552963 0x17754084048a471a28cbab8e5aa0d467201) (l 0x2e0ce229b345487d42917 0x3a6066b65c797152ca4e22a3d 0x214292d971a4e428b8e2ea588dcad2 0x17066318522d971a144ffb8f2faa581a23d 0x1710a0256cb8f4680d48b1fb 0x5c19ad933e8055f8cf 0x10807146e289cc60 0x4725f9a2236) (l 0xb821012b6403b8c1460d4c99b8 0x8020170b6b65c60a3 0x20080282dad9 0x5c048a306a6c91d993 0x8020170b6b61c68a3 0x5c0480750a0d50f917 0x16c0493950a0d51e2be2650a9b81a2 0x100402e16d6c38d) (l 0xc45b08dd5dbf467cb55c497d 0x2e0cd6c38c06864d429a0 0x420cc2d8bd012b60dc1936428902c38e 0xb61c619343ee3e22ad7 0x2e0251bb8e41e5f45aa26 0x15f148b61c60ce7d028dc7a0e 0x40100505b 0x135a6a4842014) (l 0x40727c4200a371c6a15e3f467ca104210e2bc0e95a460 0x5205c198135b229403ac1716698c98cf 0xc4581b 0xc6181b 0xc6682f 0x1ca803 0x144681f 0x146281f) (l 0x1467833 0x1451851 0x1cc805 0x1200a 0x2c63825 0x1c00a 0x2c68839 0x2c52857)) (n (l 0x1cf80b 0x20016 0x20817 0x5cdc8c1 0x5d138c1 0x5d558c1 0x5da38c1 0x5dfe8c1) (l 0x1d3817 0x1c1a8cf 0x1c51853 0x1300c 0x1d00c 0xec6880d 0x1d080d 0x21018) (l 0x21819 0x64dc8c3 0x65138c3 0x65558c3 0x65a38c3 0x65fe8c3 0x1d4819 0x1f78f5) (l 0x14010 0x1e010 0xf4088d1 0x1d1811 0x2201c 0x2281d 0x74dc8c5 0x75558c5) (l 0x75a38c5 0x1d581d 0x1f88f9 0x23022 0x23823 0x53022 0xc0022 0xf7022) (l 0x1d6823 0x2a836 0x1f98ff 0x3383e 0xc103e 0xf803e 0x13a03e 0x5f03f) (l 0xdc83f 0x11383f 0x15583f 0x1a383f 0x1fe83f 0x8ec1f9a1 0xe254983f 0x8303f) (l 0x8803f 0xe2d5283f 0x1dc83f 0x830bf 0x1f18bf 0x1fa907 0x204961 0x20f9cf)) (n (l 0x21ba53 0x1e3867 0x1f28c9 0xdc0e2 0x1550e2 0x1f48e3 0x1fe93b 0x208995) (l 0x2099a7 0x214a15 0x220a99 0x22db35 0x215a29 0x221aad 0x222ac3 0x22fb5f) (l 0x230b77 0x840488d 0x84048c5 0x241a8cf 0x1300e 0x9c0788f 0x9c078c7 0x1d00e) (l 0x3c1d8d1 0x3c52859 0x2101a 0x2181b 0xbcdc8cd 0xbd138cd 0xbd558cd 0xbda38cd) (l 0xbdfe8cd 0x73076 0x14012 0xa4098c7 0x1e012 0x4c1e899 0x4c1e8d1 0x2201e) (l 0x2281f 0xccdc8cf 0xcd138cf 0xcd558cf 0xcda38cf 0x7407a 0x23024 0x23825) (l 0xe4dc8d1 0xe5138d1 0xe5558d1 0xe5a38d1 0xe5fe8d1 0x75080 0x34840 0xc1040) (l 0xf8040 0x13a040 0x60041 0xdc841 0x113841 0x155841 0x1a3841 0x1fe841)) (n (l 0x84041 0x89109 0x105c5aa5 0x840c1 0x9e109 0x14014 0xa40a88f 0xa40a8c7) (l 0x1e014 0x541e899 0x541e8d1 0x22020 0x22821 0xd4dc8cf 0xd5138cf 0xd5558cf) (l 0xd5a38cf 0xa5c51853 0x7407c 0x23026 0x23827 0x30826 0x35858 0xecdc8d1) (l 0xed138d1 0xed558d1 0xeda38d1 0x30842 0x35842 0xc1042 0xf8042 0x13a042) (l 0x61043 0x66043 0x660c3 0xdc843 0x113843 0x155843 0x1a3843 0x1fe843) (l 0x10d1d9a1 0x10d5f9a1 0x10d6aa0f 0x10dc4a93 0x85043 0x8a10b 0xe2d52843 0x116da0843) (l 0x6108b 0x850c3 0x66095 0x8a0cd 0x6c0a1 0xdc0e6 0x1130e6 0x1550e6) (l 0x23028 0x23829 0x2d828 0x31828 0x3185a 0x2d83c 0x3685a 0xf4dc8d1)) (n (l 0xf5138d1 0xf5a38d1 0x75084 0x31844 0x36844 0x36862 0xc1044 0xf8044) (l 0x62045 0x67045 0x670c5 0xdc845 0x113845 0x155845 0x1a3845 0x1fe845) (l 0x1151d9a1 0x1155f9a1 0x1156aa0f 0x115c4a93 0x86045 0xe2d52845 0x110552845 0x116da0845) (l 0xa00c5 0x5106d 0x51097 0xa00cf 0xa0117 0x6d0a3 0x740a3 0xdc0e8) (l 0x1130e8 0x1550e8 0x1a30e8 0xc1046 0xf8046 0x13a046 0x1e3046 0x63047) (l 0x68047 0xdc847 0x113847 0x155847 0x1a3847 0x1fe847 0x8ecd0847 0xafcd0847) (l 0xb5507847 0xe2549847 0x87047 0xb5d10847 0xe2d52847 0x116da0847 0x530a5 0xc90a6) (l 0x1000a6 0x1420a6 0x1900a6 0x11b180 0x15d180 0x1ab180 0x206180 0x1b61ee)) (n (l 0x1c2272 0x52099 0x68099 0x8c0d1 0xa10d1 0xa1119 0x6e0a5 0x750a5) (l 0x750dd 0xdc0ea 0x1130ea 0x1550ea 0x1a30ea 0xc0175 0xc1181 0xf81ef) (l 0x11e9b9 0x1609b9 0x1ae9b9 0x2099b9 0x16ba27 0x1b9a27 0x214a27 0x1c5aab) (l 0x220aab 0x22db47 0xcf974 0xd0974 0xd099e 0xb651d9a1 0xdd4d0a3b 0x10acd0a3b) (l 0xe34d0abf 0x6855fc43 0x685adc5d 0x107a0c 0xe3d07ad5 0xb5622a0f 0x83e2fb71 0xa4e30b89) (l 0x197b02 0xb651e9b3 0xe35609b3 0x1109e2 0x110a1e 0xb5dc7a21 0xdcd10c5f 0x152a66) (l 0x152aa2 0xe2d52c61 0x1a0b02 0x1a0b3e 0x1fbbf4 0xb5dc7a23 0xe2e30aa7 0x113a1e) (l 0x1a3b3e 0x1febf4 0x11d9a5 0x15f9a5 0xb5c9ca25 0xc9982 0xc9990 0xb651c993)) (n (l 0xe34c9abd 0x1009fe 0xe3d00ad3 0x142a82 0xd19a0 0xb651d9a3 0xb651e9b5 0xe35609b5) (l 0xb5dc7a23 0x153aa4 0xe2e30aa7 0x112a20 0xd99a0 0xdc9a0 0xdc9b2 0x110a0e) (l 0x113a0e 0x113a20 0x152a92 0x155a92 0x155aa4 0x1a3b40 0x1febf6 0xd1992) (l 0xd2992 0xd29a2 0xdc1a5 0xdc1b7 0x11e1b8 0x1601b8 0x1ae1b8 0x2091b8) (l 0x113213 0x113225 0x16b226 0x1b9226 0x214226 0x155297 0x1552a9 0x1c52aa) (l 0x2202aa 0x1a3345 0x22d346 0x1fe3fb 0xc26822 0x1c29822 0xf80184d 0x141f051) (l 0x2c1f057 0x1c1f053 0xf82c80d 0x16c1f011 0x2429824 0x10004853 0x10007859 0x1000985b) (l 0x27c040b4 0x27c5d00e 0x27c6602e 0x27c5e012 0x27c67032 0x31820824 0x1082d815 0x50508bc)))
open T8 in private def ml1 : T8 := (n (n (l 0x284100c4 0xd0508ce 0x31850826 0x2846803a 0x31851828 0x28c6803c 0x168518dc 0x8e9009a0) (l 0x68142abe 0xa15072d4 0xb5942a20 0xb6142a34 0xb6155a34 0xa4990b88 0xc85c52a4 0xe3190ab8) (l 0xe3990ace 0xa49ebc3e 0xf5da045a 0x1181ebb82 0xb6555239 0xdd5a3239 0xe355eb46 0xe3da32d3) (l 0x8e5fe42b 0xff15ec43 0xff1acc5d 0xff222ad3 0xff22fb6f 0xff230b87 0x29456055 0x64790c3) (l 0x1f8f2 0x5c608f4 0x747a0c5 0x1f8f4 0x5c608f8 0x1f8f8 0x5c608fe 0x64618fe) (l 0x1f8fe 0x6461906 0x698d083f 0x8510783f 0xa614983f 0xcd19783f 0xdcd809 0xdd080f) (l 0xdee8af 0x15d581f 0x15f88fb 0x2df9901 0x5dfa909 0x5e0f9d1 0x5e1ba55 0x5e28af1) (l 0x104c799a9 0x10a50b8f3 0x11054d8f3 0x116c79b37 0x35f9903 0x65fa90b 0x6604965 0x660f9d3)) (n (l 0x661ba57 0x6628af3 0x104c7a9ab 0x10a47aa19 0x3d620a9d 0x3d62db39 0x41408bf3 0x7486bf5) (l 0x7604967 0x760f9d5 0x761ba59 0x7628af5 0x104c7c9ad 0x3e620a9f 0x3e59dc5b 0x8dfa90f) (l 0x8e04969 0x8e0f9d7 0x8e1ba5b 0x8e28af7 0x104c7f9af 0x10a47fa1d 0x3fe20aa1 0x3fe2db3d) (l 0x1f283f 0x1fb83f 0x104cd8907 0x10a50f907 0x110551907 0xcfc83c5b 0x10ad19961 0x110d5b961) (l 0x1175a9961 0x117db49cf 0x1185c0a53 0xd062d911 0xe2e30a99 0xe3630aad 0xe3e30ac3 0xcc4b8ae) (l 0x28c288ae 0x94478ae 0xe44c8ae 0x2942b8ae 0xbc4a8b2 0x2c85084d 0x2845c04d 0x28c5c051) (l 0x1044d8b8 0xbc60095 0x3005084d 0xcc60097 0x28c60051 0xe460099 0x29460057 0xcc678f6) (l 0xe4688f6 0x208f6 0xbc668fa 0xe4688fa 0x208fa 0xbc66900 0xcc67900 0x20900)) (n (l 0xbc66908 0xcc67908 0xe468908 0xbc66912 0x104d09a8 0x6a0c9869 0x10507a16 0xaad2a0cb) (l 0x10549a9a 0x105cc3f7 0x105cf3f7 0xe99fe8cb 0xec5a099 0x2942c8b4 0x2d02189b 0x358b4) (l 0xd44b8ba 0x28c298ba 0x26c218ba 0xd461097 0x28c298c2 0xec61099 0x2942c8c2 0x2942c8cc) (l 0xec688fc 0x218fc 0xd467902 0x21902 0xd46790a 0xec6890a 0x9f043 0x10cd0956) (l 0x6e466964 0x590509a5 0x6a8219a1 0x6a8c986b 0x10d079c4 0x10d079ca 0x749138cd 0x74850a13) (l 0x86021a0f 0x10d49a48 0x10d49a4e 0xaac66a56 0xa7021a93 0xa714286b 0xd1c66af2 0xe69fe8c3) (l 0xe69fe8cd 0xea1fe8cd 0x1144d8bc 0x3101e899 0x16c528c4 0x368c4 0x16c528ce 0x22904) (l 0xf46890c 0xa0045 0x114d095e 0x598dc8cf 0x28cb31a5 0x6b0229a1 0x6b0c986d 0x751138cf)) (n (l 0x28cea213 0x86822a0f 0x11549a50 0x961558cf 0x28d2c297 0xa7822a93 0xaad640cf 0xd1c67af4) (l 0x28d7a333 0xea9fe8cf 0xea9f48a3 0xa1047 0x5a0dc8d1 0x294d2968 0x684d7047 0x759138d1) (l 0x295099d6 0x83d0e047 0x29509a30 0x969558d1 0x2954ba5a 0xa4d50047 0xaad650d1 0xd1c68af6) (l 0x29599af6 0xeb1fe8d1 0xeb1f48a5 0xdc974 0xdc9b0 0x1139e2 0x6851d9e2 0x113a1e) (l 0x6851da1e 0x113a32 0x155a66 0x155a90 0x155aa2 0xa88d0abf 0xb5507aa2 0x155ab6) (l 0xb5507ab6 0x29d4bab6 0x155acc 0x6855facc 0x1a3b3e 0x6859f35b 0x83d9f371 0xe2549b3e) (l 0x1a3b52 0x83db8b52 0xe2549b52 0x1a3b68 0x685adb68 0xe2549b68 0xe2d52b68 0xe2d53b68) (l 0x1a3b80 0x685adb80 0x83db8b80 0xdcd10b80 0x845b8b80 0xd74dab80 0xd062dbb8 0xa4dfa43f)) (n (l 0x1fec08 0x88614c08 0xa9620c08 0xd062dc08 0x1fec1e 0xd060f45b 0x1fec36 0xd062dc36) (l 0xd0e2dc36 0x1fec50 0xa9620c50 0x104e281b5 0x10a511c50 0x110553c50 0x4e507225 0x64d07239) (l 0x64d10239 0x8811d9a3 0x109a34 0x4e51a225 0x89ca4a34 0x64d492bd 0xa90c9abd 0xa9100ad3) (l 0xa915f9a3 0xa916aa11 0xb05521b5 0x14bab8 0x4e55c2a9 0xae100ad3 0xaaca4ab8 0xb555c211) (l 0x14bace 0xb389caa9 0xb38c9abd 0xaaca4ace 0xb395f9a3 0xb04daace 0xd0142b87 0xe25a0295) (l 0xa15c3b54 0xe254ab54 0xa15c3b6a 0xe254ab6a 0x64dacb82 0x805b7b82 0x525a3b82 0x68dadb82) (l 0x845b8b82 0xd74dab82 0x10529b9168281c716229096952aaa 0x2114601d5f0a071c691c5460 0x3a6026e35550841426a169814 0xb8c65b2e3cd30c1 0x1d638f2307ee20ad3 0x5b2e3e09461) (l 0x202507205c1785a5b202451b8d 0x17026b64620eb7186984c085 0x2e04c52ad54400f5c5a01 0x2e04d6c814324af4c6aaa 0x1c82305205c1086c06616809ad901228dc61b8 0x142b8d424439fe2d2360a881d38e 0x4a05c2d0135b214828a0150ae34dc814 0x72eb00b9390f8ae5601b78c20f107ad7)) (n (l 0x1f102e0640d82f0b43196c85338ae34dc0a3 0xa42d0a2326e3cd8200 0x29026b64c9b8f3605a1008a5 0x3a60fb181c4a857ae42466340 0xe5d63a671a6c8511938c26c0b40a5 0x52169ae0a214ae3d09200 0xc181b05e168632d90a71815d8a3 0x8138198c04e452aab) (l 0x81c827032b64d946057a2889c8a5 0x10170fa3a4d92bd32615cc6aaa 0x1f102e0640d82f0b43196c85371869a308a3 0x6888e4be236 0x1405c09ad9718691b9c61144295a2192 0xe9892c610ae805c536f 0x23d471101b718a 0x202e1683e9b936a6ddc54611085a02ba011d284a21226) (l 0x4010052d9 0x5dc68c40f88511c8c1 0x1c82902ee34048a35ae8e442015 0x2e04d1d8a55ae464c983d 0x1c82902e1b0198135b1181c69b8012310528a3 0x27503206c1785a11c3196c46071a698298a3 0x805017026b61c68e93646991d87d144b5d100a5 0x71a6706803c) (l 0x40a5c69b202a2889cb724423081d8a5 0x1c69a40fa3315e442 0x5c09c603428ed5e0148be9fdb8192 0x1180661e30faa15c4b68 0x8c0e34ba8cc3c61f542b68 0x2902e16809abb46e8e475ad7440851c4814 0x80a40b8138c0e3d5dabd3700246ea27028a4d04a84 0x1014817026e3d5e9b80122951381452682542b89) (l 0x18303206c178c68c0e3d5dab30a655c528a3 0x401005460 0xe9809c6171aad0d0014 0xa5d30135b1185c6ab40122955e1b8 0x1c82975805c09ad88c2e34048a5 0xcb8d0faaa0dbb8a 0x40280b85a026b6230b8d 0x1702631a30b8c14a851c7aca43c858d0014) (l 0x2902e04d6c461718294dc00944e340670a3 0x3060641785a18cb62308a50a655d0a0a3 0xb81b18d18452957428289178c1 0x138a55ac4e407b8e 0x40026340422ce3a04e154809 0x1c8178c2c84dc03c262b58d0b8e 0x2edd9ae9a45acb34d09d1 0x80200a) (l 0x204735ca80f8838089181480a51881495e38e 0x88120c7438cf0048c4114e1d1cabc 0x1a33fc08e29d0f21c6781083ead847628941b8d 0x31d092a0188b60beb8e 0x802016 0x200918004ad9146b4423192 0x2e024518a505264dba83c 0x802460012b6451b8e) (l 0xb026b64c9a0171e11852a3d 0xb7ae5cda9839 0x200918004ad9 0x80246001228c23192 0x1605c10c600123a423a1e1146491cb8d 0x2c0b8218c00256c0e908e229c6992 0x2009180048a3 0x1604c0b99350a6c91d814)) (n (l 0x59830a414542a35758e351d90e5ec7588c8d1 0x581302f18004ad827264c28a850f8119c6aaa 0x401230009 0x5c0c81b0b40bc299c55b2319c68a3 0x5b2e3451192 0x802008046288c99b27166986ea96712b4d6483d 0x2e0bd6999f35110cff8cd 0x5c17b8d33e6a1428cd) (l 0xb82f8c01f56cbac18ce35c79a850a46549346 0x3e8cc71e84969444 0x343ebac1d2a952d119 0x4012302d9 0x2f2aeb61c7823272a5852ad3 0x1605c17c600a62886323b71a295068cd 0xb08cb051d8a51a264e219a1 0xb0fab61c78a208c6e1c68a55a4331520d1) (l 0x2605d1e9b214a4381e993 0x802460144118dc38d 0x1605c17b8f576a61068cd 0x10048c0288231b8 0x802460 0xb8c22882338d6ea64c529b8 0x23082314b0489cb87 0x10045b22882338d) (l 0x3c0bc6104ee30dc07d3264646638b 0x10045b2288230a5 0x16cab921c0f0baaa2 0xea230a0171014c6db6f 0x10045b2288231b8 0xc85875118411b8c71c4e500a383723311d3882d01f4299a4 0x8c211d42b8d 0x40116c8a2) (l 0x178c2319c68c1 0x2008b642338d 0x171d2319c6009530634d407d 0x39e02e295c62c121d104c6909 0x2c200338c2b6423b8d 0x171d2092209a8718024c787d 0x160cc63b8b57e6806223a 0x8022d9) (l 0x40102338d 0x2e0be30a9a3fea45b78cd 0x17184230a571e80542ad7 0xb8c2118510a5716e3d008d1 0x17184230a214ae3d00ad7 0x3c0bc615b009c511392ae295558cc21c84857b8e 0x1184128dd326aad1ca26 0xea230853326e206db59) (l 0x100408c6e051053 0x1604c0bc615b01191dabf0a214804993402a15eb8a5 0xb8338c2b61d638c01264d429d60784392d1a0 0x2008118dc0a2 0x200831851853 0x73c0a452809882a1482815 0x981706718414bac18ce311e8a3012681c7ad7 0x2e04d6c461012294dc0a37180a467227) (l 0x4c0b8338c2b6014b8c37028c04a27 0x4010231b8 0x802046 0x8c211d42b8f 0x8020a2 0x1004 0x208c28a30b8e472690dc017 0x10461451856c38e)) (n (l 0x10468c2e3c2028543c290d005a 0x46171e7b42dad5 0x4eb1842c04421816dc59d5 0x153ac6109a16113a2124a16c6cb8b 0x208c28a30ad8 0xe0a5558d1 0x8230a28c202cdc0a5 0x80134bf85b718ae422a9e) (l 0xa09e30ad901e1019084d7165fc6e9a2476afc2d949 0x1630ad909ae2cbfa3b0b6505c601f 0x1413c615b203c0bb2109ae2cbfa3b0b65046cb8c 0x2c6109ae2c6e9a147416c8babf 0x208d1856c80b402a159084d370b54522aa 0x1611c373715100863aa0b6b451baa6 0x24234615b202c2c23809a8f4522ab1a0e30861a0 0x505202c269b9554a906e813) (l 0x2309b924a16ca4385 0x1414c615b2e380585809a6e4522aa 0x3ac8c26e55583c1688455ca26 0xb185c7058272134dca3a56ee202d8d9 0x8c2075a1a59 0x1046145185c700b 0x730b641c8a532667e20a3b 0x85104c) (l 0x208c28a308a5 0x46a0c0853 0x411826c615b26e02b85b71710417a016421f0c6840 0x14dc3730ae16d55a385e88ecd017f 0xa11a30ad96e616dc54407180740f90c4701609297e 0x14615b26e50087c0ae3302db8b 0x11856023a272805d505b7104ca211a2 0x411851461) (l 0x10461446e16c0a5 0x4118269b85b0e3c5200b326aa9c4abd 0x1356c23521c0e0bfa1e 0x4ae3c0585b5ae5fd0f237 0x14f885871a4942d8dd5aedcd1c44546eaed9f844 0x582e342d81d2185e91b97f 0xa134dc23b71a16cd097f 0x10461446e16c00b) (l 0x836053 0x230285370af02c8db7540651398c 0x208c288dc2d8 0x21cee256983e5e816c6e00b 0x4eb026c600a464d008e71d66c95538e 0x2015b2e3cd6045 0x29f15b2e3d1b1b003e5982d858 0x23028571220c6633e) (l 0x4118511b8 0x208c289552d8 0xa6e5c485b71e8d02c149 0x509a6e5553895b216dc7858 0x1181428cc2eae2441b52 0x8230a2 0xa0a54c2d746e5fc82813 0x814aaa8c203c178c671c8711b9562b86495c84c) (l 0x8232aa8c2169c72d8 0x3ac8c203cb303d130b4dc68d1 0x28eb01e3191c18f03ce25482bd 0x14232c134d184178c647011569b8d 0x14232aa3711845280f05ee396c81e 0x7171856c96633e0f5008d1 0x8232aa3711842d38e 0xf8b31ce19cb3875805148a14db8a3)))
open T8 in private def ml2 : T8 := (n (n (l 0x2ab58c7396a0ce59c014522853702e41a8a3 0x1aab39cb212c2ce1d26e01e943 0x60f9c42c439c340662ce0081686d8a4 0x6aae30b8f 0x6aae308144625f89c8a36b215c50a58 0x1aab8c216c02ad8 0x218b64519a447b0d867193 0xd55c610b6014519b8) (l 0x1aab8c216c028a3 0x4404708f5b718c 0x35571842d805 0x19668c221482975198b650e8812ae5815f0eb 0x130b23aa2cd185c405b10ab00d0a3a3484e4d138c 0x3556e38429b944ca14178b3344af95c252 0x1aab8c216cdc8a2 0x880a9426017032428864617100cc42a3d718144299b26ea8e0c98db) (l 0x155c61066214759b22428e0a4b81 0xaf8ce424e01ba45e 0x55613085461148214af8ce1d68489cb735b220569a39 0x6aae3085b 0x2ab348dcd6ca383262950fb74 0x11002d1258beb442ca56 0x355614c6d80f 0x1aab0b46e1130535b28e052380) (l 0x1aab8c204cdc22614414429ad9 0x35563a43e80f 0xd55c610086e1130a2 0x6aac5080f 0x232148f4071186ea635b7b80 0x6aae3080637089c2c0a2 0x3557184021b8 0x2b72c85a02d2c06e64e407380) (l 0x355718402226 0x64b21d23ac168041755b28e9b922544628807346 0x6aae30804 0xeb38e47a64c8c0a5 0x1aab8c26e05100e 0x3557184dc0a2 0x6aac50809 0x6aae309b8) (l 0x35571845100e 0x6aae308a2 0x1c72d914a5c8fdab8 0xd55c61 0x3274a3041344616938859 0x6aac511b8 0x6aac510a5 0x6aac5105a) (l 0x6aac51226 0x1aab 0x7160ec52ad932667c0da3b 0x7184c183b036a45ab8d1 0xe2e30a9a57210c60975 0x38c26982d2750b2e3485842 0x1c611447c4298b5016e315fad946c5ec2381b 0x118429844174e311b17b086a49f919c) (l 0x8c202dc699337028852b75 0x1c611446e0f88530882d40783c17480590ad946c5fcbdb8c 0x461074e35d62bf 0xc04847 0x7184dc00932680542b215b203c8c8a5 0xe308a23701681f38e 0x8c2e3d42843 0x8c2289c7847)) (n (l 0x38c2288dc05a 0x7184c1835036a45ab8cf 0x1c610b62916c98d0360d44299f334a45fe1a0 0x1480f840200 0x1c5c610b62901f2367186355129e00c678cd29d 0x11045204671810cd023a 0x23086c34c16c1f05971ca14c9b8d36000cd61aa 0xe308a23700f82cb8e) (l 0x7185c7a0114206d42ad7 0x71845138f14e2843d842 0x8c2289c7843 0x1c611440f9c7992 0x8c2e3d1d98d06a21507ad7 0x1184511b871e0506128557e6346c808 0x7185c7a3b50a0241a2d7 0x461548b04d205b0b0a785d10c3428491c38e) (l 0x38c2288dc03e 0x62882d83f50a645c7192 0x1c610b62905fbb8524a79c619e31a8d807042 0x7184511b8 0x7184510a5 0xd86e5c6ad5440050fd808 0xe308a2 0x38c2054212672327edb783d) (l 0x71841d81b522dd4b903c 0xe30b8e14a0d40a83b084a0d48abf32667d1d1a0 0x15130b4d5f1a0 0xe309b871c2940403502a08407042 0x71849fa0e46e01019a9d 0x38b8c22940a82908664c87abf 0x1c610128e15e821 0xe3080919ee34d8021) (l 0x1c61370e385283e0125fc0701b 0x38c2e385283e0126a8bf843 0x1c61370e382d03e 0x51a0c0100851b8c2 0xe309b871c16804192 0x2988c2e381f9a0490118c902e168a0cffa38 0xe309a671c2941f9b0012180bf992 0x38c26e1c705a) (l 0x71856a85b0106481f042 0x1c610b64fd073865448dc36015 0xdc705b07c10dc323814ab4d5e821 0x6e382d80807c10dc329e47029569abd 0x718560b8e0b6020c903e 0x628dc705b0106490601b 0x1c61370e3804192 0x718560b8e0b664c1f1b035816542b8d) (l 0x38c26e1c7008 0xe309b871c0f80d8a5 0x38c26e1c7192 0xe30ac171c16cc983e36016542b8d 0x7184dc38e 0x603c68a27 0x602467a27 0x1c61370648508c2012869073fc) (l 0xe309b807c64861009 0x38c2e3cc904333c1b00a846 0x6b48c9239086e196a2185742d42db8c 0x8c2e3c52043 0x38c26e01f192 0xe309b832606dd402114a05533ad7 0x38c26e01f008 0x60248ca27)) (n (l 0x7184dc03e 0x38c26e004042 0x7184dc008 0xe309b8 0xe30809 0x66e45080f 0x11860942b0468e852b8f 0x1c61) (l 0xe3d6933a41c2845a285 0x119c783f4280d05a1ff6e310cc4a39 0x180971e6485fb46340869070c270eaf0c7a83 0x6025c78a1168711c3043 0x602452b8f14233d53386 0x180971e0f85a387184b64d6045 0x19b8012295c7992 0x19b8012295c783f) (l 0x28533ee351d845 0x19b8012295c7b86 0x184685699d5c83f 0xc04ad170e2d02c045 0x66e0048a5 0x602452192 0x3370025c7845 0x382660c2905b3264316c03f) (l 0x1a671eb650083f 0x66e004b8f 0xcdc009 0x8472d19fe34043086822b8d 0x602053b8f4722941f845 0x84722fd0c33441caf1c38290860381705a 0xc0419271eb605283f 0xc0419271eb6052845) (l 0xc0f85a27e434428f4 0x307c285a380f 0xcdc19271eb6052b8d 0xe3d6b84305204c68a0f 0x6110ffa1408703c288a3 0x528443ff0a42185b 0x10e3cc182106aaed1b8c23a431d490a3 0xc0419271e2916b83f) (l 0x1c7ad842457c67444 0x3370649c7ad8 0xcd323835516d1d3870861b00a846 0x19b871eb662da3a88ae1c2185a 0x6999a38708467cc883f 0x1a435428d1d44570e590cf815468cf9fa3384642084c00e 0x66e0c938f 0x168a920d83d828004) (l 0x2d15241680a812 0x19b8324d182185a 0x14a0b82db383d8e1c0309a 0x19b8324d182183f 0x18085a22945ab465240b8d605b07c645c3845 0xcdc192 0x19b8086169c783f 0x23d086e3d00ad9) (l 0x337010c2d38f 0x66e02185a 0x66e021813 0x66e021b8f 0x66e021a84 0xcdc043 0xd3191084e1ccf83f 0xcdc01514a4651d83d)) (n (l 0x4133262954202907c6b809805 0x19aa2068ec689a1 0x664cd51034760f0670a3 0x3370295c699f8b640c671a0 0x19b802ae3c52a84 0xcdc28533ee34d51ae1fa8ec1e0a3 0x609da38d1 0xcdc38f50a11d1c237) (l 0xd20083263086228508ee351b2d8 0x3370055c78a5 0x66e02d38f08cb61c69a0 0xcdc38d2141651b97f 0x337016809ad871a6842ca36 0x66e02d38f 0xcdc05a 0xea1c3a278be365a3285) (l 0x19b871ae3d6c1a0 0x19b871a4291c8a1 0x19b871ae3d6c346 0xa471eb64d0346 0x3370e3d6c9a0 0x66e1c6b8f 0x66e1c69a0 0x19b8) (l 0xc50809 0x603850ad8 0xdc7ad93f620c4f964 0x302a2ecce964 0x6e3c070a1 0xc979640b26dd1a809 0x1b8f2c81651a034 0x6e3c07084) (l 0x64e54292f10a5902cad8 0xdc780e 0xdc78a5 0x1b8f 0xc070a5 0x6164b2009 0x3 0x4) (l 0x399 0x6 0x8 0x39b 0x7f81150404271f0a91a461 0x1c2d44bbfc334d182288d3248694d216428594b3b8f 0xf8b4671c6415d460 0x104c070a5) (l 0x2916c23367411541a34 0x6e00701b71eb61198b5 0x148e3e30845 0xa371ea6100c6103e08542ad7 0x72aa71207c0ba2719917c2aab5 0x41b8f19884969444 0x20c518a405ee3d6c9ac35069886a12 0x370038b238f) (l 0xaad07a1f424dcd7a0cf 0x370038b22d8 0x20980e085104c8c605a6b2dc4845 0x6e007164 0x37003955461 0x68486a3b 0xdc00e 0x3f2525185c31921462f0c88a0)) (n (l 0x6e0178197f8fd90e21443cfd10746147605c621d43248e451b8f 0x370aa81796419a29630ad8 0x84ff1f91a0525185c723808a9405e192 0x427f8a814f3f23411856cb8e08a11cc98a3 0x1b88820bc66c6171c8e00b8c431e11c1d192 0x2a0340e38620c741864cff8a3 0x6e15502f2c833452c61 0xcf1f920e14f18119a3b33c64d1c38d5060a05e0a3) (l 0x370591a32a0358fc10d21c428cf1a033e674fc9070a58c0115482d8 0x1b805e10866c6008ab650038f 0x3707c47d8587121154823840028568846 0x3700bc210cd53c1623038908ab651c192 0x3700bc210cd8c01156cb8f 0x18367cfd1071a0712310290400b4b61c7ad20ac31850abb 0x1d60bd0a0444723195e190 0x6e01798368c8510f33e7e8838d04607121102d2d80ac8e423200) (l 0xd32a267c16969ad1322261c389b 0x3700bcf88cd540a894d0a58c0e24222d94705fcbe846 0xd202f35ccf1f91a002e11dc399f 0xd202f3e2d18d733c7e4682300171881496ca3808ea415d192 0x690179f168c6b99e3407e468230017188b6423b8f 0x7aaa084a79f92921491843638c5b28d826845 0xf554109fe2a4540a894f220350fc9fa20e340a4852461 0x3cb222668ca910d214678d019f33a41c292302d8) (l 0x1b85540bcb20cd 0x199185c7845 0x5289cd0013 0xdc2aa05e59230ad8 0x6e15502f8c2b6452846 0x10a30b8e470649fe0114a05785e045 0xdc2aa05e59230992 0x6e15502f8c2b643e04650a134c6840) (l 0x1b85540bcb2461 0xdc2aa3063323038f08c6491c845 0xa60c18cc712b61c78c60a41102d05657658850ad7 0xa5a38d1 0x1b8554331c4b8f08c0740f82114aaed1b8a001a1de08ad7 0x1b8554590664605b0118c938c 0x8f6159a9 0x7db49d5) (l 0x5940dc09 0x8604967 0xd4c10967 0x50c098bd 0x9c81914a09d55c60 0x230a2 0x51851 0x6cc1a917) (l 0xd4d9917 0x7c86a1f 0x7c86aa3 0x7c86b3f 0x8486b3f 0x8486900 0x6980995f 0x3ac09885) (l 0x1001e815 0xf80983d 0x3502e 0xb201a 0x3001a 0xe500e 0x4100e 0x2c00e)) (n (l 0x8c028c10b8e7146915f0a0 0x8cc10967 0xcfe2d909 0x3a46007d 0x104cd7901 0x110480aa1 0x116c80b3d 0xe2c7da9f) (l 0x7d8f2 0x104c7d9ad 0xcce71df 0xcc83117 0x58019971 0xf8c5 0xfba7 0xa600fa59) (l 0x6980f967 0x7dbb2f5 0x7d9a2f5 0x7d0a1d5 0x7d669d5 0xadc0f967 0x5004c 0x9004c) (l 0xbd04c 0xf404c 0x26049 0xab00fa59 0x7c8f2 0xe816 0x139146e2a30021 0xb5e22a17) (l 0xc98171468ecd9035 0xa5558d1 0x28d00ad9468e3c1a916 0xa40990f 0x7401a9df 0x5881a971 0xcd009aed 0xa6009a51) (l 0x850099cd 0x9f0ae 0xc4076 0x97076 0x8100e 0x29822 0x3742a8ae 0x11913813) (l 0x6e1554603248e40e81f71a89c090a1 0x6623b3267501a0a1 0x23d198b6422b8f 0xdc4413e2332303895b28e023045 0x6e066460712b64148a303e8004f9a871e208c6b46 0xd3441199181c499118c0740f8a10b4b4d6890d 0x1eaa9c48c602e2844f85a5a24397a012 0x1b8554332302d905228dd60c603a07c10992) (l 0x6e0f88cc8c0e256c8291465a00f8583268d84138f 0x23d198b6423b8f 0x370aa817964 0x370aa817ad8 0x1b85540bc230cd 0x370aa817846 0x6e15502f 0x782e)) (n (l 0x3711846eb8f 0x1b88c2b605ea27 0x6e230ad8 0x371184c91a0 0x6e230992 0x1b8 0x23d 0x2c1) (l 0x35d 0x413 0x1a0 0x1b2 0x3f 0x41 0x43 0x45) (l 0x47 0x174 0x53 0x16 0x18 0x1c 0x1e 0x20) (l 0x22 0x26 0x28 0xa2 0x10d 0xc1 0xc3 0x3ab) (l 0xc5 0xa6 0xda 0xe8 0xcd 0x1185c59a414220899885 0x1520a15a603c42012 0x13) (l 0x3c 0x15 0xd1 0x1184c92aa 0x1184c900e 0x1184c92d8 0x1184c9085 0xf474800a11333f6afc9c346) (l 0x230992 0x1184072aa 0x1184072d8 0x23080e 0x11d2d8 0x230aaa 0x230ad8 0x118450885) (l 0x1184528a1 0x461 0x38c 0x2bf 0x14a7b48c167 0x2f4928822cc0d5c7885 0x508a5 0x50967)) (n (l 0xa1 0x4c 0x52967 0x52ad8 0x295c7885 0xa5 0x167 0xcf) (l 0x149 0x1a5 0x388 0x2d8 0x38f 0x2ca 0x2d6 0x201) (l 0xf 0x1ca 0 0 0 0 0 0) z z z z z))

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

open T8 in private def ad0 : T8 := (n (n (l 0xbfa96d130c98e50bc401828bf20ab321fb4020820bea0a01722c119848100930460dc0c0036cbb5930ec0a5844ba4203c860020800f92510a05ea59401c905803008c2e500004171848100202c201c17a9694b2a082f8a08020473c2e458002933b25589610605ed048721dd2119dca9212ba5e907c2e1080348c1101212607c 0xd4148cbb1046ca0207d230440c4d61359065d418a920e425c52baee94b087a011b50b605064ec8bd2087cc6dc66201262861f2cac460dc0c12602400fbab1b56036c2cd8609ce0e41036102e1a9050409bba1808bf5dc0701342f93943b820126746181cc07ced85ea728770b85230440480f8e37880498181804001ca21c580 0x48118850ec64c9286c080564105e14b34944cf70ab0c130211979a54278150415a500648be5580ee080bcfa30f81807a486c605ae0ad2849cab8062ae018279da0c24bea3350c461381b81809e21c30964c03000052fb45c7198801b8183bc4209db96b0020776a5b44e002010c152f231f7230440249ac2219ed85da3cfbc0 0x341025b44e08261a0082209ac93db0a25da3cfbc0d434f74108e44862a483901e8a16c0a0c810f8cbb30576c2c9e7de09acd6204e32ea7203d142d81419021f01f6bea5afe5e4210c20fc20eddea106e106619f6390b36036dce6d58e410126030464ed53323604ec66dc26123b2041e7823350c463980f8370305582000810a 0x11efd190e214c3d2f39301224363001f988a4e1004282203448726553229295a0800644278365bd65f2e8dc6784b93931a97d0a5c57ed021cb04f080020429df2279299d8438612c99252b410018855b8ce29928850801e65206a8425a624e832a1640d1190e3d24363001f8500b91600909316bfb4bec9de05ac05798577883 0xf3199c2805c8b05a5a4cec9e1290d8c0b5ad7fe0a10e6f01086f5b5c25cc683841b24315c03744e070086b6543192958d40d14c6120c87cb04f0421b208086043380613c0a929e866125465c270382674860431842f842d83453321919509e3a00a929ac4430010c559302ae2f702b62000971a83202a56c10ae2c8aebe5c110 0xf091798a3e1b20dd07086400ccb821dc35043091799889c5fcb0b110c00427038162218008f9a20d4f2c144cb822022122f3321c394501100c8cb81b208035043bce4c04831138be3d040486c605ac03f939da0375960cadc25f8687a4c68395da2ba77cac04024a0c5c5f00a1c00c06564c99581d208609e0bcb0156643cc0a 0x5e87a4ac9ad164ee1e2a0b3e334b935286b9a54e709848200b31530f8230b006010fe7399612c0f4830ea0320748c85de00bd96459127080020428120461000e1494001c96200460646400b18e192aac1c64e6609753048c8463af11087b5c5cd085ad7d5c56bd21c95e007dd58ae08603744e070144cb82212a5603b82022f) (l 0xc444044026d26e536a9a9435c26120801381b81803b4b31c8196a7354c3e08c6010e40cd13c008f43095b3c9419072198b3231c5fd00018b0b8870422006e0607581226d50d665a9cc8032428b598a987c118390c439ce0b648652449e420ab75800040020748152b61881c9cd7e3a2f12bbec1a00c1854b5c972bc652ca9b1 0x720049b90683394b03017969b30336f188b0c5487e2a04f700f94d2a130c028f8d4958593b8650575e71406ec440042408054fca41f16256c488e433517e80cd8066e4d9ce09644903b82007a4d6bb807a90e1242e06c914018147c6e20af19f4697213090180802cc54c3e08c0f14de8723089ce08830060618347823350c46 0x412b40cf55b0a40e4e6bee939a4cc000d4717c2306152c32780404e6971d64e4a6a50d7098480c0b12b8286232336501f0c40e47388a35333979ca5a1900d1e428cc2ac303ac588ca03e088091e6a7381ca4b03d0023e7060c419a87218c738221da99e4f3107a8ee466203a36501f12e426120304183c0c2a33156ccd0190 0x8b03d046d1c81a084458c831483159503a4012722015c71a9941d40644c0512c8b10839c501bb110121530f8193cf4c226254b8638ea1c801cf9b130285cec8262c0185d83519a86230da31083219898759918e00018b0b8871322006e060758120cb539900598a987c1181d20bd6546191003414eaa744890b941fa1e81a002 0x14200f96311a2844d9c676c930849582784212112e97d055b8afeaa9dd1559641126641de09864cf01922a3951d44b8832055843fea20d12fc866d960321e614e10a0223c1729815e693210746373b2192aac2d7fe9a1053a5430c10f0e78233100230302a61f213090c5a689600c0990327a4a0e7a28404c4a638ea032260cd 0xcccbdb900b773ca1c0e6210059eb110c0041a8f9a20635155b200c896232c020d4ca9941d47ac8320748c85de00bdbe6591721678646408b2581fff3cacb82212c1345c864640222af8a0fc5597cbc05603b9d1b8cf79c20325558321cc4496214064750c8222cb3b449cef8c936816786464021a970ae797cbc056060a1c68a 0xb28020e44b019a278a96167806063d84229c99950e409c0e020d70114658b04100883ca060c2259239028b548502c0b5fa86e606e4980c14e4a6d50d665a9cc027639100589eba758971663280bb6e1a58038b10454860022b58646410725e089f784ce0ea142c321909901a499617de1024c764325558d0dc5f3684e06e65cb 0xed1381c098216064f397880d12c3cb4351b30c88811d1a6832580f710888464ea0d04193db4631301c4b22fc851ff11382591240ee38ce182321eb8304440a443e21921b40ed1458c6d239c90ea032260389645f91600c1190e1416bf50dcc0dcf29196a69539fb482cff4d08299041003c4012600e41150809ce040115663d7) (l 0x6689e01fb54ca87204e07008bb08b7204447bcbe1417ecf271321d92264a2c021416bf100e606e4981166f817be9264faa7c4b5739a5c84c303ac090b1194100598b179d1530f823152e7b422bdef23cf7058fba96aef3598b179d1530f8230b00601a8013c60053019ea7a44c09a01c0c896232c020681210266001db08f880 0x4f896ae103280f897162f3a4261827f4121c22209241f10c90da0768a2c021406e322a7d4b57081662a61f04625c58bce9098480c0093c01d20bd7ca892080a249c0945c671a93f2b09f22117ef8d5d59dcc90e2bcb875019130224b20806452d5c20598a987c11897162f3a426120832c0140f00dc0c01018f4010727c4bb60 0xeaf101a27042321a8d98252e426643d7008884f046620143730370304faa7c4b5708162328200b31530f8233da4eb162f3a04834d06411ae11108e8ee580100c8a5ab840234ccc18e497162f3a06084c2408cf5008465be84231d070c808c37cebe65f1abab20888f6d18c34141c591240ee38ceea0322604c9643c020153645 0x6e498351004f5c046f892236d3d2fa54840e2582ed260105004b07baaf30437f025ab498401662a6b5f864831196096392c4758971942c5904f04662033a2862303e06084c2409287a4066222172c90a2d82e9598a987c11897213090a97060b01a88281e01b8180020681211066001dbf10490ed1381c01913042c960220021 0x22047784758d541710e2064204edc6711ce3551e5c576486d0a2c7319110f900ba59213828b649240270a037031dd08acae12c30dda59e0fb108e35069267d6811dc20598a987c118972824098ce130901807213c7396d740a9cd0d4009e30cf44c09a0184b0983ea420a6410400f10049803904542027380181827038112e60 0x700488050dcc0dc0c77f7254e84565623dd096186ed2cf07d8a835f6a499f5a11823cc08ee103280f8972130c0eb2824198cc2404063d0041c9f12ed819a27807edf32a09c0e061556c3310e40c99a0c052c0ce40104456c1c9e403219a8bf459623a3b829b00e338681190d46cc0cd990ed1048807301f06e06093012152e32 0x3b981b9260027ae140a38890b4f4be95490389613008285258031dd08acac483868dde741a3512d7e1920c465805d6328fb542589037dca82408ecccd861b10813b54d43498200240600f823233b4b3c0010340908d5423fc71571e6001db3c9381c0982160643557dea5808811f63551dc1888c9c670f50681a8d98e4c8700d 0x2048dbcc0103b944a3d0c9a649510bf25313f15e5048b8b450ea2f7cf0ec07a16c12262d1f822cfd35b125741d0ca42d6a16038d72e3af3c3b0a054e686a004f1867a2604d00c2584c1f521053208200788024c01c822a10139c00c0c1381c01fa1e81a00230572b40cf55b0a40e426bee942a4cc000d4717c487844324d4464) (l 0x1cdc028e196d7ac49d8485b5a643477f9a343667edc5f5b0215a8500261063acb2c7a76721e787605925613caf069b18a4c0867c021313cc7949901963a069dccca3532aa8c5e9194411f38676c49b84998cdd8e8125e125612d09271b0af2fb3cf0ec2cacd7545a860262f40248d323ce51284b45a26251484a4247c6b21d13 0x254dff2f31fea3536043fc47704a78b633084a5833dff684b431059e50747f4bf95333d4066875452128e60b8bddc671bb636ecd3d85db1b37fc2140c925c13504a19d314e7c0882521d06e236d1b4a9053406bd825b1cd1e80832e86224fd622641b2bf7427afd97eaa8e4cb27f7dc671391a5b1352dc2985b06adb87fa21e 0x9fd7bcb12ce04b3284d45329045b0db43563a04b1a66027b18b0d367fba0de01370e339adb19f66aec2edc35ff084afbff4b826a095b3a629cf8113cc01065d0c6641b284f5fb2a3932caf2e660e864d1b6a8854824593406bd89570e5fd7719c4e426a5b8530b60d5b70cdc0f0e08ec32b8287545274c239f0224cc1d01999 0x1ba872132430ca64049649584f2bc1a6c60230b9270841046752e81494625c9a12c858cecc33a0ceae42d342d4130e2c071ae582cfe9067b2d9df3d614c5b8a1e80671794a250a084c1814d897f0a0b1025ec2520cd5f7000e369268a450dfb14c00184bb84b9872c62d9b41108827a12d334996425bd44212d60bd3348d7d9b 0xdf5360b4025b368011a9302041003e5d0006c7b036094131613d526800b80098626c2665000f09484f43a19a4d81d80a0df45a2623328005a924240de4386c1a688b100b032c747b43814ccf50c566e16a0059a4d81d80a0df45a2623328005a924240de4386c1a688b101963a3da4cc62b370b50162e4640e18f0ebd7ec1d8 0xa87e7a67d52a9c3b28b92c80342d000bc264cce0d8db25890eccff7375264262646795905a8580e35cb321cdb790c1978eb2c92b09e57834d8c1c7d8002b3b008c4305871238116cef85316e286503365288013a7f4282d1029ac0c8249c148263cb92c809885250c2641c28514095c008063a1066f70fdc094ecf3e044868ec 0x3d982bb90c08db8be793c000adec33c3b02c92b09e57834d8c046c93957bc6711c88186881411680537d18a0b11ed04a419e8000ad4280d02109660e3409133e13360d76112d059fa66cee70003350743290b4d0b50b01c6d9ae5990f9b048034141623da09972d4b1941e80669373de1b28de42a2058240e05df16a0341eb0c 0xc598604914d090458014c0d272004f06dba0dd35c025000d97232070c78700961376a5d1b5b5eb2cb3754e050832f9f022003b328a96426dd6504d984d78b64f0802396e1ca84d58b409a70043003f010d8c01d801b84b4268d320b26d26690900d366df94c3994a5914e316513705033618502bd738142e33a64098287b3c8e) (l 0x80cb1d1ed266204dc6f58f5ae400c6640e18f0e0cb9ce97adc671394d4140b70a606fb64952299ae9941c6d7008874d2228037db2499ae6a53297009c8443a6251520b2784c80787669671a149a346005b00571661812516005f32a84e38820e05354c2120270c014c0d272004f09bf06db74d701a59a4d8685268d18016c015 0x4395a1fd21b83a15073a1a5444082e1c2dc148d220e76873dc09cf7a805001bc7523a52d0e9a003583336de9c59b19a4d8068019c042d2346be05a0d10391d81963a3da4cc1eb409b8b194da3a1507650ca7b8e8b0514d2438141a24272c19d1896e1b6ecd26c03400ce021691a35f02d00e476028218871a240d0335b86dbe8 0x34ca9d47c055479638ece94cd6833fa4011613932a84f980438f61e58a286ac041bdc007f1d68360945b88efe6c13de4d0097a3003d84f58b30c093f104809e70349c8278cb807ac02fac6536803b99543113be13b60eb6e9832e396cdacf81121a00736906684426c7c02d0d1e8813aeb48274c04297459b40d1a43861964e1 0x388507a92400bc0c0480a08b42e6026d898a0b0097009326c120cf01a0e9e663da605ad4b18742a0f403349b9ef0d946f215110c120702ef8b501a0f59386893b410d9019bd6e2866dbf6721832e73a61133c9630088626215568c140e3e0023d4f2ffd34ebe369953aad42688bdc501afac4ff84fd8881e58a6722e013eea79 0x8ca8335e942d802dc500a60f40166144e14460602405054a22d0b9809b0a1f626024c240886e6762014ea81175a702d039ed360a1b0a170d9e02bd3d19e766196c74f0156011e5a819d07a000538ec550aa81114a7d4f06957c81489a1c4f10911020b870b70051bb30ef66dbcec145434148027c8702816c142622bc72dc45d 0xaa555320e3628ac030cb624aea546e3634d019804e351b30089a94310c7a1b6e2401a0a0b1002fc02ec6e2c6507f319a4f816154885750f0860906a51b8d280d07aca46a00e154688469ca896985d0e1d942a0d425c9a105652d63379ba962130e640d3420d4120643a86219659b6f21832f1d7d9fb07605925613caf069b180 0xa4f816154885750f0860906a56943700d07adda1081c0ba2180709a84b93420ac866f50ce646dbf66b1832e2020888721fb0cf0ec0b24ac2795e0d3630118a3f00c735aad43401d362ca2a149a2d828ec72a161552aa84d62146ea99268053615753a880282c435684c5380dc16745aa0fe60a334306a9598b587d2700a2f522 0x4d52ab1556b521dc8dc401fc2d298becd34066380d07fa10e012d4ad2803ac6e00638dcdb5aad40a5334e875d9bc460293c039cd52860038c380c2cc207bb33dc4d4a19cc87a1b6f116037d4ba149601b6148eb48290ccf2aa58980d700d300cf0b28ed42401a1a2e8101960681e6cdbdbf4e660763568facdc58c3a1507f319) (l 0x7834d8c047294e9d566c2940293d4326bf0477ae8e031c0162af511313f2957268135eb5235c8c32d0380e7401045551a1c04e19435c8dc4e18a5f2e401e6b202b2a0fb3230d11760b8852daab42da070243542685cd9e554806b8067b133b5090220034d56a00b4e8077aa75c19a2e02ac6e283f98442ad4d6a14ae4606f057 0x88385c019120d227a56481a0f59e0b4a706d42acd0859a59c8901601c4062411c56481a1e0b4a350a9848d15aeb143805379536b959414d65c8299d6405654199ef3f04400f707a8531a700a598068ac154699f4ca174387650464b90079b42590159034120d99e0321c50f50c15d9b6f21832e312c964cf12b09e7b0761d9d 0x5d030021e3950a8307fb0216020e02061df66eee4af545648fa0a65a018340853facc00ff104132f0e05380ee7a81e029eca99e4ba301ee449c5d5aa0fa7d43c516804804f280cc70d76e33b45f758906cd72c76dc75990ebd6287a87218f436dc481da853b8cc0a7335684c07dbd5003ec02edd975a20cec6680f98cd2ce448 0x1c0aebca0ba840d8aab0aa70aa30a9f1f58a9b1453204c152eabd5988985b27a0d58ba8e542a4c782020637b7257f61b142601c0f5b3cea8a7d26815d59c023efa8aa3d6ca7000b7011b3358a8f594022e2d9e82700f0022674d53861d1a24e78afa83cef540f1b0705d23cd36080271516331d70765805af55aa3b90a8716c6 0x489998026e6c5013335684c07dbd51216262025ead106659e80f982f2b380967a212044313add366907f890119e8b801c0bab4a7067826c903802566ab860096c0938707e66103dd99ee196902408855a855d8091878d9bfb6c90ab723c2d1a90559bf36bd186380d07a35006b0aaf0baa9c4d57e42501ce9c67131f61b15ab1 0x859585938591858f87bd80fb3a76746ce7d8b1b1cdb5eb162e1626161e63072ec5858e4d865b160e160615fe15f615eeaf071ec5798577b367662bad52aa19011b5169d81c5b15ce15c615be38762b6c2b5c2b4c2b3c706c5658563856192c33aab9441016d80c148e19c49720188302afcda20286ae1224027e02764b1f60ed 0x16ee16e616de16d660576c16cef617c2841d883b1b979de6200240600f8232333cf62d8c2d7c2d6c2d5c2d4c7834259015958c0c89600a3a0c0b4f0b4b0b470b4353687277cb2a0b3f7cc87a4acfd106bb1d761b6cf2d9e3b84c09daa7656786c6ed8edb3bf7696776cedd8fdb1f76766cebd9d5b16761f363e6c59b85998597 0x30bff109b21371d71d641ec83d905b20b605ec5fd85fb85f983bd8bef0beb0be70be30bdf0bdb0bd70bd30bcf285a85a85c8721c862f2c2f1c2f0ca96a971971971962efc40ec80d9edb3d767a6c5dd85db87fd8ffb1766175e1756174e1746173e1736172e1726dabdabdab05760aec5c785c585c385c1842d80db16fe16f6) (l 0x64cf228b28b1886187eaa91fdb3f767e6c61d861b8fbd90db21b6d7a0e761cec619a18025b04b626a5b87d6c0999a7546a5c1d9630bc02bc6e0077aa74b537af7af7ae9454fa4d0039cd522d0022c272d01f30f9d90bb2176226c44d889b10f621ec43d9f1b033617ec615861386118f7d8c1f0c1b0c170c130c0f0c0b0c070c 0x329c328c327c73a611009f0c9b00fb080a93422a0e149c192e9890c930c8f0c8b014b0c877a889e0c830c7f0c7b0c770c730c6f7b01219e0635bc15e023250c670c630c5f0c5b0c57201b0536156157d1f46a1a86b96b96b961e6c38dc85c85c85b35b35b35d0741d061bec6298ffd8c4f0c4b00a30c4707bb21f601cc1d6ce 0x359c358c357c356c355c354c353c352c351c350c34fc34ec34dc34cc6caa917ee86978695bbd4349d3921a461a3e1a361a2e1a261a1e1a16758cfa650341c010c6f215d5941a0619fe19f619ee19e619de19d619ce19c619be19b619ae19a6199e1996198e1986197e1976ab130a196e3b9f4219661190caf0cab0881a93fa2c 0x1c4e1c461c3e5e90e1b0e17068bbf5963c24384c383c382c381c380c1d21bfefd50dfb0df731c86f99620768800def0deb2e400c61bce1bc61bbe840376c375c9306e986e786e580a7a701ba86e386e186df86dd86db86d986d786d586d386d186cf86cd86cb803786c986c786c586c386c186bf86bd86bbbd7435cc35bc35ac 0xef300eb012f00771d08777877587738771876f876d876b87698767876587638761875f875d875b87598757875587538751874f874d874b87498747bd643a2c3a1ce425c5620741873fbc45eaa1cf69ad0e771642ed0e730e6f0e6b0e670e630e5f0e5b0e570e530e4f4bc872587238721871fbbb4bea1c761c6e1c661c5e1c56 0xe1ef61eee024e3b50137002300db34687b9802587b787b587b390e1381ec600f666d67c1ebe1c0038c3d6c3d5c3d4c3d3c001c3d2c3d1c3d0d4721e7e1e761e6e001e1e666590f2f0f2b0f270f23340bf94042c2821e3e1e361e2e1e26a997e48787a994007c3c2c041c3c1c782d503c0d3304a5ea3be0eff0efb0ef7098b4a0 0xd740a470eca0d45c9a119d4052deb093321fa32d059879b01965b921b8ce71aa24ab02c5ea19c28a6dbcdead9ac4aa0cbc9eb042ceab2d284678aae0a0182aa2aad19594077f707cf8101aea6e50115740a5815357686155d26d5508a7a28c0a945b602fa9b0a028f9b0f970f930f8f540809187c59ad43e1d4ea1f06010e1ef 0xc0a29af900170c485e054a1963a00b580f5a995575719ebd4050f651eb150792c1cb0dace8b03a838a94a810a059c0b28653d50cc05f64128fa7422b552978bc1a66e1986a080e156750ecb05a9eca643a140d82513c0a49897a802c6a1941e014f554a1700050ea3e8c016057d5caa216754051d5e202b602ae107eb04cfa4c) (l 0x59d1607507152954a94f743ebc150f25f394aa0194b2afd3288c353897ac2d8aba94ca514fe50ea001740177186a99c3eb5fa1d5603581147d58f64792af402e60a805033eb09394cc870006528a86ba9c15d00a88bd62d5107ce3558143353951d59bd61458914db7719ea1518900132f03f1391d394aa6a11228016f01010a 0xcaf2c58a7b07db983ae9064f8524e6f58454c872277716a728940d82a02275a8514097028638d5944b02a141f66fcd095f122a3bfe70f754981002fe3e140a984317b854a31299005ad50a820ab02fa0fb861a8ca293e1401b84b47c2a8559a4daafb917bff6888d8113017b02716af85ca5906aaa3814c2b150792d4cbe9157 0xc4283f109ad829da138a7229ae87e788279cd45401574ecadba189542b4ca8a6b02824f82c4adb20316b010fcb00eb4008ad81871f0a721f0ac1cdeab2aad0eaa38040a556b8562a0f25089e9274581d41c54a556450415fa8114f2502831aae91f0ac1814a000de700b380c182202c2800f0fe014a3f1c0807e187df86343ee 0x2466c8bd8469b5010685955258cd56752cc0978a15d200c14871239d47958254f650a8016056cbe01e1f4bf8210549d41651489e2b05f728c50499c3e940c7a53462c5eed1239d51659cd443b8d54708c2cb19ab5c95252cc097065d2159e5629500c7ed87eb87e980b530175838630aaed1f6a32a39946450a29858a404d53 0x58fef1c0a33a9a966b51ad4c400737ac6eb1aaad0a19808a0c1380feb0cc93e23caa12ad4b682d2010089141780bc18908bba9d4e057a92f508955d54c14d81e8a000165748500521cea3f9c3cac12a7b2ba00a80500058b0be0fa40c00351fc63e50fdf01931f8a4509358d51b7aed1f8b612c0e9d59e08d2c5eff812755914 0xcace6b1caa24a5c08038fe4290fd5f228657b1678534d585c8b72b120f0f350081cb61a3f10e0b81ce6ab7a90034b4034e03461ffe195c7157d153951389aa8ffb028ab02a95cd43b55d3fc87329944b548dd9f680603c04d6822e83c15c2d31b84ef006290a3fdca5674a80c1fe6033e448066c065c000a2ee0c4505b674ae2 0x52eb1a5101f01b301af03aa092eb480826d07f419d3825ab462d0cabeac64af92cfca69c7ca4508fd901b1d8aa14f904162c1741a1007f012ab432a6eab72c32a33f9eea71cc70e2d06ab8a80271eab62ab08405c06acd96404c80103db21f60ab11100f205b33d40c1d8a7aa900b08db23b67528cea7459d95d851d54c40073 0x54e553d4db7a1d519594dc5f58c0d7ac0440bc0ced382f6b6d0ff5fa2c747c24415bd4de2a1040ac6d2b76ac740c6c8139b747fa4b944f720463ab5b944e084add2b1904aa142921b0291fa932a2a10a55c9433a3161f50d154255f953221ae5885425403143d1a599d403f88168d57cd67f534dcb59c9423b1d6a152e02f118)) (n (l 0x258e81787e2780ef3f2312a28f90375b5db8fd9ad00a2268c587d434550557c55f54f62e80814295361652b25344362463c5aed400052b5a2832f6429d840cc0b6c523866dafb80180a04a1aff0d3821413956e51f680af82a014a552f036d4624b92a781d00701e7e43f914a812fe56df2d8ce391d43359953558b163d5541 0x8d6652cd355a1d550536dd00510c1acbac0dfb5c01b736c8f8038eb12ad5e836d05d9053104f2a5ebc283aa412d39072e435208e74fc2410d0a3fa56b56084453557b54d8dfab310d49a35ed6cb5e1a4c81f8182bca0406b5fc00dd97b5c8c5ee19606dc2cb903b0e809d6be55c95c67d18bdaaf0adfa1a968c5ed5785165e6c 0xd62c536de8759e55c5f061ef1bb4d1ff04055a420b614926cf085ca81028272c65816b92c3ea1a2a84abf29140555725060802875577540557252356b059aa760358dcace5b10a06715e5713ecd4352338b92fbc405412d00446a830fe94206d4031895147d725875678372b8317b8d898a5b701500a202aa9fc0415c0f00973 0xd80d6cc23e2bb556d40e59c336d6c94e0234a9aaa729c48359a28504a6902e08ca81c71fc81e1b88fd4dca9d1c1d60419d6f140040a2b00e18d4520c670e37523561c519ff3252c96f536d66540713c4c8a295077c79526549a520be19d584ac9609ec1e1fc0307fb806e33a6ab23aa54b17b9e4fb54bd57855ed4335994b399 0xdcc1bdb86883b8839ab955ed6d064782b7aa84ae3385cab128a48fc0deb5c0ac5ad57842828fa4225b07092049bf41962f08379c1422ec1bdd72a1aad702b17b56312deaa12932ae338f2abea8a3e3dac5ef132c66b3f2d18b0fa868aa0aaf8a3e2f75b8d200000a555651486daf05c0459039e57964a6bc0507520d89016b53 0x427d056426d5ca9c01bd6b815889ad0b32a3b1a159fc79526547b5147c84baf2c849b0349d7ca04182423dfe203b61c101d701bf5a806b40d2d2a496e727642e54fd57a5a0939075484588438f8123b210613d407e2925ad483f92059e883d80e9a9e4d329c9f041f67dba8eab12afaae9fa56af5e1472fc2a6a8443888ca970 0x43c1140ac41943aa42bc15290ab01c5011ba95aa079c429d6722146e499c5795c4f7111e6a3ca932a9ca8ceac253ed0180781941501e3295c15c7ea7fbcf2a28f806292a8b92cf08c5578518aa0a3900c9317bc8ca97aaf6b23aaccaa4a9669a2a6ab43ac58a6db88638241137e87404ea077c9017b5c8835f84740de97804ea 0x70995625451fb19050a018f6ab928673f2d18aa12afca9001552280c172521862a8392048463154ed57755e1471438203d65c94aa11eb582cd53b01aecf5fe2d15c1d899c579462aa3a00aa828ac41943aa9da8a49d8a017810bf59c885da4aef2ed0442ddc17886715e5713eb253f80601e45821661a106493321c7952655c5) (l 0x5a3d622550957e54e5569544be9158c164b592557c50cc3252a00713c458a320a81f6a47ac3ca86285402947af8c3e9478514a435c3a2060002465417570d5a6bfe0a4ad2417290d37fc00a5eb3caa24e9b28e691952e1b999ea433c07bc432c9b3c2bda8056e538c345345dc24431d423f403040902eabdaa4ca972b75884a2 0x32362306541d34f0b7aaf8d9116a8245404434da11eb32a37f45aad2a9ca87ae5ca80c21c60a801ac1486f80fd82554515b85e62191b1086d8a8211b03064f0c98b541241745a8c5990e07dd6aa1504f2927b1e07e16654cd56954e56161ffe09ec6b9a995a28b6a2d8010281f3230a00062c32ab80503919b078e320282a10e 0x2de0ac1fd49f58896815a3d54053fd663321cd3a3563258996d654024211f0ad96e3a3c800a21def3526643ac5ca9b6a060fe511b675a9eaa33a9fd6805a095e352014c4007422cfcae822e55a000a0307ea9501e06baa3561055b007fda7047db5037d7d14492c4ea50290e7224b632ec460eb050990184aa83a03f64515b84 0xb479a070e4a488e420a15334276a4fdb4854532abcaa9aa321b845405405aa9e0781302e87923658e540050090f36068263584abb0025542d0c690756ca4695332a8bc28ea9e0048b6b1015078852205576502b65403555002b1a8218ba72d8484a5d0079c70a82035ae893588965ac67fd883fa940a33ab214055088180785d 0x534ae6ab5783c30bb8b272d06a118a3e952a56b29807e9dab12b2c2ab2abb2866a2aa8cb4c29a8846f8f54db78c55c5fa796045a414d3b616b2540819b10fb019710f71907707229cca84281a3200b45ad1aa45a98883968f517d59c47d50b479a0709136850c72157c82952536cc2ecc8ed6da42a29a55e954e517d59c47950 0xba2e5ab6d020f12fba6961d517fc8858883896d80481058725fe36222aa0d60829440f55cd56af2ca30257615ab00a75a820745eac5aa2ca37272d0405d16da27962d56016d84082db101ac10503d57355abc6c449ed9b545540a006440db402b5070e32429020745ea8b28d48764e5260149e542b643fc5136202585404140f 0xa61630500fdce41fa886ac02967222d1eb4ea88aaa9ab20a087c447db1b8107fbda8086d6fa042e313c48dadaa446ce920fe51546039a09b10ad488b9cd56f242f728a8e491b75814822b098dc86b472c5eaa7ab16b6ea731744704444c74ab00aa10aa5b88a056a85504054251503b1483f42522ea762dae89e519fc8878109 0xa74a9aaa6ea5528a6a2719a5147c0323142b5257675a80aa448d71203764052cca2c21a97f01d95c49ac415ab04bb19a2e4958d15502801b7a8764a212156b1390ad9415ab949ac37a876570a045e73d2886b139082b553941cdd8081159074089c088d28ab85e315e96bd405182546d76315029a89c66559a5541653147d2b5) (l 0x846cd28a1e28fa56b29807e4d6e0363d5f31d10237254a44ed69aff8e1a04660456d804cec4328a8e8889b92a52266b4d7fc70d112f023b373eb32a1e92a5dcc74481a046eb5044ac952970224e40d5c68704e82fca1c90cddba93df43502336c004362676295e96515609763b8d505345dc243b24312883ad4754c4a838a16a 0xa3c29a517fc10504d7355abe565049e4ed5920166963d58c55455147dd24d1ba28f440e2e44be2b55824b2e6abaa814127608afc41050496048ef8e88227e171400504845b043220285628a846d57c5a7162f510d55050486047ef9d22019073a9902a0e19d8a84a93cb16aa36ae802a0140ca76ac4acaeab9a8a6893c62b41a 0x64d402ea212559c5a6d46b4972d42a320063a00a80110942c318a0a0de290a2180025948a3a3b574d254a5c37340d1e881c2f8ad5771a5cd4115f8820a02200d03804ae4894307548120ad494ddca81298aa590d68e5a714c3570d4b50c55405bc2602b00e1b341caa450ce18203474a4f2c5aa55a8cfe5d08a52a9712d14212 0x36eb1382c2b9c844523d49152bd40830aa59d28b512c6aa252ab0acaa800a41702524544553c8585e158f5928455c6f17b552d44336dc51f6555a01bc43761da9e0a0e08a9ae757120208d285402837204cfaa21807e7528d94d3a8d69d5b9921a83d5229e028452cd011e5e0d8451382b2b9c8425150040b3a8163351215565 0x7aa0e1d64bb2a20a522bbe2600f99d5445cc4deed448f12856095463c015d5ba41ea8a6a62b26aabab8cee32028912d4ab2baa9aaab2894a2a2a351e02a0022daa8823c944c01c22de22d622ce9016a4567d40e988b195b56800165551d500022aad8a540f1570131ea0a0de296a6db812a0411a51b9025b115f115b389e2b38 0x5e56a1403f54d554536dda75a19443147c826978d80b092d3cb532d58a69dccb1fa872a8f1d55742a9543350608f08c388c19d748e2aa4a88a759014499536510148bf9e00a6ee2c44098c77aa18a3c08bd8787a896a4531806ac097c792bc4011142fc3b950b57151fea84ad26b4aa928a62298522ee759038b51078a340a00 0x8f548c586ac2c0ee91a6d0518256eb145ca8f04080123a50197102a0141c89cba1a180b145112515011f81358b850486440322e946529503e951152b163a58f152957401500a5106f557c8764bea866a97aca42e8eaa18527843b65411002670a8121478238268f20f2562a485025d4e5719e4b5143e655449d3957a9691508e 0x5c80b0c0aa74048e7095105f54e0226c3a8aca078ca5731cbca64391a31eea812233e89dc33560148cd8ba0f0940150440099c465c242b159347904c2970b89621158cc08c228aee14807e8ce00a81f53e948c9911502c62b14b658e963c519fd4e5719c5332ac96a2a2a24e352b38de204b755118f2886e9086a070680c6445) (l 0x272a01faa6aaa2cbca219b6e8faa46a01ed81e50ac2694228991af331e2701c30ea46ace72130222ab6a469ca5789aa28ad1426145406659d3ab55ac7caceab3cbb607940e15ac435443731dd490fd888a0e17d51e518ca674ae78980ca1489852694b8515928ad38b552c7aa28aabaacd2ed044551a2b0a46ecfb45101378fc 0x6bf32a8b5299eedd26ab4795c6794545156695255008d517552a87d2db884e507950c05860547743da4e14b86e6071c3017d51e95588335237630f5203ca8f2b8ce893835b7880a50702601221a815b8f5451566952550096ba5614fb4272a180b0c0abb088dbbf288eda35f548d9aac4c02987a901e547954e5719d12758c0a 0xad14d85be5a2974b79910f1a2c6cb1bac70a81759a8c6518851542e240177a6a009ec932d277308e7bfc69846d413bbc614844f6ed2babbb90beb76a45120844889a04e60289f08e580d5238e23861315a23eb0cc53567559e51c10089bc40110d41acaa5d880a503144c1704889c2fe6ecabad225b00804a8f08dfae847cadd 0xdf7b28c82ec0d08ea8442600cb6e29cb74050f779238a61a8cc7750fc9830408e2e24a194755765e28655db8a72ad7eee24fd661598953651a166a500fd595050e1f502830a3e476c15791d7059ef323351f1035b2a54f858d56b5572d62f792d65853e5416d9f4a31291d34d6afc2c3cad22b4aa8b6c1ddbb6813faf048aee6 0x500fd1654596e04fd660250a47ad892840331240a06a82973be803cd03fa7852308128ba7656ea5ecad6511a3aa8424794c8097bbd519c9927358928a25310287a38a0a4c0560a3c479c512988bd10204717125411991d95bcd23aa8919378132423c62894c40a1e3fa051604e6719d1f55afd165b80204c04a15df579245111 0xb050f47d5e6466a80282830caa3ea1796b5572d56bf008952e9830d6f74810020051957923188a22f5c262a6b352800ba0aca8a1e47cc92291ef000053649952b545900e98b5761da5cd6f12f1d20009840200061abba82e2bcf0b11f598951541b1535143ef14f3322d6bf77127eb30aa6ca0a1d19a8d0a32a8fa85e5ad55cb 0xe2fd68b4ba846fb2a7ead6aa7ab592804a314ee8469046ae920088ca4a95d9505f68cacc00fd0040566e4cc65ea8cd4c90a25310287920702af0108155b7212033c892c523fe23f6054e1376ce124513374608fbbfc0004653be92b57655ae08eac540a8cf1a469400029f5e6b93b08c9897b781028f19a9927358928a253101 0x2a80a31b058ba82277e16655991699508d41500d3f5ad1422518e68e6ec241efe80306955e9ad02a260a59abcc46d3a48b849a40a3028c2abd2dc05474097ae47c168d500502ee2d1409f80a404a451120b180b73abca815b940702e69d57ac8b889133479520518145d518546855e96e35a0544bd723f0d58b0f2a7ca31d70a) (l 0x5a128c1a46a081dc4498846251b55b555e9ad02a065345c8c015af5691588d543500f48044e21846675143c63a714237ed542528ca2a22d6ea29361490fa2d747502bf5f0b5275a128312436381415d815791c48829217121318ea6128f88b85db95911347a7b8aa912aa2a8bedca572d5cd573d64756957a3f1c8c028e01310 0x55e1443089c0bda6f5689472dd309942750890d1775d2048ace72b38a332cf0be56f06415a855f97f8346c82b4aa740a4be5344b3969f11f4bca838ac4ab8bebd00a5b0799522a1139a5b14abeab4aa112b8ce932ac63f21983e22ed66653195315bb151e435a81681039aae82ba4a489c33358170b8b298ca488c0229b04287 0xe8135568d7230ce62e2fabea69bf8b342d3aa11d7ca6dbac4ab1a805b3550d6b8518946591ad532502d0207355d053e17d204142555280111d59551b55a753d9ac04a514d4d82429204f310559995e74022fb8b794eb42511df245e881d1f4bd35a054028a511d48562f06d5fc9ad3b2099e54161978366a28fbccabd5a456b9 0x6ab52ad529e69b05671965247e161d6b531941c18629e66b551415a3571d0141e0640132476246e48d49199f0fad16b65cab3195b445caa3685245cae89aaaf40a8051c2d963557c27814821a03136084b56594986c8951454238976012fa9aaaa5efce0aa2aaa8e0b1dbb16c1501e0321686f404d2459c146351ad7f62f40a8 0xf17fa00c8b8bd02a270b6d2e46c9ad26866f89cd5585d8b85ac4ab1a9b6e64a8a8bc14260453756d9403089ddf534dff55196bb528ce3362cd6b502846490c805e8394ae929447c409fc4126352d8bb93b48e65a8a2ab3928bfe99a4ab352cd2b4bac98aea2ba2ae7ac040a26aa372b28a40ad8c541243230ece2f06cd2d6eab 0xf881e646a3ad78a0b4c494d740165b4a130037babed19cada21f16dc2fd5762368bdf320e62ab9eef2d0e745249e363de824caac2ac6ae5aba2ae92ba6aea2baca2fa1612884f96a940e0167ad9429a82cb124b2aea252d007351f08117811193e5b857a5aa6e491d37281467d53851c544e0e0a40a17159d52cd7056b15ad52 0xa69ac6e2fa94a51a442274d9432395316bf53482aa91a528276efd4f4a4f8bd00a0e8a2708147d632ab60af420c1518326a17a975a94bb84e6db246fa82d7580b177896a91224b624aea4807f62f40a805012bcab2cab329b6ead2ab6aa4aa96b5f2a6ab4c29c8a06ab9d02ab22c820244a9026eaf50705b0546856e95345acd 0xe5396c25408c6a99e95ad524c60cd7752776d62b4caad697a9c6b5ad62a01295cb60282d3236b7312050d02023c93950ad46157315cd57a0b3ab9eaeaabacaebabb0aed2dc89244bd00a3475ba5187a20700b3cceab28ad56c92864a18a83ea15ac06d82925f1ec93e55691f4bd00a0b682559cb070a8af44575a3d5aa500b02) (l 0xd94b612b8bf672d44aa9a946113d74a69d5aa11c68aaa2d90ab118db2411d9456127f6f0480d22d0400842b48010108d609f28f8319667548505c44547c18aa49ec49dc78adfc83a524e69d016aae60b7cb7a8aaa9e016d9ac03c147c455495231b24de34027ec0e03c505c9fd93db9eb00b979723b114a372baf14d324d624c 0xe5bc79d0ac360286f13781ea4063c069c2daa40251641bd19d9eea7b07359ad5b1508a72aa438cfe0ebae69162149438095428253480ac8b8a00f75fe97fa0197805b5495065400d58ac12d5ea492a109283081b13f6067c6cadfab0effac64b03019aef014b66a19b8ce71ec65c282568557052836e57062b16ac528c4db71c 0x6aaf02cdca200aa28f870a1105e08bbb315e8b6803355cd04581200d09c17980ab602c2ef8a014951965500d5254b4a8a3e5c1b656a95c67c012b4b3728dca37ad34abeab70a41a69502e3129f3d6816faf00b6a4a6c3d2252e20d048b4103268384416d88bf521cf644a4d3fa820480d329ec9ad5b1568bd1ad93db251ec8f7 0x1f2e1412b42ab7abc29b9501158f510cf836c9044076c075cf6ab48d42e048f836ab70270bdec4f1fc62f11380a1616723daad2350b8123e0daadc089559ec40afded6112fc74111bda93ea438272315828ec7e544e028585f6b089417387e5a08a4383ae5c1b3574c72d8850dd5737b034a82e712a724c8564607783ea8fcad 0x62d88b6529f0a82a10940e498280aa6c56c95a754d15d3052602b04099aa244d168c3277dac0d1e8a4acc4abc91a972a5b298850d47c504099a816b320fe9040f887d466aa4a814583357595d955955c677c14507a0568254d95de577d5e057855ad52a93c26c56cd452b2aaa8e017991a5a6ea1a2b16a1a2ef04d9403500945 0x6514086d455d5451fa1956b56e55a650cec855654a3b014d38e96a852e0715696ce5708c7095d9453fd13c00c078a10523fa8fca510fb5bc978077516d46254e15461faa0bac55003a90301c2da4aba2991f0f0061f8af727a836aa4eb5012bb69c210e626a81e2818256ea056f04ba118507769b2992a66299ebb9736acdeb6 0xad1a9547a840ade4c6b67942650a9682290e0ebee5cb4084dfe0024152880b7a3585b69a35077666a9a0a69ace2b39aa8aa32fb20ab9b46a7e01799bb55ed6d6274a01c8c969896794012cb3ce85602778510a0eb944781782f20c2a2dab76bc168d4fc02f32f6a9d292c712c30e0a68017780e03c323c124afcbf2c5caa438 0x528ec2534e3c55716d05788c719408e4343446a9ac2f403bb3454d459c96745b3d5bb5461b02a248727313c6a22dd4366c171af2360a4b6c97385b52a839225c6a081fec96fad4021f354a8c122376ad1a882a202d02ad9292db1541c9236f7931ad9e509942a570bc9fdcf5805e4606aa8025ae158286dea3d4867fbc82da88) (l 0x534e3d55756d157c8c7217452443d103825e66b95a556abb8d086a212860ab98068044913045172ee1fea7e14234aab578383d976825400d00892234aa7e2ee60891d5a555ea44bbd74a13f70ef9249758a2104a2c2f05e48a831a8baa094d72a8c140331a28a19be063442824f2daa05a807552dacabba8a3ef0a80c125c15b 0x57a09e2adcaf0abceaf42bd2a7b22616401417b9ef42da0c941c0d2ade2d6e8983816b9ad56e94834daa93035a4f8c5e1706195835551d0d44bfc0decf25047625f62c3f72b980690e4a2097b81c10886956f156d521944e39aad9ab0ca28f90287251d9474459ceea3c2b84ae1a806d35089df95141c82895714a372bb2d6c3 0xa2705554a1270bf91375328cdaa0aa032f840a0181a845b9975223b5927aa8426cb3208baccfc6d75262e11be8b5047c0149f289289898fe54456a249e288db4b1498787974d16bf5b056c258894bf53119a07f48ba05fe05f63596e54f0a0f561282017f817d87d46b295410d53d57996af57815e555e55ea5717de25a215df 0xcdb75cdd2a5018588a5264e8a00c2ac2a0158c6f42b300520d582522945620cbae1ee1c06955885713e282540087bebaac504756089136bd5bad294c5759264619fc7556195c2544bc183b0040fa8f4ae1a82408108a7f07e52095d057c150ca21931f1e2a28ff55931b2446b541675257d4a39015605b5162231ce423572a0a 0x560e4af922a807a1054ce34cb67aafaa7ba8dca8ea528452eb4028b0a8e84110dcaf1a40267e03be0f7dc2510d43750e5693c1540803eb3d28f6ae1abce81956755e6244a043dc4340281516151f0a72a40000382d20ad8099dadf44cdc1ef91fb0fd5a5538c3326660504cbc1b018197c5a194995ad6510c9adbe283aece508 0x2ef14b6db7934b300061e4ad373e9529e947457015c15035544580e6323872343018832c584a91c47456114029e293472a2af9a52038a208460ce3cc49149a18d85dcb9e167a5b414dac65f078061995b616dc5323d63558cd390956254152faabc287bee22b5ea59afca31947582be0a88536ddd25a4dacb211088609500290 0x9c8c7617d5031305aa97226ae9d801ac1950826a6061c0060571156355bd577522d44e25a87156ed43362d5c7552842ad08b70962fc0a52aa2afa2c151202155dc03503db4736950f659d90541b501e84050a00f299c398d3ada0b718a7b713de840f0682c6a2f280a88e20cb160a25b017946000a89a790653f10a4a0824f16 0x5bc6480885a1145aa58e450795471cb82c6e5769ab68ac4287bf3eab86aa6ae0a9f4442a52806abb86daafc1480975967650d00a0545995be5ba91b6a07ac2907140c5d3b1e326beff167a26b658c3dfb4501e8445115443510942819c398d52da6b65a886a62dc6e279c6d92b02a69c8aa39acd442ce2ac8a51ae6115956d95) (l 0x69c90ab42db8b5118ef25123d5555e08001f057d146458b14200f780d986b543524047769c1c8504a6ca314d07178dda97038dcb50ad48a300528df2839b228df28c2a0c1004e3a9660df910a052dc2cca4dacc000217281aa551be54801728c2a6971612551513ecadf5762035402246d20136736de36a9363010f4b4a41fcf 0xa4f84e2c2f06c70296e169519962c13870d089c191fd8b4b842c1d031b137f0301995c557294e870636c1d0300010ccae5297017851fa34e322a404e03009bd87d547b64ddc4dcc197dd0d9ec2a8247444dbcb1b95daca01b3eab9d04adba9d587be492a5ab02d6e57054835ab95915735422a7a8a4431cd6cab3a946113d9ca 0x8a77ae258060375108669c94ab528c66125943aed8508c0304ad2b6f2d84a3ae16e45c4800c496d854e149c992054630950d14f555d569546901089c7b722aea0a5cce14f5a30821db43ea3854aa7f88115df4a5287bef7a806f141b292282ac22bd8af8abe6afaabeeb5d2a6c7e503eafc25289c02e5600252898a906c66497 0x69e56316e65af96ea536dc4314d2cab02bbea01844f0428e5caede534ec9508e5055c14638a156f5b9172251ee522eda2011cea872bc493e57694f696c029f3ba89cb85b7e4d194eda0b872aab8a4aadc7c10003f0aa32beca1b29b57e95d200c798712d991527b4b602e1b07e90280d800094524c875d68152a2adae4614299 0x6ca48a4aaa4ac62be8afcabf6afe2bfaaffac5ab3badb4274e2746273e06769c1d253fd7e83e138aa7fbd8ea2c0dca982fbc17d139b5084b1d7d574b59d45d77e14f59d5e460516151384ca934a96a07f63fa9a4a7928a8725433b556e356655d55063e281bb0e550c887c339881299c5495f2449adb80a8e81615c8c2a5071 0xcae8ad3cb512c946f5433378c6aca2ab8abe0a97510cdb718c507c4b1ad0e4d35c16e5528c3aedf508f329900d7eb75af049dd893276e4cd4825f22276610920009984a008249d7a945a555ae234ac540a8cf1abcd365d8464d4d57f160681919105781614ac449fabf684946aa9a4a6208aed650a3df7508d1593ab786f10ce 0x288fea0b0ff2231761345520742930bfb16252cf2375d40350115d4469a8064ea892ad014a6169e940515c512d44e2e4b1411370144b56514025277e6802b3837217baffe0327340741402512d49a5347dc55a0b0f7c9b520510ca040b323159a575d672ae28140a8b92a94b01a1d43745503df015487515d42c186fea75136 0xa85abc439807a338e33b7ca506eef5bcd443713d05467b92eaf82a7d6aa5651451f2e0bd2af0a51b95dcea69cb2abcaddabd918c0056cd8ea416554720c4cfaac31084bc02880e4ba905d528847013d8e4a4f1d0978304d95f640cacec280a8015278653951c5288090b11912a232af7226d5304015354915b095f454688d2ed)) (n (l 0xe2b1ea22642272148453ab24576c032f098219132ac1a0ca283ba0893ea8964224a9522a42a916a4eed1e578035a8229525380e3276570e41998c0e0853a1186609daa903bd52061a835516153c0a422549e7867f0150c452db6de70020daaaaa92825f0263245b3f9712d21d80aa4f2c98a0fd032b31ea09987497456eda808 0x19c2c5bc8724085c0ccc4f6c2cafa6b942d4ce37cae279089c852114eac91523d6b344f5ce52dd091e005223b6a09130e2289aa3028bea550844e42d22a42ab38a0116656a82faa35de08ec5a3d69252a82ca99c6f95c4fbbd4cf7581573db0ffa1308311d5a204f4d0d3b45806946046b3495227d5401c0148df2b89e452b8c 0x96a2558d9756096bd5719dea10ea4a2806dc054029fb012118d157b5bc17e251806af1b294b2cc2946e20040b030a93eb144a4c2d3cb842b4abb620042614a562a4f9ca31ea28821110aa160a2142aa302a7ecc481c6914cf72193d4a022bb13c626a833709807029d14478e5293e3005d144f7c00aa4476d4134faf07f9a887 0x6056f650114a390a26d05bf14095408068d500d805bd57f614eb48281ca812d44a3c102004b884e280c0a80500e5d0d0c3fc82c006bf2de6b451e6254dd8151530296e1537d57e534e5d55f54637c984035f16f15fc946022a9480109ca8304c082ac0054db649d7402293ef00b35f5830bd83ba887c2dde55abdc1530c62558 0x4504d627f67c088019fae94541e6288aa40f85197ddc4e802a2b6b86abe9692527d5f45989582503d0cfe8920286301918f22b6b150785e2a07fc4fdcb603df2495e61344f1492867533800cedee2507c19989f9908f8ab46b398a61145338e3adf0a31875de0a11df2aaa399ef542806a21fd557aae4ae33804422967963a5 0x47a924ad32938b4511350ccb3bd95e857a540289bf56d1528c0a5bdd4230156529126142c0445f4504d65a5e541838ea30a1f56523c82e877a94b02900a4114a07826f28165cd4a038a8656a500cf50985771546030b2d0faa77ab3000cd256822d1ab79ab48af30925185134790050cad12515009483290ea46544913ff2289 0xe9408528c0d53f941a180548d282d5d256019b558558651ad7d2401bad4d39955855be5463031542af2c1cb042a3599c8416f3501d67308a8257152a5402110a0d584140d5140294f8051f84a505851386da6114585db0ffa4350ac0f7d8252051423141f1a683056544ca0da63560d4635b545071502ca838282e74944c146a 0x87600154a9fca3c123d84cba055a8042211fca0d0c19202560c56715c677f1034b18c4355b445eb943730eb552c684692c2ae92bd9034714330040566319c9bf88a179265bd53c08a158a1395557ed1d6a74298818eec5ab168ade23959a601b8051ad18533959aabead12c1eb08ac24b09ac2aa1154d063e5b7d585508ef45b) (l 0x87a06bebd8920a2384c5c417e7c230f444abeb0495ec2094f3e16f4aad5e272c4c478c001ad854d92075d020af4ab0076109aa510ce7a9e59d5449caa50e00d5d6aa811ec5ab1aa31809ea304adc04adc563969f58c16cb57595cc56ab62b30dd255b546e51b556322b6216f55bed48300c48ad128353034f143f292ab610952 0x149765009710a650285608308daea517c372e0cae610ff8d5682508c02f72b88a4182625528b661d4a2bb0c4f1fe60d9c0d6514c0d8cc3a9129f2110beb89836b830049108a513c762c310a2ac11875899f9b72a67ba3c761524035f098b882289661d6a39e8847f08c3d30eaf9088112a365f582488253cf85bd2ab57db5947 0x2305d254a8f72713f6c514147c5f517971254a0134260de148a532c6eaf6aaf2a0dec45a468e7ac704f14c255e94233403251aae6f83fc82c0ee96af635463013da95acd48ae2a536dd78558d8e5c05483b6d51d502bc423106ee06e606de2f1c20c3500ba2af62d288d94a35c45036b4644937996396ee0528ce8c54a318021 0xba8a3e30a8bea260de54ca532bdaabcaaf4a011aa546ac118d506f68e045a30951a39eabd2a9ea11b71056ebd280406fe28d603834051f32bb61146a39adf0430ff20b157a43ff09560b1dd2d5e51828a0445e106180a4ca943b00e2685a50024184809854885a287080d5a4a04792080120c1814ad5265490244bf1264a7023 0x626486052655dc56c55cd56e9620147f62a9060c0a4cab4024185a7a53b8a9f038514023d91564d463013c4e16ea312990be562631240e0cefa9f5f06542c70b69ab6caf9a8089e30554985c51147b30463541450224cd20c301499528760128eec4d026b1251ba8bca15bc0aa2414732648155261490d81c1a051bd7dad24b1 0x88d442a03519aabf1b211888260a80e2faabf299efbe0281cc4855d45b75468018c255c4f078ffac1eab1b20b81aa05906416ad5dc504948f148b03be58aaf4a612df4008b32a0eb422d0ea11b3c7915a03d8a662a363560440a210b4cd148707db418302932aee2b62ae6ab74a520d84a856f100a38110288bc085836736690 0x398ed29c6e35655709540b18db152cde25b0d71745e0425fc4976bf2395012e29553555d1655a580e4de01b240c8231aa838f0057a5c1d53440e2cbf08211cb164b01b4622a92283dbae8526d4b3c0007105580bc2904000d90a4b85a57e386314a2c1c8a20f429200080c4a92588a4997752417717e3e8a84140b817a141c3 0x7d95f556756db5bb1640515764708953401d181cf81cd88b4651d75a60a2299cacb38802800fd02400e5cf5a36004014120bb8bf1f4439a94caaf78702b0f82ac2a047bdca528cb00a4f9f078f148c4000121934910a81c380d5bb17e02aafc574c4aa0ebe28002c960650285631156594830b1f00306ac22b8ea67b8e4a6185) (l 0x89c02a5ba826ac2535d537523a8c2a9c1800cc9d85fc1b158014d552f0a4283af3dc06eec45006084091dd73f57195df50cdff57094b554d9168b22aa8eb1008f50756295e7f164452400e9c2f0c250e18da7016de59a18d223895a490936c55de32a074011087208e4cb0a558bef7cf184529c3278149ebc2d502dc757e54b3 0x972b24adc8ae3ac06a21098581d7c652fc68a8842f07208f4cb3e867594bb380a35f8148d83228846004809a5073696270141d7228fba8c4164d2286679f8b2c16475b895fc57f54827138deb57395ba5bb15d5536dd6367959f5c49502c6320d728122d49b51576212f254e114b74128084402eb7f9536085be829662f00ecd 0x30ce03e3891270203b2c407d1f9824080ecb7b0a2da7c40525e880508b0aae2b8bc20552f4fca8014a3768c1b50cb0209b1f942aabf09855715c9034635f87006aebb14f296a023d374f6a95aae0a8641b58a0480080bc061613896a3c95aa4805e190a0e9ca229c07b8f1ab8caaa3c00a95029583970045c28a3f79ab48afba 0x829b66414138f2fc836a4e908e80f5e1bec4cd5e65c754864062c15551f0ad875078b1db5b7aaf72b6eb01a966e339b6e24ec1dd81db8a381146054484404f00e11520da2014cac629ec8364a26a0aa038411f85c7514d7112800447228f6534c533c532c7ab8048e49ca108ddabd9316ecaabdf05220160054e514c7248bd85 0x2c928003ca1ca0f0c897f16e334914eb239ff41a357c16d1501bf1152936dfa8502015b958154b3f0df663eae162548257a143604694ed28de2ca93eca739a3520db302a1d82f1374538c57ac189b7580d42c5850302d4eb262c08a1b0e43f4a0301801c29be401244b35a695c351fd4bc02882d5fc0182117e03bf162b22ac2 0xa86641c18b05a982a32ac12b50aa6c8c057cdf6b28acd0c6911c4ad255b86fd242a2a53fd8ca81d1c5f3be948e03cf2c8b902d0d135c7d32c078634953aa0b22d964d505d14fb0282cd490438a1f053dcc92a7694e2051f5608001fc5b8d1cf29e678c18b85e53320796078e29dea8c1cd88b54c0ca3caab2a9b8ae02e200a0e 0xc0ea0f5c5979124f1151318eacb5c9966f52a2b1eaa73eac23df95225a9171c51090590eab18a5dad195f0c283ec7b558a5c91554728dbe524c14a1b1d852cdc45b394db718b4483848e52403d30e0a9724e039ed360e82d14db4543c482c85546d3298608415b8fdb2a167b8541d88a2a064dfe2ac85520d74b553029ba4af5 0x986b29ad46b772c16a38aa48ad503c724807a61c552e4b428a89f644301e5882cfcf2a5678df7572d46bf2a4e228440a91ab5476249038aa5c88a105b048055d957dd5cb5c596c0576baa151cfa8da8508856e547c9e2951b1c82a2e0cc02a8e794bb659f41f557294bef04d5fab0107b605935aad7a8665d2ca2b50add8b032) (l 0x6b04a02054dc71ac1d610842030299605582959e130aaa2b389f4004f43faa442fd5345ccc646a0d58055d15715ea3225036363aa0a505283df3e4c7100088e471a2a664e511ca62df21a2e95ed3e49ea020513d0402c407d1f9e26596a14a97a0d58055d1501bce354dd3eea5bab96a09b094a376b07b624d50ad6ab5ea33a 0x7f038cba9205117714e551561e022a031ee4ffa97eb0ca83c7d54cffa1806068354b8eaef8c8d502c8388906d5587fc632a7e08c915ac2ac5475484015e0719752f09fa5117f156553954558780301f19ff52fd64f533ff0ac1e3eab4300c586ac952a7612760eec0edc519071120c52a01808e017115c558350a281a102b499 0xd7bf07e62a8e59fd2dde85c14aa12169126b02550515432c84400fbd73a44108207d6028217722bd8911244d1aaaaa6adfc9b05bc8f9a92ca6e292d6e752a94905f903f2914b01a59bc815ab520e32d52e3ca816318b0b3560f9c030e75bc04220f442a03528092247b25156a2492018682a8cbc1793055211072bdd71f56cc0 0x302338b772fc40dfbd48194c6521541e80d446a07f610840a41bd0cf535d728548933cacda9588854cf778b02812a924a0357f2bf8a163bbea29b715c15731554764d5e4558db056c5724540b18c83a49e5cb51c8c73acbc03093f4a82fe6d452d5967d07ed6055a5062acaaaadac3c06132cc910dfb5080fdd340aa5b134976 0xc213557e032db0915292838f139b2abe209e686308934420184b023865ea077be79222fbe7ac1f79444b22fa52c108402ab66d932a9dcb942c46b34a8cfe4b282635fbf2aa8384635bfcaa1a8450908138c22aae193e7ae944cca63acb4b08acd2a897854f6fa955340eecf2bc4acda99ee91a1ed5183d081ff94412aa553c48 0xbb0bf5611cbab56ae4ab6a2b64a45641d455b5841136b932e10eba491070249011f92abd9441d14e828094985799043b1cb21541c2648d2db6514cbc53116595bd160f52ebe10fcaaa025573ac201a62c02db2c32b032cacb78ac16aa12bcd4ab59b652ace08c9eaf9a8400cb6c169156303db25964f5961422f9a840505304a 0xd128407f69a049a210f9ac0c911a4b3252fbc9957f14535abde55085da1533ddb3578941f701bc1f59b35849085be42211317255815ba57f149f5023e839e545bc16a752657e4126b01abbf6fab88b97aa448adcf528d9e5551de7508926c2cb282650528b9ca55cc101c55bd93ac6b7d96d425fb1f948258096d9546061709a 0x51470261499504dfc5cc943ad6af16b08f0857fd6a358c88042f912515032b315080c225f506b64a2be9f5611a40a96ad56b56ad5eb93a975bf8bc20985ceb541316100d0e286609596560e550530aac22c94372081292922a5b59756615541c231ae01550d4228484a820e4752ac0f41664a5f7c28afb284014840b64095e54) (l 0x74a31ae4b092279726592a6cd5f21108d881a74140aa4dadd6812410ec72c1c1a5b74a2997ea63acb8b562deeb092a8a820789440124bd61349e260841a932b292bf8b6b2cb2b2dacbab302c3c5d16095b7910c6087f200d28b314ca567d4be688a9fa325582044a986da1521064a88fb2a0baa957f157b1577147fb11da438c 0x2ef2b0b1e98045ef57b578e5e288504a69010c32e52e0eab1dceb032aa8ef4abe0a297515d55c8915b38a39959502a322214bf57ed4ac9a5434c7e94934cb1a5504077acbca563d94a220daae50a124f9042cac582b700d5c8ac380a2c0aba2dfc81e378a50a95836f09596f25aa5674128b98a90771719728508210bbd8dc2b 0x2a805cb544b94ab1906575c65372a568c051821d8b092824868534b9e168ad44cd598968a5ac9618585948347b05a441661795221849a008f86a149047b2d0585960b504171a39e442a36e5412d30acf9de00c2214acda901ec2400e5d05a8443610a29b0a081a8533dc20980a12a8924560e3699781de00c147c04f78b38b2b 0x6bac405213d2a56ccd4393abf9c10a66582974a584561252b5e01be3d06619e03422151b74a106c0fdca3a082e7cc18456ac9ca2b4e7c8b2a9e854051afc65cab82b87a845b875620056e42ac4c48d2a02405dadfa84edbd293e0702493c5e10ae0a858e270e453d57cac1c18faf832cda55ccc40b802d6aa6aac20af1ac3eb3 0x661995b09d04ba845b885568f78b38bc31488db68ba942c70cb9eb6c2915c44af32aa8efa2b8ab0a29b2b34ad22b5cae08af3ac46b122885a1558cc2a974cb6bb922d5465ed660aa708adf8bc4603cd4d150877340add9ec184aa422b6e075e083e2f1100f758815e452c9e0554d91acab57fc601cad047b1cee858856675088 0xa90802442a36f9412113284df2c24842df21102495c72d2abeac1082118aa59d04ba93ab89a845b885568f00efa445a9f01785029200ed4c258414e850e18da8150bc1d8570ca423095ac588a519204754602814e5534d653bc38c2908fc3d881d4a2155a6c8d855abc4ade56823d8e6bc004fb811728a3e512844fe01c1a307 0x58085e2bb6c8d37cafd2be42bae085e8d89ca2ba60add69505ee0613de85b4110a150703966bac40ab4ac208a850856c9537caf908846c81d224efa1f2145b40527c7e523e838124808fb31024bf2c59449a930b3970122b9e34bd7946d53294cd534961d53e0109d092c402b967b534c88c53cbd615f47a40937f18343d07ca 0x15cf2b70a82776ad259ccc3d421b91adf667aa71796a84483e8baeb11a8a69e2f8021d65ca6452bd6185e3465a8964579d6f2a9026843a4251a0ac12e588784a4a2bc64f90433455a986d0c2abc82bbe515536521d0d5b1591883d5c3fcb96bc50f53eccf1420d81dedda8060f47929affaca6df26ec5759622514f022202351) (l 0x335b302e000b8149746faf80a59972ae8791b24c6a57ec996efe5345f905a34549a15f733067573240d20094122b6c08fb800cec6b251562a226b829fea460984b444945402528aa633314f819a55499ca9bcb19a8141694a3cf94c3cd5408f4c779828415c3f530da0236195d2581940ef003657cc0151997a2bde009086019 0x14bb0af1a8e779afa7062fe59ccc5540322b9fd6e7538bccd48241800a411b236aa82292e802da2a968fe5538580d4b20640300c5383d978629ca58e922300926d90c87ccd29eb9a24cf6060dac52c0209450106d4a5732b87f0a299d67351cef15b955db589d45369d54e535810fc53ec2e1faa003884e4b35af8c8aff821db 0x322d984617654d3682adcaa33fe76aaef844742cae1fb7ca852ca66c02e370a051fa444a8a5828dd80c7c412834ae2bad853162a3f482e1b053155ac00028075422181b5715da05548722c72a0534e58597304e1f927fd37600cb8551c323c9542b6f3545603af3b5023d4c5aaa9d2f0df6686a27fd306d011b18ba32825a95 0x715c261945d96154430f74042c8511ab74a2114b050114c586d9ba2f94d8562572c4a00b0b9ba5a70584d72a8cfe9f2948583d11b8ae49a6bb4c9cc87161151132c1626142aba2c8c1945b94060281f76581c4601b46d63bed5ef6817324113c341b39f8132154d02994811576521804ec211600a01d524cc8708968a99b216 0x4b13a6e162327c81a4116ce220636d0a8b1bd0d4ff72955c5779d4b0f80850b5456d958d0d408f269226ee1a05231022aeca0b01420aaa91765e380708c0afb3ab36b85955efcc10d070fc1e6aca385302629808ae26142aba2cca2dca0301465a9ae015828a9f2b68a62485104b955895cb13f00383c2ce11329bc59b9aea8d 0xbcb23863f2a36119c0e10626db2c8608c614e8a2b8ba6ac56a6c2ba8b882e7ab62ae58b90aceab8d2e66aa29d536d657586d5ef52c7e010217c80e8163b60c00c832c6eced03894d40cbc136cb19a22124a6d4d65c1058bc99a08be051162b7d8ce9138b9ca739414412efec0a05b94061940505e2fe2fc88173846c281c00ce 0x5ff4fd0e8046b074c550242378686d87fd3f43a011bc11ac1d31541c216428ba2094d457012382a340121c0036f572f50cc50f36dc5e5c91a3281422090be1657067192965317cced0240106633d450a8652336be22136b734395c45a157235acc2cf74d4921f8adb2803e8993ea512e8c13070a9cab9e22c9e197cec52c9617 0xa6eb08e6e40e42a229d65296deaa9ca2878086fd44e1663165f165b0045178c9537df203a1831bd508e6e416d2271216868008048058660ef804839f94db71519fae40fe0a15331192940a2f2cfd724e410ba539066490db728d0e572d723548c830b3ce867c93e0740e0270a1544529a8ae02470543837aa2832f548c50f8c9) (l 0xdff808d01460a882e4aa91600ede9540572d4da2a25eeb2e46b59b8ca95b968a47ab315aa996a64a884e50018c17bacfa2384c15f057596805cc55c65061566f4aa20b92a8a1f052c68b3ba924a7d4da504baab89293a8601e48b35a174090b339c258d829a40162b5c4566654bd73058bd4fa5673b2924a794d9500d3ce419f 0x852f65449727504a64b99aa14a91cf2aaa2a1537d6285151140059182e8a8c9510981e51821d35c211101268489d4921e325153d40963023642ca64aea479151e6868cb5d11024d1518ea4aaa48d05273bd1117c0489ea0555a461000dd1e43ea8f0955d0d24808eed09682812166f366a7a271b5895697181972c3aaf8a96aa 0x7656b32486ea885c954cd734500e2a57e942285aa25e3b0f4218a93a9d8b1b280513dccff59a9715548d541c0b102be8b517852f75a895135ca167a523d5988a5767538db300d6ea65aaf8a21394167326686011ea1a5b3afd02984539c681217c0111b219481ae28b44acd2b0eaa56f0c28c94b37ad5f25a0944af961c4b517 0xed192a54e73ae66a01b80886520cafaac40a71c06b1aa96695bbdeb18ad0aa257cb0e5536de0a548b00760910bb4aedae2eb942d66490df548d541c4a3172d6a4545572a59f148a105e088e899a8352708b3dbcc7fa8be4128080a5808141a56f3281027916771c89384302a067281219eae32bbcaebafa5b483e894a3996335 0x95a426c8d54cc3700204a0ab52d1637d436a3a3465d651bbd0a8938c02d0e4ef69ea86d198781432cd156fde1b57e2ea423f92bf761476470a01bc58a8729dcafe29c88b148618400d74a4e2a48109ca13ad932a4512446c297716297c048450e150e08f59ca2d068abc9c52ab659fc696672ea5953b18045082e1c542a1a411 0x58f54a25aad680df5361ba16a72159caaef2e34b67ada62a553d1982d46a4d3dd8106e8fe19e68e87617cdcc9954e0920211b425a3278c081282ad638528fe355e8d08f2d3e4905a6ce03bc6121c120da320205a5d4996ca9b002da23e3dec5efc1d4127282d262d1e76560e5001279bc104f29b89ea6783a7810a4df747222d 0xa0af528fd136785accf62c72a9b1f43c8a6aae10808164a962c68a110916091e092ef78856300182d6ba426ffc27d957b09262d5e091e7d5048b03084949f50011aaadc0081282bd737528ff4547226915992438d476146b53bbeb8dae58a91c4cafd2d45e14bf55195cb9680520c32eb2da0b1e29e4a96aaa8aa14e658c1600 0x6ac3a91cd4b7f8128c0827f85b3c4713edea596cb694953ffc5049f256ede29b2a0820946d29692824f8b63b3c4300185a8b152bfcadffc24b1cad08b9dad58a6b2ca08705b0da0a09362d7e1800c16d57ed6d25aa97e30cd452431bc1c84b916bb0a61c16b7049b0c0060dffe70a85601020296b42825f74097830cc3700204) (l 0xfea283cf47dd5f852790c01c9b4a5b4ced2bd2a7226907d129478ac7ca2942b020296b6ac7418a9ca174fa1f15cc564153d089a14b5178522b57fd512738e52d16544955e510c6aa9929eeb02ac84a91aa83ad702536fee7528c8320a3caea2bb6af22e40b472e9ab6aae66b599243a144af961dcb56ad0aa797f8daa91c0099 0xd43a900560540e11c8d96685238096214421c51c4bc0610870d26494a6184025b5d01a37f14abfcab5fc7ca7d15e5e6011ab70c208f21c4d2002dc5ab012c7ca47013a963009d5503081e4950421c7829542558d2c22191b3c920180cc246aa129c6b29c8088648a1c68e3c52b062c74aff29e0b9fa8671daad7e893e78b15ab 0x916a462a0a941598e3a5849618580ce3d116aaf0a60eafea867202bf8a8dfc5cb08ac7eb01abd2b92adb4b97abd5f2c3cd6b259b1442fba9148e54dc540d40430c7ceea4094ad61e58d2238556f52ca9de80a957c72a0ea4ad1c86e7c338fd610534b3d142bf8f972459ad7961e4b58abf8afb29d040940430cc8d66a50746d2 0xb15882a808619932cdaa53ab0007365b9c5b8c090105b7da62c180e7df1e96a4058c160454b142bf228117cc0416db474afea867202b72ea82a08a300182eabc0002a51005441045061c00e4067430180f25157f5451f0103424117802588ba57cac3288208a02186134af94067375452da74ac312c56c0fc1ffe3679b8adfb 0xe80862021cc548b8713c07b972a5cd1422c9256ea792ce2a4980960159215926a2b12a12cc5bcc0ba39071abaea83a808619942cdea0221d412bc5bbcc00a958f8f18c0beb87d456a6f2992a15a96eb174b0160553814de51803da790a8a00f75a95cc6a31435d19422dff5147c12f5ae4ea492b453bd73159b9562418c5f95f 0x491424ff0020b4d412dda4a1a1212a7d2181c00105a6a096e67549f4e0a91c35d61a72e8be3f01c4ae429caadfba37eec2d88af228460391567250ce465321e3458256f25a6560355aff5394b5a5432feae8ea257cb0f95c2986aa24e2a20257bd72b5d616e05ace9052495c29e6b1b2c14ad120ca256aa3c6009101ad854d 0x8316a2f0a61ea6141153f544d7339d164f570c42a11504aa8ae94f8520e9b5a4941e4270b81910f0cb061a723954261825f9d34f2296ff23c08bc6b1c2b15a383e88ea80425da3e43a860730c411c0bf994082bf765005b4dd60d592548e6a596fb13a9e45795422f800c991c3c897877a86933aa53173102d3916f70f686003 0xbea9f28e227079963e51a57a0009c8a19673ac9cb092b7ee02240005a26ed28068baa46a57aa70600332095ecf53c604094182aa06c62490105c3cdd042f06170b182a0423e4448acde9e8bacb83b1c40f2715d3fdb748a1830080bc13824acb2b2628a3e8563017d50080cef8ae6eb272bfea2838a87f972d5d696e2548e385)) (n (l 0x338a3e300e9500845c98a033e6cba5ac74b072d3aa016c507098e149200b26a8264454555415419614594543241be6b97aeb8b722d66490f7548e945ccd54578a7d2cecb88abc4e212ed0ea68171d46c2ffc28128ea0a466abc0d0b7dd42079ba1ee9e555e114293021a728811c4799538283b8f946942824e58495c5742b060 0x16492be53e5678580a05f4504e62b1caa8c0785cbc5cac5c9c05fca3a7a15e75fd0f621883fb901296ee29f449552155b544454f8134c0412f549c44a672a458058c40414298644cb1f3484125c133d112d3d000894010a4e234672a6c0205c8cdd07354f15145c7dfa1bacb8d914552d74e59214b8b942da15afea132c5c4cb 0xa399414b35600ec208f6f8c12ce21d03807438c32a880265e5841422c921f4ac3051fcf10c0348743514e951b530c6fdebf5a5d73c5449ca1401ce5679584a25f5508e64a50278127aca6613c9c8288032095147cd353a15eaf961fea8939cca4ea07fe7e83da8e95f158594a61c002132c135c56ec60302b07aa00ae9ab7fe1 0xf8b9da24451a2753daa77a1ed5848fa48df973718595c28900432135d44060700489c8d0d1c02c228513f0be11bf2e662b8019394c873ad44af96204b062b7ee19c9eaa92ea6a89a3cb5178531658fd6135449c383c2b66ad662182d406700c13092bf0b9a2d32a116492c153f167b58ca65e45489412728ccd69850e8f9a8f2 0xba1a9388d1a8a9b1e04a4b29ac740554c957e9899c47d561641c1a38e9a827e8136c9328a02cedf14040e20bc83109c9857465a6950ac51f2b76c2a9050457e573f5cce565449f515550802845924b094fd59f1542862c94b2bac861a500803b7e14539aac3299c50c82c33c2a89a9658604c7137b9f0017ad5e0287b9494b9 0xcb2a195cbf8b9c2a474eae84b99aa8b1550359fd5781eea934f81d03825e8d5500b63eaca8b1d0165329412d221d0386a481c41d026f923a8a02035a4a50bc778272625c616575435498d8ecd2b0108e2e6691d36a28faa8b0d5015d0151273cb0c00803b9f5552fca8c7365961413292e8e7d5172a09631fe080a021b9ca61c 0x24137c0406b5a8acb14760a03a574acf202026d9f142cef5047112942820c44c2108ec0676f7a84e309c02001900572095027f575d2571a54b964d59696730ea8702080cf2b294689e542060700020dda7bd402f622e96895144a4015c10fe878011649100555975754b964d59696730ea87020ad4fc61e5500c128f2a1eb0e2 0xa923d57039596c8544964d597142310280744413ac091563dca139c010b1da447c6e1cc0203b4049220100fa01bdd0524297570e59baa29c06f7297531840485d3c0222d593d626550551954a552ad6bf765522ccb5d291f8a72e78422b092bfcb9d2d674fa9244095f2d5247a2e06099556c75a055aa58991c0b932281038b5) (l 0x9694273a264d6ac7c3894215a0d5449e43525038ed0f788d696a5e544d4cd57dd0b282bf48b0e869284ef400b9e2d06aaa092208aa923d9703b25672e5751d083ade2b272cbaa1988541201829175f175b37443d492b4f15148628754605062bfca916395bacfc48eaa40aababfeb9daeb4b99aa8419422c92206af97412a84a 0xcd450747552ad4557cb5491f0b818a422d23d454922a8d7560254195095a156a35b2d73e5965427d827b8122ac89d37078c943e81651a6b072c02b9eaa46aa10854ab5491eeb81cb0b512c9eb2f288622508be2a01b295529f0269802d1f40201f41022ec604b0076ffac68ba428f800b84f304cf4449ad554d3de85b4110da5 0xdfcdcae64afe0e753c1601528a92aa7ac0ab002957b6eb0976a26ca3f2ef678c2438241812177704937fc6791b2e089f01026e068b977303db09e62ede2ed609fe890d20bb39ff500dcaedb5eba1a7bd0b6822245c60a6ea8b28cf509de70bd3d6b3981672c74226a3964dfc98a0e2205971402f9282423282a2ab11acbea19b 0x955170c01c2092a28440a066e81022f1e7f15024c5881600518141ea12ed3c528d04094404418136e9f7551b71426bd4bc5801fa254096c86228948007f6f52858ec8ad52a505455623597d64c5d907d22f0ed356a68ae0f6b537dd53c570b51773c215536dca2a920763938a692c57ad53455715474140cdd05845e0c13fc5 0x539556557559c57002f2eac83c4e019c50a36ae8ae7c488e60b4df1a8284463081de9587962a5972bf5eaa9c951cbb4a2cad14a312b7ca70145c144c143ca46dee513d520567d5f3588007480354514a51f61ca209442d24a0d51cf40f82510d38b472d0ca142c45a329202b106dd5d25e698726f4462003305554283896650a 0x2560d162e6d60f0680187a156bf715e635c0fc3c49c3aea8a28fdeab742c44a39e64be980ced1de0b6029c6b072806f0e29873428a725a9675150513701c56d25e52f3e03900a701f16854bcd8420da80c1cc0e83637c6feba9aabde033f2442b7c21cf315288c62d002a1a97971793582bab2a40a002595c00097c55544522 0x6c0f12bbeb682daab6e2a10a78d02eae91652684978962d4146e5a3c83192cca4b3895d995514103c1aaa57319d8a5ebcc2280c039aca72969ada0bcd22c56e2f388ad3daabc20d5230116ce42bc0a5eac30a82bb6839ac5000bbf41cd60c295210d616aeb0c340bc1cec0a368cf94626527917a73c4259b3297a32659c8a7f3 0x696d551c83ab5e028728c1a94ea1a105564902299394ae8149cae7eb69f556c1c42980b4d6d05b6d6dc5db1508340a4e255522eafaa8700a4657d62e5861a052085ecd2faa39fa7a1cd7caa4b389582940cf7b571270eae2be98828f828626762af0bba2fc8a5c2dc646219d40c01cf086f32ebc050a82b306e175a5cf1dc254) (l 0xb8a31d59051b38068152a4488e60b4df1aa2844ead6732850a8962a5992d0cb112bf5eaa9cd5715de856f84b25512a4a5f1cb0aa4ead32b30c4003a561712a067aae82979e2577d69251ea14ac5f0ce01a052f7e4a8efaa46a7305a17bb025efcacc676297b7544b0b2c16b1522a1027992ad6e318a3e31277500b010fa28005 0x54589541e7b0d64e51cf35538bc2a21ad22aaaabe8b720025acb6ca8043a024040533028530e122e40335b568141df9165aa96145687d54a2062c3e25480d93ce10a0a36432079742c44be9bf5ab49ce5019dec53b14e2d581d0360fa2845eb42d3545179414064281d8a2110eec37c5650afbc00295511488be59525820b0ad 0x4160060189a55e953780a2e42aeb6daa28aada03814fd73abeaa0711f5d71728a14ecb57e14081df6556b07874adc855d6db545155b40bbc112c3923ea5f3c16029b96af30bcab16a969510c6533a5a578c5da5420754506884154ae63130432321f2f5f4d82c8a48a13a674ae2bcccb818c4f44add6a28f8ee80670d8118457 0x2a9d33a5147f5d42d3575008c6020a140ea288283a962673a84489c4e02aaaa3245e959570163245e8cf70a8e0a862fe6281293b3afc1b781b59c1f3a8902cd2afaa97ef11691a0dbb7ebe0017eb43c9c4728a14dd97ab05ad5e4b0e55173dc570497e717e317df0047894bed87a72fae7f7cbe9912f7895f7591951f56c148c 0xd7105d6d41538c03a1ef77036a3006be159d538b52f6153daf2d154bff8227b8144aeaaad4abaeaa56df2f2a554abd0051f008000bfd9f657dd487da72eea2827aeab76a152cf12e86ae9abaaad3abb4aee2e8eba5ae9cba829cea910de1d04c166950b0fb2804b88932a3ea8738740e8ae22fee3a1b422e5488fe28a8a29acf 0xaaf9a6193f4a460824006c1afa5954c2590b63a92ccdd50246198400d7d2c8a4b33653c8c6f351898cac26a214d16975d6d43c52d36f50e9c1acd5844e31aac8c014eb6f5e2d42a982938c07aeb5019c28404c58602cf82be4a1d6cf773bd6425bb0df15942bef0010492140ef56f814bc4b2321da3bcd4624e0b38ac26a21ba 0x1874af0d006e416772994800606cde04ff5215fd504874a4f14ee5d9158ae5e58f15b28a59188002bdec4392581d74453b162559c57aacc0bbfac28598b65ac2ea7aa98629ca8aa1081f0e380ae2230261e5f5b57a1462f837f56dd5c814b8349f577bae36a21a5690a2bb4580f0a842ef12c18ac52b94e69652d92b0928c5bc 0xe0be415e410a5655c25940aea304e19be3143cbd807b17925b716df5b9550860c6a942ab9205940297b16304608c7925613c4e4d77058217604103df4a607d0bac25b46ac08adf252cb6ce6300f455b356135321ead51cf3c530ced5899541f9c9453e456215f4e555548c61857f54002c6b6f297cca91a283c024560d911f52) (l 0x34ac52aae294a0655f2f8457d62c822392ac23407fbf2baa28115701c99b240c9415ac96be50ab6708d52f84305ec592980f095611a03fd48f7fd79352582e2aa533dc122b020f062104d1354a90aaaaa69510c608dac29dda08c1585e4ed21c346819e7042f26a4b1e26e0a01b9dca103e248b1403d1542859ab662b8ae7b29 0x898b5b00ebce200a15f5e13160b87e56ab509102456021a5690babb4580f22f3483d541556957e56c16d2a91f912e3965c1a453375eadf4b8f2c6482b3a1750ac6581042e60cc53a2bf610a4000421376ce1f75c38157db92df52e7d5e45ea56542321ab60b696e2f8ac037cc1ada04f44e496dd55b56e55b997174da0be56ab 0x1556d184e497f28060352294b58bc9da346819e759a86c8c94226112b50ad60b1720130dacc70e2805ec52cdc4b39282282c4389fe392bb1241174257ad5625a78e4ac6455d1d48bd2609fe500ec0a575507e2254e9a1aae51a400307e7f8e202c0279eaac761460ecf92aaaa792dc14c1ba0f5b7d70758c165f585d4b0dbd2a 0xc21908f5712aea5520f03114c514bb72ee4a016360041c58c620516b6090481181d52f53fd4fe50b061cf2a6f0be44c5414aa561a824122b0089eeba729f2ae2b86c84579c510a83e2920c42a15fcbcaf18d56d2500ed65b554f20a02b79966e738a8503d56d55b516045008a62d7cb022804d8d288a1e36c5085d2d50b17c12 0x2bdea613c19fe24e754fc5000033850409412013a0412a54a8295e7504c2a59f557a175a5d797615d8d423a8adb2b6c2a4473d21661584d70aac176206612dba2ac4a294611d022a9bb97015dd5739e584d7505b616d750ae658566abc02c24be4318608bba2d3560fe297eb46500f4f5b5d6d657315ed57c82436004ff58154 0x51d5cb57555c357b87012a0fab46acc4b16ac468059156c857abc689bade0b552807a42c0dd54e2c6c14295f42e3167d48155894126d5818e8ab52e0d260cab02e254c22c282b39804614c19a027eb9500dca7457ef1820002109bb67101ac040abedc85cfabc9daf645cf29a6f15e0940201eb0af32ba0bb82b8aaf6aacaae7 0xd8e22eaa615cebaeaeaf702a382a1937fc4f1a272b40a857e1d02c73f14c3f11453af164750cf6a53f95d7553d22aa9427e1575575d69e3dc0af655d6c0a26582b91d71a272aa0f9feee338276d5dd1676589d7d3681562d94b792ecab242d04b422d0aa118bd664592d6437324b1621474a38560eb232de2a1d0e8718d950bc 0x72e26b832e1ea171ae5d80afe8ad118485015ecca0061cbafa5f161150892cd395e2704b3960d7a552310029c05072f4b0928249669ab31cdd045340030de340f138059483ca1750100930b461ad052a9e99e03271867268a6f28aa80417c3d1c615a58cd0245600185d6d853a02f14952b100830c607929db2d3c1d58c2f8c2) (l 0xad45a8c3db66447290654160ce2bc42a49b0aafd6643b96a031333280a3633410aae18ad09aa8268213135540061dcd61b0067105340118ad446160c49a67222c688d64643caea032380af79348c399fad41f8196405fcb399b92b0ea573335afe8aeb348d036115865788e218874ebc228847330e69504f5058e9686514e938 0xfc50318aa8649b356916314e539a54452d813453404d21558d1ba109415fd000c4197d5c41585519fd1c058b1743c8115c4c20b0ee8b328e9a82c050d81355295024dac7344b15ef8855fd553f661fd411a14702605873faa653545801b1205d6066450aad6802001a015b5415dd16a23100057bc142004d55b0067105340118 0x80f01d00ff3c905a85c0006b1625b41403c4014059b70c56942cb9d25df560405936ce8254d90c45acb587d41311abbe49a36f0f2c7eb45ac62ac9a8b8b0d412190f99d86c43ac524c8aa39eaaa618a73729ccddd6437100068a59955550f011a0e919310e58d384d855c150b1e1092980f011a8d5584a65892b94039162bcd6 0x163405a76e8311e08505a354883169c62cc38167d118000b849ae8a8dbc80b462d15990e12a09174464957e561d6f9530c5394ab49f251716228249bd6f2171de1ac5897a2cca07874141600ce200a1875e88a5ab396d750a668b93847154162980f011a03fd5efb4963b0303410f59855875e884d32e566ac3ea4d20b4b3af2 0xb0f2ea86c987c5d69e5da12c8b695518c88bc4baaca4312e150212569b42007e0056a15ca734537c2d7a9f5d194677e2b3126c6d5c5724d1b7e45701560d6f75eb570058116fa5321c2adb60bd54638d2e1ab23a80cf8aa8e7abadcab71a806f19a987382c82b46a8a78100cb2d719c05ab00008505c02b865730304b0e1fc44 0xef92706aad7ec8a990e81f3eac43ae534e475f4c63871402c20774b641462538baaadad4548043e4a398696364bfaebc1090401806111598d56545ea9082930191ea70a09a630b8ba98a74840b66319a99e4314614980075c438354c0374bd316e58d9125ed4872bfa800d79ad2d9976100189f275978a2c4baabbaae939e189 0x8a450fab0ea2d21a520862bc9e2be48a030c61542ddb0c524543d5ef099c71115298572948a1f561d45a064819f93b5c3506498630aa16ed862922a1f661f005c000a9a8fab5a28b49c8e77957e91b0219f82028a714614c572d71000e82c9b6750fa84a85a5829d218ab1ccde55634e03655abd5c550b1ea48a87c4616dca 0x29e477957ed4138badcea2e240d8e54456533e2c3cab4a878e1146c008048043a3f5ab4a62f9ab5c671b6a000170c1700ae1a5c00630dc711154c91a37446e82e19f01a6aa441ab4e1be61cdb14460002e1268dbd15aeea64384a954452263d4c5f8cff6196fa531760b7e54d47d5ae94c5b8ca18b30b476968e00c059c10141) (l 0x31cc8ab26a31158500f6601bc5e98b82c6cb6a449649000173cb22da5547b335a57610013597882e5a2c58eab8af8e2e1eb24abc2aefac00a033f5eb812e90bc9aed882e39be6feb7605a0c4400e90654f12e800002e2b864142dbbb05ec5482bf36c5735420724f1275cbb7abf2a39beeb72aa36e6904e385ba2eb2b21ad1ea 0x25ecd5f958e16ecaec2c6a80cf04e455a454537ed6085dc578358016395adae84c6baa3b5ad388098b2230b3e000d96170c69893dc15f85e095ff58d1ba23758c1f01a6991574b6494622b0b87ac84319e31962a5180660633533c98e2beeb032edebc62c00a113f26bd7af60b80a8055e08707ad38808df223db10006cb0b86 0x342844c6fb1a5f0f12762b1c2ddd6465a495e4580d77c57415fe500ddd95e115cc58255fc580576c5dbd772510807752a0473d714c314e755d4c68dd0169d8c36e4168caf211500b2eacca8b85b17b150137822aa3b3ccc6d86c380a3164145bd85cb165b26b571b3a52905d35d8e215006481cf40000170fef8454f2228b0fb 0xb651baf90b08ab66b9adc6a81e36ac9abc43cfb45e4567658f968e5c0f6289bb96ed56b8ce02d58006300b80570fae6006d05d7404e3145c2b83f80711659f93428043a6bcad3ac98e335c671b6a0018c02e015c3eb800994310c28a0938fac6cb125019c2e1008ad51e05a766a59da96e85081e020a7b570990060d04595875 0xac92e08a191cf61592d697514fa3792de2b3f231ceb08b328e96e09c1526bc9001d8179378ade0ad736f4b32c396102f382f19c252f52c8952db26f2a85af27585df764b03ac14b9571d5d7d783762de0b77aaeab082e04a61569cd2be05db638a07ece2fb80a3fb948ddca841cb57f0a0a8557064a6306ac60829dd405d9f52 0xbc2925033cfb95ec98ef1a4ebd5c15e9863ac57209f7041864171285c6c4a800d79416018cd577524e1756d155a394e6810af218fad80111422b1d25a13f6b956631674e02c1c3498fac68b0010adcbcebf5704af90085e1050f92eeb893b65edd451f5414a008dc5a8896449010eee563578af0150af6d82ff58ab5adfa241c 0x531fe68be9863ec63dc57209f6ae13ad864171285c60027e561164416cdb82babc918c1ae4040bce0bc6b08b2264ca9417ac112d050c7985af215bc1579585140ff577e35524e53580d473e595eb5e75404da36fdcab1eb8628071c3c0af4aafc8416385012c10b052eecbbcaefca095c827b1ac9ab4ca8a7e1bd16f3518c30a 0x48c2f792aeb2de25a679b10259de2f32b8a294cf4c20795541e7320e54f61425378b47d519561d4e2a09648e7b2af87893ba530c539f97e37b2deaa41a0ebc1cf645f4ae0b8c0d3590ad800bb6111426a54a5a13fab956631674e12c1c34990ac683198c0a95e420a042f09287cba4594028f8855e2c89210ca9a4320670d5c4) (l 0xf33388817b85d9161c2f504cacee4d6d660a8e0cb87aa64085c03716645c6d17158ab3226e89aca6c1092f76bc56cb2e06b842e1cb490518214e44f2321ea495554611935421b8ac30e9acecf3919232b0c96c2841d357f0a52aaaad3682a800320ffc2b7917500f73b49429db8af092cb2b1a2098990c85a3b4a62ea540f235 0x2363935e90d1aaf8b7badeca491716a28249fd7f2010bf629d4648ab5102a30b2e18e1a4c8d76f417dc04259905f3338881602770a990217d916e4a884c74f40001ddac4ebd328f59b45c54a03c4af1abd6b092ab880d605582960c5dd577b5e0142fd8a751922ad440a8c2d665c31ccc19c0d2547235c1976f417dc04259905 0x5815607583177a5df5716060312c9a455901228f1428b356d1ab10acc2e14bd0aad8af22a94a047c5584aba85d61456c9712c62a17fceaab84af8646d0a2ad0aa603c0469b207f885b071db300f7cb2b2c60a067a246c728a81e90d22afaa1421d57eb569406ab5f8b8b55412486b40283ce398a77c2deea518e502767500150 0xb4fadeca07fd8611f0140cf9156394b4a079c280b848d67e35ca8ea824337d2df2a6130c53a095d239ed2be1e240097be50cf10c58180c4b269156443aa6176b68d5a25170bc2f7ab356181d882f42ab12561728aa52323e6601e04455f21758ed5b3e5146c7482cb36abeae2ca28ff5ebdf29a6d95f8f22840f8e38f575d614 0x57656165ddd607582560e5de577c5dfd7845c59132abe81b5e13305c4026d03078245d135950b2b28ac52b34b83ae18a01ec2cdb862dca165cf32f22b02354514a0081db2e3e2b552d2ecaf32bceb0201d4039a5f7c82ad921450b28d8b7d6e45bad796590e8e804060b055b384de15d950511da058bdaa98e501e02352caca6 0x48cfb7ad49c15000aa6cc0662bd42e30b0da827b7280eb972b20b72314500988aaf5adcb7428043c6c697650b0837df004c6ca0903324af50408d0a8001b19c39958d943c2fca0113a6e2a02a86c08cb8b61874ec9549765ba575d4b2ad94b8b226557d036bc23b5e60efd6e3892c246c29680072cb15a8783680b1e6579d791 0x47749b9a55b6aaec827c9d55078d94c9fb235c39665834cce0283e263b2cf07019c0243caaefb26d42bfae572555a297a5569d6537ea858e79867c85081f7154e9bb2cc2a1b051fa8970302947326ac3abe1c4d7724690c9d8c9b9cf574156a464cdc9992f015f742e1275a0404f155dbd40856457005bfd4c958c939023a2a6 0x5e4d6b64fe2c68b624c52a6eb672ccabbaae7cb3151683215b50217302c110aa1571152aee4a000de20445d2d4a0d4d710ca58ca39c942d1fd431826113a34800556b52dc467d44ac8470b0442188c4ad96385010caac82a8402c6e889f488253546cafe2b3cb1930c3beae4a328604de71172013a1151a1d4df95d26e69eac8) (l 0x765a8019f2140325ac4aad9861b061738c8756a46eeb76400013812e02a184dbb2a90811936a55ab518993a846b75bf542c790d7765baa408c9b5aa2e31e5c0a01fef2a1a0c14c9adc804cb3dc46a0121e5f4e28b8bae36ac3aa0661af8a95625537808aa957744160ca9889f76513e8ca7815755f7291c570106823858d9562 0x180b0de704050a92ab68a06f2b2f59b1403816991c5700eb2c2c78816675229468a5ac265f2a91a0798a9e6c43ca5e9d47349d4a64e7d3a314207dcd40c50d84998d412655d9ba4699928b4de101c0180b2d55571743ba0e202c110813dc940b50d841989426207e4acc6323f8aabae48751305998796305f51a75e956529d3 0xceeab49f4e8e50394361666552a92b8af259b543a006ae31e444cade90c42a1652b9b2ad680c726b520da1828cb38cb1bf2d58ddc804c68195f744881423f96895a45c597195c7577840b0ca02854955b450379597ac66b89715e345269312a01858b6cc85a38cccd40e5aca01b29169b5756e8388de1061f195b54ebba2d1c 0xee3c196b1e7e6a949b4e9bdaf0cbc22c7ab9150d9332c6eb11af98b0aa827c7aeeca07a804e31402610c4e7198f37b4188c09b08091478a02da656090058e57e1112abea1e01647eba1e70be0e13e242c0040c4a2bd4ad87e62840e7f01e17c898020aa40124de6b782c44a1e1166242c274de956afb89451717009004504cfc 0xc63c8b7a465cc310a84af32d54c99aae74a060da31c60d430d830b9c6446b9aaabcddd196f2d88000e434610b83aad895e204718d7aef4862150b2d5cd548381ae0aa163c52a9d37c57a14b3d8613492aff2c3ca643805f5587156b5cbac32b1eae494364ceb1c2c48b5eac2ca09f20bbba820a0138d5049a4264811ad50005a 0x2f0ab22a1ca2aa5e164152b1008e516db5010700be7189094f4310a1d23340929250496e65b4ceab2aaf26b7c2db4a01718af37b47f0cbb95e2d89937a54c870c4ef3d4b31e2f847ab935181d0204c9b651b1d2a87862963e41d31e0b801d48300dceb1cac2ea188c09f40a01225587578e5e454229d0361c6685de177d50455 0x998721ea2aa71bcfa490a018d2a085519528405bd14ab4cb262c10a15ecf73745b9afb82039c03f0660d20ae5ea618a601a9d6795709e4155e9402cac402396501bcae324b302f50bcf2dbaa28f997f046b37c5364a18ac257d2af6abd82ef4b8d30250cda02d4ab5adf6b91acf0b59ad6ab5b2867032ead5ab81d2aa0aa997b 0x4d556078d71484a5a6dac0d82c136cbe17ae592d42ff80f72b5388f61402c1fa5f258866650e80828b8bc171e026a9e0541a508c886995b150cf25f58a174dd23815e3328020e0147e8a40ccdf963540c2863704eb7f418ccaf37e418bcc9f4cafd2c46bbeaf2aa57adf547cac1ef89ee4428cc58da43178930ff5514c115582)) (n (l 0x415bf010126218dd431f8294d96523930c76198296fd5c15170ca2849bf654b6d8607009bcb17bd5b4f115561c62841fc9a85082c7901444bc12c55826ffac00bd5abd4b1b2c46b142f2abcd2f38bcf283dee16319a1672587d4835a50e7c1a838a1d01251992d2359221b457014100d863d6fe5c117af5045638506d5ac4246 0xada9580b6fd5ae533367ebdb45c9d7bd5c781078241370166d5170b9bc94ccba4c50492fae4090d2daa42520adf808042d97ecafb4b95a864a4063b0cc8dd4264c5270546c760ae02999308de2e37a5e917aa87ca444cbab32a663c36023df48dfd5b856696854596c9ad5c04c8331bacb477161859bf697db5c8121a5b5484a 0x552864f78c58d46ebbf20c962604d21230cacaab32aab03c7acbd629608f20687ce3757fd4323a04702a454520254667caebb82adb06c5f2b7fae0abd82d8610fc6a9067040c329a299555581e003c504a2d7fed282fb0c865b56fc041c1209d06336feb75418bdbf264d1bf8dd431f8b1520229033393e0942540d6c2452226 0x6822175c2e2434af3b4502b666cc4fb9b4e0d413039002c04bd62ebca375808ae22458a57945e6d79d5e7d472b4a1cf8450e96c2d20a7f0cd7825db858067350757a6504d4cd596351bab84e49702130848c32ec6b844ccaf069560788e0194dd62c6ea4c0cd3a454daaab3b810b7250536c1b0c62df4b7cadfebd82843e668d 0x60273cbc3a840a517ab1f8031a60940714f8336e7294029c2560afa281c4a8cc2955f0683c264baf500e158745adf68045b885014130cae4483ca995de50c03199be5d86c40967bab22a8c6ac20307a3c5016dba841ec1f259267651cf86507d4fe0441550480991d49157fae0eb90242520af6d55952328fd2de96d4d406603 0xe0b9b66d7834ab03c764addaadc80e6701b181ae16bdb2843ea1a86572841e552b4300c3e5d864b3e059193049a80b8610ad6e444788cdfa02ccdd88176e9420f9e54684caab5b84412084fe52aa2971bcc241c72969439f12a112f56a1d158724a0c2962a44726dd2f0c8ec70a9c651b17faf6aa599b5421505d4294152e19 0x703619a5ed9421f0a1710bd02f48a0f79d8848cdab3eaab03c19cf376bc3a6b12421b1802e0ab85af6ca10fab0be050a9162a4419cb405b74a107ca4a0901311a66153ce13ca8b372990e671d552c7eb212c8120a0c865b5048a4448086648eb885f81410478a6b1965188ccb82a8b80f17ba95580caa978a094949432d8ce18 0x97c96e13942a4056ce6f508d4d2ac3935065647532ab848a55f950380b19b58ed0786d001949665584914ab58038cdaaac0f0b7a91094032f9bb5ad1141ac0d833b6c017b65087e6e53f8a0f8b833aebdd53c54f570af7803c33a63b10919b567d556078f71402e328b8bdd652504865267d408dfb8a14ae4f855c3271d5c651) (l 0xcab03c06864d4b058e0ad5023e152bd068910d82b76a107bfcdf54ccbbea58915ea58068c71032c52b17a83df8f013170db23e58f559b5c017065c2170c5edd78a5087de324a06990a048e139d57e16be2ac0f12428194cf3a047c2a4976bc79f0293e81351936cc057005c197085c314cf1833fcd119df0b8685107c52843e7 0x2c886c55bc5083e6755896dca0e3128af4a2a93171c40eaaf22a58c164a507be4d514f04b862e3c0817f2a83f82aa88b86a8b867146c770a0d2827c5aa8ab542ad6e67dd202d0f8a54fd5b647cb7fae02b83ae12a1229c67b500824cf99c222c33de92547aac6abc41a02499951619eb47abceaf42bd1a83deae6d5bda75e198 0x4ea41ab0e5d43a03aa1910ca0a0822d5e9165e040658a0aab0b811fc58a979c5e7d7a35e9578c50954f2342f14ce18e23c408f896464d42446ea9c756f171e041e592818682c681d32aefea46493a81d7b358a963052df60f79a037c2a67fc0ba60819cd8a2d6b65164c533f62c14080cde0cd60cceab9f12edcbc215e96f526 0x150415daa39e090023529c60b2af510f48488a250d09b3b496a97c7dd72748c0042bbbae16ae508ee78c275b9826cbf215df350b1ab262361ab22bc42ae14204c5d70ba3a010182c683ce139d5978cb3023fca417b40aae3cf8ca56e70185bb51d5485925556a5525abc124d4a093cd6b75581e29876ea1144ce6b3f28e7c728 0xa1f338add2f0e9c155bd25033ddc05f994d0d87df8f1bda2088e7867737806d325a84aa1ac2886c606b82ae16bde2c8aa10f8b8bf54124d6ab12ef141b5d205c04c9f8c716f5d00d0b8fff511528416b06ac5ab17ac68bd32f54a0f7d60a01108a558730ab4a0794838ad52239f1ea142a62bc423d9952ad14be570a68a94559 0xebee9aaaeacbe62f02ab3a349c4af494c341320d018a346632001345e98d7e75c8973a59618fae40a79e24ba7aee6aa19d97a7591155d5e856165ea161858e160e5c711b2c60a09f54bc8a854b4028f94d159704689d073705756102445915728009bc8571f5d394f3dc95c21a2348e8162bdb3e3d4258ed34883c368ee16041 0xd0e290171d732ee4c986831a3b08bee6afa0a311925bd57495ee55687008a415c26b6a5685481d87f52fd6b7515e067f2e0a230bd6346e82801fa5433d85af3c5f356485869420f57f65aefa3581542274cfb358217195575c121428c9792504e06586164658d563a5ea97ac5eb9793558cf0a16285cf2e0b69551ad0e011484 0x541f4022f455752b48c505cab428b95674f9a9a4cabb8bea0b220e490320f99a3f48c0cc90b87ae0eb941c5f5b97d4b92ab8ab9eae44b91ac8ea79ac1bc417125d4977655c805cc57c01a3ce963127156497495ee54c0484f357e953119daf47539688a356504ff895050c34193d5302641a0c83e723a863704ea4a5c520d160) (l 0x300293ad6a5c4a57506976d084c7190c6a2abd6d7ed5d0148570ad386b9aa841fad2f2cb5a2a80bb950b1c22704e5e5b080888955c50892e2a801fca2f40ba879112ae29bb50d2699d7cb5059cd04b8ae22cd0b4829d460940672b9e7ab56ba9ae7aa89780bb4ce4b5931797568e3ab5bab44f3da860b43ace6a19088e589597 0x1a9ca6a9715735d7104e8d2db506aea5236420cf9f2169c5a19000a8694351830fa81564cd2b885f5a01a7cbe0ae39ca694d541c47dcbe5a8c82990255a48cea8dca9a4f2b4919d53ba00293af9e438a692dabaad0d90320d2388ed86972e08421a6d0f2c38a09a8fed5d014c57291a0aa81fada867b7a2a833abab5855a91a4 0x8fcf355ad5351e0aadcabaae76b642948641413ba0a58317815883ee504f609d494b8a45215441acd521bc5719420f0d0e0d1691504a9930d0634de7454a85e9a9a6b0c47a0b0ed965bbd6fa5d356ea067f5485c11a674470f286af7dca51c7ea194df52a07050d31807f6b55c01a5f388ab1a9717a653410329d41905561aac 0x854b85212c146c14d3b9684b528cd5fb5909f7ae84a532919711ba50ad66caeca1955ac089598aa1220527d06bb440aac29a7348ca0725a3cba2f83f068342eb4514d6af32b71140360aec6e9ad4d4d0a1adc02390400b5dacbcb33aa306495bb5a456cc597158a5341072af85095a28c87ab5abc05d8bbb08bbd555d72b8e5a 0x6bca323660c8b615317fd85d2173d5a0d42b59e2ea8a033865cd53201078275dad75f3cb28af3aab57d1cb922d05b44ef98c4933d29468d5a45451fa094375849c6c3594015ccb0ae2d7d659a15fb4c2ae35052b346b4a132960602e6d71c446b282c9eb20ac86bd9abe6e55cb572c5aeb04f9c50d578c41a11b4b920095d158 0xd4c6ae5a9a04201b1d05a86c30681913445e559e75a0146ec3a0d40675f062f95c6d1503aa0e23f5534fd25e3d3e00d1e74ba981afc310345c6ae1a9a8306b31488a84020426032af53261af2913b34fe58b60eb807d539e1a7b14410ea64c23855a1400b213533c8e3a451c720d029d797f45d1d761519fcc0082fcf22355cd 0x49788810e7d4cd4f9d45a0d450f995404496a9e396a8420141b1d05a86c3068260d11795679e7957515a21a9b0fc42d14a8d4ba4c46a4c5ef83804ae8a11a8f1a8b174a8811741aba4a5cec0675936ea286cb41eb7a2c7b2e3718ab80bd9447de047a06a1ccbac26a1a3102e49fe15a8237baccca2d064506a873cf2b4f26392 0x745095daad5f622934441511d25d395c157abf515b453503f073e42aeaabe2df8ba12d26b32ae6404146b921448d53a6350d9e59778a26f5089730350b9a930a89a82d06a751895019dd25f595b25d697445de81b2d556e00295b023d065d434426ad13100fc168ff0a215a90e78b95568da35467315e81d408af2b33286a30b) (l 0x2c70a6aecaea5794f2aad3aa3f691608450f59b7a9c46aad17346adcf8a9ab30c3f9a0b85c8a355e8183d7b0a8c54a82d2173d52bbc2b5fa2e78ba3aceabae2cb0083e482dc8badf559aab06d373ab292ca2b41adceb97ae5ca09f3cb501a279e167a504d10b5dada8ab57b67c90a35f50a2531a86cf6289bd4225cc390513a9 0x19d31f2524b301b12fb2ba4aebeae3a9a88712eab6b2525350b9af24315728a835567ea0398a7532459a967859e95895c717445edd6d35e4d06d33f803906d7374b13aa8400c4eaafa86d749aa0725413fc439dcc512b1f9922cd4abe2e34ba12d26b67a98ab924fe1cc542059a82d78c41a0c54d11795679cad5541c47eab35 0x3cba0dce90133aafeb5a3201ac71eab62519867b977b0dc6b4946647e95c482bde2f2cb95590036f8d61af443136b5172968b56500f2cb95590036f8626d6b56557101af4c1984961b6c603635d814227357ef01625590d484b23afb4ba5283dfaf2e58b9728e7d02a065650e579f573d77e676b732b90b26a82033036da0258 0xd50cce651b09a945a0080086ef7309a6179b8c147e044b4d733213ea815c04bc12ed2b72adc2a06c40f3fe97d751986b037595c0cc0dd607be06406afaa9a4e9857209f7f2ad857a61acb40ca057fb29072956e54217cd1733508b96bc52bacb3083d83e8965750412b2cc69351cfa3510c0b526a9d55a2724e595128210f153 0x301c2ad71451df1e988414a909c9acaaed504112266aebc34b162c5cb242c9abfe2e9ea0f78b5ec8b992e68bd32ac493971423d2afc0aeaae8ab49a2d43f53b1b2ad647dd41749ba95c341342b72ae82f8abe6afb2a3f0f6185815c0571f5d1d7ba5b5147e46b4c331d35410cfacd6a52aa006b3d3a28089a94d802e9d157ab3 0x2cc9734b3ee5a180da5750504fea24b4ac4235e6e3d72776a35de0dfef8d504610bae2c10b18a0485c837d8c02ca8d75a4206f7180e0b3b1b32d647e5437ba0648444d1ae72e699b7908b2a0de68b14d71a4e535be187cc06a0a0ebf266b6d043fc5d3d7695351dd2504fd12266c166b5caeb8078d5210294b2a0a93270125a5 0xf52b47ab44f3028c4435b4b44d7d8381bea535ee8214a3d824ec4e8813cd2818fc2bf6bff2884a33f9a4ce97395009cd66cebd42b7ab0125c5448c9ab80bbe00fd2b3a22e5488a2558b564d593d473ea1583ff2ea2ade2cbca21ac882b9cae70a0959d1a40d36d9560a670b9ba8feb8d415277d68c0c40dfe2d16b8a09821606 0x3f36a57614ec5643606521eaaea82e8812fe4c15b9c2ff154284571e15621226b82dc056fd76857815033cc00770e460ac9ca4a797e54d2734a685792cb800ed0bffae76b9d2843efca9a4e694d09ac012a052ffeb9dae74ae13cbcb192c1094960a005122679dae74aaeb825c050c9aff0006e92aedaea6b5d6c1649cf8a107) (l 0x4ae72ad98cd56a536260d52e88d04deae02bbcaebafa8bf02cf6a3f132c42e4cba72f82aed2870b564db981ace4b1429ed7314020a5538a966a2e30aa152361e0e0e169cca36161f9b52bb0a762b212cea95487aabaa0ba204be82e23103699ad1b7694385ab20feb0358a14f6a6c1c020a5538a966a2e30aa2d0383ab841bcc 0x52d4c30d71c8d8ba2b774cd8a01945595cda6a0af37013294c4313e85d8576e50311fa198a4a9390c4fa17706c2a990387a6a5db96a61869d2ee26c560c285482a83e070685feb2f2c96aae2b75147ddadf0587963058f57b9592164a593565259557c651cfe55d554007754504f515ead7aa5080afae8ea222dc403a32e9ebb 0x2b87ae20bb1ac9a8d2532db564601c30569ebaba818dc151cf1cfad56e564f4ef280c5d5696a113d72bb5ae76aa0b8d0d3169250e26981451fa254126c8d4eabb8bd62acea61ea6ae9080b0ae92a232e06ba508e90ba8acdeaea28209356a0aa4a9390c4fa15aa5c3576155591b1f1e4301fca844e6c6c55a2c96e00e1e5a773 0x4173fcf20e2ed3d6063fea5924592ac8d93b8e5372a876d5dc1467f002dd5d400f7565ea9cf39d48811af301357f3a856b4b5089e6c500807272dc0a4ae7105133a5d4c0405aa1885a2fa966e59c166f56995a95d8d6325e78b9a288ee3705d5d42b5a5aedaa09fb5860cc2acae6d350b99b809943f25310cc1885a2fa950435 0x2f0a8a7415048079f4eb2c00aaf2a0944200bbac28049945aa1885a24a0d52ec8a941d65e7973e80c14cb715d61483a6ad26a031755a62827e5b6c681b2b2c2a01db173c51cfae578fd0bd6aea4a1c4cb12e94a23a86712eeaa92a4e5b823743123b52d17d4b372dcc6995ac5c3d7635818ff2964a1a2ac92052b2f3cea9302a 0x8386936e55814b0bd52a43082e7cab5070d26dca59258146aaaf257507bff157686116e420ff3ca7259bd60355690d6802ef4d42a41b334108dd63558e175351e7e93365e58110c308baadb958e7deb5ac38b80175417d4943215a98d6a05fa975a5d39401b759504fb055a94c3d59420696baa2b78b0136927a59174c512573 0x5850df658509297f46a3f059855a40c8d979140b1875e4a0e36d416965d554e5f5ab698feb5aeab4f56f54126cecc966d022b5a987aba80368b5fd6bb7ab1c59140327a59574d5129742f128c612b03aa2b40fd4bca2d51af003d585034731e9d75366e0ac69c563758e17e3557927acaea0f7edca07ec038185928054ab4372 0x7955c0166a255210070d229009409f14da5ab41b4711aa8e44aa0329052b0cf281c3a9ba29a0248261344f94aad23858154da1b32722a0840ce7d0f5e1cae640a52b807bc861b3f071f185aaca01dc158e0c5acaa0908e86a6d34250cb7cb27a5d569abd8aaccba8ae9caf1aea0bab2ea69751cfb2512d6235f28e416518aad2) (l 0x6179b1681cac6d5cde0066fc1288429e452bc926f075022d1a8045ad82573536a6290f72ea016815ada7006053b48ca3f31a3ceb2d68db9b4f6eaa337864434f2ec2ba041c9d5568e787234d8b542905d4bdc2d52b597f6abe0b9f2da7b429e7492b9edae66c422cfa55452062c31cfb9514941e5b2a113a67e1b154e2021a31 0x195c815b5536be9f57102e4833583378333804f4938fabd0c5171c508188ae34b64aae0b8928aaa89fcd34bf1283e9ae5dad47e1087a167c508864b8dcfeb470f39fada7b4a9e639a88cc1f92086d562c58bd7104786f06d6d4bae22b8bae38befaa849096b25129a1f20ba1414fcde0d40fc88b20acbad5cab1e6106ef2ec9a 0xea21ea1f41028dd64958b961e00c7291b675d0ad42f449405ab214b72aa31ec51d5166a0e442280508067bb4619248180e460e4eaab36c6a8baa14d2fb2a142ef55dc586b0ad20f816a355addde30738addeb99b101ce2cf0796f2d0c7cb259df2e86b69edab812844e21c4945750056ae54ca0602ba79966e21ca0988f29fd7 0x9fd5424cc2ab80201457b1467ff614ea5b8b6eaa1fe1cafcd405b4ce74891b771b73550bc17be5efd458500fe15a0562cfb154c201bcd84b40ab74a0800b40104e9860d7257a138ae28b8b2e38b8f2f20ba34743b95ba16ea508bd428141a8a1ea204a28c0183aa0e5636dede159556716b3536d6018d304a3f4c51ac2010741 0xf286b9346e2ca1248578d5db5197e1e5242872f300a0fcc6e1cb3fa86af4554d6a424d1bf2811b830083503f032cb2b3abeb2ceea148d1720a3e54d28499841c00474482879c01b7f6f4081481ec56e97055c19467fa6d47546a0b35162fb4b072211d00041b7b06935209715424100485d12a6d5c07a4b811100b4ab8ae3ef4 0x62508ad6f712bf4e486e7c6e6c302d34a020dcba3e3c7cc022404ac922dcedf58e547a54f29a85f158259417a6acb2ad4b01fc85d97f65b295c57f916a751cfc2500c2270c8b6a02ad64ab940c0674f33ce449c487a92d1a8421b52315c4f4c40ea37260116a651696e15bb56eb53a8d5ad62a71da86a01d4a9a34db8b7a29b8 0x2bfbb940455c18dd0a072c082e3a15684533dce3d0e9010e78512891a460b5ede84bda9baf368e7401f40224b50e5e3756374e04806c55bfd6f153a8d62857e3187d1a859559753a1481ea005eba8041ba35bca1cccbdaf48a11531609008733748943508a04e85deeb6faaf8a49a37ffb2d8ab7729d46b142bfa7962cfbb16 0x61510b19a9a06f03f19e53b15a02f79f75079b0a019fa054facc6bd0228be2b4fa8fcf794847401ca50039a42da7b929e6062c333ded84489f2c7304bc06b5c5f60e6451fb91402032d50a4b103e1a8b8b42ab7ca0800b42114e985d95e8630b8d2e40b912fd0ab2ad203d8f5aba14e81b000b168023a552a1a65b2a3f01d4c4) (l 0x610135fd6d85b8d65251f8753c551796b55213ecb50216b2ff95d296d3dd1653a455db504a06039a79a475367ab44dddba4441a591439ba2651f042cddb99841c0045f2a3a593169f5c30c1afa8b8cadbaabb2ce8409632b4317756fd528472a8f2c411e1bc2ecbd32a857195c6d7265fa56335018e005a1bb353c82bd5d210d 0x30810c08b7030b315c028c2fc5b91581516bb455c351accea39f8ea8df9bcb1bc7014b5628c0ba62da7bb2bbaa8180f6ca749a866e7512b3a8d8a9bc35e2a09add6b2ffb53cd43b9da86a1bc7429b299377e0094cb28282eb742a3c09ffd1af016a15461ef2df4b712afea616611f3549d6a0ddd040a5af4e108e310f5b88768 0xe594de0540c0876a659a94ea368b599a868551bfafd4237b2886ba5ba956b7035473f294635d3d6d3de54f3a59462b9e8da8af9b45482dbc1841f952a9ece0d5a75f816fa500e9cb69ef0aefaa06041a79d2aa2958f244a4fea312d16a0827b537a60816085ad54e4c02a1ea4b5bca35084371414ecde7b6a46eb0e086490b0f 0x22d37ce213d285a2b582ffeba82da7bd2daab0160bf809564b3cb53cc39f802072d2ea3960f646451e91068df1afb5094e5b94f63f86e16929858a288602c37be37b66f02563f16e55d9071f4faad31a55b716e15abd5e0540c087439d98833cf532844bd966a5be540221894e8d1bd778ab0e398156adc2e75c20196116b2ff 0x6047b1d287470958caede17f594154038063f9112e3f1a7537fe309550b7b2873b4d8a01f8009b596ec5af15880e7a8ada7bdab8bf29d30a414abacb3cc960006b2613e1f3140f5ac546551e91bfb1bf772683a18df99f84a8a6fbc6fad13badeb53a8a1bf7d438d8c2cc25256500c23f2b0561ba098bf29089410fcda15030 0x29f5e613f2a704c111be5089a8d4d348a83a18d0d2a254572f253894fabc8b7d2fa5a9e9f75eb0dbadc659d64a08ae10bf1633a803eeeabfd2f16a01d5174d504bb8b4b2c668127ceba62805d34703c0d774ad4cac32d04adc03a58e05a5551e9550b572691318b282f756514ba2fc86017564dc9557924701cfe0535420f12a 0xe2480d951288ed58a352ad62e07a5d9aa2eece0bbe30e96507d783fcdf1330a711715400d0544b4b2b067fb828a9f7d50f415a27bf96ce5625422380af61ba5629d61ba138a302ec8e23f6a1d3c111c052c5f137f828bd3aab43d6cb8d1bf5fcd7325e11441708867675ad546a5c25402b7785ff5750510c4a8e20d2a196e918 0xe2caa34a340c51ab5bdd66a508ae98743346fd25a50eae49952cb8a23048000deeabb25e16d2141f0384ebe54e1182718634456f974061c01389202a1504d44b4b2b060a2bf6a7fb928628d5abd86e958a75800db4383e6e977c5d60127fb93e835d96cdbd86e958a758c514b29c49004a0b17a001d4cfd1a3bb97141c1b24c8) (l 0x5e1d423582fdca39385e5d14f8312a4a2f952f80b2d70a362e16b57afdabfe2bc4a91ea4a3162d5715c9d1282bb61d7da322f8ab01202ab5ba8d6b862d5cbf62ff6af0aa47a8a8a58a29e9ab59a9422bd86e958a7588e81d6d8220d470ac28a5393f86e9181764710943f6a00bbaba874f0447014b177f98d1bf55a1f1379d4a 0xce30374e951c3f041f13881e4713e3c4c94618aff28d7f502824008443876083651d3e6105ca9a88947c9754941a86457e369d6a050483ca935c39522eb855ade3a3f468e995901a824991c3703df1c3304494d7140b3b8c178ab28a7105e3bc1387e0e05c0c6170e5d955a0b99e6aa28f962e0bad72a36ab86ba9ae3470977b 0x15a01b1ab59862b047b1cf0f5f5962156928dbe0902211003700762469175d284db1bd4b1704dbca210655c55ac97f0512bc68e22efabaaa924e25ad41c471285d56f957f0dc074de02a11140662945b8eb9506170f5f8bac57ef57fd5e4567891ea8a411b95e358cd024a8161e4f60e219ac7b5b58adeab14eb174a83c98a5f 0xdaf450716a4b8c5a6a3b123628d7a834b5e2efcbab2e95841303eb515181de0441380e2d66b88ab8ca0ef9d01798da8e0a023f157554ac401ce14a2797f11ec2f0bed6dfab14eb0715d75ac369b8560ac629e8251f9835e0883542e8e2983a983adad45f4b180e279bf5b4170b5bf95ed47c0f2ce1579ae1cb69aad5efa1b340 0xb6106abdeb8ead7cbf175aafe6a025a00bbac2be5e74a4b3805f65472500838bc62984f831cac82a46afd4276f125467efa5d3a5dd579578c941d026d74e8b050716e757a874ab5483e9d4a15fbad666a1ad500fc030084db1d891b14bf95b05d2b7594ac40fa0100906d6bd51c57105ad17f25dfd7575fe973952c874a714e2 0x40e7e1d9f02a758e8fd0e31839b8e244c842e6458f9b9b36a4a2234c72ce8b4159a858e0148fe2d2ac967b6a58b826c057297825d8575a5019c23fead6ea116f3c5fd571453883ca3a284fb3c613dc4a18752f861558090735c4d6b65fd14120eabd2a91eb2a698e851a38be28953cb07ae28aa94941058a362a593b0c62060e 0x2eeba947d68420ede0ed6a594021c6f5a61dad4b2a1080225ec3b3bd15a5140cfba8045a5bad2ea5eec328cb815990ea17500ec638d69b11748223146fe955e614e339c60045b760920c321120c220902dd009d2a0178fa75898cc85e695b10b3a1d952b1040a0239853091a6a756215b35c0b62973206b7d15aada01896a047 0x82858e4582375222d84530b118553172f4b2d32bb903b980acc852eae37f508d6750390ef4d57b45d22c5e6c41f204fe451e76b76fdf52ba96107771c83585d5417f671fc5d6cf1471ec030d8fa2b91c770bdb7fd7dc5d594d0510ac30afd2841efcca717d739a5208846239148651252ea05671cc1dcc08027b696588cd39c5)) (n (l 0x13d46aa39ca71ca30bdbfad460df5c2ed79c504daaa3124904a2396a01e1d1175229c9f7a6af1a0f066b8726c725cf1aa5542070edec90000e49b93b0948a8044cd877f3274d2b008c62eeb9d548a80bb5adfa846b17c549a825236b8e22a5569854481e0c1dfdd2a0dc60376c9d34b1a13b46303bdba95ceaa4569355adce47 0xce659ac5a4d67753211e28ba4d0ace9283e4528bfeea69c398ea4d62e5043712a9959cc31cbf1cbb6b5f0752a8c61e4c2fed70d95cbe85465e16075965fbca72dc72cc187f48a1e3c58acd001102534ad02f54ba9401ea0f7aee4afa02672bc72ac3e3877b229f615d915030f16cbd56fd87037caa07bd32bca2faab6b2fccad 0xa3439c6a6122c8e01601320966a857c16f8004a517625d9573a58629e6810f75550703d6c33c7d38cbd9ae30b8caccab0c269d40e54aa8797636b6b00853e93d27e728b555541819cdf37abb12e2eb4d2cfce516a049d5e59cdb1404c9a629a539ae39a6dc93a0ad1013399e94d7f3564d2688f142fec9ff045634a7d03cbb32 0xa08a0b07d1166659ceb364bf82d32b996fbac640695f01476942608326b2c15541f2cb08c057773510c5fff5ad3ebf629c5a27b456a3551c536e28c6e97d72db5020d3c9a56b7fb94c15e89473cd2fb6a81031392bb3a93083cda984dca011f0fc2c469e538b44e59241620bd6201144cd80a81be5ead1ce76aca5f2f3ea6930 0xbab4d50342f683258e7d807fbaadc57079e0cbeba88cbc26869deb5a82fe80bedc92b095b5951270b13680eb08c05767951e2b08609d52d315029cf7478a58aead078f2b3fc3a87943c38cae22eea232e5def5ace799905ab55f552bd75a89451e287a328c8f2dc2739de9181e7c30ef436d9b1aeccbafaec4bb52e6aa10fe40 0xa13095b855160189ca55abc1335ac309ad5039536a16ac495d35a3cfa4f4f28a8303f5d571db7cae1aed0bdc2e3aa11d58a81f75da80d016029ed40b862d2875d5c5fd0bf657215069b8a0f4e965546463ab5484d55aabda3a06c8507a31e5866324e8e7f9aa3042df61d7c196c19cc9e20680a7ad32d40a5b17403471d43d3 0x71d135b0a8d661e48afb2545c1d45340b89e1dedf42887518c1beb9ada986bd22dbaa4918f9c5f7541289489e48e4daa1eacfa2ed4a01b59416642a0c7a8538a1d0f086250b6506883023184c624afbab2ea7c02c680aee16b73a961b3a1630c5318b6e62ed2b712e3ea11d580a7b6b30c5717c1a3eeb90a8347bd4e83a6b5f4 0xe797df53157a652cdbea8144a6543990b146b09455523f594d344bb32ec6bb5a9479d53a3e44a64a750091c5cb609aeb13eca36504b372f76b0d79d1b648a8e0fa4f454140482d40b2f695ce575176b5230cc28455211c285a8b603414905a749506f019368041d8f942d4a736654ed043e23ab014dad3cb712ca49904d429d1) (l 0x6028c5d3040680b5b702b8ae74bcf9a18b485118acd6b25019104a1941554ea8f85211d2c12a32f84c6d01d74c010f423609b4a97eb61920b9853a56aad4e93b861d237548001acac954e510b5507c480bd72d3abb5a8cbfb42dc0a10ff86d22becc257f25024d48c5fe533f05a996d552ff7d733950ce22aaa3db4b93296609 0x161d471d43152a16a0f567c5466f1837d70f3382b68a29aa794105912c5de033adb79d3f1d3b256b494916e7c16f6036cc63c4d6e75861190e09afa94173416419fb8aeb2edabdeae46b0901a4dea5b2ff42901607470189cb594d10897552838674ddedac74a32fb25cc4d581331e4da010f423009d33134a9d532980af5c81 0x5dcb695465f7554e3a9d4361bca094dac024752dce092d32f995e695ab52fd0faa1d9c996b9ec0240014448d661d66bd6a1f120afbca32fd60a1e4cb5bd3cb72aca4ae15fcd6a3eb8632f4eb9d2fe2b852f86fb38e50cee1876fd60150a45320b7ab48c2815491c39016a9c1442045f75d0c1a02c05ad0b5380a472705109311 0x75a8945399fa8eab87a790d7de5dcbf8160d5e2973c5197ee352ff7d72d855482de09fcd6e2550a45547089c4c85ea57f554cac572d4adb15dc54cd3cb05ac1ca602b7c89a438ae7049761aebb241732bcd2a768085332f81772568ad229d531d4f338ab1574df0c4cb35863afa553c4ed092fe851c500028159aa9caa83e241 0x75bc75ac253915c5cbd0a849b1c87af07b353001cde2929a80176a5087ce30082c3ace88cdac2ada25aedbc0be70496997c5af36bce2867e256f907af2fe8eb19a6569d6a354afd6a13100350bbd704ab25611d4021fa4d4549e23abe69d577406ecc0417ec46f321fea5361125b98aa655adc7c354a156f4515879f07771d5b 0x6a97a3e35fd947c510b39c8cb51ac20ac968aa582562bb526d5d0190b620008103dd9933b16161272fd8bf3a8f0715234008761c09b516a2560aa5be66289640b17bdaf5b5e7648ed6c246bc6c09f40e34164ecaee0bcc2f80a81a0d6f4026760c75fc75ec64787b7445981b3aee0f165df657217b7017cbaf32b06a9d730fae 0xb5f55d617875f4563a46317c45b232556407ca445f52984aa73e75048dddd4227cbd30810d6c4c210238c8397b14a93b05c3a84334a8a81013dc7c8ec797dd90cbf5280c6af9bfed7e85089f3c54680116b4047ae37d50b292e356e05521432a4769f68bd2a990f9c3785c8b087ee6508fcabd7abe9497d8243504c6aec2e405 0xdab04434460002e1262ded3ae0f580b718769ca222b15e2d94ae8298a3c38aab75468013e854c500c0399100648ca23063198535a9abaca984a0194971ab702857b055290a1940fb4c878314d858e0093a11ef8ae30ed1bb14767c766dd820f7e41578755ad7d4a98a0311a37446e8ecb9f01d9353581281379283955216e810) (l 0x8d1087cec50a158a86c10fd4a7eae496545d82e55fa1722ec2e4851f146aa90a2d67392d5f2f17485c20142c099292a08076d0b80011a5400c5abab78910091e5ba57b0512bea2eb8ac9715c9384d65452328f8a2d67392541075c2d960b5c671b6a0009da0b8057462bb5c000a6dc73664051bad2c20aa938957dd5b34e1be1 0x14750feb6886425a068573dde4ee3f15fc97ee5089fdf580bac14c87ec967095176a927515b4fbb5eb17ec504fddf9613012912523b7e2d52fdb3b76e381efd7e28c2ecad94edb9275ad14ee500a08c1d4128aa0137af298eb08a821e827e827684676cc76bd2626f95c2a4ea77284432a90b74fd2f18a64afbaa39fed615553 0x42273bb6d11583df8082b15bd10006f68bb35caacf4bf4ae45d85c96a3e29059ce4e584c05d32aa3bae7c1532bc5af94f0500aa4e394207e2a6b00c2309314343095e0904ea4a5c523ba63b9e3b96ac543e1a9acee3b9c4f82a63e6811c576102ded934eb855552016ebf8bafaf1ca191cb40a4043b181bca158a96c8ee1b2ad 0x40251e4a6b71d344064d3201a1f398844de5aa928ac644cdf0c4cc2a5c987cf07cb16c97c50c2aa40f8e7fd79150082493ffd6485c12cf8bf5ace72828296f02b218c9de716c97fd9ac18f6890ca467afe6bfa2d54a5d7e15051de016331184f2cb2072a8ef195212ab8f53592e2b45843f0cc3bbe29f72d2fc96ee528d54e01 0x572bd9ae756732971bc93a095480276ff4a6439b6b7b2f5ebb543576172828f8a616739597f75488474c002342c400bbf8ac38a0b3b49a8d043870c95c1deb578a821f4cc06f8b5a83f652b01a7cb43640c82919b264c01401ae1412c182be858800f4e65e294133423add7f8540ce682b433543c25c5869423056d98827681 0x533050db0a0898146634584268fc82df813f76a5c8077fc7aa6983314a50fae4a10ead92a4214952093b0ac7f0a130fe23080601c0fb63bf62b1fc287df1d818f7c9e4400bca912266422ba50a907db1df71df34bcbfc2958471130ae8bb2d15416e2ba50ae507d7732817d9ea8661def7f0bfea8b097d58380d9b5df8d301 0x355c05610b9cc41940bdbd438d5b4843fd923b97b941afca8afd7fb5d5570379bf1460f655d81308c104b196c85b396df5053d05ed08c02b9850089e7155bf505dd0657fc8c87000010ed5b356cc53c060d7eb85bcdc46c5262a88c5295518eb8637cb156c7506502e6f16a762d66d37104b07662ca8041910c1da0844d48410 0x14b26b118434319530d86a799215a7c7af96bde2d25dc421f44ffcb7eade4b2a20af628fa901f0d506af22e9d5a7d6895ed5766bb457a0c304efa29cb0b9ceaa02abb01faa5d5fe17fa595d62759697a4564806eff8b81c4de6c37e2f642e2385616040689532cb5b355c055cee05054d05fd08c6c4f81e42c895504051554cb) (l 0x41445122aa0ba71cb4130ac1fc3894227081ffaa3093140300e632b9129ae1622e97628aa6415b5db8817b82819eea009d148b0549b512287d3068b397ff52b0d138b4c9c282888a08658b290400763805880334227321de2fb24ef2951602f5ea92f615061d055d88d56b73bd4183423e4d79e51b1000ef1c0305aa52d05c70 0xf57aae82b818461d616230b6015aa600e76265063d3c9796504844ee378086f50b81c4990e11147f00570ffeb94af86fb33391d0c14a1c2034051b9185d6f8004e2578c505fd2800ca7014fe586540450a161a80412917015154194118ca885766dcdc1462142c35bf02e2b980d3d6629e07424e802a06e8011b411b82f3cad 0x665b4875941155eab85f5eacac810d8d582abd6520fc00d98ca52214a22500de8a67b8b0a506f015b5fb5c257445b881c0ac07bb0b07250f0abd73750015eab451a021b1a37eb2fb2a356010f078f059fdfdd892281fed88bf106431aa4542c16c305b6076246fd754e802ba065a009a41bbf4a10dd1c02c6f443009ad5e2e6c 0x952524af541736ed5da960f5da176d5dc97735e857eb5036d3c2e2d9474a4449526d5a599a2538316d4efaf578b538d5b252583168046817b215ce6448b132802681969b8a113e5e80257d29e13235e8ca218a704a9108026dabb82dfc3b95bcb290e02b891348d6d554c94fcb99ae709f24f7abeaa7570dae6596c8c8772959 0xe45058d08f975a0a74015d010d7015c6f7294c314df857abb62a3ebb6ad22b1915c4156c061e2303e3033b7ed709506fe2b0070063f4ba1df00b0b57d1c2297e5cb59cc098065a72a8d0079e9831e82702113b8df02af6001d10480655f2c057f1034b6449b144ff058d063d08c094d90d7e3c3e3c36861628588d421f2dd10e 0x5c19b42300aa425516ea92424bb5aee0bd22824057404f400b453e1bec0d964a84763a9dcb4696588961a58954193627537d4dd57486cd0ea586d8854e550a0aa3c56215c2361772a2ca2b2929888cff9797da5f6d7e05058d3c4e6136ed7dc8ac1ede0f031d72951acc314e26230b4a1175b415305392cb00f7d539551f55ce 0x2dd428bb92f4ca015cee9505dd08f88444afd2944c3dc42aa72ad5aa92bacc6a01000fc1c9507f670a86c7156c25e414cf76c9c5a843e1984d96a78bd31ec422704a0ca14043e1beccb97055017d015d004d1cf0793b94115125ba160271d94b8229c0a1b023c183d4007048217b000e8824c5a109270bd6af76bf72eecb9971 0xabc2e889ff652876347c8f1db334aebc3eb7d2961608642d000ade615b6718a62f82764a8346f1abc92f28bcbac4405b7ae5bed793c12115dc160a5ec041201d08697620061f678dd462b95bf09aa05dd2f3c001047e0896616c03f7785a49b6a99ee0d1a11caa8f19a4c4001be3f044ba65419f61d58956285e59421f5484aa) (l 0x62f506cdf0fa4f25ba1582d792a1041ecf97455b296ad525f63c188d82defbcb37ac24b8169652d8a10a84bc03167aaf92d9821d2f0a9af345c0574d52f3c1306ad0eb05fd08df3ecf4792a70315322832aea587d6fa52c2c1144450015bcc2b6ce31451f0f6ebd139a99c8f238f21a3e478fd9101f72d94e6b41602ba853c4e 0xd7bd1ec89fef9e3cb0a501adbfd4ef58c16ee5062d08e620dba19009df4fc4f29a985b79db22e95101a41c2de500e1cb4d2fe424f40162a1940636cc57d15a2702dd0e04c002061b810a211a8ac130e11010f15a8d880c5ce2689532147479283387e301f76f483142c3c9e018db3174f5689d4878e19b282729019d3b9410b 0x828a09a87004540a01ab9aa03d495407290480a5031012a49a02d4164052d280257d200aa011c02a83a680ca7ba80cad2280aaa900353cc60014f2fbf2796df9541f93caef4c48a880d20e16fac2aa1f9ca81ef5261d22944ead487033d00b45831b0036052df5b9561558901f9ca81ef5a88bc2feb9c9418342201da0b5af16 0xb3203a56c5072a5603b50d5d0dd55b50dd42f3435584d06ca17fa1a28461aace61a2847f066a536c3350c943150c142f54dd05ab0120b1638056a1620a9413414ad300a15b404ea1d612a84ae84aa9c20916fe046a0a20896aa040b39840aa701f5ed103abd801c5951036ab60185ed5032a02fc0bab98a0b2830a0ba82ca0aa 0xe2fbcbf2281368256868a021b3a2f14041f1aa7eb2f57e0e7a0d6ed81c4aa30195348b5862bc4802145ddc78bcb2ae2886454b0f2e65a01123081d2e852cb17ef5d79533c655a27cd15535eaf34bafafc6505160157a910c57495ca565f5d4c0684753abc01507ddeb108eb9fa886a22a888a21a884bd821014b741fa87c707c 0xb135c2a013bace17a39729b02185566c3a281b2172e897404386e7534a44591943cd8005eb96b2b298cf30a42fe12ac1e38a0801af4355129496395b283d7678b3aad26961e7700c0300b9bf528a3ec9679cd0da850ac56cf3784a551fc41d93af62ad80b4da926643b240a4013cd63cce12d522f067d6276626e14481fbebe 0x1f4e76b98a87ef45c0a2e5e10f0821f6c45148142471086976544573c5cdc859972ab04c00b6f3d2433335cc540253d809ac94a107bb0af3aa1116100a89471be825f58498376ea2b9128026810b49a0e80a169ac90e14f3f9c23c2b0d45223883ef97446520fdece95e54122873ee44b095b20523cf691540150fd60b2d5c8f 0x4181313ff8c5d0d42df5c21daad5e0a2830baf2990fee2848e818a113ebea0dfab5b832a00fa02fa10a82f6fc41c775459a9410016bcc50cbbcc815a66fea0228060b149514142cf428252720dfad9c58b75a86a8036f3d2e9ccd7315b1141350b0d083dd8541af5e541d3a04ab115d20520b8d8b998afc6025fc94627a808e0) (l 0x2de66ca2c0055d0b05942cf64d5086dd917a05058ed891a8525207c785bcab40642c40250d4e92d4355b7382aa80c20be0580f0e597b2cf070d5e3d26cd90b0269b210673d1ecd942a50197ae47a2c7a1d40a92eb84549ac8cff31c91408768a80805de46bacaf4aad13a660baea6a0c7a15fa282851ef1742ad840b514ebacf 0x2cb712dd6b8e3723c3135c5540db45ffd0d42df40af00c0c0408c922be257e00f9cdb3e95f8d7e55fad7f15063de955a210fd1c1936a0280ca6450b14a97dbe31413aeb0ed67e2d5e0929f49196d6646a4928f48b6f0ba02cbb22f32a0aae46bb1b459e418d801b0015425dcbf10f4daee58c14f4bb1e50392d1e20faf82e87e 0xa4a0c7824ac9299b538f5d580b2a2042cb4bf6a81eeed0b392ddcaa100e2a8b40a838b2688525163e164292811e7a8c282813f6e2f1c08162d50409c87e371081bb426362cf45802a908b8978b7953f5ccacb2a67fc64831ead0d4263242df6636170844b992510a2ace7df414950cfdcd66b5d2d7aaa0a3d3e590881354112f 0x11e519d30fc22359a16d54022ae491642cbdd5f6acb5c8827fc25784de289eae2f804e98412b7225321c2df6c2e10894315633661ecf61af353d7e3d763d6e3d663d5e41be825f957f150ed427b58bda85e16ecf55821f4ca27c4506ed04d12de81ea70a4a13ff96be42f8abe3af9abe7afa4a001a12ba5e2331327a52083730 0x5d095da69092ee5b89d8bfd5beb40a82c25d1d892948200ca1fac42f8a6a1d3b258b1b501fd33650584ba10bf013fcf658525023dc3513d41d7a1541e444a09160218766b488e34130a64c7ab023a1a85bed4693617084c68c733063d091d03143b506fde414227c9553552f31350114f63ad542e25c95f8b99342a1ae0d7a10 0x25d9bd4007409b425b57749d200f6113e45de8c0974209d858a4afafe46c0505bd05ddaf541cb43c5197f605070d00cd6ba901170940b026444b81a775644b2d412b44ff8081480216fb617087c31ed371c80e0088943e58f6783e7a7f51cd04a0a3a013a10fa658dd8376806ae96626fa6561987c85f157c75f357d25000d02 0x580ae06ba1ccd82a0e7bab2e4ea0cba7b7c06a81cb1caf38071d64f6041a0c1ac96d91d826a01ef62c86d8fd8c9b0fe6ccc12010f54b2513787b6c292c27e15ec1601aac76e5a50f57ea5f31433d9b5855b2f768960def9c1258056a6580c680cef629c62d69a83c8b9b5dbaa215be428a81fe7b5c7d6996bba05fd03d523f10 0x205c7d63c5e4c5fe2c03bf74654e9570a0b2f07892925a2580d68042873819367d71d2a6587f35a48145061dccc19b403d84a681ebb1283a687cbaba839684728504854bfd7a2a87f705ced65e20603050651228b949422450c3d151418f0bd7f25fcd47c043e0fa84ab1dac74b5d6ca6cf71853580bc7c2906a97a0b38bfd3a) (l 0x1dba0e942050496725087d15413ae14bc1e4a901f1602facbe82f94a598276832efaab6923de60afd3dde1555f9f1877782e06be6a86c38c65fd8d62ffc15595dc279c1eeb2659ee7031680eab10057a64051a81f257cb5004d029d099d00e52a110c83aeeb0a0e7a1fec3e28aaa047d10a2126907f70a6c3b5224cc41d55cc 0x824bea2f30bb628b00bad042d0480441510b628ec045b2d4164871753dee159485f02944ca0aed5cad06b37a88512c385411132841b13d42a50a56a3818085c2d576ea8b50c5421fdb9b9c29783c91f1602ec6a09967eb28276824b392f90be8a8cbfe62f049bd7ce544b4101c2efea82a872a177b690c7d159445fc0c07365c 0x4182f2a485097e09866908f224758a2c02ef765501d423b7995db579b5269462a380a1d02173b57c806a85b32fc6ba52821ed00b619597f3504d7d55088244251a1121105dc21e53673c5cf9406508dd577f4055cf53f60bc5244f7131312cf2a0cdc8301c046751414c33ea16b32aa84f684be80eb9d2bc5139dd6e20dfbf92 0xdd025424379b5dbd6030cfab5064d469d065b72f5ca598068e5d31428f7f550296120aafaea08ba210c888b110423c892141a5d6af75ae5d6500362122248caf20ba005065a12e7cbb6a89fe2122248caf20025d1064657b6a99ef46aa3804d50b675d9974b5b4caea145bfa2fc8a04a8226810b9e2c04145f59423f4321110d 0x82cbec2848ef38bb828a44222a8264758b05d06840c1795252c408f94210255a514ed041f09662191da9c8be144276ca22020b2f2e241cb4caca0f2282124a589d65aa0c3df132652391e2df0a08289d7c04adc10597962efb097c4239932af891d72d5be1442664bb6511010597942877120e5a656507ecea8df927d528b00b 0x9cb99074dec14b34718133dc8f42ea831e316ca64fc05801e6d423b52ee0a092cc0a147bf3ac5fe05ae7ea2c23217fa0bacb4becafeea08fa125bd6a8c452232ed2a0c179525ac408f947204210c945022b2fafeca19f58a2c02fb441f3913ba109110f7d811597d7f65d1140b5283c8a12671f4ca01da57ab5046d02973e588 0x9047239188a45229d81468514ceaa59f994a2007a4902ad20828e8e426f463be28a77c510f6aa19ed5423daa827b5500b9e8f8381c740bb20fa513a88809217552bfb0d692b262b85cf098e065e2e323a8d940a9f030b6a3efdf4a109a2a20f66e9d56951755765169404f5a145d52f9ee201bf0039d6283368667bfcdd600ae 0x9a5230918c06332102ad90826531f941201a697615c6d0fea59f85ab092c985a3ae3625fb804dad180d52bb1a98bb0d55ee1dca5647c3c3da84ee9983e164a11a5b2e17f66af914b248210faf10a5411f5521a782ce009a39004d189658a4077512187860eb44a217ba490ccd60924367572494d90e8a299fd5626bb85aa5124) (l 0xc071b02f28beaad62a0bad0ab562830b4128b0f95776500a27e2af32a09a9141b509cd14c466289589e5f33908be20976a5022e0acdc8d1f170983e26839e8d5f395a2d3356b38ed55fc858bc9aa27e22f30b51a834a137b58282cb422805932984c84d33154a04522116015a926722da6b9d7e5ace5b40ee57845e4d79250c 0x24ce3cebf49422190697c85a2179c510f2ebcc2b45c34120d44629194b25381feb0a47caf35673219d5784510928a330042d1e845f408732a89f8cbcd2d4aa0e284eeed8b592b85c5f0616865089c7e82807955161f32eeea0960cc503018cae69a002a112e7a996d8f291154d00150894f8dbb8584041f1304daa395c2ca8da 0xa844c2e4a452acce5cee9354195b2d6aa0e2d14a8e01d5a1d41289f94bcf2806a9508142876db50c9652b19cd6532d9b088eb3828a0d4d52855aa98bb068f70415af86b2efd5132950a83fc52864b6d2862ac954ce522bca9b81ffc210184eebeb2805c2c6f4a2a88ce810e6d77958e176c5788a66311717c123b0185dc16fd5 0x68e9f0a8d60945d2f12cbec05e3945818629f86a6930d2542b9147e3d500faaad037e504b450218aae43df64d66a3719c864b492d6ea59b85836901170647c7cce21080c3de59e97895e4545001abe6047340873ca89f96bcfad54a10a85168340d16b7584b8bfeaac76a01ad941d5a2d4136e280ca19aa05d2f95cd66834970 0x994e2602d964d254215ad34fb0052ec5a22bb843ca04554c40228b0fb54f46fea110704dada57de538a24d2c1a0a644ff130cbee97514083113f397a25ab542450a5dae96b9508168e547010ad16a0114b46b3797ce05a35235597523942af0794035ccf22c6fee06a8fc570bc6256471af9abac287b93a2d18a25a83eb5a2e5 0xf2a6e07ff0840613fafbcbe82f48a102e0ab1168b45e282bb5f694766f0a112d20ae1c0c24e369715c03ba2887a3508c80a0990cc50269b8822b47a120d0218323e460613f281abf12f1aa58ef9556636662ba58fd7d950083eb8228ecddd6f269b0da5c57e894587dca7a38050ca27e7af46b57284aa14dbbaad76a10ad1ea0 0x45fd15f2a108826832178ae7da5c0807220169549157d0112806b9fc8a7c9c06a978a68162f9896560940400d5d8b0690a09b9fa042500bf22f1ebcba8a0b11632c1177d1389715c22500a2758284ea151b5ead70a122d1cb5e2ce451ff6d6415089e808d7d15a457a550cf04a2974dc6f2b188d646f4a6a890e810c295b420a 0xccec265161fb289abbe2d84b11b0ac6b2e378ecf2b04eb818f61f2dccbbf2ef4a122e16b5108887839164c0532a1ec57ad5331ec2cd474c48349253f3c22218a7c1f2f512bf2a856ef26bcb2fbca6603339d8e456b7d8ec0513174349ace241309f88b8a7b1b22cf0a1aa38145a892ed34a28a9f2b122a5838a4a1d28b00f16e)) (n (l 0x9970d5e88c6434114d844349d0ba6d311458f63675029518b472d3ab4aa8a8a1ea852a12ae18a0188c6452d174ce683097050e8fa558c41fec109c0c2843b127d14fe653fd1f330a03e0e0a18d36cbdb58b7c1139b55702c15d4aa8e0da84424cf805960a56935f9976039ea8a541d500b81ebafbebc1ee55479ca39e0166b6 0xa82ebce2ec58a0b396c65008e6c2496c84673e188d1ebae2985148aea162884b752d9aab920ec60351acb4612e90a94027cfdf42a08821504544a74605f5a9b4a62768bd828a0f6d66a3a60ea844d8c1154391f3b43e9cd47cddf42d18a161bccaf2cbf0a8a00a16b3c95adf737171bc2450b2d13d77e5b0d4f4588a0104983b 0xf9c26117893978c00bb0dcdb0babfc9551c02112c9504d67039971bec853d011b417f2e90c9244369a496623213e860614575ca5178a69c3ae70a1bab8283abb25524b76d29a5391d3f7d4623b026dae6222dd8b67ad90bb19c7f32d8ea0908801a8de4a30908dc43ef702e97867e301c8d0482e18cbe67c21882e5069530bf5 0xe8e735042b4ba83cbf9a85de959be857945e91762fec51407944847d202294452002886f20940ec67100a95f662da4227a252012826cb5005403c7a890b29a9888b1ec6dcb4aad48a222d2452e3786cb49a85ded38b4f28b6a182f040309a8986f321b88ec8152e8bed5fc144450e169a117b0655b75b1792a8b0b4ea870b932 0x24144ac452e23aa9e01279caf714d403cca804a5100856f3133219af0430753229881d55f4afd52115a1d42094c8042953e9e29148af3e960694d031741f51354205e817955d8ba4b14c2d5fd166a052a2da8a02f8cc2948a15bf4aa01a800a2900c2c70480ca510caa8e11003812c88502111d1d02111c9fe23148e87a28723 0x67b6cea8e400560da59dd8254e53080aa110fdc4073eb610a2402a0bb50ece6c095141b12ca24604b12086511f26dcdaf8b5da3f3eae03159bda2422123927fd50ca25e35b8aae7d4c21fe9451560ec7a 0 0) z z z z z z z) z)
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
private def c3_ok : checkRange allData 4 12 (BR.at allData 0 425) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c4_ok : checkRange allData 4 16 (BR.at allData 0 709) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c5_ok : checkRange allData 3 20 (BR.at allData 1 448) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c6_ok : checkRange allData 4 23 (BR.at allData 2 546) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c7_ok : checkRange allData 2 27 (BR.at allData 2 1001) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c8_ok : checkRange allData 4 29 (BR.at allData 7 144) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c9_ok : checkRange allData 4 33 (BR.at allData 7 527) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c10_ok : checkRange allData 4 37 (BR.at allData 8 361) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c11_ok : checkRange allData 4 41 (BR.at allData 8 1023) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c12_ok : checkRange allData 4 45 (BR.at allData 9 583) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c13_ok : checkRange allData 4 49 (BR.at allData 10 626) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c14_ok : checkRange allData 4 53 (BR.at allData 11 427) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c15_ok : checkRange allData 2 57 (BR.at allData 12 137) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c16_ok : checkRange allData 3 59 (BR.at allData 16 240) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c17_ok : checkRange allData 3 62 (BR.at allData 17 581) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c18_ok : checkRange allData 3 65 (BR.at allData 18 616) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c19_ok : checkRange allData 3 68 (BR.at allData 20 325) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c20_ok : checkRange allData 2 71 (BR.at allData 21 611) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c21_ok : checkRange allData 4 73 (BR.at allData 23 564) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c22_ok : checkRange allData 4 77 (BR.at allData 24 192) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c23_ok : checkRange allData 2 81 (BR.at allData 24 608) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c24_ok : checkRange allData 3 83 (BR.at allData 27 615) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c25_ok : checkRange allData 4 86 (BR.at allData 28 678) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c26_ok : checkRange allData 4 90 (BR.at allData 28 916) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c27_ok : checkRange allData 4 94 (BR.at allData 29 294) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c28_ok : checkRange allData 1 98 (BR.at allData 30 804) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c29_ok : checkRange allData 2 99 (BR.at allData 36 924) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c30_ok : checkRange allData 3 101 (BR.at allData 38 381) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c31_ok : checkRange allData 4 104 (BR.at allData 40 434) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c32_ok : checkRange allData 3 108 (BR.at allData 40 858) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c33_ok : checkRange allData 4 111 (BR.at allData 45 21) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c34_ok : checkRange allData 4 115 (BR.at allData 45 290) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c35_ok : checkRange allData 4 119 (BR.at allData 45 353) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c36_ok : checkRange allData 4 123 (BR.at allData 45 416) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c37_ok : checkRange allData 4 127 (BR.at allData 45 448) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c38_ok : checkRange allData 4 131 (BR.at allData 45 490) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c39_ok : checkRange allData 4 135 (BR.at allData 45 545) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c40_ok : checkRange allData 4 139 (BR.at allData 45 598) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c41_ok : checkRange allData 4 143 (BR.at allData 45 629) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c42_ok : checkRange allData 4 147 (BR.at allData 45 672) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c43_ok : checkRange allData 4 151 (BR.at allData 45 735) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c44_ok : checkRange allData 4 155 (BR.at allData 45 766) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c45_ok : checkRange allData 4 159 (BR.at allData 45 808) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c46_ok : checkRange allData 4 163 (BR.at allData 45 867) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c47_ok : checkRange allData 4 167 (BR.at allData 45 883) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c48_ok : checkRange allData 4 171 (BR.at allData 45 928) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c49_ok : checkRange allData 4 175 (BR.at allData 45 943) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c50_ok : checkRange allData 4 179 (BR.at allData 45 1006) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c51_ok : checkRange allData 4 183 (BR.at allData 46 46) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c52_ok : checkRange allData 4 187 (BR.at allData 46 107) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c53_ok : checkRange allData 4 191 (BR.at allData 46 167) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c54_ok : checkRange allData 4 195 (BR.at allData 46 224) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c55_ok : checkRange allData 4 199 (BR.at allData 46 254) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c56_ok : checkRange allData 4 203 (BR.at allData 46 306) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c57_ok : checkRange allData 4 207 (BR.at allData 46 361) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c58_ok : checkRange allData 4 211 (BR.at allData 46 415) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c59_ok : checkRange allData 4 215 (BR.at allData 46 455) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c60_ok : checkRange allData 4 219 (BR.at allData 46 479) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c61_ok : checkRange allData 4 223 (BR.at allData 46 535) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c62_ok : checkRange allData 4 227 (BR.at allData 46 567) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c63_ok : checkRange allData 4 231 (BR.at allData 46 605) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c64_ok : checkRange allData 4 235 (BR.at allData 46 640) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c65_ok : checkRange allData 4 239 (BR.at allData 46 662) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c66_ok : checkRange allData 4 243 (BR.at allData 46 721) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c67_ok : checkRange allData 4 247 (BR.at allData 46 768) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c68_ok : checkRange allData 4 251 (BR.at allData 46 778) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c69_ok : checkRange allData 4 255 (BR.at allData 46 822) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c70_ok : checkRange allData 4 259 (BR.at allData 46 864) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c71_ok : checkRange allData 4 263 (BR.at allData 46 907) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c72_ok : checkRange allData 4 267 (BR.at allData 46 947) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c73_ok : checkRange allData 4 271 (BR.at allData 46 992) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c74_ok : checkRange allData 4 275 (BR.at allData 47 16) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c75_ok : checkRange allData 4 279 (BR.at allData 47 62) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c76_ok : checkRange allData 4 283 (BR.at allData 47 126) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c77_ok : checkRange allData 4 287 (BR.at allData 47 156) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c78_ok : checkRange allData 4 291 (BR.at allData 47 192) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c79_ok : checkRange allData 4 295 (BR.at allData 47 256) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c80_ok : checkRange allData 4 299 (BR.at allData 47 320) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c81_ok : checkRange allData 4 303 (BR.at allData 47 382) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c82_ok : checkRange allData 4 307 (BR.at allData 47 443) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c83_ok : checkRange allData 4 311 (BR.at allData 47 473) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c84_ok : checkRange allData 4 315 (BR.at allData 47 501) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c85_ok : checkRange allData 4 319 (BR.at allData 47 549) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c86_ok : checkRange allData 4 323 (BR.at allData 47 597) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c87_ok : checkRange allData 4 327 (BR.at allData 47 627) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c88_ok : checkRange allData 4 331 (BR.at allData 47 663) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c89_ok : checkRange allData 4 335 (BR.at allData 47 727) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c90_ok : checkRange allData 4 339 (BR.at allData 47 791) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c91_ok : checkRange allData 4 343 (BR.at allData 47 854) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c92_ok : checkRange allData 4 347 (BR.at allData 47 915) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c93_ok : checkRange allData 4 351 (BR.at allData 47 969) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c94_ok : checkRange allData 4 355 (BR.at allData 47 969) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c95_ok : checkRange allData 4 359 (BR.at allData 47 969) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c96_ok : checkRange allData 4 363 (BR.at allData 48 7) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c97_ok : checkRange allData 4 367 (BR.at allData 48 71) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c98_ok : checkRange allData 4 371 (BR.at allData 48 134) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c99_ok : checkRange allData 4 375 (BR.at allData 48 197) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c100_ok : checkRange allData 4 379 (BR.at allData 48 197) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c101_ok : checkRange allData 4 383 (BR.at allData 48 197) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c102_ok : checkRange allData 4 387 (BR.at allData 48 227) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c103_ok : checkRange allData 4 391 (BR.at allData 48 287) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c104_ok : checkRange allData 4 395 (BR.at allData 48 317) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c105_ok : checkRange allData 4 399 (BR.at allData 48 347) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c106_ok : checkRange allData 4 403 (BR.at allData 48 397) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c107_ok : checkRange allData 4 407 (BR.at allData 48 453) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c108_ok : checkRange allData 4 411 (BR.at allData 48 502) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c109_ok : checkRange allData 4 415 (BR.at allData 48 550) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c110_ok : checkRange allData 4 419 (BR.at allData 48 609) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c111_ok : checkRange allData 4 423 (BR.at allData 48 658) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c112_ok : checkRange allData 4 427 (BR.at allData 48 713) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c113_ok : checkRange allData 4 431 (BR.at allData 48 770) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c114_ok : checkRange allData 4 435 (BR.at allData 48 828) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c115_ok : checkRange allData 4 439 (BR.at allData 48 890) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c116_ok : checkRange allData 4 443 (BR.at allData 48 948) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c117_ok : checkRange allData 4 447 (BR.at allData 48 1004) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c118_ok : checkRange allData 4 451 (BR.at allData 49 37) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c119_ok : checkRange allData 4 455 (BR.at allData 49 99) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c120_ok : checkRange allData 4 459 (BR.at allData 49 162) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c121_ok : checkRange allData 4 463 (BR.at allData 49 207) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c122_ok : checkRange allData 4 467 (BR.at allData 49 255) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c123_ok : checkRange allData 4 471 (BR.at allData 49 309) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c124_ok : checkRange allData 4 475 (BR.at allData 49 355) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c125_ok : checkRange allData 4 479 (BR.at allData 49 365) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c126_ok : checkRange allData 4 483 (BR.at allData 49 385) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c127_ok : checkRange allData 4 487 (BR.at allData 49 409) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c128_ok : checkRange allData 4 491 (BR.at allData 49 424) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c129_ok : checkRange allData 4 495 (BR.at allData 49 487) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c130_ok : checkRange allData 4 499 (BR.at allData 49 545) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c131_ok : checkRange allData 4 503 (BR.at allData 49 596) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c132_ok : checkRange allData 4 507 (BR.at allData 49 655) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c133_ok : checkRange allData 4 511 (BR.at allData 49 714) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c134_ok : checkRange allData 4 515 (BR.at allData 49 775) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c135_ok : checkRange allData 4 519 (BR.at allData 49 836) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c136_ok : checkRange allData 4 523 (BR.at allData 49 886) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c137_ok : checkRange allData 4 527 (BR.at allData 49 947) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c138_ok : checkRange allData 4 531 (BR.at allData 49 1005) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c139_ok : checkRange allData 4 535 (BR.at allData 50 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c140_ok : checkRange allData 4 539 (BR.at allData 50 88) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c141_ok : checkRange allData 4 543 (BR.at allData 50 144) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c142_ok : checkRange allData 4 547 (BR.at allData 50 200) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c143_ok : checkRange allData 4 551 (BR.at allData 50 264) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c144_ok : checkRange allData 4 555 (BR.at allData 50 328) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c145_ok : checkRange allData 4 559 (BR.at allData 50 392) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c146_ok : checkRange allData 4 563 (BR.at allData 50 456) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c147_ok : checkRange allData 4 567 (BR.at allData 50 509) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c148_ok : checkRange allData 4 571 (BR.at allData 50 565) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c149_ok : checkRange allData 4 575 (BR.at allData 50 624) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c150_ok : checkRange allData 4 579 (BR.at allData 50 688) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c151_ok : checkRange allData 4 583 (BR.at allData 50 746) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c152_ok : checkRange allData 4 587 (BR.at allData 50 801) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c153_ok : checkRange allData 4 591 (BR.at allData 50 865) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c154_ok : checkRange allData 4 595 (BR.at allData 50 929) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c155_ok : checkRange allData 4 599 (BR.at allData 50 993) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c156_ok : checkRange allData 4 603 (BR.at allData 51 33) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c157_ok : checkRange allData 4 607 (BR.at allData 51 94) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c158_ok : checkRange allData 4 611 (BR.at allData 51 158) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c159_ok : checkRange allData 4 615 (BR.at allData 51 222) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c160_ok : checkRange allData 4 619 (BR.at allData 51 286) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c161_ok : checkRange allData 4 623 (BR.at allData 51 350) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c162_ok : checkRange allData 4 627 (BR.at allData 51 414) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c163_ok : checkRange allData 4 631 (BR.at allData 51 470) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c164_ok : checkRange allData 4 635 (BR.at allData 51 529) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c165_ok : checkRange allData 4 639 (BR.at allData 51 588) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c166_ok : checkRange allData 4 643 (BR.at allData 51 647) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c167_ok : checkRange allData 4 647 (BR.at allData 51 698) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c168_ok : checkRange allData 4 651 (BR.at allData 51 759) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c169_ok : checkRange allData 4 655 (BR.at allData 51 817) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c170_ok : checkRange allData 4 659 (BR.at allData 51 881) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c171_ok : checkRange allData 4 663 (BR.at allData 51 931) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c172_ok : checkRange allData 4 667 (BR.at allData 51 992) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c173_ok : checkRange allData 4 671 (BR.at allData 52 32) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c174_ok : checkRange allData 4 675 (BR.at allData 52 93) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c175_ok : checkRange allData 4 679 (BR.at allData 52 154) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c176_ok : checkRange allData 4 683 (BR.at allData 52 215) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c177_ok : checkRange allData 4 687 (BR.at allData 52 279) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c178_ok : checkRange allData 4 691 (BR.at allData 52 343) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c179_ok : checkRange allData 4 695 (BR.at allData 52 396) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c180_ok : checkRange allData 4 699 (BR.at allData 52 454) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c181_ok : checkRange allData 4 703 (BR.at allData 52 505) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c182_ok : checkRange allData 4 707 (BR.at allData 52 566) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c183_ok : checkRange allData 4 711 (BR.at allData 52 630) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c184_ok : checkRange allData 4 715 (BR.at allData 52 694) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c185_ok : checkRange allData 4 719 (BR.at allData 52 758) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c186_ok : checkRange allData 4 723 (BR.at allData 52 822) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c187_ok : checkRange allData 4 727 (BR.at allData 52 886) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c188_ok : checkRange allData 4 731 (BR.at allData 52 950) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c189_ok : checkRange allData 4 735 (BR.at allData 52 1011) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c190_ok : checkRange allData 4 739 (BR.at allData 53 43) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c191_ok : checkRange allData 4 743 (BR.at allData 53 97) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c192_ok : checkRange allData 4 747 (BR.at allData 53 148) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c193_ok : checkRange allData 4 751 (BR.at allData 53 209) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c194_ok : checkRange allData 4 755 (BR.at allData 53 267) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c195_ok : checkRange allData 4 759 (BR.at allData 53 328) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c196_ok : checkRange allData 4 763 (BR.at allData 53 386) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c197_ok : checkRange allData 4 767 (BR.at allData 53 447) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c198_ok : checkRange allData 4 771 (BR.at allData 53 508) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c199_ok : checkRange allData 4 775 (BR.at allData 53 569) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c200_ok : checkRange allData 4 779 (BR.at allData 53 633) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c201_ok : checkRange allData 4 783 (BR.at allData 53 697) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c202_ok : checkRange allData 4 787 (BR.at allData 53 751) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c203_ok : checkRange allData 4 791 (BR.at allData 53 807) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c204_ok : checkRange allData 4 795 (BR.at allData 53 866) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c205_ok : checkRange allData 4 799 (BR.at allData 53 927) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c206_ok : checkRange allData 4 803 (BR.at allData 53 988) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c207_ok : checkRange allData 4 807 (BR.at allData 54 28) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c208_ok : checkRange allData 4 811 (BR.at allData 54 86) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c209_ok : checkRange allData 4 815 (BR.at allData 54 147) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c210_ok : checkRange allData 4 819 (BR.at allData 54 244) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c211_ok : checkRange allData 2 823 (BR.at allData 54 493) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c212_ok : checkRange allData 4 825 (BR.at allData 58 833) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c213_ok : checkRange allData 4 829 (BR.at allData 60 480) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c214_ok : checkRange allData 4 833 (BR.at allData 61 156) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c215_ok : checkRange allData 4 837 (BR.at allData 61 428) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c216_ok : checkRange allData 4 841 (BR.at allData 61 823) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c217_ok : checkRange allData 4 845 (BR.at allData 62 648) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c218_ok : checkRange allData 4 849 (BR.at allData 72 617) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c219_ok : checkRange allData 4 853 (BR.at allData 74 441) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c220_ok : checkRange allData 4 857 (BR.at allData 75 483) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c221_ok : checkRange allData 4 861 (BR.at allData 75 694) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c222_ok : checkRange allData 1 865 (BR.at allData 76 551) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c223_ok : checkRange allData 4 866 (BR.at allData 82 712) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c224_ok : checkRange allData 1 870 (BR.at allData 83 272) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c225_ok : checkRange allData 4 871 (BR.at allData 84 366) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c226_ok : checkRange allData 4 875 (BR.at allData 85 465) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c227_ok : checkRange allData 1 879 (BR.at allData 85 755) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c228_ok : checkRange allData 4 880 (BR.at allData 90 480) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c229_ok : checkRange allData 1 884 (BR.at allData 90 826) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c230_ok : checkRange allData 3 885 (BR.at allData 94 875) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c231_ok : checkRange allData 3 888 (BR.at allData 96 441) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c232_ok : checkRange allData 1 891 (BR.at allData 98 732) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c233_ok : checkRange allData 3 892 (BR.at allData 100 183) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c234_ok : checkRange allData 4 895 (BR.at allData 101 965) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c235_ok : checkRange allData 4 899 (BR.at allData 103 747) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c236_ok : checkRange allData 4 903 (BR.at allData 104 580) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c237_ok : checkRange allData 1 907 (BR.at allData 104 788) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c238_ok : checkRange allData 4 908 (BR.at allData 108 840) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c239_ok : checkRange allData 2 912 (BR.at allData 109 657) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c240_ok : checkRange allData 2 914 (BR.at allData 111 758) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c241_ok : checkRange allData 1 916 (BR.at allData 112 940) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c242_ok : checkRange allData 3 917 (BR.at allData 114 840) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c243_ok : checkRange allData 2 920 (BR.at allData 116 897) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c244_ok : checkRange allData 3 922 (BR.at allData 118 913) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c245_ok : checkRange allData 3 925 (BR.at allData 120 604) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c246_ok : checkRange allData 4 928 (BR.at allData 122 700) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c247_ok : checkRange allData 4 932 (BR.at allData 123 274) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c248_ok : checkRange allData 1 936 (BR.at allData 125 630) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c249_ok : checkRange allData 4 937 (BR.at allData 126 911) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c250_ok : checkRange allData 4 941 (BR.at allData 127 248) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c251_ok : checkRange allData 3 945 (BR.at allData 130 285) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c252_ok : checkRange allData 4 948 (BR.at allData 131 315) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c253_ok : checkRange allData 2 952 (BR.at allData 131 842) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c254_ok : checkRange allData 3 954 (BR.at allData 133 756) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c255_ok : checkRange allData 1 957 (BR.at allData 134 976) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c256_ok : checkRange allData 1 958 (BR.at allData 136 91) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c257_ok : checkRange allData 4 959 (BR.at allData 137 732) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c258_ok : checkRange allData 2 963 (BR.at allData 138 156) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c259_ok : checkRange allData 4 965 (BR.at allData 141 527) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c260_ok : checkRange allData 4 969 (BR.at allData 142 451) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c261_ok : checkRange allData 4 973 (BR.at allData 143 858) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c262_ok : checkRange allData 4 977 (BR.at allData 144 543) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c263_ok : checkRange allData 1 981 (BR.at allData 145 236) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c264_ok : checkRange allData 3 982 (BR.at allData 147 352) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c265_ok : checkRange allData 2 985 (BR.at allData 148 493) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c266_ok : checkRange allData 4 987 (BR.at allData 149 488) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c267_ok : checkRange allData 1 991 (BR.at allData 150 430) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c268_ok : checkRange allData 1 992 (BR.at allData 153 64) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c269_ok : checkRange allData 4 993 (BR.at allData 154 343) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c270_ok : checkRange allData 3 997 (BR.at allData 155 95) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c271_ok : checkRange allData 3 1000 (BR.at allData 157 886) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c272_ok : checkRange allData 4 1003 (BR.at allData 160 1003) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c273_ok : checkRange allData 2 1007 (BR.at allData 161 598) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c274_ok : checkRange allData 2 1009 (BR.at allData 162 936) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c275_ok : checkRange allData 3 1011 (BR.at allData 163 1011) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c276_ok : checkRange allData 3 1014 (BR.at allData 166 1016) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c277_ok : checkRange allData 4 1017 (BR.at allData 168 939) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c278_ok : checkRange allData 2 1021 (BR.at allData 169 730) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c279_ok : checkRange allData 4 1023 (BR.at allData 173 148) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c280_ok : checkRange allData 1 1027 (BR.at allData 173 608) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c281_ok : checkRange allData 2 1028 (BR.at allData 176 31) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c282_ok : checkRange allData 3 1030 (BR.at allData 177 809) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c283_ok : checkRange allData 2 1033 (BR.at allData 179 439) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c284_ok : checkRange allData 4 1035 (BR.at allData 181 719) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c285_ok : checkRange allData 4 1039 (BR.at allData 183 141) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c286_ok : checkRange allData 1 1043 (BR.at allData 184 52) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c287_ok : checkRange allData 4 1044 (BR.at allData 185 928) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c288_ok : checkRange allData 1 1048 (BR.at allData 186 579) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c289_ok : checkRange allData 4 1049 (BR.at allData 187 941) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c290_ok : checkRange allData 2 1053 (BR.at allData 188 773) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c291_ok : checkRange allData 2 1055 (BR.at allData 190 696) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c292_ok : checkRange allData 2 1057 (BR.at allData 192 278) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c293_ok : checkRange allData 3 1059 (BR.at allData 193 873) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c294_ok : checkRange allData 2 1062 (BR.at allData 195 36) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c295_ok : checkRange allData 2 1064 (BR.at allData 196 215) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c296_ok : checkRange allData 2 1066 (BR.at allData 197 828) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c297_ok : checkRange allData 3 1068 (BR.at allData 199 19) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c298_ok : checkRange allData 2 1071 (BR.at allData 200 420) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c299_ok : checkRange allData 1 1073 (BR.at allData 201 718) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c300_ok : checkRange allData 4 1074 (BR.at allData 203 955) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c301_ok : checkRange allData 4 1078 (BR.at allData 204 217) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c302_ok : checkRange allData 4 1082 (BR.at allData 205 60) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c303_ok : checkRange allData 3 1086 (BR.at allData 209 803) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c304_ok : checkRange allData 4 1089 (BR.at allData 213 739) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c305_ok : checkRange allData 3 1093 (BR.at allData 214 288) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c306_ok : checkRange allData 4 1096 (BR.at allData 218 214) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c307_ok : checkRange allData 4 1100 (BR.at allData 218 754) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c308_ok : checkRange allData 2 1104 (BR.at allData 219 301) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c309_ok : checkRange allData 2 1106 (BR.at allData 220 328) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c310_ok : checkRange allData 3 1108 (BR.at allData 221 754) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c311_ok : checkRange allData 4 1111 (BR.at allData 223 479) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c312_ok : checkRange allData 1 1115 (BR.at allData 223 987) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c313_ok : checkRange allData 4 1116 (BR.at allData 225 893) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c314_ok : checkRange allData 1 1120 (BR.at allData 226 328) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c315_ok : checkRange allData 2 1121 (BR.at allData 227 529) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c316_ok : checkRange allData 2 1123 (BR.at allData 231 904) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c317_ok : checkRange allData 2 1125 (BR.at allData 233 552) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c318_ok : checkRange allData 1 1127 (BR.at allData 234 563) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c319_ok : checkRange allData 4 1128 (BR.at allData 235 748) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c320_ok : checkRange allData 1 1132 (BR.at allData 236 885) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c321_ok : checkRange allData 2 1133 (BR.at allData 237 959) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c322_ok : checkRange allData 2 1135 (BR.at allData 239 473) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c323_ok : checkRange allData 2 1137 (BR.at allData 241 852) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c324_ok : checkRange allData 2 1139 (BR.at allData 243 612) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c325_ok : checkRange allData 4 1141 (BR.at allData 245 265) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c326_ok : checkRange allData 4 1145 (BR.at allData 245 763) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c327_ok : checkRange allData 2 1149 (BR.at allData 249 170) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c328_ok : checkRange allData 3 1151 (BR.at allData 250 841) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c329_ok : checkRange allData 2 1154 (BR.at allData 252 58) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c330_ok : checkRange allData 4 1156 (BR.at allData 253 640) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c331_ok : checkRange allData 4 1160 (BR.at allData 255 147) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c332_ok : checkRange allData 3 1164 (BR.at allData 255 620) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c333_ok : checkRange allData 3 1167 (BR.at allData 259 474) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c334_ok : checkRange allData 3 1170 (BR.at allData 260 960) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c335_ok : checkRange allData 1 1173 (BR.at allData 263 878) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c336_ok : checkRange allData 1 1174 (BR.at allData 265 294) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c337_ok : checkRange allData 3 1175 (BR.at allData 266 689) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c338_ok : checkRange allData 1 1178 (BR.at allData 268 123) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c339_ok : checkRange allData 4 1179 (BR.at allData 269 170) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c340_ok : checkRange allData 4 1183 (BR.at allData 271 462) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c341_ok : checkRange allData 4 1187 (BR.at allData 275 777) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c342_ok : checkRange allData 3 1191 (BR.at allData 276 82) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c343_ok : checkRange allData 4 1194 (BR.at allData 281 899) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c344_ok : checkRange allData 1 1198 (BR.at allData 282 1021) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c345_ok : checkRange allData 3 1199 (BR.at allData 284 474) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c346_ok : checkRange allData 4 1202 (BR.at allData 286 151) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c347_ok : checkRange allData 1 1206 (BR.at allData 288 992) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c348_ok : checkRange allData 2 1207 (BR.at allData 290 261) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c349_ok : checkRange allData 3 1209 (BR.at allData 292 311) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c350_ok : checkRange allData 2 1212 (BR.at allData 294 401) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c351_ok : checkRange allData 4 1214 (BR.at allData 295 669) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c352_ok : checkRange allData 3 1218 (BR.at allData 295 898) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c353_ok : checkRange allData 4 1221 (BR.at allData 297 439) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c354_ok : checkRange allData 1 1225 (BR.at allData 298 53) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c355_ok : checkRange allData 1 1226 (BR.at allData 299 577) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c356_ok : checkRange allData 3 1227 (BR.at allData 301 39) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c357_ok : checkRange allData 1 1230 (BR.at allData 303 377) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c358_ok : checkRange allData 4 1231 (BR.at allData 304 598) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c359_ok : checkRange allData 3 1235 (BR.at allData 306 256) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c360_ok : checkRange allData 2 1238 (BR.at allData 307 704) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c361_ok : checkRange allData 4 1240 (BR.at allData 309 418) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c362_ok : checkRange allData 1 1244 (BR.at allData 310 67) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c363_ok : checkRange allData 3 1245 (BR.at allData 312 450) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c364_ok : checkRange allData 2 1248 (BR.at allData 314 210) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c365_ok : checkRange allData 2 1250 (BR.at allData 315 549) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c366_ok : checkRange allData 3 1252 (BR.at allData 316 746) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c367_ok : checkRange allData 4 1255 (BR.at allData 318 340) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c368_ok : checkRange allData 4 1259 (BR.at allData 318 444) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c369_ok : checkRange allData 1 1263 (BR.at allData 319 142) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c370_ok : checkRange allData 2 1264 (BR.at allData 320 755) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c371_ok : checkRange allData 4 1266 (BR.at allData 322 830) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c372_ok : checkRange allData 2 1270 (BR.at allData 323 188) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c373_ok : checkRange allData 2 1272 (BR.at allData 326 597) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c374_ok : checkRange allData 2 1274 (BR.at allData 327 710) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c375_ok : checkRange allData 1 1276 (BR.at allData 330 207) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c376_ok : checkRange allData 2 1277 (BR.at allData 331 551) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c377_ok : checkRange allData 3 1279 (BR.at allData 333 517) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c378_ok : checkRange allData 4 1282 (BR.at allData 335 900) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c379_ok : checkRange allData 3 1286 (BR.at allData 336 707) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c380_ok : checkRange allData 3 1289 (BR.at allData 338 721) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c381_ok : checkRange allData 4 1292 (BR.at allData 339 846) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c382_ok : checkRange allData 2 1296 (BR.at allData 340 493) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c383_ok : checkRange allData 4 1298 (BR.at allData 341 856) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c384_ok : checkRange allData 3 1302 (BR.at allData 342 334) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c385_ok : checkRange allData 3 1305 (BR.at allData 345 476) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c386_ok : checkRange allData 4 1308 (BR.at allData 349 570) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c387_ok : checkRange allData 1 1312 (BR.at allData 350 332) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c388_ok : checkRange allData 2 1313 (BR.at allData 351 601) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c389_ok : checkRange allData 3 1315 (BR.at allData 352 921) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c390_ok : checkRange allData 4 1318 (BR.at allData 354 467) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c391_ok : checkRange allData 4 1322 (BR.at allData 354 562) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c392_ok : checkRange allData 4 1326 (BR.at allData 354 673) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c393_ok : checkRange allData 4 1330 (BR.at allData 354 783) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c394_ok : checkRange allData 4 1334 (BR.at allData 354 891) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c395_ok : checkRange allData 4 1338 (BR.at allData 354 995) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c396_ok : checkRange allData 4 1342 (BR.at allData 355 27) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c397_ok : checkRange allData 4 1346 (BR.at allData 355 113) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c398_ok : checkRange allData 4 1350 (BR.at allData 355 217) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c399_ok : checkRange allData 4 1354 (BR.at allData 355 318) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c400_ok : checkRange allData 4 1358 (BR.at allData 355 427) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c401_ok : checkRange allData 4 1362 (BR.at allData 355 530) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c402_ok : checkRange allData 4 1366 (BR.at allData 355 636) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c403_ok : checkRange allData 4 1370 (BR.at allData 355 692) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c404_ok : checkRange allData 4 1374 (BR.at allData 355 799) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c405_ok : checkRange allData 4 1378 (BR.at allData 355 914) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c406_ok : checkRange allData 4 1382 (BR.at allData 355 1021) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c407_ok : checkRange allData 4 1386 (BR.at allData 356 95) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c408_ok : checkRange allData 4 1390 (BR.at allData 356 165) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c409_ok : checkRange allData 3 1394 (BR.at allData 356 875) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c410_ok : checkRange allData 3 1397 (BR.at allData 358 7) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c411_ok : checkRange allData 3 1400 (BR.at allData 359 391) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c412_ok : checkRange allData 2 1403 (BR.at allData 365 647) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c413_ok : checkRange allData 2 1405 (BR.at allData 367 495) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c414_ok : checkRange allData 3 1407 (BR.at allData 369 848) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c415_ok : checkRange allData 2 1410 (BR.at allData 370 1022) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c416_ok : checkRange allData 2 1412 (BR.at allData 372 910) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c417_ok : checkRange allData 4 1414 (BR.at allData 374 639) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c418_ok : checkRange allData 4 1418 (BR.at allData 374 731) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c419_ok : checkRange allData 4 1422 (BR.at allData 374 827) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c420_ok : checkRange allData 4 1426 (BR.at allData 374 923) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c421_ok : checkRange allData 4 1430 (BR.at allData 374 987) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c422_ok : checkRange allData 4 1434 (BR.at allData 374 1023) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c423_ok : checkRange allData 4 1438 (BR.at allData 375 138) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c424_ok : checkRange allData 4 1442 (BR.at allData 375 291) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c425_ok : checkRange allData 4 1446 (BR.at allData 375 695) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c426_ok : checkRange allData 4 1450 (BR.at allData 375 926) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c427_ok : checkRange allData 3 1454 (BR.at allData 377 254) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c428_ok : checkRange allData 3 1457 (BR.at allData 378 333) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c429_ok : checkRange allData 3 1460 (BR.at allData 379 556) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c430_ok : checkRange allData 2 1463 (BR.at allData 380 957) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c431_ok : checkRange allData 4 1465 (BR.at allData 382 90) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c432_ok : checkRange allData 2 1469 (BR.at allData 383 248) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c433_ok : checkRange allData 2 1471 (BR.at allData 384 632) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c434_ok : checkRange allData 4 1473 (BR.at allData 385 637) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c435_ok : checkRange allData 4 1477 (BR.at allData 386 664) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c436_ok : checkRange allData 4 1481 (BR.at allData 387 641) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c437_ok : checkRange allData 4 1485 (BR.at allData 388 650) = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
private def c438_ok : checkRange allData 2 1489 (BR.at allData 388 897) = true := by decide +kernel

private theorem core_false {g : Table} (hp : Packet g) (hm : NoMono5 g)
    (hm6 : NoMono6 g) (hj44 : NoJoined44 g) (hj53 : NoJoined53 g)
    (ha : Anchors g) : False := by
  have step := fun k ci wi bit h ok => checkRange_sound hp hm hm6 hj44 hj53 ha allData k ci (BR.at allData wi bit) h ok
  have h : ∀ j < 0, Holds (val g) (unpackClause (multiLits.get 9 j)) := fun _ hj => by omega
  have h := step 4 0 0 0 h c0_ok
  have h := step 4 4 0 0 h c1_ok
  have h := step 4 8 0 0 h c2_ok
  have h := step 4 12 0 425 h c3_ok
  have h := step 4 16 0 709 h c4_ok
  have h := step 3 20 1 448 h c5_ok
  have h := step 4 23 2 546 h c6_ok
  have h := step 2 27 2 1001 h c7_ok
  have h := step 4 29 7 144 h c8_ok
  have h := step 4 33 7 527 h c9_ok
  have h := step 4 37 8 361 h c10_ok
  have h := step 4 41 8 1023 h c11_ok
  have h := step 4 45 9 583 h c12_ok
  have h := step 4 49 10 626 h c13_ok
  have h := step 4 53 11 427 h c14_ok
  have h := step 2 57 12 137 h c15_ok
  have h := step 3 59 16 240 h c16_ok
  have h := step 3 62 17 581 h c17_ok
  have h := step 3 65 18 616 h c18_ok
  have h := step 3 68 20 325 h c19_ok
  have h := step 2 71 21 611 h c20_ok
  have h := step 4 73 23 564 h c21_ok
  have h := step 4 77 24 192 h c22_ok
  have h := step 2 81 24 608 h c23_ok
  have h := step 3 83 27 615 h c24_ok
  have h := step 4 86 28 678 h c25_ok
  have h := step 4 90 28 916 h c26_ok
  have h := step 4 94 29 294 h c27_ok
  have h := step 1 98 30 804 h c28_ok
  have h := step 2 99 36 924 h c29_ok
  have h := step 3 101 38 381 h c30_ok
  have h := step 4 104 40 434 h c31_ok
  have h := step 3 108 40 858 h c32_ok
  have h := step 4 111 45 21 h c33_ok
  have h := step 4 115 45 290 h c34_ok
  have h := step 4 119 45 353 h c35_ok
  have h := step 4 123 45 416 h c36_ok
  have h := step 4 127 45 448 h c37_ok
  have h := step 4 131 45 490 h c38_ok
  have h := step 4 135 45 545 h c39_ok
  have h := step 4 139 45 598 h c40_ok
  have h := step 4 143 45 629 h c41_ok
  have h := step 4 147 45 672 h c42_ok
  have h := step 4 151 45 735 h c43_ok
  have h := step 4 155 45 766 h c44_ok
  have h := step 4 159 45 808 h c45_ok
  have h := step 4 163 45 867 h c46_ok
  have h := step 4 167 45 883 h c47_ok
  have h := step 4 171 45 928 h c48_ok
  have h := step 4 175 45 943 h c49_ok
  have h := step 4 179 45 1006 h c50_ok
  have h := step 4 183 46 46 h c51_ok
  have h := step 4 187 46 107 h c52_ok
  have h := step 4 191 46 167 h c53_ok
  have h := step 4 195 46 224 h c54_ok
  have h := step 4 199 46 254 h c55_ok
  have h := step 4 203 46 306 h c56_ok
  have h := step 4 207 46 361 h c57_ok
  have h := step 4 211 46 415 h c58_ok
  have h := step 4 215 46 455 h c59_ok
  have h := step 4 219 46 479 h c60_ok
  have h := step 4 223 46 535 h c61_ok
  have h := step 4 227 46 567 h c62_ok
  have h := step 4 231 46 605 h c63_ok
  have h := step 4 235 46 640 h c64_ok
  have h := step 4 239 46 662 h c65_ok
  have h := step 4 243 46 721 h c66_ok
  have h := step 4 247 46 768 h c67_ok
  have h := step 4 251 46 778 h c68_ok
  have h := step 4 255 46 822 h c69_ok
  have h := step 4 259 46 864 h c70_ok
  have h := step 4 263 46 907 h c71_ok
  have h := step 4 267 46 947 h c72_ok
  have h := step 4 271 46 992 h c73_ok
  have h := step 4 275 47 16 h c74_ok
  have h := step 4 279 47 62 h c75_ok
  have h := step 4 283 47 126 h c76_ok
  have h := step 4 287 47 156 h c77_ok
  have h := step 4 291 47 192 h c78_ok
  have h := step 4 295 47 256 h c79_ok
  have h := step 4 299 47 320 h c80_ok
  have h := step 4 303 47 382 h c81_ok
  have h := step 4 307 47 443 h c82_ok
  have h := step 4 311 47 473 h c83_ok
  have h := step 4 315 47 501 h c84_ok
  have h := step 4 319 47 549 h c85_ok
  have h := step 4 323 47 597 h c86_ok
  have h := step 4 327 47 627 h c87_ok
  have h := step 4 331 47 663 h c88_ok
  have h := step 4 335 47 727 h c89_ok
  have h := step 4 339 47 791 h c90_ok
  have h := step 4 343 47 854 h c91_ok
  have h := step 4 347 47 915 h c92_ok
  have h := step 4 351 47 969 h c93_ok
  have h := step 4 355 47 969 h c94_ok
  have h := step 4 359 47 969 h c95_ok
  have h := step 4 363 48 7 h c96_ok
  have h := step 4 367 48 71 h c97_ok
  have h := step 4 371 48 134 h c98_ok
  have h := step 4 375 48 197 h c99_ok
  have h := step 4 379 48 197 h c100_ok
  have h := step 4 383 48 197 h c101_ok
  have h := step 4 387 48 227 h c102_ok
  have h := step 4 391 48 287 h c103_ok
  have h := step 4 395 48 317 h c104_ok
  have h := step 4 399 48 347 h c105_ok
  have h := step 4 403 48 397 h c106_ok
  have h := step 4 407 48 453 h c107_ok
  have h := step 4 411 48 502 h c108_ok
  have h := step 4 415 48 550 h c109_ok
  have h := step 4 419 48 609 h c110_ok
  have h := step 4 423 48 658 h c111_ok
  have h := step 4 427 48 713 h c112_ok
  have h := step 4 431 48 770 h c113_ok
  have h := step 4 435 48 828 h c114_ok
  have h := step 4 439 48 890 h c115_ok
  have h := step 4 443 48 948 h c116_ok
  have h := step 4 447 48 1004 h c117_ok
  have h := step 4 451 49 37 h c118_ok
  have h := step 4 455 49 99 h c119_ok
  have h := step 4 459 49 162 h c120_ok
  have h := step 4 463 49 207 h c121_ok
  have h := step 4 467 49 255 h c122_ok
  have h := step 4 471 49 309 h c123_ok
  have h := step 4 475 49 355 h c124_ok
  have h := step 4 479 49 365 h c125_ok
  have h := step 4 483 49 385 h c126_ok
  have h := step 4 487 49 409 h c127_ok
  have h := step 4 491 49 424 h c128_ok
  have h := step 4 495 49 487 h c129_ok
  have h := step 4 499 49 545 h c130_ok
  have h := step 4 503 49 596 h c131_ok
  have h := step 4 507 49 655 h c132_ok
  have h := step 4 511 49 714 h c133_ok
  have h := step 4 515 49 775 h c134_ok
  have h := step 4 519 49 836 h c135_ok
  have h := step 4 523 49 886 h c136_ok
  have h := step 4 527 49 947 h c137_ok
  have h := step 4 531 49 1005 h c138_ok
  have h := step 4 535 50 32 h c139_ok
  have h := step 4 539 50 88 h c140_ok
  have h := step 4 543 50 144 h c141_ok
  have h := step 4 547 50 200 h c142_ok
  have h := step 4 551 50 264 h c143_ok
  have h := step 4 555 50 328 h c144_ok
  have h := step 4 559 50 392 h c145_ok
  have h := step 4 563 50 456 h c146_ok
  have h := step 4 567 50 509 h c147_ok
  have h := step 4 571 50 565 h c148_ok
  have h := step 4 575 50 624 h c149_ok
  have h := step 4 579 50 688 h c150_ok
  have h := step 4 583 50 746 h c151_ok
  have h := step 4 587 50 801 h c152_ok
  have h := step 4 591 50 865 h c153_ok
  have h := step 4 595 50 929 h c154_ok
  have h := step 4 599 50 993 h c155_ok
  have h := step 4 603 51 33 h c156_ok
  have h := step 4 607 51 94 h c157_ok
  have h := step 4 611 51 158 h c158_ok
  have h := step 4 615 51 222 h c159_ok
  have h := step 4 619 51 286 h c160_ok
  have h := step 4 623 51 350 h c161_ok
  have h := step 4 627 51 414 h c162_ok
  have h := step 4 631 51 470 h c163_ok
  have h := step 4 635 51 529 h c164_ok
  have h := step 4 639 51 588 h c165_ok
  have h := step 4 643 51 647 h c166_ok
  have h := step 4 647 51 698 h c167_ok
  have h := step 4 651 51 759 h c168_ok
  have h := step 4 655 51 817 h c169_ok
  have h := step 4 659 51 881 h c170_ok
  have h := step 4 663 51 931 h c171_ok
  have h := step 4 667 51 992 h c172_ok
  have h := step 4 671 52 32 h c173_ok
  have h := step 4 675 52 93 h c174_ok
  have h := step 4 679 52 154 h c175_ok
  have h := step 4 683 52 215 h c176_ok
  have h := step 4 687 52 279 h c177_ok
  have h := step 4 691 52 343 h c178_ok
  have h := step 4 695 52 396 h c179_ok
  have h := step 4 699 52 454 h c180_ok
  have h := step 4 703 52 505 h c181_ok
  have h := step 4 707 52 566 h c182_ok
  have h := step 4 711 52 630 h c183_ok
  have h := step 4 715 52 694 h c184_ok
  have h := step 4 719 52 758 h c185_ok
  have h := step 4 723 52 822 h c186_ok
  have h := step 4 727 52 886 h c187_ok
  have h := step 4 731 52 950 h c188_ok
  have h := step 4 735 52 1011 h c189_ok
  have h := step 4 739 53 43 h c190_ok
  have h := step 4 743 53 97 h c191_ok
  have h := step 4 747 53 148 h c192_ok
  have h := step 4 751 53 209 h c193_ok
  have h := step 4 755 53 267 h c194_ok
  have h := step 4 759 53 328 h c195_ok
  have h := step 4 763 53 386 h c196_ok
  have h := step 4 767 53 447 h c197_ok
  have h := step 4 771 53 508 h c198_ok
  have h := step 4 775 53 569 h c199_ok
  have h := step 4 779 53 633 h c200_ok
  have h := step 4 783 53 697 h c201_ok
  have h := step 4 787 53 751 h c202_ok
  have h := step 4 791 53 807 h c203_ok
  have h := step 4 795 53 866 h c204_ok
  have h := step 4 799 53 927 h c205_ok
  have h := step 4 803 53 988 h c206_ok
  have h := step 4 807 54 28 h c207_ok
  have h := step 4 811 54 86 h c208_ok
  have h := step 4 815 54 147 h c209_ok
  have h := step 4 819 54 244 h c210_ok
  have h := step 2 823 54 493 h c211_ok
  have h := step 4 825 58 833 h c212_ok
  have h := step 4 829 60 480 h c213_ok
  have h := step 4 833 61 156 h c214_ok
  have h := step 4 837 61 428 h c215_ok
  have h := step 4 841 61 823 h c216_ok
  have h := step 4 845 62 648 h c217_ok
  have h := step 4 849 72 617 h c218_ok
  have h := step 4 853 74 441 h c219_ok
  have h := step 4 857 75 483 h c220_ok
  have h := step 4 861 75 694 h c221_ok
  have h := step 1 865 76 551 h c222_ok
  have h := step 4 866 82 712 h c223_ok
  have h := step 1 870 83 272 h c224_ok
  have h := step 4 871 84 366 h c225_ok
  have h := step 4 875 85 465 h c226_ok
  have h := step 1 879 85 755 h c227_ok
  have h := step 4 880 90 480 h c228_ok
  have h := step 1 884 90 826 h c229_ok
  have h := step 3 885 94 875 h c230_ok
  have h := step 3 888 96 441 h c231_ok
  have h := step 1 891 98 732 h c232_ok
  have h := step 3 892 100 183 h c233_ok
  have h := step 4 895 101 965 h c234_ok
  have h := step 4 899 103 747 h c235_ok
  have h := step 4 903 104 580 h c236_ok
  have h := step 1 907 104 788 h c237_ok
  have h := step 4 908 108 840 h c238_ok
  have h := step 2 912 109 657 h c239_ok
  have h := step 2 914 111 758 h c240_ok
  have h := step 1 916 112 940 h c241_ok
  have h := step 3 917 114 840 h c242_ok
  have h := step 2 920 116 897 h c243_ok
  have h := step 3 922 118 913 h c244_ok
  have h := step 3 925 120 604 h c245_ok
  have h := step 4 928 122 700 h c246_ok
  have h := step 4 932 123 274 h c247_ok
  have h := step 1 936 125 630 h c248_ok
  have h := step 4 937 126 911 h c249_ok
  have h := step 4 941 127 248 h c250_ok
  have h := step 3 945 130 285 h c251_ok
  have h := step 4 948 131 315 h c252_ok
  have h := step 2 952 131 842 h c253_ok
  have h := step 3 954 133 756 h c254_ok
  have h := step 1 957 134 976 h c255_ok
  have h := step 1 958 136 91 h c256_ok
  have h := step 4 959 137 732 h c257_ok
  have h := step 2 963 138 156 h c258_ok
  have h := step 4 965 141 527 h c259_ok
  have h := step 4 969 142 451 h c260_ok
  have h := step 4 973 143 858 h c261_ok
  have h := step 4 977 144 543 h c262_ok
  have h := step 1 981 145 236 h c263_ok
  have h := step 3 982 147 352 h c264_ok
  have h := step 2 985 148 493 h c265_ok
  have h := step 4 987 149 488 h c266_ok
  have h := step 1 991 150 430 h c267_ok
  have h := step 1 992 153 64 h c268_ok
  have h := step 4 993 154 343 h c269_ok
  have h := step 3 997 155 95 h c270_ok
  have h := step 3 1000 157 886 h c271_ok
  have h := step 4 1003 160 1003 h c272_ok
  have h := step 2 1007 161 598 h c273_ok
  have h := step 2 1009 162 936 h c274_ok
  have h := step 3 1011 163 1011 h c275_ok
  have h := step 3 1014 166 1016 h c276_ok
  have h := step 4 1017 168 939 h c277_ok
  have h := step 2 1021 169 730 h c278_ok
  have h := step 4 1023 173 148 h c279_ok
  have h := step 1 1027 173 608 h c280_ok
  have h := step 2 1028 176 31 h c281_ok
  have h := step 3 1030 177 809 h c282_ok
  have h := step 2 1033 179 439 h c283_ok
  have h := step 4 1035 181 719 h c284_ok
  have h := step 4 1039 183 141 h c285_ok
  have h := step 1 1043 184 52 h c286_ok
  have h := step 4 1044 185 928 h c287_ok
  have h := step 1 1048 186 579 h c288_ok
  have h := step 4 1049 187 941 h c289_ok
  have h := step 2 1053 188 773 h c290_ok
  have h := step 2 1055 190 696 h c291_ok
  have h := step 2 1057 192 278 h c292_ok
  have h := step 3 1059 193 873 h c293_ok
  have h := step 2 1062 195 36 h c294_ok
  have h := step 2 1064 196 215 h c295_ok
  have h := step 2 1066 197 828 h c296_ok
  have h := step 3 1068 199 19 h c297_ok
  have h := step 2 1071 200 420 h c298_ok
  have h := step 1 1073 201 718 h c299_ok
  have h := step 4 1074 203 955 h c300_ok
  have h := step 4 1078 204 217 h c301_ok
  have h := step 4 1082 205 60 h c302_ok
  have h := step 3 1086 209 803 h c303_ok
  have h := step 4 1089 213 739 h c304_ok
  have h := step 3 1093 214 288 h c305_ok
  have h := step 4 1096 218 214 h c306_ok
  have h := step 4 1100 218 754 h c307_ok
  have h := step 2 1104 219 301 h c308_ok
  have h := step 2 1106 220 328 h c309_ok
  have h := step 3 1108 221 754 h c310_ok
  have h := step 4 1111 223 479 h c311_ok
  have h := step 1 1115 223 987 h c312_ok
  have h := step 4 1116 225 893 h c313_ok
  have h := step 1 1120 226 328 h c314_ok
  have h := step 2 1121 227 529 h c315_ok
  have h := step 2 1123 231 904 h c316_ok
  have h := step 2 1125 233 552 h c317_ok
  have h := step 1 1127 234 563 h c318_ok
  have h := step 4 1128 235 748 h c319_ok
  have h := step 1 1132 236 885 h c320_ok
  have h := step 2 1133 237 959 h c321_ok
  have h := step 2 1135 239 473 h c322_ok
  have h := step 2 1137 241 852 h c323_ok
  have h := step 2 1139 243 612 h c324_ok
  have h := step 4 1141 245 265 h c325_ok
  have h := step 4 1145 245 763 h c326_ok
  have h := step 2 1149 249 170 h c327_ok
  have h := step 3 1151 250 841 h c328_ok
  have h := step 2 1154 252 58 h c329_ok
  have h := step 4 1156 253 640 h c330_ok
  have h := step 4 1160 255 147 h c331_ok
  have h := step 3 1164 255 620 h c332_ok
  have h := step 3 1167 259 474 h c333_ok
  have h := step 3 1170 260 960 h c334_ok
  have h := step 1 1173 263 878 h c335_ok
  have h := step 1 1174 265 294 h c336_ok
  have h := step 3 1175 266 689 h c337_ok
  have h := step 1 1178 268 123 h c338_ok
  have h := step 4 1179 269 170 h c339_ok
  have h := step 4 1183 271 462 h c340_ok
  have h := step 4 1187 275 777 h c341_ok
  have h := step 3 1191 276 82 h c342_ok
  have h := step 4 1194 281 899 h c343_ok
  have h := step 1 1198 282 1021 h c344_ok
  have h := step 3 1199 284 474 h c345_ok
  have h := step 4 1202 286 151 h c346_ok
  have h := step 1 1206 288 992 h c347_ok
  have h := step 2 1207 290 261 h c348_ok
  have h := step 3 1209 292 311 h c349_ok
  have h := step 2 1212 294 401 h c350_ok
  have h := step 4 1214 295 669 h c351_ok
  have h := step 3 1218 295 898 h c352_ok
  have h := step 4 1221 297 439 h c353_ok
  have h := step 1 1225 298 53 h c354_ok
  have h := step 1 1226 299 577 h c355_ok
  have h := step 3 1227 301 39 h c356_ok
  have h := step 1 1230 303 377 h c357_ok
  have h := step 4 1231 304 598 h c358_ok
  have h := step 3 1235 306 256 h c359_ok
  have h := step 2 1238 307 704 h c360_ok
  have h := step 4 1240 309 418 h c361_ok
  have h := step 1 1244 310 67 h c362_ok
  have h := step 3 1245 312 450 h c363_ok
  have h := step 2 1248 314 210 h c364_ok
  have h := step 2 1250 315 549 h c365_ok
  have h := step 3 1252 316 746 h c366_ok
  have h := step 4 1255 318 340 h c367_ok
  have h := step 4 1259 318 444 h c368_ok
  have h := step 1 1263 319 142 h c369_ok
  have h := step 2 1264 320 755 h c370_ok
  have h := step 4 1266 322 830 h c371_ok
  have h := step 2 1270 323 188 h c372_ok
  have h := step 2 1272 326 597 h c373_ok
  have h := step 2 1274 327 710 h c374_ok
  have h := step 1 1276 330 207 h c375_ok
  have h := step 2 1277 331 551 h c376_ok
  have h := step 3 1279 333 517 h c377_ok
  have h := step 4 1282 335 900 h c378_ok
  have h := step 3 1286 336 707 h c379_ok
  have h := step 3 1289 338 721 h c380_ok
  have h := step 4 1292 339 846 h c381_ok
  have h := step 2 1296 340 493 h c382_ok
  have h := step 4 1298 341 856 h c383_ok
  have h := step 3 1302 342 334 h c384_ok
  have h := step 3 1305 345 476 h c385_ok
  have h := step 4 1308 349 570 h c386_ok
  have h := step 1 1312 350 332 h c387_ok
  have h := step 2 1313 351 601 h c388_ok
  have h := step 3 1315 352 921 h c389_ok
  have h := step 4 1318 354 467 h c390_ok
  have h := step 4 1322 354 562 h c391_ok
  have h := step 4 1326 354 673 h c392_ok
  have h := step 4 1330 354 783 h c393_ok
  have h := step 4 1334 354 891 h c394_ok
  have h := step 4 1338 354 995 h c395_ok
  have h := step 4 1342 355 27 h c396_ok
  have h := step 4 1346 355 113 h c397_ok
  have h := step 4 1350 355 217 h c398_ok
  have h := step 4 1354 355 318 h c399_ok
  have h := step 4 1358 355 427 h c400_ok
  have h := step 4 1362 355 530 h c401_ok
  have h := step 4 1366 355 636 h c402_ok
  have h := step 4 1370 355 692 h c403_ok
  have h := step 4 1374 355 799 h c404_ok
  have h := step 4 1378 355 914 h c405_ok
  have h := step 4 1382 355 1021 h c406_ok
  have h := step 4 1386 356 95 h c407_ok
  have h := step 4 1390 356 165 h c408_ok
  have h := step 3 1394 356 875 h c409_ok
  have h := step 3 1397 358 7 h c410_ok
  have h := step 3 1400 359 391 h c411_ok
  have h := step 2 1403 365 647 h c412_ok
  have h := step 2 1405 367 495 h c413_ok
  have h := step 3 1407 369 848 h c414_ok
  have h := step 2 1410 370 1022 h c415_ok
  have h := step 2 1412 372 910 h c416_ok
  have h := step 4 1414 374 639 h c417_ok
  have h := step 4 1418 374 731 h c418_ok
  have h := step 4 1422 374 827 h c419_ok
  have h := step 4 1426 374 923 h c420_ok
  have h := step 4 1430 374 987 h c421_ok
  have h := step 4 1434 374 1023 h c422_ok
  have h := step 4 1438 375 138 h c423_ok
  have h := step 4 1442 375 291 h c424_ok
  have h := step 4 1446 375 695 h c425_ok
  have h := step 4 1450 375 926 h c426_ok
  have h := step 3 1454 377 254 h c427_ok
  have h := step 3 1457 378 333 h c428_ok
  have h := step 3 1460 379 556 h c429_ok
  have h := step 2 1463 380 957 h c430_ok
  have h := step 4 1465 382 90 h c431_ok
  have h := step 2 1469 383 248 h c432_ok
  have h := step 2 1471 384 632 h c433_ok
  have h := step 4 1473 385 637 h c434_ok
  have h := step 4 1477 386 664 h c435_ok
  have h := step 4 1481 387 641 h c436_ok
  have h := step 4 1485 388 650 h c437_ok
  have h := step 2 1489 388 897 h c438_ok
  have hlast := h 1490 (by omega)
  have hzero : multiLits.get 9 1490 = 0 := by decide +kernel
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

end OMA.E107S112A9FFT

open OMA.E107S112A9FFT in
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R2_H2_R1_H2_R1_H4_R1.H1 := by
  intro g hp hno5 hno6 hj44 hj53 hc hy0 hy1 hy2 hy3 hy4 hy5 hy6
  exact core_false hp hno5 hno6 hj44 hj53 ⟨hc 1 (by decide) (by decide), hc 2 (by decide) (by decide), hc 3 (by decide) (by decide), hc 4 (by decide) (by decide), hc 5 (by decide) (by decide), hc 6 (by decide) (by decide), hc 7 (by decide) (by decide), hc 8 (by decide) (by decide), hc 9 (by decide) (by decide), hc 10 (by decide) (by decide), hc 11 (by decide) (by decide), hc 12 (by decide) (by decide), hc 13 (by decide) (by decide), hc 14 (by decide) (by decide), hy0, hy1, hy2, hy3, hy4, hy5, hy6⟩
