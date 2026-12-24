/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve/open-math-agents).
-/
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1
import Mathlib

/-!
Independence number 9. Let `I` be a largest independent set, and suppose that the template does not occur. A vertex is *high*
if it sees at least 5 of the 9 points of `I`; the other vertices outside `I` are *low*.

* Pairs (4): two vertices outside `I` cannot both see at most 3 points, and two that are not adjacent do not see at most
  4 points together.
* Structure (5): high vertices are pairwise non-adjacent and have at most one neighbour outside `I`.
* Stars (6): the edges between low vertices do not all meet in one vertex.
* Matchings (7): if all low vertices see exactly 4 points, no two of these edges are disjoint. Here the sets of points seen
  determine the graph outside `I`, and a short search extends two disjoint edges until the template appears.
* Conclusion (8): if a low vertex sees at most 3 points, it is adjacent to all other low vertices, which is a star. Otherwise
  the edges meet pairwise but not in one vertex, so they form a triangle, which is impossible.

The finite checks (3) use short tables of ways to place the 11 vertices of the template, see `roles` and `works`. The proofs do
not depend on what is in the tables or in `hints`: a wrong entry could only make a check fail.
-/

open SimpleGraph
open scoped Classical

namespace Nine

/-- Three orders in which roles are filled. -/
def orders : List (List ℕ) := [[10, 9, 3, 1, 0, 2, 7, 6, 8, 5, 4], [10, 9, 6, 8, 0, 2, 7, 5, 4, 1, 3],
  [10, 4, 9, 5, 2, 3, 6, 0, 8, 1, 7]]
/-! Tables of role assignments, see `roles`: for pairs of vertices, for stars and for the search with low vertices. -/
def pairTable : List ℕ := [0x10200000, 0x201000, 0x200020000010, 0x2010]
def starTable : List ℕ := [0xc6573248ba9, 0xca94b862573, 0xc89ab765432, 0xba9587326c4, 0x7ba189325c4, 0x4a91bc65873,
  0xc98a7564b32, 0xc768b95a423, 0x8ca19b47523, 0x6ca14b97853, 0x6794a81bc23, 0x56a78cb9413, 0x569784cba13,
  0x54867a9cb13, 0x45a9b768c13, 0x45a796c8b13]
def table : List ℕ := [0x100390070501, 0x100260080904, 0x100290070604, 0x100280090604, 0x103090080601, 0x908036010,
  0x907045020, 0x908035010, 0x9b48a367c52, 0x706010, 0x9cb15378a26, 0x106007040, 0x8040605010, 0x7010506040,
  0x907026040, 0x7040605010, 0x907035010, 0x103080050901, 0x103090080501, 0x905027040, 0x908030, 0x908045020,
  0xab536217948, 0xb8149257a36, 0xb7345128a69, 0x103080070501, 0x100090470502, 0xbc689437a51, 0x103090070601,
  0x103090070501, 0x908026040, 0x100280070604, 0xba27c148639, 0x308005020, 0x100080470502, 0x508030, 0x807030,
  0x103080070601, 0xac65b397821, 0x906081300, 0x100090480502, 0xb9518347a26, 0x406010, 0xab149253876, 0x604079020,
  0x807026040, 0x807035010, 0x807045020, 0x807036010, 0xa09035010, 0xa09045020, 0xa09036010, 0xc936a485b21,
  0x108007040, 0x3090806100, 0x806010, 0xa843cb95721, 0x40a08069020, 0x605010, 0x508006040, 0x4a07068020,
  0x3080905100, 0x100490070602, 0x506040, 0x907063100, 0x804059020, 0x704059020, 0x1030a0070501, 0x841276a5b09,
  0x70a053100, 0x1000a0390501, 0x100480070602, 0x305020, 0x805027040, 0x526437b8a09, 0x906071300, 0x806070310,
  0xcba47623915, 0x615347b8a09, 0x835126b7a09, 0x846215a7b09, 0x6071080300, 0xa053810900, 0x678214b5a09, 0x805071300,
  0x902064080, 0x604078020, 0x814375b6a09, 0x852143b0a79, 0x865214b7a09, 0x309075100, 0x736521b0a89, 0x3070805100]
/-- Digits (base 128) for the nodes of that search: `i + 1` if entry `i` of `table` works, 0 if one has to go deeper. -/
def hints : ℕ := 0x124049010004001000090000000002400000017804e000000084000002002e009c0000002edc0002d9f00bc021000000042000001002421000003e7e2002000240000000d09000001e3e00d5a0000f043c0801a00240000002c80002004812000007cfc400409c000004df93064802e00010800000021000000800b90800001f0f1001058000098f260c900ae00c000001727000000f1001027000000f260c900300000f3001eb20008c007b1dec7007c03c78f1003000c003000000076edd89000000012000003e00d1a8a0000422781003424000015889e0404f80006000000bc480000088800b000022b00466400100aa60000226004664001013e0128d4a3528d5e00018000000030000005e00b800000b80002002000240000000d450000f02006801700000170000400409c000004c19200b8017000091306487800040810205c000244c1921e3c183060c00020408102e00012260c98f1e0c183063c183060c00020408101c38709000001f3c080890001d447511d00020408001500001e2098324b40170000417014d90006496ad06b41ad06200001c3870e1c3870e1c3468d58000022210084081010204102020408204040810102040810204081020000d1a3560000088840210204040810408081020810102040408102040810204091000068d1ab000004442010810202040820404081040808102020408102040810204891000000000ac02b00ac02b00ac00016000000001c80000003000e40000001c800000b006200580000000b000001601498801600000002c000005801c00000430c0058000021b70c018001600000002c00000580264d440008474e96009801c00000004670000006c300a00001b6e180233800000361429b0a01180002c00000005800000b004c9a7800108e9d2c0130b00000293a7549d520002a000004e000000600c550000a80340104b009aa80005401a0082a66290095c257095c31000000c003000c009000a142920000006001800600480050a1490000003000c0030024002850a480000018006001800e00000001c0000006008e58000dcd86008ce00000029b0a1c2804600c8000005800000b00320001900cc00600c0c800064033001438501298224489b366c00035000001b0a143852801a800001a8000d00060ea0a140e503940e1800014285224488c8000640330014385281c2850a1428500640000c1d4140e503940e503860c194285018a952a54a952a54a800000000

/-! ### 1. Finding the template among named vertices -/

/-! The functions below are evaluated by the kernel, which is fastest with the plain operations `Nat.land`, `Nat.beq`, … -/

/-- Binary digit `i` of `a`. -/
def bit (a i : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight a i) 2) 1
/-- `r` and `s` are adjacent in the template; the number consists of the 11 rows of its adjacency matrix. -/
def te (r s : ℕ) : Bool := bit 0x802a0294280a802a12a0284a80a (Nat.add (Nat.mul 11 r) s)

/-- Named vertices: `0, …, 8` are the points of an independent 9-set; vertex `9 + j` lies outside, and the binary digits of
the number `L[j]`, its *trace*, say which points it may see. Two outside vertices may be adjacent if their traces are
disjoint. -/
def ad (L : List ℕ) (u v : ℕ) : Bool :=
  bif Nat.blt u 9 then (bif Nat.blt v 9 then false else bit (L.getD (Nat.sub v 9) 0) u)
  else bif Nat.blt v 9 then bit (L.getD (Nat.sub u 9) 0) v
  else Nat.beq (Nat.land (L.getD (Nat.sub u 9) 0) (L.getD (Nat.sub v 9) 0)) 0
/-- Vertex `v` can play the role `r`, given the roles in the list. -/
def fits (L : List ℕ) (r v : ℕ) : List (ℕ × ℕ) → Bool
  | [] => Nat.blt v (Nat.add 9 L.length)
  | p :: a => bif Nat.beq p.2 v then false else bif te p.1 r then fits L r v a else bif ad L p.2 v then false else fits L r v a
/-- Give each role in the list the first candidate that fits. -/
def place (L : List ℕ) : List (ℕ × List ℕ) → List (ℕ × ℕ) → Bool
  | [], _ => true
  | (r, c) :: q, a => match c.find? fun v => fits L r v a with
    | none => false
    | some v => place L q ((r, v) :: a)
/-- Digit `r` (base 16) of `w`. It says which outside vertex plays the role `r`; 0 means one of the first `m` points. -/
def dig (w r : ℕ) : ℕ := Nat.mod (Nat.shiftRight w (Nat.mul 4 r)) 16
def roles (m w : ℕ) : List (ℕ × List ℕ) :=
  let o := orders.getD (Nat.mod (Nat.shiftRight w 44) 3) []
  ((o.filter fun r => !Nat.beq (dig w r) 0).map fun r => (r, [Nat.add (dig w r) 8])) ++
    (o.filter fun r => Nat.beq (dig w r) 0).map fun r => (r, List.range m)
/-- The role assignment `w` works. -/
def works (m w : ℕ) (L : List ℕ) : Bool := place L (roles m w) []
/-- One of the listed role assignments works. -/
def tem (T : List ℕ) (m : ℕ) (L : List ℕ) : Bool := T.any fun w => works m w L

/-- The conclusion of the theorem. -/
def Template (C : SimpleGraph (Fin 21)) : Prop :=
  ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
    (i.val, j.val) ∈
      ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6),
        (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ))

variable {C : SimpleGraph (Fin 21)}

lemma bit_eq (a i : ℕ) : bit a i = a.testBit i := by
  have h : bit a i = true ↔ a >>> i % 2 = 1 := Nat.beq_eq ▸ Iff.rfl
  rw [Bool.eq_iff_iff, h, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Nat.shiftRight_eq_div_pow]
lemma beq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by rw [← Bool.not_eq_true, Nat.beq_eq]
lemma ad_eq (L : List ℕ) (u v : ℕ) : ad L u v = if u < 9 then (if v < 9 then false else (L.getD (v - 9) 0).testBit u)
    else if v < 9 then (L.getD (u - 9) 0).testBit v else Nat.beq (L.getD (u - 9) 0 &&& L.getD (v - 9) 0) 0 := by
  have h : ∀ a, Nat.blt a 9 = decide (a < 9) := fun a => by rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq]
  unfold ad
  rw [h, h, ← bit_eq, ← bit_eq]
  by_cases h1 : u < 9 <;> by_cases h2 : v < 9 <;> simp only [h1, h2, decide_true, decide_false, cond_true, cond_false,
    if_true, if_false] <;> rfl

lemma fits_iff {L : List ℕ} {r v : ℕ} : ∀ a, fits L r v a = true ↔
    v < 9 + L.length ∧ ∀ p ∈ a, p.2 ≠ v ∧ (te p.1 r = true ∨ ad L p.2 v = false)
  | [] => by rw [fits, Nat.blt_eq]; simp
  | p :: a => by
    have ih := fits_iff (L := L) (r := r) (v := v) a
    have h1 : Nat.beq p.2 v = true ↔ p.2 = v := by rw [Nat.beq_eq]
    rw [fits, List.forall_mem_cons]
    cases h : Nat.beq p.2 v <;> cases h' : te p.1 r <;> cases h'' : ad L p.2 v <;> simp_all

/-- The roles given so far are consistent: different vertices, and adjacent ones only in adjacent roles. -/
def Good (C : SimpleGraph (Fin 21)) (g : ℕ → Fin 21) (Q : ℕ → Prop) (a : List (ℕ × ℕ)) : Prop :=
  (∀ p ∈ a, Q p.2) ∧ ∀ p ∈ a, ∀ s ∈ a, p ≠ s →
    p.2 ≠ s.2 ∧ (C.Adj (g p.2) (g s.2) → te p.1 s.1 = true ∨ te s.1 p.1 = true)

lemma place_spec {L : List ℕ} {g : ℕ → Fin 21} {Q : ℕ → Prop}
    (h : ∀ u v, Q u → Q v → C.Adj (g u) (g v) → ad L u v = true) : ∀ (q : List (ℕ × List ℕ)) (a : List (ℕ × ℕ)),
    (∀ p ∈ q, ∀ v ∈ p.2, v < 9 + L.length → Q v) → Good C g Q a → place L q a = true →
    ∃ b, Good C g Q b ∧ (∀ p ∈ a, p ∈ b) ∧ ∀ p ∈ q, ∃ v, (p.1, v) ∈ b := by
  intro q
  induction q with
  | nil => exact fun a _ ha _ => ⟨a, ha, fun _ h => h, by simp⟩
  | cons x q ih =>
    obtain ⟨r, c⟩ := x
    intro a hq ha hp
    rw [place] at hp
    split at hp
    · cases hp
    rename_i v hv
    have hf := List.find?_some hv
    rw [fits_iff] at hf
    have hQ : Q v := hq (r, c) (by simp) v (List.mem_of_find?_eq_some hv) hf.1
    have key : ∀ p ∈ a, p.2 ≠ v ∧ (C.Adj (g p.2) (g v) → te p.1 r = true) := fun p hp =>
      ⟨(hf.2 p hp).1, fun hadj => (hf.2 p hp).2.resolve_right (by simp [h _ _ (ha.1 p hp) hQ hadj])⟩
    obtain ⟨b, h1, h2, h3⟩ := ih ((r, v) :: a) (fun p hp => hq p (by simp [hp])) ⟨by
      simpa using ⟨hQ, fun a b h => ha.1 (a, b) h⟩, by
      intro p hp s hs hne
      rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hs with rfl | hs
      · exact absurd rfl hne
      · exact ⟨(key s hs).1.symm, fun e => Or.inr ((key s hs).2 e.symm)⟩
      · exact ⟨(key p hp).1, fun e => Or.inl ((key p hp).2 e)⟩
      · exact ha.2 p hp s hs hne⟩ hp
    refine ⟨b, h1, fun p hp => h2 p (by simp [hp]), fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    exacts [⟨v, h2 _ (by simp)⟩, h3 p hp]

/-- If a role assignment works for named vertices of `C`, then `C` contains the template. -/
lemma works_false (hE : ¬ Template C) {m : ℕ} (hm : m ≤ 9) {P : ℕ → Fin 21} (hP : ∀ i < m, ∀ j < m, P i = P j → i = j)
    (hP' : ∀ i < m, ∀ j < m, ¬ C.Adj (P i) (P j)) {N : List (Fin 21)} (hN : N.Nodup) (hNP : ∀ x ∈ N, ∀ i < m, x ≠ P i)
    {t : Fin 21 → ℕ} (h1 : ∀ x ∈ N, ∀ i < m, C.Adj x (P i) → (t x).testBit i = true)
    (h2 : ∀ x ∈ N, ∀ y ∈ N, C.Adj x y → t x &&& t y = 0) (w : ℕ) : works m w (N.map t) = false := by
  rw [Bool.eq_false_iff]
  intro hw
  let g : ℕ → Fin 21 := fun v => if v < 9 then P v else N.getD (v - 9) 0
  let Q : ℕ → Prop := fun v => v < m ∨ 9 ≤ v ∧ v < 9 + N.length
  have gm : ∀ {v}, v < m → g v = P v := fun h => if_pos (by omega)
  have gN : ∀ {v} (_ : 9 ≤ v) (hv : v < 9 + N.length), g v = N[v - 9]'(by omega) ∧ g v ∈ N := fun {v} h hv => by
    have : g v = N[v - 9]'(by omega) := by simp only [g]; rw [if_neg (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact ⟨this, this ▸ List.getElem_mem _⟩
  have gt : ∀ {v}, 9 ≤ v → v < 9 + N.length → (N.map t).getD (v - 9) 0 = t (g v) := fun {v} h hv => by
    rw [(gN h hv).1, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]
  have inj : ∀ u v, Q u → Q v → g u = g v → u = v := by
    rintro u v (hu | ⟨hu, hu'⟩) (hv | ⟨hv, hv'⟩) e
    · exact hP u hu v hv (by rw [← gm hu, ← gm hv, e])
    · exact absurd (by rw [← e, gm hu]) (hNP _ (gN hv hv').2 u hu)
    · exact absurd (by rw [e, gm hv]) (hNP _ (gN hu hu').2 v hv)
    · have := hN.getElem_inj_iff.mp ((gN hu hu').1.symm.trans (e.trans (gN hv hv').1)); omega
  have had : ∀ u v, Q u → Q v → C.Adj (g u) (g v) → ad (N.map t) u v = true := by
    rintro u v (hu | ⟨hu, hu'⟩) (hv | ⟨hv, hv'⟩) e <;> rw [ad_eq]
    · rw [gm hu, gm hv] at e; exact absurd e (hP' u hu v hv)
    · rw [if_pos (by omega), if_neg (by omega), gt hv hv']
      exact h1 _ (gN hv hv').2 u hu (gm hu ▸ e.symm)
    · rw [if_neg (by omega), if_pos (by omega), gt hu hu']
      exact h1 _ (gN hu hu').2 v hv (gm hv ▸ e)
    · rw [if_neg (by omega), if_neg (by omega), gt hu hu', gt hv hv', h2 _ (gN hu hu').2 _ (gN hv hv').2 e]; rfl
  obtain ⟨b, hb, -, hr⟩ := place_spec had _ [] (by
    intro p hp v hv hlt
    rw [List.length_map] at hlt
    simp only [roles, List.mem_append, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨r, ⟨-, hr⟩, rfl⟩ | ⟨r, -, rfl⟩
    · rw [Bool.not_eq_true', beq_false] at hr
      replace hv : v = dig w r + 8 := List.mem_singleton.mp hv
      exact Or.inr (by omega)
    · exact Or.inl (List.mem_range.mp hv)) ⟨by simp, by simp⟩ hw
  have ho : ∀ w' < 3, ∀ r < 11, r ∈ orders.getD w' [] := by decide
  have hv : ∀ r : Fin 11, ∃ v, (r.val, v) ∈ b := fun r => by
    have h : r.val ∈ orders.getD (Nat.mod (Nat.shiftRight w 44) 3) [] := ho _ (Nat.mod_lt _ (by norm_num)) r r.isLt
    by_cases hd : dig w r.val = 0
    · exact hr (r.val, List.range m) (List.mem_append_right _ (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨h, by rw [hd]; rfl⟩, rfl⟩))
    · exact hr (r.val, [Nat.add (dig w r.val) 8])
        (List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨h, by rw [Bool.not_eq_true', beq_false]; exact hd⟩, rfl⟩))
  choose v hv using hv
  have key := fun i j (h : i ≠ j) => hb.2 _ (hv i) _ (hv j) fun e => h (Fin.ext (Prod.ext_iff.mp e).1)
  refine hE ⟨⟨fun i => g (v i), fun i j e => by_contra fun h => (key i j h).1 (inj _ _ (hb.1 _ (hv i)) (hb.1 _ (hv j)) e)⟩,
    fun i j hij e => ?_⟩
  have fin : ∀ i j : Fin 11, i < j → te i j = true ∨ te j i = true → (i.val, j.val) ∈
      ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6),
        (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ)) := by decide
  exact fin i j hij ((key i j hij.ne).2 e)

lemma tem_false {T : List ℕ} {m : ℕ} {L : List ℕ} (h : ∀ w, works m w L = false) : tem T m L = false :=
  List.any_eq_false.mpr fun w _ => by rw [h]; exact Bool.false_ne_true

/-! ### 2. Labelling a 9-set and traces -/

variable {f : Equiv.Perm (Fin 21)} {W : Finset (Fin 21)}

/-- The vertex with label `i`. -/
def pt (f : Equiv.Perm (Fin 21)) (i : ℕ) : Fin 21 := f (Fin.ofNat 21 i)
/-- `f` gives the labels `0, …, 8` to the vertices of `W`. -/
def Lab (f : Equiv.Perm (Fin 21)) (W : Finset (Fin 21)) : Prop := ∀ i < 21, pt f i ∈ W ↔ i < 9
/-- The neighbours of `x` in `W` as a number. -/
noncomputable def tr (C : SimpleGraph (Fin 21)) (f : Equiv.Perm (Fin 21)) (x : Fin 21) : ℕ :=
  Nat.ofBits fun i : Fin 9 => decide (C.Adj x (pt f i))
/-- The neighbours of `x` in `W`. -/
noncomputable def nb (C : SimpleGraph (Fin 21)) (W : Finset (Fin 21)) (x : Fin 21) : Finset (Fin 21) := W.filter (C.Adj x)
/-- Number of digits 1 of a number below 512. -/
def pop (a : ℕ) : ℕ :=
  let p := fun b => Nat.mod (Nat.shiftRight 0x4332322132212110 (Nat.mul 4 (Nat.mod b 16))) 16
  Nat.add (Nat.add (p a) (p (Nat.div a 16))) (Nat.div a 256)
lemma pop_eq : ∀ a < 512, pop a = ((Finset.range 9).filter fun i => a.testBit i = true).card := by decide +kernel

lemma pt_inj {i j : ℕ} (hi : i < 21) (hj : j < 21) (h : pt f i = pt f j) : i = j := by
  have := congrArg Fin.val (f.injective h)
  rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
lemma exists_pt (x : Fin 21) : ∃ i < 21, pt f i = x :=
  ⟨f.symm x, (f.symm x).isLt, by simp [pt]⟩
lemma Lab.exists_pt (hf : Lab f W) {x : Fin 21} (hx : x ∈ W) : ∃ i < 9, pt f i = x := by
  obtain ⟨i, hi, rfl⟩ := Nine.exists_pt (f := f) x
  exact ⟨i, (hf i hi).mp hx, rfl⟩
lemma tr_bit {x : Fin 21} {i : ℕ} (hi : i < 9) : (tr C f x).testBit i = true ↔ C.Adj x (pt f i) := by
  rw [tr, Nat.testBit_ofBits_lt _ _ hi]; simp
lemma tr_lt (x : Fin 21) : tr C f x < 512 := Nat.ofBits_lt_two_pow _
lemma ext_bits {a b : ℕ} (ha : a < 512) (hb : b < 512) (h : ∀ i < 9, (a.testBit i = true ↔ b.testBit i = true)) :
    a = b := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < 9
  · exact Bool.eq_iff_iff.mpr (h i hi)
  · have h9 : 512 ≤ 2 ^ i := Nat.pow_le_pow_right (n := 2) (by norm_num) (not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow (ha.trans_le h9), Nat.testBit_lt_two_pow (hb.trans_le h9)]
lemma land_zero {a b : ℕ} (ha : a < 512) : a &&& b = 0 ↔ ∀ i < 9, a.testBit i = true → b.testBit i = false := by
  constructor
  · intro h i _ hi
    have := congrArg (Nat.testBit · i) h
    simpa [hi] using this
  · intro h
    refine ext_bits (Nat.and_le_left.trans_lt ha) (by norm_num) fun i hi => ?_
    simpa using h i hi

/-- Sort the vertices: first `A`, then `B`, then the rest of `W`. -/
lemma label {A B : Finset (Fin 21)} (hW : W.card = 9) (hA : A ⊆ W) (hB : B ⊆ W) (hAB : Disjoint A B) :
    ∃ f : Equiv.Perm (Fin 21), Lab f W ∧ (∀ i < 21, pt f i ∈ A ↔ i < A.card) ∧
      ∀ i < 21, pt f i ∈ B ↔ A.card ≤ i ∧ i < A.card + B.card := by
  obtain ⟨r, hr⟩ : ∃ r : Fin 21 → ℕ, ∀ z, r z = if z ∈ A then 0 else if z ∈ B then 1 else if z ∈ W then 2 else 3 :=
    ⟨_, fun _ => rfl⟩
  have key : ∀ (a : ℕ) (S : Finset (Fin 21)), (∀ z, r z ≤ a ↔ z ∈ S) → ∀ i < 21,
      (pt (Tuple.sort r) i ∈ S ↔ i < S.card) := by
    intro a S hS i hi
    have h1 := Tuple.lt_card_le_iff_apply_le_of_monotone (j := Fin.ofNat 21 i) (a := a) (Tuple.monotone_sort r)
    have h2 : (Finset.univ.filter fun i => (r ∘ Tuple.sort r) i ≤ a).card = S.card :=
      Finset.card_equiv (Tuple.sort r) fun i => by simp [hS]
    rw [h2, Fin.val_ofNat, Nat.mod_eq_of_lt hi] at h1
    rw [← hS]; exact h1.symm
  have hd : ∀ z, z ∈ A → z ∉ B := fun z h => Finset.disjoint_left.mp hAB h
  have k0 := key 0 A fun z => by rw [hr]; split_ifs <;> simp [*]
  have k1 := key 1 (A ∪ B) fun z => by rw [hr, Finset.mem_union]; split_ifs <;> simp [*]
  have k2 := key 2 W fun z => by
    have := @hA z; have := @hB z; rw [hr]; split_ifs <;> simp_all
  rw [Finset.card_union_of_disjoint hAB] at k1
  refine ⟨_, fun i hi => hW ▸ k2 i hi, k0, fun i hi => ?_⟩
  have h0 := k0 i hi; have h1 := k1 i hi; have h2 := hd (pt (Tuple.sort r) i)
  rw [Finset.mem_union] at h1
  constructor
  · intro h; have := h1.mp (Or.inr h); have : ¬ i < A.card := fun h' => h2 (h0.mpr h') h
    omega
  · intro h; exact (h1.mpr h.2).resolve_left fun h' => by have := h0.mp h'; omega

lemma card_label (hf : Lab f W) (p : Fin 21 → Prop) :
    (W.filter p).card = ((Finset.range 9).filter fun i => p (pt f i)).card := by
  symm
  refine Finset.card_nbij (pt f) (fun i hi => ?_) (fun i hi j hj h => ?_) fun x hx => ?_
  · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, Finset.mem_filter] at hi ⊢
    exact ⟨(hf i (by omega)).mpr hi.1, hi.2⟩
  · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi hj
    exact pt_inj (by omega) (by omega) h
  · simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx
    obtain ⟨i, hi, rfl⟩ := hf.exists_pt hx.1
    exact ⟨i, by simp [hi, hx.2], rfl⟩
lemma pop_tr (hf : Lab f W) (x : Fin 21) : pop (tr C f x) = (nb C W x).card := by
  rw [nb, card_label hf, pop_eq _ (tr_lt x)]
  exact congrArg Finset.card (Finset.filter_congr fun i hi => tr_bit (Finset.mem_range.mp hi))

/-! ### 3. The finite checks -/

def four : List ℕ := (List.range 512).filter fun a => pop a = 4

/-- The traces `a`, `b`, `s` lead to the template if their vertices play the roles 1, 3 and 5. This is only tried if `a` and `b`
share three points and `s` contains two of the points in `a` or `b`. -/
def bad (a b s : ℕ) : Bool :=
  Nat.beq (pop (Nat.land a b)) 3 && (Nat.beq (pop (Nat.land s (Nat.lor a b))) 2 && works 9 0x100000302010 [a, b, s])
/-- After the traces `L`, `a` a low vertex with the trace `s` is still possible. -/
def ok (L : List ℕ) (a s : ℕ) : Bool :=
  !Nat.beq a s && L.all fun x => !(bad x a s || (bad x s a || bad a s x))
/-- A trace `a` in `L` with four points and a point `b` outside it that has no known common neighbour with `a`. -/
def gap (L : List ℕ) : Option (ℕ × ℕ) :=
  L.findSome? fun a => if pop a = 4 then
    ((List.range 9).find? fun b => !(bit a b || L.any fun s => Nat.beq (Nat.land s a) 0 && bit s b)).map fun b => (a, b)
  else none

/-! The search returns the unused hints if it succeeds, and `none` otherwise. -/

/-- Run `g` on all elements of a list. -/
def run {α : Type} (g : α → ℕ → Option ℕ) : List α → ℕ → Option ℕ
  | [], H => some H
  | x :: l, H => match g x H with
    | none => none
    | some H' => run g l H'
/-- Follow the next hint: use a role assignment, or go on with `next`. -/
def visit (L : List ℕ) (H : ℕ) (next : ℕ → Option ℕ) : Option ℕ :=
  match Nat.mod H 128 with
  | 0 => next (Nat.div H 128)
  | i + 1 => bif works 9 (table.getD i 0) L then some (Nat.div H 128) else none
/-- All ways to add `n` high vertices with traces from `D` lead to the template. -/
def highs : ℕ → List ℕ → List ℕ → ℕ → Option ℕ
  | 0, _, _ => fun _ => none
  | n + 1, L, D => run (fun l H => match l with
    | [] => some H
    | s :: r => visit (L ++ [s]) H (highs n (L ++ [s]) (s :: r))) D.tails
/-- All ways to add `n` vertices, the low ones with traces from `K`, lead to the template. -/
def lows : ℕ → List ℕ → List ℕ → ℕ → Option ℕ
  | 0, _, _ => fun _ => none
  | n + 1, L, K => match gap L with
    | some (a, b) => run (fun s H => visit (L ++ [s]) H (lows n (L ++ [s]) (K.filter (ok L s))))
        ((511 ^^^ a) :: K.filter fun s => Nat.beq (Nat.land s a) 0 && bit s b)
    | none => fun H => (run (fun l H => match l with
        | [] => some H
        | s :: r => visit (L ++ [s]) H (lows n (L ++ [s]) (r.filter (ok L s)))) K.tails H).bind
          (highs (n + 1) L ((L.filter fun a => pop a = 4).map (511 ^^^ ·) ++ [511]))

/-- Permutations of the nine points used to normalise two traces. -/
def perms : List (Equiv.Perm (Fin 21)) := [.swap 0 1, .swap 1 2, .swap 2 3, .swap 4 5, .swap 5 6, .swap 6 7]
def flip : Equiv.Perm (Fin 21) := .swap 0 4 * .swap 1 5 * .swap 2 6 * .swap 3 7
def permute (s : Equiv.Perm (Fin 21)) (a : ℕ) : ℕ := Nat.ofBits fun i : Fin 9 => a.testBit (s (Fin.ofNat 21 i))
def key (a b : ℕ) : ℕ := 512 * a + b
/-- `a` alone is least among its images. -/
def least₁ (a : ℕ) : Bool := (flip :: perms).all fun s => Nat.ble a (permute s a)
/-- `a`, `b` have the least key among the pairs obtained by symmetries. -/
def least (a b : ℕ) : Bool := decide (key a b ≤ key b a) && (decide (key a b ≤ key (permute flip a) (permute flip b)) &&
  perms.all fun s => decide (key a b ≤ key (permute s a) (permute s b)))

/-- Stars: a centre, and `rem` vertices grouped into its neighbours with at most `q` pendants each. -/
def stars : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => false
  | n + 1, rem, i, q, L => if rem = 0 then tem starTable 0 L else (List.range (q + 1)).all fun p => decide (rem < p + 1) ||
      stars n (rem - (p + 1)) (i + 1) (min p 3)
        (L ++ (0xffffe ^^^ 4 <<< i) :: List.replicate p (1 + 4 <<< i))

lemma pair_ok : (∀ b ∈ List.range 512, pop b = 3 → tem pairTable 9 [7, b] = true ∧ (b &&& 15 ≠ 0 → tem pairTable 9 [15, b] = true)) ∧
    tem pairTable 9 [15, 15] = true := by decide +kernel
lemma stars_ok : stars 12 11 0 4 [1] = true := by decide +kernel
/-- Low traces that are possible after 0-3 and 4-7. -/
def second : List ℕ := four.filter fun s => s != 15 && ok [15] 240 s
/-- The search for two disjoint edges with the traces 0-3, 4-7 and `a`, `b`. -/
def pairs (a b H : ℕ) : Option ℕ := bif Nat.beq (Nat.land a b) 0 && least a b then
    visit [15, 240, a, b] H (lows 8 [15, 240, a, b] ((second.filter (ok [15, 240] a)).filter (ok [15, 240, a] b)))
  else some H
lemma lows_ok : (run (fun a H => bif least₁ a then run (pairs a) (second.filter (ok [15, 240] a)) H else some H)
    second hints).isSome = true := by decide +kernel

/-! ### 4. Pairs of vertices outside an independent 9-set -/

lemma mem_nb {x w : Fin 21} : w ∈ nb C W x ↔ w ∈ W ∧ C.Adj x w := Finset.mem_filter
lemma nb_sub {x : Fin 21} : nb C W x ⊆ W := Finset.filter_subset _ _

lemma tem_nine (hE : ¬ Template C) (hf : Lab f W) (hi : ∀ x ∈ W, ∀ y ∈ W, ¬ C.Adj x y) {N : List (Fin 21)} (hN : N.Nodup)
    (hNW : ∀ x ∈ N, x ∉ W) {t : Fin 21 → ℕ} (h1 : ∀ x ∈ N, ∀ i < 9, C.Adj x (pt f i) → (t x).testBit i = true)
    (h2 : ∀ x ∈ N, ∀ y ∈ N, C.Adj x y → t x &&& t y = 0) : ∀ w, works 9 w (N.map t) = false :=
  works_false hE le_rfl (fun i hi j hj h => pt_inj (by omega) (by omega) h)
    (fun i hi' j hj => hi _ ((hf i (by omega)).mpr hi') _ ((hf j (by omega)).mpr hj)) hN
    (fun x hx i hi' e => hNW x hx (e ▸ (hf i (by omega)).mpr hi')) h1 h2

/-- `u` sees at most `A`, and `v` at most `B`. -/
lemma pair_core (hE : ¬ Template C) (hW : W.card = 9) (hi : ∀ x ∈ W, ∀ y ∈ W, ¬ C.Adj x y) {A B : Finset (Fin 21)}
    (hA : A ⊆ W) (hB : B ⊆ W) {u v : Fin 21} (hu : u ∉ W) (hv : v ∉ W) (huv : u ≠ v) (hu' : nb C W u ⊆ A)
    (hv' : nb C W v ⊆ B) (hd : C.Adj u v → Disjoint A B)
    (hc : A.card = 4 ∧ A = B ∨ A.card = 4 ∧ B.card = 3 ∧ (A ∩ B).Nonempty ∨ A.card = 3 ∧ B.card = 3) : False := by
  obtain ⟨f, hf, hfA, -⟩ := label hW hA (Finset.empty_subset _) (Finset.disjoint_empty_right _)
  let b := Nat.ofBits fun i : Fin 9 => decide (pt f i ∈ B)
  have hb : ∀ i < 9, (b.testBit i = true ↔ pt f i ∈ B) := fun i hi => by
    simp only [b]; rw [Nat.testBit_ofBits_lt _ _ hi]; simp
  have hb9 : b < 512 := Nat.ofBits_lt_two_pow _
  have ha : ∀ i < 9, ((2 ^ A.card - 1).testBit i = true ↔ pt f i ∈ A) := fun i hi => by
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq, hfA i (by omega)]
  have ha9 : 2 ^ A.card - 1 < 512 := by
    have : A.card ≤ 9 := hW ▸ Finset.card_le_card hA
    have := Nat.pow_le_pow_right (n := 2) (by norm_num) this; omega
  have hp : pop b = B.card := by
    rw [pop_eq _ hb9]
    refine (congrArg Finset.card (Finset.filter_congr fun i hi => hb i (Finset.mem_range.mp hi))).trans ?_
    refine Eq.trans ?_ ((card_label hf (· ∈ B)).symm.trans ?_)
    · congr!
    · congr 1; ext x; simpa using @hB x
  have hd' : C.Adj u v → (2 ^ A.card - 1) &&& b = 0 := fun h => (land_zero ha9).mpr fun i hi h1 => by
    by_contra h2
    exact Finset.disjoint_left.mp (hd h) ((ha i hi).mp h1) ((hb i hi).mp (by simpa using h2))
  have key := tem_nine hE hf hi (N := [u, v]) (by simp [huv]) (by simp [hu, hv])
    (t := fun z => if z = u then 2 ^ A.card - 1 else b) (by
      intro x hx i hi h
      have hw := (hf i (by omega)).mpr hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [if_pos rfl, ha i hi]; exact hu' (mem_nb.mpr ⟨hw, h⟩)
      · rw [if_neg huv.symm, hb i hi]; exact hv' (mem_nb.mpr ⟨hw, h⟩)) (by
      intro x hx y hy h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl h.ne
      · simpa [huv.symm] using hd' h
      · simpa [huv.symm, Nat.land_comm] using hd' h.symm
      · exact absurd rfl h.ne)
  simp only [List.map_cons, List.map_nil, if_pos, if_neg huv.symm] at key
  replace key := tem_false (T := pairTable) key
  rcases hc with ⟨h1, rfl⟩ | ⟨h1, h2, w, hw⟩ | ⟨h1, h2⟩
  · have : b = 15 := ext_bits hb9 (by norm_num) fun i hi => by rw [hb i hi, ← ha i hi, h1]; exact Iff.rfl
    rw [h1, this] at key
    exact absurd pair_ok.2 (by rw [show tem pairTable 9 [15, 15] = false from key]; decide)
  · obtain ⟨hw1, hw2⟩ := Finset.mem_inter.mp hw
    obtain ⟨i, hi, rfl⟩ := hf.exists_pt (hA hw1)
    have h3 := (ha i hi).mpr hw1
    rw [h1] at key h3
    refine absurd ((pair_ok.1 b (List.mem_range.mpr hb9) (hp.trans h2)).2 fun h => ?_)
      (by rw [show tem pairTable 9 [15, b] = false from key]; decide)
    have := (land_zero hb9).mp h i hi ((hb i hi).mpr hw2)
    exact Bool.false_ne_true (this.symm.trans h3)
  · rw [h1] at key
    exact absurd (pair_ok.1 b (List.mem_range.mpr hb9) (hp.trans h2)).1
      (by rw [show tem pairTable 9 [7, b] = false from key]; decide)

/-- Two non-adjacent vertices with at most 4 neighbours together. -/
lemma pair_union (hE : ¬ Template C) (hW : W.card = 9) (hi : ∀ x ∈ W, ∀ y ∈ W, ¬ C.Adj x y) {u v : Fin 21} (hu : u ∉ W)
    (hv : v ∉ W) (huv : u ≠ v) (ha : ¬ C.Adj u v) (hc : (nb C W u ∪ nb C W v).card ≤ 4) : False := by
  obtain ⟨A, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq (Finset.union_subset nb_sub nb_sub) hc (by omega)
  exact pair_core hE hW hi h2 h2 hu hv huv (Finset.union_subset_left h1) (Finset.union_subset_right h1)
    (fun h => absurd h ha) (Or.inl ⟨h3, rfl⟩)

/-- Two vertices with at most 3 neighbours each. -/
lemma pair_small (hC : C.CliqueFree 3) (hE : ¬ Template C) (hW : W.card = 9) (hi : ∀ x ∈ W, ∀ y ∈ W, ¬ C.Adj x y) {u v : Fin 21}
    (hu : u ∉ W) (hv : v ∉ W) (huv : u ≠ v) (h1 : (nb C W u).card ≤ 3) (h2 : (nb C W v).card ≤ 3) : False := by
  by_cases ha : C.Adj u v
  · have hd : nb C W u ⊆ W \ nb C W v := fun w hw => Finset.mem_sdiff.mpr ⟨nb_sub hw, fun hw' =>
      hC _ (is3Clique_triple_iff.mpr ⟨ha, (mem_nb.mp hw).2, (mem_nb.mp hw').2⟩)⟩
    have c := Finset.card_sdiff_add_card_eq_card (nb_sub (C := C) (W := W) (x := v))
    obtain ⟨A, a1, a2, a3⟩ := Finset.exists_subsuperset_card_eq hd h1 (by omega)
    have hd' : nb C W v ⊆ W \ A := fun w hw => Finset.mem_sdiff.mpr ⟨nb_sub hw, fun hw' =>
      (Finset.mem_sdiff.mp (a2 hw')).2 hw⟩
    have aW := a2.trans Finset.sdiff_subset
    have c' := Finset.card_sdiff_add_card_eq_card aW
    obtain ⟨B, b1, b2, b3⟩ := Finset.exists_subsuperset_card_eq hd' h2 (by omega)
    exact pair_core hE hW hi aW (b2.trans Finset.sdiff_subset) hu hv huv a1 b1
      (fun _ => Finset.disjoint_left.mpr fun w hw hw' => (Finset.mem_sdiff.mp (b2 hw')).2 hw) (Or.inr (Or.inr ⟨a3, b3⟩))
  · obtain ⟨A, a1, a2, a3⟩ := Finset.exists_subsuperset_card_eq (nb_sub (C := C) (x := u)) h1 (by omega)
    obtain ⟨B, b1, b2, b3⟩ := Finset.exists_subsuperset_card_eq (nb_sub (C := C) (x := v)) h2 (by omega)
    exact pair_core hE hW hi a2 b2 hu hv huv a1 b1 (fun h => absurd h ha) (Or.inr (Or.inr ⟨a3, b3⟩))

/-- Two non-adjacent vertices, `u` with at most 4 neighbours and `v` with at most 3 if one of `u` is counted for `v`. -/
lemma pair_common (hE : ¬ Template C) (hW : W.card = 9) (hi : ∀ x ∈ W, ∀ y ∈ W, ¬ C.Adj x y) {u v w : Fin 21} (hu : u ∉ W)
    (hv : v ∉ W) (huv : u ≠ v) (ha : ¬ C.Adj u v) (h1 : (nb C W u).card ≤ 4) (hw : w ∈ nb C W u)
    (h2 : (insert w (nb C W v)).card ≤ 3) : False := by
  obtain ⟨A, a1, a2, a3⟩ := Finset.exists_subsuperset_card_eq (nb_sub (C := C) (x := u)) h1 (by omega)
  obtain ⟨B, b1, b2, b3⟩ := Finset.exists_subsuperset_card_eq (Finset.insert_subset (nb_sub hw) (nb_sub (C := C) (x := v)))
    h2 (by omega)
  exact pair_core hE hW hi a2 b2 hu hv huv a1 ((Finset.subset_insert _ _).trans b1) (fun h => absurd h ha)
    (Or.inr (Or.inl ⟨a3, b3, w, Finset.mem_inter.mpr ⟨a1 hw, b1 (Finset.mem_insert_self _ _)⟩⟩))

/-! ### 5. High and low vertices

`I` is a largest independent set. A vertex is high if it sees at least 5 points of `I`; a vertex outside `I` that is not
high is called low. -/

def High (C : SimpleGraph (Fin 21)) (I : Finset (Fin 21)) (x : Fin 21) : Prop := 5 ≤ (nb C I x).card

/-- The situation in which we look for a contradiction. -/
structure Bad (C : SimpleGraph (Fin 21)) (I : Finset (Fin 21)) : Prop where
  tri : ∀ {x y z}, C.Adj x y → C.Adj x z → ¬ C.Adj y z
  com : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w
  no : ¬ Template C
  nine : I.card = 9
  ind : ∀ x ∈ I, ∀ y ∈ I, ¬ C.Adj x y
  max : ∀ J : Finset (Fin 21), (∀ x ∈ J, ∀ y ∈ J, ¬ C.Adj x y) → J.card ≤ 9

variable {I : Finset (Fin 21)} (H : Bad C I)
include H

lemma Bad.free : C.CliqueFree 3 := fun s hs => by
  obtain ⟨a, b, c, h1, h2, h3, -⟩ := is3Clique_iff.mp hs
  exact H.tri h1 h2 h3

lemma Bad.high_out {x : Fin 21} (h : High C I x) : x ∉ I := fun hx => by
  have : nb C I x = ∅ := Finset.filter_eq_empty_iff.mpr fun y hy => H.ind x hx y hy
  rw [High, this] at h; simp at h

lemma Bad.high_high {x y : Fin 21} (hx : High C I x) (hy : High C I y) : ¬ C.Adj x y := fun h => by
  have h1 := Finset.card_union_add_card_inter (nb C I x) (nb C I y)
  have h2 := Finset.card_le_card (Finset.union_subset (nb_sub (C := C) (W := I) (x := x)) (nb_sub (C := C) (x := y)))
  have := H.nine
  unfold High at hx hy
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (nb C I x ∩ nb C I y).card by omega)
  rw [Finset.mem_inter, mem_nb, mem_nb] at hz
  exact H.tri h hz.1.2 hz.2.2

/-- A high vertex has at most one neighbour outside `I`. -/
lemma Bad.one {h x y : Fin 21} (hh : High C I h) (h1 : C.Adj h x) (h2 : C.Adj h y) (hx : x ∉ I) (hy : y ∉ I) : x = y := by
  by_contra hxy
  refine pair_union H.no H.nine H.ind hx hy hxy (H.tri h1 h2) ?_
  have h3 : nb C I x ∪ nb C I y ⊆ I \ nb C I h := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw <;> rw [mem_nb] at hw <;>
      refine Finset.mem_sdiff.mpr ⟨hw.1, fun hw' => ?_⟩
    · exact H.tri h1 (mem_nb.mp hw').2 hw.2
    · exact H.tri h2 (mem_nb.mp hw').2 hw.2
  have h4 := Finset.card_sdiff_add_card_eq_card (nb_sub (C := C) (W := I) (x := h))
  have := Finset.card_le_card h3; have := H.nine
  unfold High at hh; omega

lemma Bad.nonempty {x : Fin 21} (hx : x ∉ I) : (nb C I x).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h' : ∀ y ∈ I, ¬ C.Adj x y := fun y hy hxy => by
    have := mem_nb.mpr ⟨hy, hxy⟩; rw [h] at this; simp at this
  have := H.max (insert x I) (by
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
    exacts [C.irrefl, h' b hb', fun e => h' a ha' e.symm, H.ind a ha' b hb'])
  rw [Finset.card_insert_of_notMem hx, H.nine] at this; omega

/-- Two low vertices, one of them with exactly 4 points, share at most 3. -/
lemma Bad.share {x y : Fin 21} (hx : x ∉ I) (hy : y ∉ I) (hxy : x ≠ y) (h4 : (nb C I x).card = 4) (hy' : ¬ High C I y) :
    (nb C I x ∩ nb C I y).card ≤ 3 := by
  by_contra h
  have e1 : nb C I x ∩ nb C I y = nb C I x := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have e2 : nb C I x ∩ nb C I y = nb C I y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    (by unfold High at hy'; omega)
  obtain ⟨w, hw⟩ := H.nonempty hx
  have hw' := e1.symm ▸ hw
  rw [Finset.mem_inter, mem_nb, mem_nb] at hw'
  refine pair_union H.no H.nine H.ind hx hy hxy (fun h => H.tri h hw'.1.2 hw'.2.2) ?_
  rw [← e1.symm.trans e2, Finset.union_self, h4]

/-- A low vertex with 4 points has at most 4 high neighbours, if there are two more low vertices. -/
lemma Bad.pend_le {y z z' : Fin 21} (hy : y ∉ I) (h4 : (nb C I y).card = 4) (hz : z ∉ I) (hz' : z' ∉ I) (lz : ¬ High C I z)
    (lz' : ¬ High C I z') (h1 : y ≠ z) (h2 : y ≠ z') (h3 : z ≠ z') {P : Finset (Fin 21)}
    (hP : ∀ h ∈ P, High C I h ∧ C.Adj y h) : P.card ≤ 4 := by
  by_contra hlt
  obtain ⟨P', hP', h5⟩ := Finset.exists_subset_card_eq (show 5 ≤ P.card by omega)
  replace hP := fun h hh => hP h (hP' hh)
  have hW : (nb C I y ∪ P').card = 9 := by
    rw [Finset.card_union_of_disjoint, h4, h5]
    exact Finset.disjoint_left.mpr fun w hw hw' => H.high_out (hP w hw').1 (nb_sub hw)
  have hi : ∀ a ∈ nb C I y ∪ P', C.Adj y a := fun a ha => by
    rcases Finset.mem_union.mp ha with h | h
    exacts [(mem_nb.mp h).2, (hP a h).2]
  have small : ∀ z, z ∉ I → ¬ High C I z → y ≠ z → z ∉ nb C I y ∪ P' ∧ (nb C (nb C I y ∪ P') z).card ≤ 3 := by
    intro z hz lz hyz
    refine ⟨fun h => ?_, (Finset.card_le_card ?_).trans (H.share hy hz hyz h4 lz)⟩
    · rcases Finset.mem_union.mp h with h | h
      exacts [hz (nb_sub h), lz (hP z h).1]
    · intro w hw
      rw [mem_nb] at hw
      rcases Finset.mem_union.mp hw.1 with h | h
      · exact Finset.mem_inter.mpr ⟨h, mem_nb.mpr ⟨nb_sub h, hw.2⟩⟩
      · exact absurd (H.one (hP w h).1 (hP w h).2.symm hw.2.symm hy hz) hyz
  have a := small z hz lz h1; have b := small z' hz' lz' h2
  exact pair_small H.free H.no hW (fun a ha b hb => H.tri (hi a ha) (hi b hb)) a.1 b.1 h3 a.2 b.2

/-- Two non-adjacent low vertices with 4 points each do not both have 4 high neighbours. -/
lemma Bad.pend_four {y y' : Fin 21} (hy : y ∉ I) (hy' : y' ∉ I) (hne : y ≠ y') (ha : ¬ C.Adj y y')
    (h4 : (nb C I y).card = 4) (h4' : (nb C I y').card = 4) {P P' : Finset (Fin 21)}
    (hP : ∀ h ∈ P, High C I h ∧ C.Adj y h) (hP' : ∀ h ∈ P', High C I h ∧ C.Adj y' h) (c : P.card = 4) (c' : P'.card = 4) :
    False := by
  have hd : Disjoint P P' := Finset.disjoint_left.mpr fun h h1 h2 =>
    hne (H.one (hP h h1).1 (hP h h1).2.symm (hP' h h2).2.symm hy hy')
  -- common neighbours of `y` and `y'` can be added to `P ∪ P'`
  have big : ∀ D : Finset (Fin 21), (∀ w ∈ D, C.Adj y w ∧ C.Adj y' w) →
      (∀ a ∈ D ∪ (P ∪ P'), ∀ b ∈ D ∪ (P ∪ P'), ¬ C.Adj a b) ∧ (D ∪ (P ∪ P')).card = D.card + 8 := by
    intro D hD
    constructor
    · have key : ∀ w ∈ D, ∀ h ∈ P ∪ P', ¬ C.Adj w h := fun w hw h hh => by
        rcases Finset.mem_union.mp hh with hh | hh
        exacts [H.tri (hD w hw).1 (hP h hh).2, H.tri (hD w hw).2 (hP' h hh).2]
      have hh : ∀ h ∈ P ∪ P', High C I h := fun h hh => (Finset.mem_union.mp hh).elim (fun e => (hP h e).1) fun e => (hP' h e).1
      intro a ha b hb
      rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
      exacts [H.tri (hD a ha).1 (hD b hb).1, key a ha b hb, fun e => key b hb a ha e.symm, H.high_high (hh a ha) (hh b hb)]
    · rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hd, c, c']
      refine Finset.disjoint_left.mpr fun w hw hw' => hne ?_
      rcases Finset.mem_union.mp hw' with h | h
      exacts [H.one (hP w h).1 (hD w hw).1.symm (hD w hw).2.symm hy hy',
        H.one (hP' w h).1 (hD w hw).1.symm (hD w hw).2.symm hy hy']
  have h1 : (nb C I y ∩ nb C I y').card ≤ 1 := by
    have := big (nb C I y ∩ nb C I y') fun w hw => by
      rw [Finset.mem_inter, mem_nb, mem_nb] at hw; exact ⟨hw.1.2, hw.2.2⟩
    have := H.max _ this.1; omega
  have h2 := Finset.card_sdiff_add_card_inter (nb C I y') (nb C I y)
  rw [Finset.inter_comm] at h2
  obtain ⟨b, hb, b', hb', hbb⟩ := Finset.one_lt_card.mp (show 1 < (nb C I y' \ nb C I y).card by omega)
  obtain ⟨w, hw, hw'⟩ := H.com y y' hne ha
  have hw2 := big {w} fun z hz => by rw [Finset.mem_singleton.mp hz]; exact ⟨hw, hw'⟩
  have key : ∀ b ∈ nb C I y' \ nb C I y, b ∈ I ∧ b ∉ ({w} ∪ (P ∪ P') : Finset (Fin 21)) ∧ nb C ({w} ∪ (P ∪ P')) b ⊆ P := by
    intro b hb
    obtain ⟨h3, h4⟩ := Finset.mem_sdiff.mp hb
    rw [mem_nb] at h3
    refine ⟨h3.1, fun h => ?_, fun z hz => ?_⟩
    · simp only [Finset.mem_union, Finset.mem_singleton] at h
      rcases h with rfl | h | h
      exacts [h4 (mem_nb.mpr ⟨h3.1, hw⟩), H.high_out (hP b h).1 h3.1, H.high_out (hP' b h).1 h3.1]
    · simp only [mem_nb, Finset.mem_union, Finset.mem_singleton] at hz
      rcases hz.1 with rfl | h | h
      exacts [absurd hz.2 (H.tri h3.2 hw'), h, absurd hz.2 (H.tri h3.2 (hP' z h).2)]
  have k := key b hb; have k' := key b' hb'
  exact pair_union H.no (hw2.2.trans (by simp)) hw2.1 k.2.1 k'.2.1 hbb (H.ind b k.1 b' k'.1)
    ((Finset.card_le_card (Finset.union_subset k.2.2 k'.2.2)).trans c.le)

/-! ### 6. The low vertices do not form a star

Suppose that no two low vertices other than `x₀` are adjacent. The 11 vertices outside `I ∪ {x₀}` fall into groups: a vertex
that may only be adjacent to `x₀` and to its pendants, and these pendants, at most 4. Going through the possible group sizes,
one vertex can always be deleted so that the other 11 of the 12 vertices outside `I` form the template. -/

omit H in
lemma sum_groups {K S : Finset (Fin 21)} {P : Fin 21 → Finset (Fin 21)} (h1 : ∀ z, z ∈ S ↔ z ∈ K ∨ ∃ k ∈ K, z ∈ P k)
    (h2 : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → Disjoint (P k) (P l)) (h3 : ∀ k ∈ K, ∀ l ∈ K, l ∉ P k) :
    ∑ k ∈ K, ((P k).card + 1) = S.card := by
  have e : S = K ∪ K.biUnion P := by ext z; rw [h1, Finset.mem_union, Finset.mem_biUnion]
  rw [e, Finset.card_union_of_disjoint, Finset.card_biUnion h2, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    mul_one, add_comm]
  refine Finset.disjoint_left.mpr fun z hz hz' => ?_
  obtain ⟨k, hk, h⟩ := Finset.mem_biUnion.mp hz'
  exact h3 k hk z hz h

lemma Bad.out_card : (Finset.univ.filter fun x => x ∉ I).card = 12 := by
  have := Finset.card_compl I
  rw [H.nine, Fintype.card_fin] at this
  rw [show (Finset.univ.filter fun x => x ∉ I) = Iᶜ by ext x; simp, this]

/-- There are two more low vertices. -/
lemma Bad.others (y : Fin 21) : ∃ z z', z ∉ I ∧ z' ∉ I ∧ ¬ High C I z ∧ ¬ High C I z' ∧ y ≠ z ∧ y ≠ z' ∧ z ≠ z' := by
  have h1 := H.max (Finset.univ.filter (High C I)) fun a ha b hb =>
    H.high_high (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun x => x ∉ I) (High C I)
  have h3 := Finset.card_le_card (show (Finset.univ.filter fun x => x ∉ I).filter (High C I) ⊆ Finset.univ.filter (High C I)
    from Finset.filter_subset_filter _ (Finset.subset_univ _))
  rw [H.out_card] at h2
  have h4 := Finset.pred_card_le_card_erase (s := (Finset.univ.filter fun x => x ∉ I).filter fun x => ¬ High C I x) (a := y)
  obtain ⟨z, hz, z', hz', h⟩ := Finset.one_lt_card.mp (show 1 < (((Finset.univ.filter fun x => x ∉ I).filter
    fun x => ¬ High C I x).erase y).card by omega)
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
  exact ⟨z, z', hz.2.1, hz'.2.1, hz.2.2, hz'.2.2, hz.1.symm, hz'.1.symm, h⟩

/-- The high neighbours of `k`. -/
noncomputable def pend (C : SimpleGraph (Fin 21)) (I : Finset (Fin 21)) (k : Fin 21) : Finset (Fin 21) :=
  Finset.univ.filter fun z => High C I z ∧ C.Adj k z
omit H in
lemma mem_pend {k z : Fin 21} : z ∈ pend C I k ↔ High C I z ∧ C.Adj k z := by simp [pend]

lemma Bad.star {x₀ : Fin 21} (h₀ : x₀ ∉ I) (l₀ : ¬ High C I x₀)
    (h4 : ∀ y, y ∉ I → y ≠ x₀ → ¬ High C I y → (nb C I y).card = 4)
    (hL : ∀ y z, y ∉ I → z ∉ I → y ≠ x₀ → z ≠ x₀ → ¬ High C I y → ¬ High C I z → ¬ C.Adj y z) : False := by
  let K := Finset.univ.filter fun z => z ∉ I ∧ z ≠ x₀ ∧ ∀ k, k ∉ I → k ≠ x₀ → High C I z → ¬ C.Adj k z
  have mK : ∀ {z}, z ∈ K ↔ z ∉ I ∧ z ≠ x₀ ∧ ∀ k, k ∉ I → k ≠ x₀ → High C I z → ¬ C.Adj k z := by simp [K]
  have low : ∀ {k z}, z ∈ pend C I k → ¬ High C I k := fun h hk => H.high_high hk (mem_pend.mp h).1 (mem_pend.mp h).2
  have adjK : ∀ {k x}, k ∈ K → x ∉ I → C.Adj x k → x = x₀ ∨ x ∈ pend C I k := by
    intro k x hk hx h
    by_contra hne
    rw [not_or, mem_pend, not_and] at hne
    obtain ⟨k1, k2, k3⟩ := mK.mp hk
    have lx : ¬ High C I x := fun hh => hne.2 hh h.symm
    exact hL x k hx k1 hne.1 k2 lx (fun hh => k3 x hx hne.1 hh h) h
  have p4 : ∀ k ∈ K, (pend C I k).card ≤ 4 := by
    intro k hk
    obtain ⟨k1, k2, -⟩ := mK.mp hk
    by_cases lk : High C I k
    · rw [show pend C I k = ∅ from Finset.eq_empty_of_forall_notMem fun z hz => low hz lk]; simp
    · obtain ⟨z, z', a1, a2, a3, a4, a5, a6, a7⟩ := H.others k
      exact H.pend_le k1 (h4 k k1 k2 lk) a1 a2 a3 a4 a5 a6 a7 fun h hh => mem_pend.mp hh
  have main : ∀ (n rem i q : ℕ) (t : Fin 21 → ℕ) (N : List (Fin 21)) (U : Finset (Fin 21)), U ⊆ K → N.Nodup →
      (∀ x ∈ N, x ∉ I ∧ x ∉ U ∧ ∀ k ∈ U, x ∉ pend C I k) → (∀ x ∈ N, ∀ y ∈ N, C.Adj x y → t x &&& t y = 0) →
      x₀ ∈ N → t x₀ = 1 → ∑ k ∈ U, ((pend C I k).card + 1) = rem → i + rem ≤ 11 → (∀ k ∈ U, (pend C I k).card ≤ q) →
      stars n rem i q (N.map t) = true → False := by
    intro n
    induction n with
    | zero => intro rem i q t N U _ _ _ _ _ _ _ _ _ h; cases h
    | succ n ih =>
      intro rem i q t N U hU hN hNU hadj hx t0 hs hi hq h
      rw [stars] at h
      rcases U.eq_empty_or_nonempty with rfl | hne
      · rw [if_pos (by simpa using hs.symm), tem_false (works_false H.no (Nat.zero_le 9) (P := fun _ => x₀) (by simp) (by simp) hN
          (by simp) (by simp) hadj)] at h
        cases h
      obtain ⟨k, hk, hmax⟩ := U.exists_max_image (fun k => (pend C I k).card) hne
      obtain ⟨k1, k2, k3⟩ := mK.mp (hU hk)
      have hs' := Finset.add_sum_erase U (fun k => (pend C I k).card + 1) hk
      rw [if_neg (by omega), List.all_eq_true] at h
      have h := h (pend C I k).card (List.mem_range.mpr (by have := hq k hk; omega))
      rw [Bool.or_eq_true, decide_eq_true_eq] at h
      replace h := h.resolve_left (by omega)
      have masks : ∀ i < 12, 1 &&& (0xffffe ^^^ 4 <<< i) = 0 ∧ (1 + 4 <<< i) &&& (0xffffe ^^^ 4 <<< i) = 0 := by decide
      obtain ⟨m1, m2⟩ := masks i (by omega)
      let t' : Fin 21 → ℕ := fun z => if z = k then 0xffffe ^^^ 4 <<< i else if z ∈ pend C I k then 1 + 4 <<< i else t z
      have tk : t' k = 0xffffe ^^^ 4 <<< i := if_pos rfl
      have kk : k ∉ pend C I k := fun h => (mem_pend.mp h).2.ne rfl
      have tp : ∀ z ∈ pend C I k, t' z = 1 + 4 <<< i := fun z hz => by
        simp only [t']; rw [if_neg (by rintro rfl; exact kk hz), if_pos hz]
      have tN : ∀ z ∈ N, t' z = t z := fun z hz => by
        have := hNU z hz
        simp only [t']; rw [if_neg (by rintro rfl; exact this.2.1 hk), if_neg (this.2.2 k hk)]
      -- everything adjacent to the new group is in it, except `x₀`
      have new : ∀ x, x ∉ I → ∀ y, y = k ∨ y ∈ pend C I k → C.Adj x y → t' x &&& t' y = 0 := by
        rintro x hxI y (rfl | hy) hxy
        · rcases adjK (hU hk) hxI hxy with rfl | hx'
          · rw [tN _ hx, t0, tk]; exact m1
          · rw [tp x hx', tk]; exact m2
        · have := H.one (mem_pend.mp hy).1 hxy.symm (mem_pend.mp hy).2.symm hxI k1
          rw [this, tk, tp y hy, Nat.land_comm]; exact m2
      have mem : ∀ {x}, x ∈ N ++ k :: (pend C I k).toList ↔ x ∈ N ∨ x = k ∨ x ∈ pend C I k := by simp
      have out : ∀ {x}, x ∈ N ++ k :: (pend C I k).toList → x ∉ I := fun hx => by
        rcases mem.mp hx with h | rfl | h
        exacts [(hNU _ h).1, k1, H.high_out (mem_pend.mp h).1]
      refine ih (rem - ((pend C I k).card + 1)) (i + 1) (min (pend C I k).card 3) t' (N ++ k :: (pend C I k).toList)
        (U.erase k) ((Finset.erase_subset _ _).trans hU) ?_ (fun x hx' => ⟨out hx', ?_, ?_⟩) ?_ (by simp [hx])
        (by rw [tN _ hx, t0]) (by omega) (by omega) ?_ ?_
      · refine List.nodup_append.mpr ⟨hN, List.nodup_cons.mpr ⟨by simpa using kk, Finset.nodup_toList _⟩, ?_⟩
        rintro a ha b hb rfl
        rcases List.mem_cons.mp hb with rfl | hb
        exacts [(hNU _ ha).2.1 hk, (hNU _ ha).2.2 k hk (Finset.mem_toList.mp hb)]
      · intro hxU
        obtain ⟨hne', hxU⟩ := Finset.mem_erase.mp hxU
        rcases mem.mp hx' with h | rfl | h
        exacts [(hNU _ h).2.1 hxU, hne' rfl, (mK.mp (hU hxU)).2.2 k k1 k2 (mem_pend.mp h).1 (mem_pend.mp h).2]
      · intro l hl hxl
        obtain ⟨hne', hl'⟩ := Finset.mem_erase.mp hl
        rcases mem.mp hx' with h | rfl | h
        · exact (hNU _ h).2.2 l hl' hxl
        · have := mK.mp (hU hl'); exact k3 l this.1 this.2.1 (mem_pend.mp hxl).1 (mem_pend.mp hxl).2
        · exact hne' (H.one (mem_pend.mp h).1 (mem_pend.mp hxl).2.symm (mem_pend.mp h).2.symm (mK.mp (hU hl')).1 k1)
      · intro x hx' y hy hxy
        rcases mem.mp hy with hy' | hy'
        · rcases mem.mp hx' with hx'' | hx''
          · rw [tN x hx'', tN y hy']; exact hadj x hx'' y hy' hxy
          · rw [Nat.land_comm]; exact new y (out hy) x hx'' hxy.symm
        · exact new x (out hx') y hy' hxy
      · intro l hl
        obtain ⟨hne', hl⟩ := Finset.mem_erase.mp hl
        refine le_min (hmax l hl) ?_
        by_contra hlt
        have c1 := p4 l (hU hl); have c2 := p4 k (hU hk); have c3 := hmax l hl
        have e : ∀ l ∈ K, 3 < (pend C I l).card → l ∉ I ∧ l ≠ x₀ ∧ ¬ High C I l := fun l hl h => by
          obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (pend C I l).card)
          exact ⟨(mK.mp hl).1, (mK.mp hl).2.1, low hz⟩
        have e1 := e l (hU hl) (by omega); have e2 := e k (hU hk) (by omega)
        exact H.pend_four e1.1 e2.1 hne' (hL l k e1.1 e2.1 e1.2.1 e2.2.1 e1.2.2 e2.2.2) (h4 l e1.1 e1.2.1 e1.2.2)
          (h4 k e2.1 e2.2.1 e2.2.2) (fun _ => mem_pend.mp) (fun _ => mem_pend.mp) (by omega) (by omega)
      · rw [List.map_append, List.map_congr_left tN, List.map_cons, tk,
          List.map_eq_replicate_iff.mpr fun z hz => tp z (Finset.mem_toList.mp hz), Finset.length_toList]
        exact h
  refine main 12 11 0 4 (fun _ => 1) [x₀] K le_rfl (by simp) ?_ (fun x hx y hy h => ?_) (by simp) rfl ?_ (by norm_num) p4
    stars_ok
  · intro x hx
    rw [List.mem_singleton.mp hx]
    exact ⟨h₀, fun h => (mK.mp h).2.1 rfl, fun k _ h => l₀ (mem_pend.mp h).1⟩
  · rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy] at h; exact absurd rfl h.ne
  · have c : ((Finset.univ.filter fun x => x ∉ I).erase x₀).card = 11 := by
      rw [Finset.card_erase_of_mem (by simp [h₀]), H.out_card]
    rw [← c]
    refine sum_groups (fun z => ?_) (fun k hk l hl hkl => Finset.disjoint_left.mpr fun z hz hz' => hkl ?_)
      fun k hk l hl h => (mK.mp hl).2.2 k (mK.mp hk).1 (mK.mp hk).2.1 (mem_pend.mp h).1 (mem_pend.mp h).2
    · simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        by_contra hno
        rw [not_or, mK] at hno
        push Not at hno
        obtain ⟨k, k1, k2, k3, k4⟩ := hno.1 h2 h1
        exact hno.2 k (mK.mpr ⟨k1, k2, fun _ _ _ hh => absurd k4 (H.high_high hh k3)⟩) (mem_pend.mpr ⟨k3, k4⟩)
      · rintro (h | ⟨k, -, h⟩)
        · exact ⟨(mK.mp h).2.1, (mK.mp h).1⟩
        · exact ⟨by rintro rfl; exact l₀ (mem_pend.mp h).1, H.high_out (mem_pend.mp h).1⟩
    · exact H.one (mem_pend.mp hz).1 (mem_pend.mp hz).2.symm (mem_pend.mp hz').2.symm (mK.mp hk).1 (mK.mp hl).1

/-! ### 7. No two disjoint edges between low vertices

Now every low vertex has exactly 4 points. Then the traces determine everything outside `I`: two vertices are adjacent if and
only if their traces are disjoint, a high vertex sees all of `I` or exactly the points that its low neighbour does not see,
and any point not seen by `x` is seen by a neighbour of `x`. Two disjoint edges between low vertices are extended step by
step to all 12 vertices outside `I`; the template always appears. -/

omit H in
lemma mem_four {a : ℕ} : a ∈ four ↔ a < 512 ∧ pop a = 4 := by simp [four]
omit H in
lemma four_compl : ∀ a ∈ four, ∀ c ∈ four, (511 ^^^ c) &&& a = 0 → c = a := by decide +kernel
omit H in
lemma full_bit : ∀ i < 9, (511 : ℕ).testBit i = true := by decide
omit H in
lemma compl_bit {a i : ℕ} (hi : i < 9) : (511 ^^^ a).testBit i = !a.testBit i := by
  rw [Nat.testBit_xor, full_bit i hi, Bool.true_xor]
omit H in
lemma tr_disj {x y : Fin 21} (h : ∀ i < 9, C.Adj x (pt f i) → ¬ C.Adj y (pt f i)) : tr C f x &&& tr C f y = 0 :=
  (land_zero (tr_lt x)).mpr fun i hi h1 => by
    rw [Bool.eq_false_iff]; exact fun h2 => h i hi ((tr_bit hi).mp h1) ((tr_bit hi).mp h2)

variable (hf : Lab f I) (h4 : ∀ x, x ∉ I → ¬ High C I x → (nb C I x).card = 4)
include hf h4

lemma Bad.adj_tr {x y : Fin 21} (hx : x ∉ I) (hy : y ∉ I) (hxy : x ≠ y) : C.Adj x y ↔ tr C f x &&& tr C f y = 0 := by
  constructor
  · exact fun h => tr_disj fun i _ h1 h2 => H.tri h h1 h2
  intro h
  by_contra ha
  have hd : ∀ w ∈ I, C.Adj x w → ¬ C.Adj y w := fun w hw h1 h2 => by
    obtain ⟨i, hi, rfl⟩ := hf.exists_pt hw
    exact Bool.false_ne_true (((land_zero (tr_lt x)).mp h i hi ((tr_bit hi).mpr h1)).symm.trans ((tr_bit hi).mpr h2))
  obtain ⟨w, h1, h2⟩ := H.com x y hxy ha
  have hw : w ∉ I := fun hw => hd w hw h1 h2
  have lw : ¬ High C I w := fun hh => hxy (H.one hh h1.symm h2.symm hx hy)
  have four_le : ∀ x, x ∉ I → 4 ≤ (nb C I x).card := fun x hx => by
    by_cases l : High C I x
    · exact le_trans (by norm_num) l
    · exact (h4 x hx l).ge
  have d1 : Disjoint (nb C I x) (nb C I y) := Finset.disjoint_left.mpr fun a ha hb =>
    hd a (nb_sub ha) (mem_nb.mp ha).2 (mem_nb.mp hb).2
  have d2 : Disjoint (nb C I x ∪ nb C I y) (nb C I w) := Finset.disjoint_left.mpr fun a ha hb => by
    rcases Finset.mem_union.mp ha with ha | ha
    exacts [H.tri h1 (mem_nb.mp ha).2 (mem_nb.mp hb).2, H.tri h2 (mem_nb.mp ha).2 (mem_nb.mp hb).2]
  have c := Finset.card_le_card (Finset.union_subset (Finset.union_subset (nb_sub (C := C) (W := I) (x := x))
    (nb_sub (C := C) (x := y))) (nb_sub (C := C) (x := w)))
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, H.nine] at c
  have := four_le x hx; have := four_le y hy; have := four_le w hw; omega

lemma Bad.low_tr {x : Fin 21} (hx : x ∉ I) (l : ¬ High C I x) : tr C f x ∈ four :=
  mem_four.mpr ⟨tr_lt x, (pop_tr hf x).trans (h4 x hx l)⟩
lemma Bad.four_low {x : Fin 21} (h : tr C f x ∈ four) : ¬ High C I x := fun hh => by
  have := (pop_tr hf x).symm.trans (mem_four.mp h).2; unfold High at hh; omega
lemma Bad.tr_inj {x y : Fin 21} (hx : x ∉ I) (hy : y ∉ I) (h : tr C f x ∈ four) (e : tr C f x = tr C f y) : x = y := by
  by_contra hne
  have h1 := H.four_low hf h4 h; have h2 := H.four_low hf h4 (e ▸ h)
  have e' : nb C I x = nb C I y := by
    ext w; rw [mem_nb, mem_nb]
    refine and_congr_right fun hw => ?_
    obtain ⟨i, hi, rfl⟩ := hf.exists_pt hw
    rw [← tr_bit hi, ← tr_bit hi, e]
  have := H.share hx hy hne (h4 x hx h1) h2
  rw [← e', Finset.inter_self, h4 x hx h1] at this; omega

lemma Bad.high_tr {x : Fin 21} (h : High C I x) : tr C f x = 511 ∨ ∃ y, y ∉ I ∧ ¬ High C I y ∧ tr C f x = 511 ^^^ tr C f y := by
  have hx := H.high_out h
  have lt : ∀ a < 512, 511 ^^^ a < 512 := fun a ha => Nat.xor_lt_two_pow (n := 9) (by norm_num) ha
  by_cases hy : ∃ y, y ∉ I ∧ C.Adj x y
  · obtain ⟨y, hy, hxy⟩ := hy
    have ly : ¬ High C I y := fun hh => H.high_high h hh hxy
    refine Or.inr ⟨y, hy, ly, ext_bits (tr_lt x) (lt _ (tr_lt y)) fun i hi => ?_⟩
    have hs : nb C I x ⊆ I \ nb C I y := fun w hw => Finset.mem_sdiff.mpr ⟨nb_sub hw, fun hw' =>
      H.tri hxy (mem_nb.mp hw).2 (mem_nb.mp hw').2⟩
    have c := Finset.card_sdiff_add_card_eq_card (nb_sub (C := C) (W := I) (x := y))
    have e := Finset.eq_of_subset_of_card_le hs (by have := h4 y hy ly; have := H.nine; unfold High at h; omega)
    have hw : pt f i ∈ I := (hf i (by omega)).mpr hi
    have := Finset.ext_iff.mp e (pt f i)
    rw [Finset.mem_sdiff, mem_nb, mem_nb] at this
    rw [compl_bit hi, Bool.not_eq_true', ← Bool.not_eq_true, tr_bit hi, tr_bit hi]
    simpa [hw] using this
  · refine Or.inl (ext_bits (tr_lt x) (by norm_num) fun i hi => ?_)
    rw [tr_bit hi]
    refine iff_of_true ?_ (full_bit i hi)
    by_contra hn
    have hw : pt f i ∈ I := (hf i (by omega)).mpr hi
    obtain ⟨w, h1, h2⟩ := H.com x _ (fun e => hx (e ▸ hw)) hn
    exact hy ⟨w, fun h => H.ind _ hw w h h2, h1⟩

lemma Bad.tem_tr {N : List (Fin 21)} (hN : N.Nodup) (hI : ∀ x ∈ N, x ∉ I) : ∀ w, works 9 w (N.map (tr C f)) = false :=
  tem_nine H.no hf H.ind hN hI (fun x _ i hi h => (tr_bit hi).mpr h) fun x hx y hy h =>
    (H.adj_tr hf h4 (hI x hx) (hI y hy) h.ne).mp h

lemma Bad.possible {N : List (Fin 21)} (hI : ∀ x ∈ N, x ∉ I) {y z : Fin 21} (hy : y ∉ I) (hz : z ∉ I) (hyz : y ≠ z)
    (l : ¬ High C I z) : ok (N.map (tr C f)) (tr C f y) (tr C f z) = true := by
  have big : ∀ x, x ∉ I → 4 ≤ pop (tr C f x) := fun x hx => by
    rw [pop_tr hf]
    by_cases l : High C I x
    · exact le_trans (by norm_num) l
    · exact (h4 x hx l).ge
  have abs : ∀ a b : ℕ, a &&& (a ||| b) = a ∧ a &&& (b ||| a) = a := fun a b => by
    constructor <;> refine Nat.eq_of_testBit_eq fun i => ?_ <;> simp <;> tauto
  -- `bad` finds the template only if it is there
  have nb3 : ∀ x y z, x ∉ I → y ∉ I → z ∉ I → bad (tr C f x) (tr C f y) (tr C f z) = false := by
    intro x y z hx hy hz
    have b1 := big x hx; have b2 := big z hz
    by_contra hb
    rw [Bool.not_eq_false, bad, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hb
    obtain ⟨p1 : pop (_ &&& _) = 3, p2 : pop (_ &&& (_ ||| _)) = 2, p3⟩ := hb
    by_cases h1 : x = y
    · rw [h1, Nat.and_self] at p1; rw [h1] at b1; omega
    by_cases h2 : x = z
    · rw [h2, (abs _ _).1] at p2; omega
    by_cases h3 : y = z
    · rw [h3, (abs _ _).2] at p2; omega
    have := H.tem_tr hf h4 (N := [x, y, z]) (by simp [h1, h2, h3]) (by simp [hx, hy, hz])
    exact Bool.false_ne_true ((this 0x100000302010).symm.trans p3)
  simp only [Nine.ok, List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_false]
  exact ⟨fun e => hyz (H.tr_inj hf h4 hy hz (e ▸ H.low_tr hf h4 hz l) e), fun x hx =>
    ⟨nb3 _ _ _ (hI x hx) hy hz, nb3 _ _ _ (hI x hx) hz hy, nb3 _ _ _ hy hz (hI x hx)⟩⟩

omit hf h4 in
/-- There is another vertex outside `I` as long as fewer than 12 have been named. -/
lemma Bad.another {N : List (Fin 21)} (h : N.length < 12) : ∃ x, x ∉ I ∧ x ∉ N := by
  by_contra hno
  push Not at hno
  have := Finset.card_le_card (show (Finset.univ.filter fun x => x ∉ I) ⊆ N.toFinset from fun x hx =>
    List.mem_toFinset.mpr (hno x (Finset.mem_filter.mp hx).2))
  have := N.toFinset_card_le; rw [H.out_card] at *; omega

omit H hf h4 in
/-- The first trace in a list that belongs to a vertex with the property `S`. -/
lemma exists_first {S : Fin 21 → Prop} {t : Fin 21 → ℕ} : ∀ K : List ℕ, (∃ x, S x ∧ t x ∈ K) →
    ∃ x r, S x ∧ t x :: r ∈ K.tails ∧ ∀ y, S y → t y ∈ K → t y ∈ t x :: r := by
  intro K
  induction K with
  | nil => simp
  | cons c K ih =>
    rintro ⟨x, hx, hK⟩
    by_cases hc : ∃ y, S y ∧ t y = c
    · obtain ⟨y, hy, rfl⟩ := hc
      exact ⟨y, K, hy, by simp, fun z _ hz => hz⟩
    · have key : ∀ y, S y → t y ∈ c :: K → t y ∈ K := fun y hy h =>
        (List.mem_cons.mp h).resolve_left fun e => hc ⟨y, hy, e⟩
      obtain ⟨y, r, h1, h2, h3⟩ := ih ⟨x, hx, key x hx hK⟩
      exact ⟨y, r, h1, by rw [List.tails_cons]; exact List.mem_cons_of_mem _ h2, fun z hz h => h3 z hz (key z hz h)⟩

omit H hf h4 in
lemma run_spec {α : Type} {g : α → ℕ → Option ℕ} : ∀ {l : List α} {H H' : ℕ}, run g l H = some H' →
    ∀ x ∈ l, ∃ H₁ H₂, g x H₁ = some H₂
  | [], _, _, _ => by simp
  | y :: l, H, H', h => by
    rw [run] at h
    split at h
    · cases h
    · rename_i H₁ h₁
      exact List.forall_mem_cons.mpr ⟨⟨H, H₁, h₁⟩, run_spec h⟩
omit H hf h4 in
lemma visit_spec {L : List ℕ} {H H' : ℕ} {next : ℕ → Option ℕ} (h : ∀ w, works 9 w L = false)
    (e : visit L H next = some H') : ∃ H₁, next H₁ = some H' := by
  rw [visit] at e
  split at e
  · exact ⟨_, e⟩
  · rw [h] at e; cases e

lemma Bad.add_high : ∀ (n : ℕ) (N : List (Fin 21)) (D : List ℕ), N.Nodup → (∀ x ∈ N, x ∉ I) → n + N.length = 12 →
    (∀ x, x ∉ I → x ∉ N → tr C f x ∈ D) → ∀ H₀ H₁, highs n (N.map (tr C f)) D H₀ = some H₁ → False := by
  intro n
  induction n with
  | zero => intro N D _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro N D hN hI hc hD H₀ H₁ h
    obtain ⟨x, hx, hxN⟩ := H.another (N := N) (by omega)
    obtain ⟨x, r, ⟨h1, h2⟩, h3, h5⟩ := exists_first (S := fun x => x ∉ I ∧ x ∉ N) (t := tr C f) D ⟨x, ⟨hx, hxN⟩, hD x hx hxN⟩
    have hN' : (N ++ [x]).Nodup := List.nodup_append.mpr ⟨hN, by simp, by rintro a ha b hb rfl; simp_all⟩
    have hI' : ∀ y ∈ N ++ [x], y ∉ I := by simpa [or_imp, forall_and] using ⟨hI, h1⟩
    obtain ⟨H₂, H₃, h⟩ := run_spec h _ h3
    simp only [show N.map (tr C f) ++ [tr C f x] = (N ++ [x]).map (tr C f) by simp] at h
    obtain ⟨H₄, h⟩ := visit_spec (H.tem_tr hf h4 hN' hI') h
    refine ih _ _ hN' hI' (by simp; omega) (fun y hy hyN => h5 y ⟨hy, fun h => hyN (by simp [h])⟩ (hD y hy fun h => hyN (by simp [h]))) _ _ h

lemma Bad.add_low : ∀ (n : ℕ) (N : List (Fin 21)) (K : List ℕ), N.Nodup → (∀ x ∈ N, x ∉ I) → n + N.length = 12 →
    (∀ x, x ∉ I → x ∉ N → ¬ High C I x → tr C f x ∈ K) → ∀ H₀ H₁, lows n (N.map (tr C f)) K H₀ = some H₁ → False := by
  intro n
  induction n with
  | zero => intro N D _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro N K hN hI hc hK H₀ H₁ h
    -- one more vertex `x`; the low vertices not yet named have traces in `K'`
    have step : ∀ x, x ∉ I → x ∉ N → ∀ K' : List ℕ, (∀ y, y ∉ I → y ∉ N ++ [x] → ¬ High C I y → tr C f y ∈ K') →
        (∃ H₂ H₃, visit (N.map (tr C f) ++ [tr C f x]) H₂
          (lows n (N.map (tr C f) ++ [tr C f x]) (K'.filter (ok (N.map (tr C f)) (tr C f x)))) = some H₃) → False := by
      rintro x h1 h2 K' hK' ⟨H₂, H₃, h⟩
      have hN' : (N ++ [x]).Nodup := List.nodup_append.mpr ⟨hN, by simp, by rintro a ha b hb rfl; simp_all⟩
      have hI' : ∀ y ∈ N ++ [x], y ∉ I := by simpa [or_imp, forall_and] using ⟨hI, h1⟩
      rw [show N.map (tr C f) ++ [tr C f x] = (N ++ [x]).map (tr C f) by simp] at h
      obtain ⟨H₄, h⟩ := visit_spec (H.tem_tr hf h4 hN' hI') h
      exact ih _ _ hN' hI' (by simp; omega) (fun y h3 h5 h6 => List.mem_filter.mpr ⟨hK' y h3 h5 h6, H.possible hf h4 hI h1 h3 (fun e => h5 (by simp [e])) h6⟩) _ _ h
    have old : ∀ {x y}, y ∉ N ++ [x] → y ∉ N := fun h h' => h (by simp [h'])
    rw [Nine.lows] at h
    rcases hg : gap (N.map (tr C f)) with _ | ⟨a, b⟩ <;> rw [hg] at h <;> dsimp only at h
    rotate_left
    · obtain ⟨a', ha, hg⟩ := List.exists_of_findSome?_eq_some hg
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      split_ifs at hg with hp
      obtain ⟨b', hb, e⟩ := Option.map_eq_some_iff.mp hg
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      have hb9 := List.mem_range.mp (List.mem_of_find?_eq_some hb)
      have hb := List.find?_some hb
      simp only [Bool.not_eq_true', Bool.or_eq_false_iff, List.any_eq_false, Bool.and_eq_true, Nat.beq_eq, bit_eq, not_and] at hb
      have hyf : tr C f y ∈ four := mem_four.mpr ⟨tr_lt y, hp⟩
      have hyI := hI y hy
      have hw : pt f b' ∈ I := (hf b' (by omega)).mpr hb9
      obtain ⟨x, h1, h2⟩ := H.com y _ (fun e => hyI (e ▸ hw)) fun e => Bool.false_ne_true (hb.1.symm.trans ((tr_bit hb9).mpr e))
      have hxI : x ∉ I := fun h => H.ind _ hw x h h2
      have hd := (H.adj_tr hf h4 hxI hyI h1.ne.symm).mp h1.symm
      have hxN : x ∉ N := fun hxN => hb.2 _ (List.mem_map.mpr ⟨x, hxN, rfl⟩) hd ((tr_bit hb9).mpr h2.symm)
      refine step x hxI hxN K (fun y h3 h5 => hK y h3 (old h5)) (run_spec h _ ?_)
      by_cases l : High C I x
      · refine List.mem_cons.mpr (Or.inl ?_)
        rcases H.high_tr hf h4 l with e | ⟨z, hz, lz, e⟩
        · rw [e] at hd
          have : tr C f y = 0 := ext_bits (tr_lt y) (by norm_num) fun i hi => by
            simp [(land_zero (by norm_num)).mp hd i hi (full_bit i hi)]
          rw [this] at hyf; exact absurd (mem_four.mp hyf).2 (by decide)
        · rw [e, four_compl _ hyf _ (H.low_tr hf h4 hz lz) (e ▸ hd)]
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hK x hxI hxN l, by
          rw [Bool.and_eq_true, Nat.beq_eq, bit_eq]; exact ⟨hd, (tr_bit hb9).mpr h2.symm⟩⟩)
    · obtain ⟨H₂, h, h'⟩ := Option.bind_eq_some_iff.mp h
      by_cases hl : ∃ x, (x ∉ I ∧ x ∉ N ∧ ¬ High C I x) ∧ tr C f x ∈ K
      · obtain ⟨x, r, ⟨h1, h2, l⟩, h3, h5⟩ := exists_first K hl
        refine step x h1 h2 r (fun y h6 h7 h8 => ?_) (run_spec h _ h3)
        refine (List.mem_cons.mp (h5 y ⟨h6, old h7, h8⟩ (hK y h6 (old h7) h8))).resolve_left fun e => h7 ?_
        rw [H.tr_inj hf h4 h6 h1 (H.low_tr hf h4 h6 h8) e]; simp
      · have hl : ∀ y, y ∉ I → ¬ High C I y → y ∈ N := fun y h1 h2 => by
          by_contra h3; exact hl ⟨y, ⟨h1, h3, h2⟩, hK y h1 h3 h2⟩
        refine H.add_high hf h4 (n + 1) N _ hN hI hc (fun x h1 h2 => ?_) _ _ h'
        rcases H.high_tr hf h4 (not_not.mp fun l => h2 (hl x h1 l)) with e | ⟨z, hz, lz, e⟩
        · simp [e]
        · refine List.mem_append_left _ (List.mem_map.mpr ⟨tr C f z, List.mem_filter.mpr
            ⟨List.mem_map.mpr ⟨z, hl z hz lz, rfl⟩, ?_⟩, e.symm⟩)
          simpa using (mem_four.mp (H.low_tr hf h4 hz lz)).2

/-! Normal form: number the points so that the first edge has the traces 0-3 and 4-7 and the traces of the second edge
have the least possible key. -/

omit H hf h4 in
lemma tr_permute {s : Equiv.Perm (Fin 21)} (hs : ∀ i : Fin 21, (s i).val < 9 ↔ i.val < 9) (x : Fin 21) :
    tr C (s.trans f) x = permute s (tr C f x) := by
  refine congrArg Nat.ofBits (funext fun i : Fin 9 => ?_)
  have h : (s (Fin.ofNat 21 i)).val < 9 := (hs _).mpr (by rw [Fin.val_ofNat]; omega)
  rw [Bool.eq_iff_iff, tr_bit h, decide_eq_true_eq]
  have e : Fin.ofNat 21 (s (Fin.ofNat 21 i)).val = s (Fin.ofNat 21 i) := Fin.ext (Nat.mod_eq_of_lt (s _).isLt)
  rw [pt, pt, e]; rfl

omit H hf h4 in
lemma perms_ok : ∀ s ∈ flip :: perms, (∀ i : Fin 21, (s i).val < 9 ↔ i.val < 9) ∧
    (s = flip ∨ permute s 15 = 15 ∧ permute s 240 = 240) := by
  simp only [perms, List.forall_mem_cons]
  refine ⟨⟨by decide, Or.inl trivial⟩, ⟨by decide, Or.inr ?_⟩, ⟨by decide, Or.inr ?_⟩, ⟨by decide, Or.inr ?_⟩,
    ⟨by decide, Or.inr ?_⟩, ⟨by decide, Or.inr ?_⟩, ⟨by decide, Or.inr ?_⟩, by simp⟩ <;> decide +kernel

/-- Two disjoint edges `a b`, `c d` between low vertices, and a numbering for which `a`, `b` have the traces 0-3 and 4-7. -/
structure Edges (C : SimpleGraph (Fin 21)) (I : Finset (Fin 21)) (f : Equiv.Perm (Fin 21)) (a b c d : Fin 21) : Prop where
  lab : Lab f I
  out : a ∉ I ∧ b ∉ I ∧ c ∉ I ∧ d ∉ I
  low : ¬ High C I c ∧ ¬ High C I d
  ne : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d
  adj : C.Adj c d
  ta : tr C f a = 15
  tb : tr C f b = 240

omit hf in
lemma Bad.matching {a b c d : Fin 21} (ha : a ∉ I) (hb : b ∉ I) (hc : c ∉ I) (hd : d ∉ I) (la : ¬ High C I a)
    (lb : ¬ High C I b) (lc : ¬ High C I c) (ld : ¬ High C I d) (hab : C.Adj a b) (hcd : C.Adj c d)
    (ne : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) : False := by
  have ex : ∃ n f a b c d, Edges C I f a b c d ∧ key (tr C f c) (tr C f d) = n := by
    obtain ⟨f, h1, h2, h3⟩ := label H.nine (nb_sub (C := C) (x := a)) (nb_sub (C := C) (x := b))
      (Finset.disjoint_left.mpr fun w hw hw' => H.tri hab (mem_nb.mp hw).2 (mem_nb.mp hw').2)
    rw [h4 a ha la] at h2 h3
    rw [h4 b hb lb] at h3
    have e1 : ∀ i < 9, ((15 : ℕ).testBit i = true ↔ i < 4) ∧ ((240 : ℕ).testBit i = true ↔ 4 ≤ i ∧ i < 4 + 4) := by decide
    refine ⟨_, f, a, b, c, d, ⟨h1, ⟨ha, hb, hc, hd⟩, ⟨lc, ld⟩, ne, hcd, ext_bits (tr_lt a) (by norm_num) fun i hi => ?_,
      ext_bits (tr_lt b) (by norm_num) fun i hi => ?_⟩, rfl⟩
    · rw [tr_bit hi, (e1 i hi).1, ← h2 i (by omega), mem_nb, h1 i (by omega)]; simp [hi]
    · rw [tr_bit hi, (e1 i hi).2, ← h3 i (by omega), mem_nb, h1 i (by omega)]; simp [hi]
  clear hab hcd ne ha hb hc hd la lb lc ld a b c d
  obtain ⟨f, a, b, c, d, E, hk⟩ := Nat.find_spec ex
  have hmin : ∀ {f' a' b' c' d'}, Edges C I f' a' b' c' d' → key (tr C f c) (tr C f d) ≤ key (tr C f' c') (tr C f' d') :=
    fun h => hk ▸ Nat.find_min' ex ⟨_, _, _, _, _, h, rfl⟩
  have hl : least₁ (tr C f c) = true ∧ least (tr C f c) (tr C f d) = true := by
    have move : ∀ s ∈ flip :: perms, key (tr C f c) (tr C f d) ≤ key (permute s (tr C f c)) (permute s (tr C f d)) := by
      intro s hs
      obtain ⟨h1, h2⟩ := perms_ok s hs
      have lab : Lab (s.trans f) I := fun i hi => by
        have := E.lab (s (Fin.ofNat 21 i)) (s _).isLt
        rw [h1, Fin.val_ofNat, Nat.mod_eq_of_lt hi] at this
        rw [← this, pt, pt, show Fin.ofNat 21 (s (Fin.ofNat 21 i)).val = s (Fin.ofNat 21 i) from
          Fin.ext (Nat.mod_eq_of_lt (s _).isLt)]; rfl
      rw [← tr_permute h1, ← tr_permute h1]
      rcases h2 with rfl | ⟨h2, h3⟩
      · exact hmin (a' := b) (b' := a) ⟨lab, ⟨E.out.2.1, E.out.1, E.out.2.2⟩, E.low, ⟨E.ne.2.2.1, E.ne.2.2.2, E.ne.1, E.ne.2.1⟩, E.adj,
          by rw [tr_permute h1, E.tb]; decide +kernel, by rw [tr_permute h1, E.ta]; decide +kernel⟩
      · exact hmin (a' := a) (b' := b) ⟨lab, E.out, E.low, E.ne, E.adj, by rw [tr_permute h1, E.ta, h2], by rw [tr_permute h1, E.tb, h3]⟩
    refine ⟨List.all_eq_true.mpr fun s hs => Nat.ble_eq.mpr ?_, ?_⟩
    · have := move s hs
      have := tr_lt (C := C) (f := f) d
      have : permute s (tr C f d) < 512 := Nat.ofBits_lt_two_pow _
      unfold key at *; omega
    simp only [least, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨hmin ⟨E.lab, ⟨E.out.1, E.out.2.1, E.out.2.2.2, E.out.2.2.1⟩, E.low.symm, ⟨E.ne.2.1, E.ne.1, E.ne.2.2.2, E.ne.2.2.1⟩,
      E.adj.symm, E.ta, E.tb⟩, move flip (by simp), fun s hs => move s (by simp [hs])⟩
  obtain ⟨hl₁, hl⟩ := hl
  obtain ⟨hf, ⟨ha, hb, hc, hd⟩, ⟨lc, ld⟩, ⟨n1, n2, n3, n4⟩, hcd, ta, tb⟩ := E
  have hab : a ≠ b := by rintro rfl; rw [ta] at tb; cases tb
  have nd : [a, b, c, d].Nodup := by simp [hab, n1, n2, n3, n4, hcd.ne]
  have out : ∀ x ∈ [a, b, c, d], x ∉ I := by simp [ha, hb, hc, hd]
  have ht := H.tem_tr hf h4 nd out
  have hz := (H.adj_tr hf h4 hc hd hcd.ne).mp hcd
  have o1 : ∀ z, z ∉ I → a ≠ z → b ≠ z → ¬ High C I z → tr C f z ∈ second := fun z hz h' h l =>
    List.mem_filter.mpr ⟨H.low_tr hf h4 hz l, by
      rw [Bool.and_eq_true, bne_iff_ne]
      refine ⟨fun e => h' (H.tr_inj hf h4 ha hz (ta ▸ by decide +kernel) (ta.trans e.symm)), ?_⟩
      simpa [ta, tb] using H.possible hf h4 (N := [a]) (by simp [ha]) hb hz h l⟩
  have o2 : ∀ z, z ∉ I → a ≠ z → b ≠ z → c ≠ z → ¬ High C I z → tr C f z ∈ second.filter (ok [15, 240] (tr C f c)) := fun z hz h₀ h h' l =>
    List.mem_filter.mpr ⟨o1 z hz h₀ h l, by simpa [ta, tb] using H.possible hf h4 (N := [a, b]) (by simp [ha, hb]) hc hz h' l⟩
  obtain ⟨H₁, h⟩ := Option.isSome_iff_exists.mp lows_ok
  obtain ⟨H₂, H₃, h⟩ := run_spec h _ (o1 c hc n1 n3 lc)
  rw [hl₁, cond_true] at h
  obtain ⟨H₄, H₅, h⟩ := run_spec h _ (o2 d hd n2 n4 hcd.ne ld)
  rw [pairs, hl, show Nat.beq (Nat.land (tr C f c) (tr C f d)) 0 = true from Nat.beq_eq.mpr hz, Bool.and_self, cond_true] at h
  simp only [List.map_cons, List.map_nil, ta, tb] at ht
  obtain ⟨H₆, h⟩ := visit_spec ht h
  refine H.add_low hf h4 8 [a, b, c, d] ((second.filter (ok [15, 240] (tr C f c))).filter (ok [15, 240, tr C f c] (tr C f d))) nd
    out rfl (fun x h1 h2 h3 => List.mem_filter.mpr ⟨?_, ?_⟩) H₆ H₅ (by simpa only [List.map_cons, List.map_nil, ta, tb] using h)
  · simp only [List.mem_cons, not_or] at h2
    exact o2 x h1 (Ne.symm h2.1) (Ne.symm h2.2.1) (Ne.symm h2.2.2.1) h3
  · simp only [List.mem_cons, not_or] at h2
    simpa [ta, tb] using H.possible hf h4 (N := [a, b, c]) (by simp [ha, hb, hc]) hd h1 (Ne.symm h2.2.2.2.1) h3

/-! ### 8. Conclusion -/

omit hf h4 in
/-- A low vertex with at most 3 points is adjacent to every other low vertex. -/
lemma Bad.small {x y : Fin 21} (hx : x ∉ I) (hy : y ∉ I) (hxy : x ≠ y) (h3 : (nb C I x).card ≤ 3) (ly : ¬ High C I y) :
    (nb C I y).card = 4 ∧ C.Adj x y := by
  have uniq : ∀ {z}, z ∉ I → x ≠ z → ¬ (nb C I z).card ≤ 3 := fun hz h h' => pair_small H.free H.no H.nine H.ind hx hz h h3 h'
  have c4 : (nb C I y).card = 4 := by have := uniq hy hxy; unfold High at ly; omega
  refine ⟨c4, by_contra fun ha => ?_⟩
  have ha' : ¬ C.Adj y x := fun h => ha h.symm
  have hd : Disjoint (nb C I y) (nb C I x) := Finset.disjoint_left.mpr fun w h1 h2 =>
    pair_common H.no H.nine H.ind hy hx hxy.symm ha' c4.le h1 (by rw [Finset.insert_eq_of_mem h2]; exact h3)
  have c3 : (nb C I x).card = 3 := by
    by_contra hne
    obtain ⟨w, hw⟩ := H.nonempty hy
    exact pair_common H.no H.nine H.ind hy hx hxy.symm ha' c4.le hw ((Finset.card_insert_le _ _).trans (by omega))
  obtain ⟨w, h1, h2⟩ := H.com x y hxy ha
  have hw : w ∉ I := fun hw => Finset.disjoint_left.mp hd (mem_nb.mpr ⟨hw, h2⟩) (mem_nb.mpr ⟨hw, h1⟩)
  refine uniq hw h1.ne ?_
  have hs : nb C I w ⊆ I \ (nb C I y ∪ nb C I x) := fun v hv => Finset.mem_sdiff.mpr ⟨nb_sub hv, fun h => by
    rcases Finset.mem_union.mp h with h | h
    exacts [H.tri h2 (mem_nb.mp h).2 (mem_nb.mp hv).2, H.tri h1 (mem_nb.mp h).2 (mem_nb.mp hv).2]⟩
  have c := Finset.card_sdiff_add_card_eq_card (Finset.union_subset (nb_sub (C := C) (W := I) (x := y)) (nb_sub (C := C) (x := x)))
  have := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd, H.nine] at c; omega

omit hf h4 in
theorem Bad.contra : False := by
  by_cases hs : ∃ x, x ∉ I ∧ (nb C I x).card ≤ 3
  · obtain ⟨x, hx, h3⟩ := hs
    exact H.star hx (by unfold High; omega) (fun y hy hne l => (H.small hx hy hne.symm h3 l).1) fun y z hy hz h1 h2 l l' =>
      H.tri (H.small hx hy h1.symm h3 l).2 (H.small hx hz h2.symm h3 l').2
  have h4 : ∀ x, x ∉ I → ¬ High C I x → (nb C I x).card = 4 := fun x hx l => by
    have : ¬ (nb C I x).card ≤ 3 := fun h => hs ⟨x, hx, h⟩
    unfold High at l; omega
  -- `a b` and `c d` are never disjoint edges
  have meet : ∀ a b c d, a ∉ I → b ∉ I → c ∉ I → d ∉ I → ¬ High C I a → ¬ High C I b → ¬ High C I c → ¬ High C I d →
      C.Adj a b → C.Adj c d → a = c ∨ a = d ∨ b = c ∨ b = d := by
    intro a b c d ha hb hc hd la lb lc ld h1 h2
    by_contra hne
    rw [not_or, not_or, not_or] at hne
    exact H.matching h4 ha hb hc hd la lb lc ld h1 h2 hne
  -- so some vertex meets all edges
  have star : ∀ x, x ∉ I → ¬ High C I x → ∃ y z, y ∉ I ∧ z ∉ I ∧ ¬ High C I y ∧ ¬ High C I z ∧ y ≠ x ∧ z ≠ x ∧ C.Adj y z := by
    intro x hx l
    by_contra hno
    push Not at hno
    exact H.star hx l (fun y hy _ => h4 y hy) fun y z hy hz h1 h2 l1 l2 => hno y z hy hz l1 l2 h1 h2
  obtain ⟨x, -, hx, -, l, -⟩ := H.others (0 : Fin 21)
  obtain ⟨a, b, ha, hb, la, lb, -, -, hab⟩ := star x hx l
  obtain ⟨c, d, hc, hd, lc, ld, c1, d1, hcd⟩ := star a ha la
  obtain ⟨e, g, he, hg, le, lg, e1, g1, heg⟩ := star b hb lb
  have m1 := meet a b c d ha hb hc hd la lb lc ld hab hcd
  have m2 := meet a b e g ha hb he hg la lb le lg hab heg
  have m3 := meet c d e g hc hd he hg lc ld le lg hcd heg
  have n1 := hab.ne; have n2 := hcd.ne; have n3 := heg.ne
  have t : ∀ {x y z}, C.Adj x y → C.Adj x z → C.Adj y z → False := H.tri
  -- the three edges form a triangle
  rcases m1 with h | h | h | h <;> rcases m2 with h' | h' | h' | h' <;> rcases m3 with h'' | h'' | h'' | h'' <;> first
    | exact absurd h (by first | assumption | exact Ne.symm (by assumption))
    | exact absurd h' (by first | assumption | exact Ne.symm (by assumption))
    | (subst h h' h''; first
        | exact absurd rfl (by assumption)
        | exact t hab hcd heg | exact t hab hcd.symm heg | exact t hab hcd heg.symm | exact t hab hcd.symm heg.symm
        | exact t hab heg hcd | exact t hab heg.symm hcd | exact t hab heg hcd.symm | exact t hab heg.symm hcd.symm)
    | (subst h h'; first | exact absurd h'' (by first | assumption | exact Ne.symm (by assumption)))

end Nine

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1.H1 := by
  intro C hC hM _ I hI hi h9
  by_contra hE
  have ind : ∀ {J : Finset (Fin 21)}, (∀ x ∈ J, ∀ y ∈ J, ¬ C.Adj x y) → C.IsIndepSet (J : Set (Fin 21)) :=
    fun h x hx y hy _ => h x hx y hy
  exact Nine.Bad.contra (C := C) (I := I) ⟨fun h1 h2 h3 => hC _ (is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩), hM, hE, hI,
    fun x hx y hy h => hi hx hy h.ne h, fun J hJ => h9 J (ind hJ)⟩
