import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

/-!
# Structural proof of `Branch 120` (disjoint quad from the pentad)

Let `P = {7,8,9,10,11}` (mask `3968`), `Q = {3,4,5,6}` (mask `120`), and `R = {0,1,2}` (mask `7`).
For any valid configuration `3968 :: 120 :: tail` (`Shape ([3968, 120] ++ tail)`), we construct
`PaintCertificate (120 :: tail)` directly without tree search:

1. Color `0 : Fin 7` receives `[3968, 120]`.
2. Colors `1..6` (`Fin 6`) color `tail` together with all uncovered pairs of `pairs7 \ E(Q)`:
   - **Case A (`7 ∈ tail`)**: every other block in `tail` is a `(1,1,1)` triple `{p, q, r}`.
     Averaging over the 24 permutations of `Q` (plus the 11-case `(3,3,1)` check) yields a
     4-edge-coloring of `K_{3,4}` in colors `1..4` with at most one monochromatic `p`-pair;
     moving one conflicting triple into the unused color `5` resolves all conflicts.
   - **Case B (`7 ∉ tail`)**: the three `R`-edges go to colors `0, 1, 2` and `K_{3,4}` is
     colored via a permutation `π ∈ S₄` of `Q`. Union bound plus the 7 normalized maximal
     tuple checks guarantee a conflict-free `π ∈ S₄`.
3. In both cases at most 12 of the 24 `(color, q)` slots are occupied (`≥ 12` free) and at
   most 3 pentad points are missing. Any subset `F ⊆ Fin 6 × Fin 4` of size `≥ 7` contains
   two slots with both coordinates distinct, absorbing all missing pentad points greedily.
-/

open Finset
open scoped Classical

open private
  E19OnePentadCore.Branch
  E19OnePentadCore.Shape
  E19OnePentadCore.Shape.bound
  E19OnePentadCore.Shape.size
  E19OnePentadCore.Shape.nodup
  E19OnePentadCore.Shape.linear
  E19OnePentadCore.Shape.quad
  E19OnePentadCore.Shape.lo
  E19OnePentadCore.Shape.hi
  E19OnePentadCore.Shape.noQuad
  E19OnePentadCore.PaintCertificate
  E19OnePentadCore.Packed
  E19OnePentadCore.required
  E19OnePentadCore.missing
  E19OnePentadCore.coverPairs
  E19OnePentadCore.count12
  E19OnePentadCore.pop
  E19OnePentadCore.pop_eq
  E19OnePentadCore.masksUnion
  E19OnePentadCore.masksUnion_bit
  E19OnePentadCore.pairs7
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1

namespace E19Branch120Struct

/- Section 1: Permutations of `Fin 4` and 24-bit conflict masks -/

private abbrev Edge12 := Fin 3 × Fin 4

private def perm24 (i : Fin 24) (q : Fin 4) : Fin 4 :=
  match i.val, q.val with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, _ => 3
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 3 | 1, _ => 2
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 1 | 2, _ => 3
  | 3, 0 => 0 | 3, 1 => 2 | 3, 2 => 3 | 3, _ => 1
  | 4, 0 => 0 | 4, 1 => 3 | 4, 2 => 1 | 4, _ => 2
  | 5, 0 => 0 | 5, 1 => 3 | 5, 2 => 2 | 5, _ => 1
  | 6, 0 => 1 | 6, 1 => 0 | 6, 2 => 2 | 6, _ => 3
  | 7, 0 => 1 | 7, 1 => 0 | 7, 2 => 3 | 7, _ => 2
  | 8, 0 => 1 | 8, 1 => 2 | 8, 2 => 0 | 8, _ => 3
  | 9, 0 => 1 | 9, 1 => 2 | 9, 2 => 3 | 9, _ => 0
  | 10, 0 => 1 | 10, 1 => 3 | 10, 2 => 0 | 10, _ => 2
  | 11, 0 => 1 | 11, 1 => 3 | 11, 2 => 2 | 11, _ => 0
  | 12, 0 => 2 | 12, 1 => 0 | 12, 2 => 1 | 12, _ => 3
  | 13, 0 => 2 | 13, 1 => 0 | 13, 2 => 3 | 13, _ => 1
  | 14, 0 => 2 | 14, 1 => 1 | 14, 2 => 0 | 14, _ => 3
  | 15, 0 => 2 | 15, 1 => 1 | 15, 2 => 3 | 15, _ => 0
  | 16, 0 => 2 | 16, 1 => 3 | 16, 2 => 0 | 16, _ => 1
  | 17, 0 => 2 | 17, 1 => 3 | 17, 2 => 1 | 17, _ => 0
  | 18, 0 => 3 | 18, 1 => 0 | 18, 2 => 1 | 18, _ => 2
  | 19, 0 => 3 | 19, 1 => 0 | 19, 2 => 2 | 19, _ => 1
  | 20, 0 => 3 | 20, 1 => 1 | 20, 2 => 0 | 20, _ => 2
  | 21, 0 => 3 | 21, 1 => 1 | 21, 2 => 2 | 21, _ => 0
  | 22, 0 => 3 | 22, 1 => 2 | 22, 2 => 0 | 22, _ => 1
  | _, 0 => 3 | _, 1 => 2 | _, 2 => 1 | _, _ => 0

private theorem perm24_inj : ∀ i : Fin 24, Function.Injective (perm24 i) := by
  decide +kernel

private theorem perm24_comp : ∀ i j : Fin 24,
    ∃ k : Fin 24, ∀ q : Fin 4, perm24 k q = perm24 i (perm24 j q) := by
  decide +kernel

private theorem perm24_exists_of_m3 :
    ∀ q0 q1 q2 : Fin 4, q0 ≠ q1 → q0 ≠ q2 → q1 ≠ q2 →
      ∃ j : Fin 24, perm24 j q0 = 0 ∧ perm24 j q1 = 1 ∧ perm24 j q2 = 2 := by
  decide +kernel

private theorem perm24_exists_of_q :
    ∀ q0 : Fin 4, ∃ j : Fin 24, perm24 j q0 = 0 := by
  decide +kernel

private def pop24 (m : Nat) : Nat :=
  ((List.range 24).filter fun i => m.testBit i).length

private theorem exists_zero_bit_of_ne_full {m : Nat} (hm : m < 16777216) (hne : m ≠ 16777215) :
    ∃ i : Fin 24, m.testBit i.val = false := by
  by_contra h
  push Not at h
  have hall : ∀ k < 24, m.testBit k = true := fun k hk => by
    have := h ⟨k, hk⟩
    cases hb : m.testBit k
    · exact (this hb).elim
    · rfl
  apply hne
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 24
  · rw [hall k hk]
    have h24 : (16777215 : Nat) = 2 ^ 24 - 1 := by decide
    rw [h24, Nat.testBit_two_pow_sub_one]
    simp [hk]
  · have hpow : (2 : Nat) ^ 24 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have hm0 : m.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hpow)
    have hf0 : (16777215 : Nat).testBit k = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 16777215 < 2 ^ 24) hpow)
    rw [hm0, hf0]

private theorem pop24_or_le (a b : Nat) : pop24 (a ||| b) ≤ pop24 a + pop24 b := by
  unfold pop24
  have h : ∀ l : List Nat,
      (l.filter fun i => (a ||| b).testBit i).length ≤
      (l.filter fun i => a.testBit i).length + (l.filter fun i => b.testBit i).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, Nat.testBit_or a b x]
      cases ha' : a.testBit x <;> cases hb' : b.testBit x <;>
        simp only [Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] <;> omega
  exact h _

private theorem pop24_or_lt {a b : Nat} (ha : a < 16777216) (_hb : b < 16777216)
    (hne : a &&& b ≠ 0) : pop24 (a ||| b) < pop24 a + pop24 b := by
  have hex : ∃ k < 24, a.testBit k = true ∧ b.testBit k = true := by
    by_contra h
    push Not at h
    apply hne
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hk : k < 24
    · cases ha' : a.testBit k
      · simp
      · have := h k hk ha'
        cases hb' : b.testBit k
        · simp
        · exact (this hb').elim
    · have hpow : (2 : Nat) ^ 24 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha hpow)]; simp
  obtain ⟨k, hk, hka, hkb⟩ := hex
  have hmem : k ∈ List.range 24 := List.mem_range.mpr hk
  unfold pop24
  have hle_all : ∀ l : List Nat,
      (l.filter fun i => (a ||| b).testBit i).length ≤
      (l.filter fun i => a.testBit i).length + (l.filter fun i => b.testBit i).length := by
    intro l
    induction l with
    | nil => simp
    | cons y ys ihy =>
      simp only [List.filter_cons, Nat.testBit_or a b y]
      cases ha' : a.testBit y <;> cases hb' : b.testBit y <;>
        simp only [Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
          List.length_cons] <;> omega
  have h : ∀ l : List Nat, k ∈ l →
      (l.filter fun i => (a ||| b).testBit i).length <
      (l.filter fun i => a.testBit i).length + (l.filter fun i => b.testBit i).length := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons x xs ih =>
      simp only [List.filter_cons, Nat.testBit_or a b x]
      rcases List.mem_cons.mp hl with rfl | hxs
      · rw [hka, hkb]
        have hxs_le := hle_all xs
        simp only [Bool.or_true, ↓reduceIte, List.length_cons]; omega
      · have hlt := ih hxs
        cases ha' : a.testBit x <;> cases hb' : b.testBit x <;>
          simp only [Bool.or_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] <;> omega
  exact h _ hmem

private theorem ne_full_of_pop24_lt {m : Nat} (h : pop24 m < 24) : m ≠ 16777215 := by
  intro heq
  subst heq
  have : pop24 16777215 = 24 := by decide +kernel
  omega

private theorem or_lt_24 {a b : Nat} (ha : a < 16777216) (hb : b < 16777216) :
    a ||| b < 16777216 :=
  Nat.or_lt_two_pow (n := 24) ha hb

/- Section 2: Case A (`7 ∈ tail`) — 4-coloring of `K_{3,4}` with ≤ 1 conflict -/

private def colA (i : Fin 24) (r : Fin 3) (q : Fin 4) : Nat :=
  (r.val + (perm24 i q).val) % 4

private theorem caseA_pair_hits :
    ∀ r1 r2 : Fin 3, ∀ q1 q2 : Fin 4, r1 ≠ r2 → q1 ≠ q2 →
      ((List.finRange 24).filter fun i => colA i r1 q1 == colA i r2 q2).length = 8 := by
  decide +kernel

private theorem caseA_two_m3_norm :
    ∀ q0 q1 q2 : Fin 4, q0 ≠ q1 → q0 ≠ q2 → q1 ≠ q2 →
      q0 ≠ 0 → q1 ≠ 1 → q2 ≠ 2 →
      ∃ i : Fin 24,
        (if colA i 0 0 == colA i 1 1 then 1 else 0) +
        (if colA i 0 0 == colA i 2 2 then 1 else 0) +
        (if colA i 1 1 == colA i 2 2 then 1 else 0) +
        (if colA i 0 q0 == colA i 1 q1 then 1 else 0) +
        (if colA i 0 q0 == colA i 2 q2 then 1 else 0) +
        (if colA i 1 q1 == colA i 2 q2 then 1 else 0) ≤ 1 := by
  decide +kernel

private def pairsOf {α : Type*} : List α → List (α × α)
  | [] => []
  | a :: rest => rest.map (fun b => (a, b)) ++ pairsOf rest

private theorem pairsOf_length {α : Type*} (l : List α) :
    (pairsOf l).length = l.length * (l.length - 1) / 2 := by
  induction l with
  | nil => simp [pairsOf]
  | cons a rest ih =>
    simp only [pairsOf, List.length_append, List.length_map, List.length_cons, ih]
    cases h : rest.length with
    | zero => simp
    | succ k =>
      have heven : 2 ∣ (k + 1) * k := (Nat.even_mul_pred_self (k + 1)).two_dvd
      obtain ⟨m, hm⟩ := heven
      have h2 : (k + 1 + 1) * (k + 1) = 2 * (m + k + 1) := by nlinarith
      have hs1 : k + 1 + 1 - 1 = k + 1 := by omega
      have hs2 : k + 1 - 1 = k := by omega
      rw [hs1, hs2, hm, h2]
      omega

private theorem mem_pairsOf_of_distinct {α : Type*} {l : List α} {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    (x, y) ∈ pairsOf l ∨ (y, x) ∈ pairsOf l := by
  induction l with
  | nil => simp at hx
  | cons a rest ih =>
    simp only [pairsOf, List.mem_append, List.mem_map]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact (hne rfl).elim
      · exact Or.inl (Or.inl ⟨y, hy', rfl⟩)
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inr (Or.inl ⟨x, hx', rfl⟩)
      · rcases ih hx' hy' with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)

private theorem pairsOf_mem_left_right {α : Type*} {l : List α} {p : α × α}
    (hp : p ∈ pairsOf l) : p.1 ∈ l ∧ p.2 ∈ l := by
  induction l with
  | nil => simp [pairsOf] at hp
  | cons a rest ih =>
    simp only [pairsOf, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨b, hb, rfl⟩ | hp'
    · exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hb⟩
    · exact ⟨List.mem_cons_of_mem _ (ih hp').1, List.mem_cons_of_mem _ (ih hp').2⟩

private theorem pairsOf_ne_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup) {p : α × α}
    (hp : p ∈ pairsOf l) : p.1 ≠ p.2 := by
  induction l with
  | nil => simp [pairsOf] at hp
  | cons a rest ih =>
    obtain ⟨ha, hr⟩ := List.nodup_cons.mp hnd
    simp only [pairsOf, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨b, hb, rfl⟩ | hp'
    · intro heq; dsimp only at heq; subst heq; exact ha hb
    · exact ih hr hp'

private theorem caseA_pigeonhole (prs : List (Edge12 × Edge12))
    (hvalid : ∀ pr ∈ prs, pr.1.1 ≠ pr.2.1 ∧ pr.1.2 ≠ pr.2.2)
    (hlen : prs.length ≤ 5) :
    ∃ i : Fin 24, (prs.filter fun pr => colA i pr.1.1 pr.1.2 == colA i pr.2.1 pr.2.2).length ≤ 1 := by
  let hit (i : Fin 24) (pr : Edge12 × Edge12) : Nat :=
    if colA i pr.1.1 pr.1.2 == colA i pr.2.1 pr.2.2 then 1 else 0
  have hsum_pr : ∀ pr ∈ prs, ((List.finRange 24).map fun i => hit i pr).sum = 8 := by
    intro pr hpr
    have hfl : ((List.finRange 24).map fun i => hit i pr).sum =
        ((List.finRange 24).filter fun i => colA i pr.1.1 pr.1.2 == colA i pr.2.1 pr.2.2).length := by
      have : ∀ l : List (Fin 24),
          (l.map fun i => if colA i pr.1.1 pr.1.2 == colA i pr.2.1 pr.2.2 then 1 else 0).sum =
          (l.filter fun i => colA i pr.1.1 pr.1.2 == colA i pr.2.1 pr.2.2).length := by
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          cases hc : (colA x pr.1.1 pr.1.2 == colA x pr.2.1 pr.2.2) <;>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      exact this _
    rw [hfl]
    exact caseA_pair_hits pr.1.1 pr.2.1 pr.1.2 pr.2.2 (hvalid pr hpr).1 (hvalid pr hpr).2
  have hswap :
      ((List.finRange 24).map fun i => (prs.map fun pr => hit i pr).sum).sum =
      (prs.map fun pr => ((List.finRange 24).map fun i => hit i pr).sum).sum := by
    have hgen : ∀ (xs : List (Fin 24)) (ys : List (Edge12 × Edge12)),
        (xs.map fun i => (ys.map fun pr => hit i pr).sum).sum =
        (ys.map fun pr => (xs.map fun i => hit i pr).sum).sum := by
      intro xs
      induction xs with
      | nil =>
        intro ys
        induction ys with
        | nil => simp
        | cons y ys _ => simp
      | cons x xs ihx =>
        intro ys
        simp only [List.map_cons, List.sum_cons, ihx]
        clear ihx
        induction ys with
        | nil => simp
        | cons y ys ihy => simp only [List.map_cons, List.sum_cons]; omega
    exact hgen _ _
  have hrhs : (prs.map fun pr => ((List.finRange 24).map fun i => hit i pr).sum).sum = 8 * prs.length := by
    have : ∀ l : List (Edge12 × Edge12), (∀ pr ∈ l, ((List.finRange 24).map fun i => hit i pr).sum = 8) →
        (l.map fun pr => ((List.finRange 24).map fun i => hit i pr).sum).sum = 8 * l.length := by
      intro l hl
      induction l with
      | nil => simp
      | cons y ys ihy =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [hl y (List.mem_cons_self ..), ihy (fun z hz => hl z (List.mem_cons_of_mem _ hz))]
        omega
    exact this prs hsum_pr
  have hlt : ((List.finRange 24).map fun i => (prs.map fun pr => hit i pr).sum).sum < 48 := by
    rw [hswap, hrhs]; omega
  have hex : ∃ i ∈ List.finRange 24, (prs.map fun pr => hit i pr).sum ≤ 1 := by
    by_contra h
    push Not at h
    have hge : ∀ l : List (Fin 24), (∀ i ∈ l, 2 ≤ (prs.map fun pr => hit i pr).sum) →
        2 * l.length ≤ (l.map fun i => (prs.map fun pr => hit i pr).sum).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have hx := hl x (List.mem_cons_self ..)
        have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
        omega
    have h48 := hge (List.finRange 24) (fun i hi => by have := h i hi; omega)
    rw [List.length_finRange] at h48
    omega
  obtain ⟨i, _, hi⟩ := hex
  refine ⟨i, ?_⟩
  have heq : (prs.map fun pr => hit i pr).sum =
      (prs.filter fun pr => colA i pr.1.1 pr.1.2 == colA i pr.2.1 pr.2.2).length := by
    clear hi hlt hswap hrhs hsum_pr hlen hvalid
    dsimp only [hit]
    induction prs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      cases hc : (colA i x.1.1 x.1.2 == colA i x.2.1 x.2.2) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
  omega

private theorem five_le3_cases :
    ∀ a0 a1 a2 a3 a4 : Fin 4,
      a0.val + a1.val + a2.val + a3.val + a4.val ≤ 7 →
      5 < a0.val * (a0.val - 1) / 2 + a1.val * (a1.val - 1) / 2 +
          a2.val * (a2.val - 1) / 2 + a3.val * (a3.val - 1) / 2 + a4.val * (a4.val - 1) / 2 →
      ∃ p1 p2 : Fin 5, p1 ≠ p2 ∧
        (![a0, a1, a2, a3, a4] p1).val = 3 ∧ (![a0, a1, a2, a3, a4] p2).val = 3 ∧
        ∀ p : Fin 5, p ≠ p1 → p ≠ p2 → (![a0, a1, a2, a3, a4] p).val ≤ 1 := by
  decide +kernel

private theorem caseA_exists_perm (M : Fin 5 → List Edge12)
    (hmatch : ∀ p : Fin 5, ∀ e1 ∈ M p, ∀ e2 ∈ M p, e1 ≠ e2 → e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2)
    (hnd : ∀ p : Fin 5, (M p).Nodup)
    (hdisj : ∀ p1 p2 : Fin 5, p1 ≠ p2 → ∀ e ∈ M p1, e ∉ M p2)
    (hsum : ((List.finRange 5).map fun p => (M p).length).sum ≤ 7) :
    ∃ i : Fin 24,
      (((List.finRange 5).flatMap fun p => pairsOf (M p)).filter
        fun pr => colA i pr.1.1 pr.1.2 == colA i pr.2.1 pr.2.2).length ≤ 1 := by
  let prs := (List.finRange 5).flatMap fun p => pairsOf (M p)
  have hvalid : ∀ pr ∈ prs, pr.1.1 ≠ pr.2.1 ∧ pr.1.2 ≠ pr.2.2 := by
    intro pr hpr
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp hpr
    have hm := pairsOf_mem_left_right hp
    exact hmatch p pr.1 hm.1 pr.2 hm.2 (pairsOf_ne_of_nodup (hnd p) hp)
  by_cases h5 : prs.length ≤ 5
  · exact caseA_pigeonhole prs hvalid h5
  have hle3 : ∀ p : Fin 5, (M p).length ≤ 3 := by
    intro p
    have hinj : ((M p).map Prod.fst).Nodup := by
      rw [List.nodup_map_iff_inj_on (hnd p)]
      intro e1 h1 e2 h2 heq
      by_contra hne
      exact (hmatch p e1 h1 e2 h2 hne).1 heq
    have hsub : ((M p).map Prod.fst).toFinset.card ≤ 3 :=
      (Finset.card_le_univ _).trans (by simp)
    rw [List.toFinset_card_of_nodup hinj, List.length_map] at hsub
    exact hsub
  have hprlen : prs.length =
      ((List.finRange 5).map fun p => (M p).length * ((M p).length - 1) / 2).sum := by
    simp only [prs, List.length_flatMap]
    congr 1
    apply List.map_congr_left
    intro p _
    exact pairsOf_length (M p)
  have hfin5 : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
  rw [hfin5] at hsum hprlen
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum hprlen
  have h0 := hle3 0; have h1 := hle3 1; have h2 := hle3 2; have h3 := hle3 3; have h4 := hle3 4
  have htwo3 : ∃ p1 p2 : Fin 5, p1 ≠ p2 ∧ (M p1).length = 3 ∧ (M p2).length = 3 ∧
      ∀ p : Fin 5, p ≠ p1 → p ≠ p2 → (M p).length ≤ 1 := by
    let f : Fin 5 → Fin 4 := ![⟨(M 0).length, by omega⟩, ⟨(M 1).length, by omega⟩,
      ⟨(M 2).length, by omega⟩, ⟨(M 3).length, by omega⟩, ⟨(M 4).length, by omega⟩]
    have hf : ∀ p : Fin 5, (f p).val = (M p).length := fun p => by fin_cases p <;> rfl
    obtain ⟨p1, p2, hne, hp1, hp2, hrest⟩ := five_le3_cases
      ⟨(M 0).length, by omega⟩ ⟨(M 1).length, by omega⟩ ⟨(M 2).length, by omega⟩
      ⟨(M 3).length, by omega⟩ ⟨(M 4).length, by omega⟩
      (by dsimp only; omega) (by rw [hprlen] at h5; dsimp only; omega)
    exact ⟨p1, p2, hne, by rwa [← hf p1], by rwa [← hf p2],
      fun p h1 h2 => by have := hrest p h1 h2; rwa [← hf p]⟩
  obtain ⟨p1, p2, hp12, hl1, hl2, hrest⟩ := htwo3
  have extract3 : ∀ p : Fin 5, (M p).length = 3 →
      ∃ q0 q1 q2 : Fin 4, q0 ≠ q1 ∧ q0 ≠ q2 ∧ q1 ≠ q2 ∧
        (∀ e ∈ M p, e = (0, q0) ∨ e = (1, q1) ∨ e = (2, q2)) ∧
        (0, q0) ∈ M p ∧ (1, q1) ∈ M p ∧ (2, q2) ∈ M p := by
    intro p hlp
    have hsurj : ∀ r : Fin 3, ∃ q : Fin 4, (r, q) ∈ M p := by
      intro r
      have hinj : ((M p).map Prod.fst).Nodup := by
        rw [List.nodup_map_iff_inj_on (hnd p)]
        intro e1 h1 e2 h2 heq; by_contra hne; exact (hmatch p e1 h1 e2 h2 hne).1 heq
      have hcard : ((M p).map Prod.fst).toFinset.card = 3 := by
        rw [List.toFinset_card_of_nodup hinj, List.length_map, hlp]
      have huniv : ((M p).map Prod.fst).toFinset = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa using hcard)
      have hr : r ∈ ((M p).map Prod.fst).toFinset := by rw [huniv]; exact Finset.mem_univ r
      rw [List.mem_toFinset, List.mem_map] at hr
      obtain ⟨⟨r', q⟩, hmem, hr'⟩ := hr
      exact ⟨q, hr' ▸ hmem⟩
    obtain ⟨q0, hq0⟩ := hsurj 0
    obtain ⟨q1, hq1⟩ := hsurj 1
    obtain ⟨q2, hq2⟩ := hsurj 2
    have h01 : q0 ≠ q1 := (hmatch p _ hq0 _ hq1 (by intro h; cases h)).2
    have h02 : q0 ≠ q2 := (hmatch p _ hq0 _ hq2 (by intro h; cases h)).2
    have h12 : q1 ≠ q2 := (hmatch p _ hq1 _ hq2 (by intro h; cases h)).2
    refine ⟨q0, q1, q2, h01, h02, h12, ?_, hq0, hq1, hq2⟩
    intro ⟨r, q⟩ he
    fin_cases r
    · left; by_contra hne; exact (hmatch p _ he _ hq0 hne).1 rfl
    · right; left; by_contra hne; exact (hmatch p _ he _ hq1 hne).1 rfl
    · right; right; by_contra hne; exact (hmatch p _ he _ hq2 hne).1 rfl
  obtain ⟨q0, q1, q2, hq01, hq02, hq12, hM1sub, hq0m, hq1m, hq2m⟩ := extract3 p1 hl1
  obtain ⟨u0, u1, u2, hu01, hu02, hu12, hM2sub, hu0m, hu1m, hu2m⟩ := extract3 p2 hl2
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := perm24_exists_of_m3 q0 q1 q2 hq01 hq02 hq12
  have hσinj := perm24_inj σ
  have hv01 : perm24 σ u0 ≠ perm24 σ u1 := fun h => hu01 (hσinj h)
  have hv02 : perm24 σ u0 ≠ perm24 σ u2 := fun h => hu02 (hσinj h)
  have hv12 : perm24 σ u1 ≠ perm24 σ u2 := fun h => hu12 (hσinj h)
  have hv0 : perm24 σ u0 ≠ 0 := fun h => hdisj p1 p2 hp12 (0, q0) hq0m (by
    have : u0 = q0 := hσinj (h.trans hσ0.symm); exact this ▸ hu0m)
  have hv1 : perm24 σ u1 ≠ 1 := fun h => hdisj p1 p2 hp12 (1, q1) hq1m (by
    have : u1 = q1 := hσinj (h.trans hσ1.symm); exact this ▸ hu1m)
  have hv2 : perm24 σ u2 ≠ 2 := fun h => hdisj p1 p2 hp12 (2, q2) hq2m (by
    have : u2 = q2 := hσinj (h.trans hσ2.symm); exact this ▸ hu2m)
  obtain ⟨i0, hi0⟩ := caseA_two_m3_norm _ _ _ hv01 hv02 hv12 hv0 hv1 hv2
  obtain ⟨k, hk⟩ := perm24_comp i0 σ
  refine ⟨k, ?_⟩
  have hcol : ∀ r q, colA k r q = colA i0 r (perm24 σ q) := fun r q => by
    simp [colA, hk]
  have hbound_p : ∀ (p : Fin 5) (a0 a1 a2 : Fin 4),
      (∀ e ∈ M p, e = (0, a0) ∨ e = (1, a1) ∨ e = (2, a2)) →
      ((pairsOf (M p)).filter fun pr => colA k pr.1.1 pr.1.2 == colA k pr.2.1 pr.2.2).length ≤
        (if colA k 0 a0 == colA k 1 a1 then 1 else 0) +
        (if colA k 0 a0 == colA k 2 a2 then 1 else 0) +
        (if colA k 1 a1 == colA k 2 a2 then 1 else 0) := by
    intro p a0 a1 a2 hsub
    have hndp : (pairsOf (M p)).Nodup := by
      have hgen : ∀ l : List Edge12, l.Nodup → (pairsOf l).Nodup := by
        intro l hl
        induction l with
        | nil => simp [pairsOf]
        | cons x xs ih =>
          obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
          rw [pairsOf, List.nodup_append]
          refine ⟨List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) hxs, ih hxs, ?_⟩
          intro pr h1 pr2 h2 heq
          subst heq
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp h1
          exact hx (pairsOf_mem_left_right h2).1
      exact hgen _ (hnd p)
    let idxOf (pr : Edge12 × Edge12) : Fin 3 :=
      if (pr.1.1 = 0 ∧ pr.2.1 = 1) ∨ (pr.1.1 = 1 ∧ pr.2.1 = 0) then 0
      else if (pr.1.1 = 0 ∧ pr.2.1 = 2) ∨ (pr.1.1 = 2 ∧ pr.2.1 = 0) then 1
      else 2
    let filt := (pairsOf (M p)).filter fun pr => colA k pr.1.1 pr.1.2 == colA k pr.2.1 pr.2.2
    have hfilt_nd : filt.Nodup := hndp.filter _
    have hinj_idx : (filt.map idxOf).Nodup := by
      have hidx_eq : ∀ r1 r2 s1 s2 : Fin 3, r1 ≠ r2 → s1 ≠ s2 →
          (if (r1 = 0 ∧ r2 = 1) ∨ (r1 = 1 ∧ r2 = 0) then (0 : Fin 3)
           else if (r1 = 0 ∧ r2 = 2) ∨ (r1 = 2 ∧ r2 = 0) then 1 else 2) =
          (if (s1 = 0 ∧ s2 = 1) ∨ (s1 = 1 ∧ s2 = 0) then 0
           else if (s1 = 0 ∧ s2 = 2) ∨ (s1 = 2 ∧ s2 = 0) then 1 else 2) →
          (r1 = s1 ∧ r2 = s2) ∨ (r1 = s2 ∧ r2 = s1) := by decide +kernel
      have huniq : ∀ {l : List Edge12}, l.Nodup → ∀ {u v : Edge12},
          (u, v) ∈ pairsOf l → (v, u) ∉ pairsOf l := by
        intro l hl u v huv hvu
        induction l with
        | nil => simp [pairsOf] at huv
        | cons x xs ih =>
          obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
          simp only [pairsOf, List.mem_append, List.mem_map] at huv hvu
          rcases huv with ⟨y, hy, hxy⟩ | huv'
          · cases hxy
            rcases hvu with ⟨z, _, hxz⟩ | hvu'
            · cases hxz; exact hx hy
            · exact hx (pairsOf_mem_left_right hvu').2
          · rcases hvu with ⟨z, _, hxz⟩ | hvu'
            · cases hxz; exact hx (pairsOf_mem_left_right huv').2
            · exact ih hxs huv' hvu'
      have hfst_inj : ∀ e1 ∈ M p, ∀ e2 ∈ M p, e1.1 = e2.1 → e1 = e2 := fun e1 h1 e2 h2 hf => by
        by_contra hne; exact (hmatch p e1 h1 e2 h2 hne).1 hf
      rw [List.nodup_map_iff_inj_on hfilt_nd]
      intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
      have h1m := (List.mem_filter.mp h1).1
      have h2m := (List.mem_filter.mp h2).1
      have hu1 := (pairsOf_mem_left_right h1m).1
      have hv1 := (pairsOf_mem_left_right h1m).2
      have hu2 := (pairsOf_mem_left_right h2m).1
      have hv2 := (pairsOf_mem_left_right h2m).2
      have hne1 := (hmatch p u1 hu1 v1 hv1 (pairsOf_ne_of_nodup (hnd p) h1m)).1
      have hne2 := (hmatch p u2 hu2 v2 hv2 (pairsOf_ne_of_nodup (hnd p) h2m)).1
      rcases hidx_eq u1.1 v1.1 u2.1 v2.1 hne1 hne2 heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext (hfst_inj u1 hu1 u2 hu2 ha) (hfst_inj v1 hv1 v2 hv2 hb)
      · have he1 := hfst_inj u1 hu1 v2 hv2 ha
        have he2 := hfst_inj v1 hv1 u2 hu2 hb
        subst he1; subst he2
        exact (huniq (hnd p) h1m h2m).elim
    let b01 : Bool := colA k 0 a0 == colA k 1 a1
    let b02 : Bool := colA k 0 a0 == colA k 2 a2
    let b12 : Bool := colA k 1 a1 == colA k 2 a2
    let goodIdx : Finset (Fin 3) :=
      Finset.univ.filter fun j : Fin 3 =>
        match j.val with
        | 0 => b01 = true
        | 1 => b02 = true
        | _ => b12 = true
    have hsub_idx : (filt.map idxOf).toFinset ⊆ goodIdx := by
      intro j hj
      rw [List.mem_toFinset, List.mem_map] at hj
      obtain ⟨⟨u1, v1⟩, hpr, rfl⟩ := hj
      obtain ⟨hprm, hcolpr⟩ := List.mem_filter.mp hpr
      have hne1 := (hmatch p _ (pairsOf_mem_left_right hprm).1 _ (pairsOf_mem_left_right hprm).2
        (pairsOf_ne_of_nodup (hnd p) hprm)).1
      have hceq : colA k u1.1 u1.2 = colA k v1.1 v1.2 := beq_iff_eq.mp hcolpr
      have hu1_sub := hsub u1 (pairsOf_mem_left_right hprm).1
      have hv1_sub := hsub v1 (pairsOf_mem_left_right hprm).2
      rcases hu1_sub with rfl | rfl | rfl <;> rcases hv1_sub with rfl | rfl | rfl
      all_goals try exact (hne1 rfl).elim
      all_goals simp only [idxOf, goodIdx, b01, b02, b12, Finset.mem_filter, Finset.mem_univ, true_and,
        beq_iff_eq]
      all_goals first | exact hceq | exact hceq.symm
    have hcard_le := Finset.card_le_card hsub_idx
    rw [List.toFinset_card_of_nodup hinj_idx, List.length_map] at hcard_le
    have hgood_eq : goodIdx.card =
        (if b01 then 1 else 0) + (if b02 then 1 else 0) + (if b12 then 1 else 0) := by
      have haux : ∀ x y z : Bool,
          (Finset.univ.filter fun j : Fin 3 =>
            match j.val with | 0 => x = true | 1 => y = true | _ => z = true).card =
          (if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0) := by
        intro x y z
        have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
        rw [hu]
        cases x <;> cases y <;> cases z <;> simp [Finset.filter_insert, Finset.filter_singleton]
      exact haux b01 b02 b12
    change filt.length ≤ (if b01 then 1 else 0) + (if b02 then 1 else 0) + (if b12 then 1 else 0)
    omega
  have h1b := hbound_p p1 q0 q1 q2 hM1sub
  have h2b := hbound_p p2 u0 u1 u2 hM2sub
  have hflat : (prs.filter fun pr => colA k pr.1.1 pr.1.2 == colA k pr.2.1 pr.2.2).length =
      ((List.finRange 5).map fun p =>
        ((pairsOf (M p)).filter fun pr => colA k pr.1.1 pr.1.2 == colA k pr.2.1 pr.2.2).length).sum := by
    simp only [prs, List.filter_flatMap, List.length_flatMap]
  have hzero : ∀ p : Fin 5, p ≠ p1 → p ≠ p2 →
      ((pairsOf (M p)).filter fun pr => colA k pr.1.1 pr.1.2 == colA k pr.2.1 pr.2.2).length = 0 := by
    intro p hp1' hp2'
    have hlp := hrest p hp1' hp2'
    have hp0 : (pairsOf (M p)).length = 0 := by
      rw [pairsOf_length]; interval_cases hn : (M p).length <;> decide
    have hnil : pairsOf (M p) = [] := List.eq_nil_of_length_eq_zero hp0
    simp [hnil]
  let g (p : Fin 5) : Nat :=
    ((pairsOf (M p)).filter fun pr => colA k pr.1.1 pr.1.2 == colA k pr.2.1 pr.2.2).length
  have hsum_eq : ((List.finRange 5).map g).sum = g p1 + g p2 := by
    have hs : ((List.finRange 5).map g).sum = ∑ p : Fin 5, g p := by
      rw [Fin.sum_univ_five, hfin5]; simp [add_assoc]
    rw [hs, ← Finset.sum_subset (s₁ := {p1, p2}) (Finset.subset_univ _) (fun p _ hp =>
      hzero p (fun h => hp (by simp [h])) (fun h => hp (by simp [h]))),
      Finset.sum_pair hp12]
  change g p1 ≤ _ at h1b
  change g p2 ≤ _ at h2b
  simp only [hcol, hσ0, hσ1, hσ2] at h1b h2b
  change (prs.filter fun pr => colA k pr.1.1 pr.1.2 == colA k pr.2.1 pr.2.2).length ≤ 1
  rw [hflat]
  change ((List.finRange 5).map g).sum ≤ 1
  rw [hsum_eq]
  omega

/- Section 3: Case B (`7 ∉ tail`) — literal masks, 7 checks, and `caseB_exists_perm` -/

private def colB_d (i : Fin 24) (r : Fin 3) (q : Fin 4) : Nat :=
  ((perm24 i q).val + 4 - r.val) % 4

private def edgeBit (e : Edge12) : Nat := 1 <<< (4 * e.1.val + e.2.val)

private def t1Lit : List Nat :=
  [16515072, 199728, 41610, 20805, 63, 798912, 5326080, 10652160, 4032, 3194883, 8785940, 4792360]

private def m2Lit : List (Nat × Nat) :=
  [(33,197379), (65,43092), (129,21672), (513,15372), (1025,82593), (2049,164178),
   (18,12632256), (66,2363913), (130,1581318), (258,3158028), (1026,4751682), (2050,8667777),
   (20,2757888), (36,9455652), (132,4522065), (260,8732705), (516,4850000), (2052,3152900),
   (24,1387008), (40,6325272), (72,9044130), (264,4882450), (520,8716960), (1032,3157000),
   (528,983808), (1040,5285952), (2064,10507392), (288,12632112), (1056,2164233), (2080,1181958),
   (320,2756618), (576,8399012), (2112,295505), (384,1384453), (640,4199512), (1152,541090)]

private def m3Lit : List (Nat × Nat) :=
  [(1057,2312107), (2081,1280855), (577,8436988), (2113,437079), (641,4226300), (1153,612267),
   (1042,14215618), (2066,14997185), (322,4076047), (2114,10801881), (386,4010255), (1154,5824998),
   (532,7280464), (2068,12213636), (292,14010421), (2084,11689254), (388,13983861), (644,5182809),
   (536,10431392), (1048,7712328), (296,15385658), (1064,7450137), (328,15372474), (584,9382566)]

private def remM3Lit : List (Nat × Nat) :=
  [(2066,14997185), (322,4076047), (2114,10801881), (386,4010255), (532,7280464),
   (2068,12213636), (388,13983861), (644,5182809), (536,10431392), (328,15372474), (584,9382566)]

private def remM2Lit : List (Nat × Nat) :=
  [(18,12632256), (66,2363913), (130,1581318), (258,3158028), (2050,8667777),
   (20,2757888), (132,4522065), (260,8732705), (516,4850000), (2052,3152900),
   (24,1387008), (72,9044130), (264,4882450), (520,8716960), (528,983808),
   (2064,10507392), (320,2756618), (576,8399012), (2112,295505), (384,1384453), (640,4199512)]

private def t1Masks0 : List Nat := [0, 16515072, 199728, 41610, 20805]
private def t1Masks1 : List Nat := [0, 63, 798912, 5326080, 10652160]
private def t1Masks2 : List Nat := [0, 4032, 3194883, 8785940, 4792360]

private def t1Val (r : Fin 3) (q : Fin 4) : Nat :=
  t1Lit[4 * r.val + q.val]!

private def m2Val (e1 e2 : Edge12) : Nat :=
  ((m2Lit.find? fun p => p.1 == (edgeBit e1 ||| edgeBit e2)).map Prod.snd).getD 0

private def m3Val (q0 q1 q2 : Fin 4) : Nat :=
  ((m3Lit.find? fun p =>
    p.1 == (edgeBit (0, q0) ||| edgeBit (1, q1) ||| edgeBit (2, q2))).map Prod.snd).getD 0

private theorem t1Val_bit :
    ∀ r : Fin 3, ∀ q : Fin 4, ∀ i : Fin 24,
      (t1Val r q).testBit i.val = (colB_d i r q == 3) := by
  decide +kernel

private theorem m2Val_bit :
    ∀ r1 r2 : Fin 3, ∀ q1 q2 : Fin 4, r1 ≠ r2 → q1 ≠ q2 → ∀ i : Fin 24,
      (m2Val (r1, q1) (r2, q2)).testBit i.val =
        (colB_d i r1 q1 == colB_d i r2 q2 && colB_d i r1 q1 != 3) := by
  decide +kernel

private theorem m3Val_bit :
    ∀ q0 q1 q2 : Fin 4, q0 ≠ q1 → q0 ≠ q2 → q1 ≠ q2 → ∀ i : Fin 24,
      (m3Val q0 q1 q2).testBit i.val =
        ((colB_d i 0 q0 == colB_d i 1 q1 && colB_d i 0 q0 != 3) ||
         (colB_d i 0 q0 == colB_d i 2 q2 && colB_d i 0 q0 != 3) ||
         (colB_d i 1 q1 == colB_d i 2 q2 && colB_d i 1 q1 != 3)) := by
  decide +kernel

private theorem t1Val_props :
    ∀ r : Fin 3, ∀ q : Fin 4, t1Val r q < 16777216 ∧ pop24 (t1Val r q) = 6 ∧
      t1Val r q ∈ t1Lit := by
  decide +kernel

private theorem t1Val_row_mem :
    (∀ q : Fin 4, t1Val 0 q ∈ t1Masks0) ∧
    (∀ q : Fin 4, t1Val 1 q ∈ t1Masks1) ∧
    (∀ q : Fin 4, t1Val 2 q ∈ t1Masks2) ∧
    t1Val 0 0 = 16515072 ∧ t1Val 1 0 = 63 := by
  decide +kernel

private theorem m2Val_props :
    ∀ r1 r2 : Fin 3, ∀ q1 q2 : Fin 4, r1 ≠ r2 → q1 ≠ q2 →
      m2Val (r1, q1) (r2, q2) < 16777216 ∧ pop24 (m2Val (r1, q1) (r2, q2)) = 6 ∧
      (edgeBit (r1, q1) ||| edgeBit (r2, q2), m2Val (r1, q1) (r2, q2)) ∈ m2Lit := by
  decide +kernel

private theorem m3Val_props :
    ∀ q0 q1 q2 : Fin 4, q0 ≠ q1 → q0 ≠ q2 → q1 ≠ q2 →
      m3Val q0 q1 q2 < 16777216 ∧ pop24 (m3Val q0 q1 q2) = 12 ∧
      (edgeBit (0, q0) ||| edgeBit (1, q1) ||| edgeBit (2, q2), m3Val q0 q1 q2) ∈ m3Lit := by
  decide +kernel

private theorem m3Val_zero : m3Val 0 1 2 = 2312107 ∧
    (edgeBit (0, 0) ||| edgeBit (1, 1) ||| edgeBit (2, 2)) = 1057 := by
  decide +kernel

private theorem remM3_of_disj :
    ∀ p ∈ m3Lit, p.1 &&& 1057 = 0 → p ∈ remM3Lit := by decide +kernel

private theorem remM2_of_disj :
    ∀ p ∈ m2Lit, p.1 &&& 1057 = 0 → p ∈ remM2Lit := by decide +kernel

private theorem m2Lit_props : ∀ p ∈ m2Lit, pop24 p.2 = 6 ∧ p.2 < 16777216 := by decide +kernel

private theorem edgeBit_and_eq_zero :
    ∀ e1 e2 : Edge12, e1 ≠ e2 → edgeBit e1 &&& edgeBit e2 = 0 := by decide +kernel

-- The 7 fast kernel checks on literal tables:

private def check004Aux : List Nat → Bool
  | [] => true
  | a :: l1 =>
    (l1.all fun b =>
      if a &&& b != 0 then true
      else
        let ab := a ||| b
        l1.all fun c =>
          if ab &&& c != 0 then true
          else
            let abc := ab ||| c
            l1.all fun d => abc ||| d != 16777215) &&
    check004Aux l1

private def check021 : Bool :=
  remM3Lit.all fun p3 =>
    ((0, 0) :: remM2Lit).all fun p2 =>
      (p3.1 &&& p2.1 != 0) || (2312107 ||| p3.2 ||| p2.2 != 16777215)

private def check220 : Bool :=
  let t1Pairs :=
    (t1Masks0.flatMap fun a => t1Masks1.map fun b => a ||| b) ++
    (t1Masks0.flatMap fun a => t1Masks2.map fun b => a ||| b) ++
    (t1Masks1.flatMap fun a => t1Masks2.map fun b => a ||| b)
  remM3Lit.all fun p3 =>
    t1Pairs.all fun t => 2312107 ||| p3.2 ||| t != 16777215

private def check311 : Bool :=
  t1Masks0.all fun a =>
    t1Masks1.all fun b =>
      t1Masks2.all fun c =>
        let t := 2312107 ||| a ||| b ||| c
        ((0, 0) :: remM2Lit).all fun p2 => t ||| p2.2 != 16777215

private def check112Aux : List (Nat × Nat) → Bool
  | [] => true
  | p1 :: rest =>
    (rest.all fun p2 =>
      if p1.1 &&& p2.1 != 0 then true
      else
        let m := 2312107 ||| p1.2 ||| p2.2
        (0 :: t1Lit).all fun t => m ||| t != 16777215) &&
    check112Aux rest

private def check302Aux : List (Nat × Nat) → Bool
  | [] => true
  | p1 :: rest =>
    let t3s :=
      (t1Masks1.flatMap fun b => t1Masks2.map fun c => 16515072 ||| b ||| c) ++
      (t1Masks2.map fun c => 63 ||| c)
    (rest.all fun p2 =>
      if p1.1 &&& p2.1 != 0 then true
      else
        let m := p1.2 ||| p2.2
        t3s.all fun t => t ||| m != 16777215) &&
    check302Aux rest

private def check203Go2 (t2s : List Nat) (p1 : Nat × Nat) : List (Nat × Nat) → Bool
  | [] => true
  | p2 :: r2 =>
    (if p1.1 &&& p2.1 != 0 then true
     else
       let e12 := p1.1 ||| p2.1
       let m12 := p1.2 ||| p2.2
       r2.all fun p3 =>
         if e12 &&& p3.1 != 0 then true
         else
           let m123 := m12 ||| p3.2
           t2s.all fun t => t ||| m123 != 16777215) &&
    check203Go2 t2s p1 r2

private def check203Aux (t2s : List Nat) : List (Nat × Nat) → Bool
  | [] => true
  | p1 :: r1 => check203Go2 t2s p1 r1 && check203Aux t2s r1

private def t2sLit : List Nat :=
  (t1Masks1.map fun b => 16515072 ||| b) ++
  (t1Masks2.map fun b => 16515072 ||| b) ++
  (t1Masks2.map fun b => 63 ||| b)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check004_ok : check004Aux (m2Lit.map Prod.snd) = true := by decide +kernel
private theorem check021_ok : check021 = true := by decide +kernel
private theorem check220_ok : check220 = true := by decide +kernel
private theorem check311_ok : check311 = true := by decide +kernel
private theorem check112_ok : check112Aux remM2Lit = true := by decide +kernel
private theorem check302_ok : check302Aux ((0, 0) :: m2Lit) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem check203_ok : check203Aux t2sLit m2Lit = true := by decide +kernel

private theorem and_or_eq_zero_of_pair {a b c : Nat} (hac : a &&& c = 0) (hbc : b &&& c = 0) :
    (a ||| b) &&& c = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  have h1 := congrArg (fun n => n.testBit k) hac
  have h2 := congrArg (fun n => n.testBit k) hbc
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at h1 h2 ⊢
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hc : c.testBit k <;> simp_all

private theorem and_or_left_eq_zero {a b c : Nat} (h : (a ||| b) &&& c = 0) :
    a &&& c = 0 ∧ b &&& c = 0 := by
  refine ⟨?_, ?_⟩ <;> (
    apply Nat.eq_of_testBit_eq; intro k
    have hk := congrArg (fun n => n.testBit k) h
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
    cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hc : c.testBit k <;> simp_all)

private theorem and_or_right_eq_zero {a b c : Nat} (h : a &&& (b ||| c) = 0) :
    a &&& b = 0 ∧ a &&& c = 0 := by
  rw [Nat.and_comm] at h
  obtain ⟨h1, h2⟩ := and_or_left_eq_zero h
  exact ⟨by rw [Nat.and_comm]; exact h1, by rw [Nat.and_comm]; exact h2⟩

private theorem pairwise_fst_unique {l : List Edge12} (hpw : l.Pairwise fun u v => u.1 ≠ v.1) :
    ∀ e1 ∈ l, ∀ e2 ∈ l, e1.1 = e2.1 → e1 = e2 := by
  induction l with
  | nil => intro _ h; simp at h
  | cons u us ih =>
    obtain ⟨hu, hus⟩ := List.pairwise_cons.mp hpw
    intro e1 h1 e2 h2 hr
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact (hu e2 h2' hr).elim
    · exact (hu e1 h1' hr.symm).elim
    · exact ih hus e1 h1' e2 h2' hr

private theorem or4_perm {a b c d : Nat} :
    a ||| b ||| c ||| d = b ||| a ||| c ||| d ∧
    a ||| b ||| c ||| d = c ||| a ||| b ||| d ∧
    a ||| b ||| c ||| d = d ||| a ||| b ||| c := by
  refine ⟨?_, ?_, ?_⟩ <;> (
    apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or]
    cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> cases d.testBit k <;> rfl)

private theorem check004Aux_sound {l : List Nat} (hl : check004Aux l = true)
    {a b c d : Nat} (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hd : d ∈ l)
    (hab : a &&& b = 0) (hac : a &&& c = 0) (had : a &&& d = 0)
    (hbc : b &&& c = 0) (hbd : b &&& d = 0) (hcd : c &&& d = 0)
    (hneq : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) :
    a ||| b ||| c ||| d ≠ 16777215 := by
  induction l generalizing a b c d with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [check004Aux, Bool.and_eq_true, List.all_eq_true] at hl
    obtain ⟨hx, hxs⟩ := hl
    rcases List.mem_cons.mp ha with rfl | ha' <;>
    rcases List.mem_cons.mp hb with rfl | hb' <;>
    rcases List.mem_cons.mp hc with rfl | hc' <;>
    rcases List.mem_cons.mp hd with rfl | hd'
    all_goals try exact (hneq.1 rfl).elim
    all_goals try exact (hneq.2.1 rfl).elim
    all_goals try exact (hneq.2.2.1 rfl).elim
    all_goals try exact (hneq.2.2.2.1 rfl).elim
    all_goals try exact (hneq.2.2.2.2.1 rfl).elim
    all_goals try exact (hneq.2.2.2.2.2 rfl).elim
    · have h1 := hx b hb'
      simp only [hab, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
      have h2 := h1 c hc'
      have habc := and_or_eq_zero_of_pair hac hbc
      simp only [habc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, bne_iff_ne] at h2
      exact h2 d hd'
    · rw [or4_perm.1]
      have hba : b &&& a = 0 := by rw [Nat.and_comm]; exact hab
      have h1 := hx a ha'
      simp only [hba, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
      have h2 := h1 c hc'
      have hbac := and_or_eq_zero_of_pair hbc hac
      simp only [hbac, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, bne_iff_ne] at h2
      exact h2 d hd'
    · rw [or4_perm.2.1]
      have hca : c &&& a = 0 := by rw [Nat.and_comm]; exact hac
      have hcb : c &&& b = 0 := by rw [Nat.and_comm]; exact hbc
      have h1 := hx a ha'
      simp only [hca, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
      have h2 := h1 b hb'
      have hcab := and_or_eq_zero_of_pair hcb hab
      simp only [hcab, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, bne_iff_ne] at h2
      exact h2 d hd'
    · rw [or4_perm.2.2]
      have hda : d &&& a = 0 := by rw [Nat.and_comm]; exact had
      have hdb : d &&& b = 0 := by rw [Nat.and_comm]; exact hbd
      have hdc : d &&& c = 0 := by rw [Nat.and_comm]; exact hcd
      have h1 := hx a ha'
      simp only [hda, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h1
      have h2 := h1 b hb'
      have hdab := and_or_eq_zero_of_pair hdb hab
      simp only [hdab, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, bne_iff_ne] at h2
      exact h2 c hc'
    · exact ih hxs ha' hb' hc' hd' hab hac had hbc hbd hcd hneq

private theorem check004_sound {a b c d : Nat}
    (ha : a ∈ m2Lit.map Prod.snd) (hb : b ∈ m2Lit.map Prod.snd)
    (hc : c ∈ m2Lit.map Prod.snd) (hd : d ∈ m2Lit.map Prod.snd) :
    a ||| b ||| c ||| d ≠ 16777215 := by
  have hpr : ∀ x ∈ m2Lit.map Prod.snd, pop24 x = 6 ∧ x < 16777216 := by
    intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact m2Lit_props p hp
  obtain ⟨hpa, hla⟩ := hpr a ha
  obtain ⟨hpb, hlb⟩ := hpr b hb
  obtain ⟨hpc, hlc⟩ := hpr c hc
  obtain ⟨hpd, hld⟩ := hpr d hd
  have hne0 : ∀ x y : Nat, pop24 x = 6 → x = y → x &&& y ≠ 0 := by
    intro x y hpx hxy; subst hxy; intro h0
    have : x = 0 := by rw [Nat.and_self] at h0; exact h0
    subst this; have : pop24 0 = 0 := by decide +kernel
    omega
  by_cases hab : a &&& b = 0
  · by_cases hac : a &&& c = 0
    · by_cases had : a &&& d = 0
      · by_cases hbc : b &&& c = 0
        · by_cases hbd : b &&& d = 0
          · by_cases hcd : c &&& d = 0
            · exact check004Aux_sound check004_ok ha hb hc hd hab hac had hbc hbd hcd
                ⟨fun h => hne0 a b hpa h hab, fun h => hne0 a c hpa h hac,
                 fun h => hne0 a d hpa h had, fun h => hne0 b c hpb h hbc,
                 fun h => hne0 b d hpb h hbd, fun h => hne0 c d hpc h hcd⟩
            · apply ne_full_of_pop24_lt
              have h1 := pop24_or_lt hlc hld hcd
              have h2 := pop24_or_le a b
              have h3 := pop24_or_le (a ||| b) (c ||| d)
              have heq : a ||| b ||| c ||| d = (a ||| b) ||| (c ||| d) := by
                apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or, Bool.or_assoc]
              rw [heq]; omega
          · apply ne_full_of_pop24_lt
            have h1 := pop24_or_lt hlb hld hbd
            have h2 := pop24_or_le a c
            have h3 := pop24_or_le (a ||| c) (b ||| d)
            have heq : a ||| b ||| c ||| d = (a ||| c) ||| (b ||| d) := by
              apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or]
              cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> cases d.testBit k <;> rfl
            rw [heq]; omega
        · apply ne_full_of_pop24_lt
          have h1 := pop24_or_lt hlb hlc hbc
          have h2 := pop24_or_le a d
          have h3 := pop24_or_le (a ||| d) (b ||| c)
          have heq : a ||| b ||| c ||| d = (a ||| d) ||| (b ||| c) := by
            apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or]
            cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> cases d.testBit k <;> rfl
          rw [heq]; omega
      · apply ne_full_of_pop24_lt
        have h1 := pop24_or_lt hla hld had
        have h2 := pop24_or_le b c
        have h3 := pop24_or_le (a ||| d) (b ||| c)
        have heq : a ||| b ||| c ||| d = (a ||| d) ||| (b ||| c) := by
          apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or]
          cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> cases d.testBit k <;> rfl
        rw [heq]; omega
    · apply ne_full_of_pop24_lt
      have h1 := pop24_or_lt hla hlc hac
      have h2 := pop24_or_le b d
      have h3 := pop24_or_le (a ||| c) (b ||| d)
      have heq : a ||| b ||| c ||| d = (a ||| c) ||| (b ||| d) := by
        apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or]
        cases a.testBit k <;> cases b.testBit k <;> cases c.testBit k <;> cases d.testBit k <;> rfl
      rw [heq]; omega
  · apply ne_full_of_pop24_lt
    have h1 := pop24_or_lt hla hlb hab
    have h2 := pop24_or_le c d
    have h3 := pop24_or_le (a ||| b) (c ||| d)
    have heq : a ||| b ||| c ||| d = (a ||| b) ||| (c ||| d) := by
      apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or, Bool.or_assoc]
    rw [heq]; omega

private theorem check112Aux_sound {l : List (Nat × Nat)} (hl : check112Aux l = true)
    {p1 p2 : Nat × Nat} (h1 : p1 ∈ l) (h2 : p2 ∈ l) (hdisj : p1.1 &&& p2.1 = 0)
    (hne : p1 ≠ p2) {t : Nat} (ht : t ∈ 0 :: t1Lit) :
    2312107 ||| p1.2 ||| p2.2 ||| t ≠ 16777215 := by
  induction l generalizing p1 p2 with
  | nil => simp at h1
  | cons x xs ih =>
    simp only [check112Aux, Bool.and_eq_true, List.all_eq_true] at hl
    obtain ⟨hx, hxs⟩ := hl
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · exact (hne rfl).elim
    · have ha := hx p2 h2'
      simp only [hdisj, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, bne_iff_ne] at ha
      exact ha t ht
    · have h21 : p2.1 &&& p1.1 = 0 := by rw [Nat.and_comm]; exact hdisj
      have ha := hx p1 h1'
      simp only [h21, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, bne_iff_ne] at ha
      have hcomm : 2312107 ||| p1.2 ||| p2.2 ||| t = 2312107 ||| p2.2 ||| p1.2 ||| t := by
        apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or]
        cases (2312107 : Nat).testBit k <;> cases p1.2.testBit k <;> cases p2.2.testBit k <;> cases t.testBit k <;> rfl
      rw [hcomm]; exact ha t ht
    · exact ih hxs h1' h2' hdisj hne

private theorem check302Aux_sound {l : List (Nat × Nat)} (hl : check302Aux l = true)
    {p1 p2 : Nat × Nat} (h1 : p1 ∈ l) (h2 : p2 ∈ l) (hdisj : p1.1 &&& p2.1 = 0)
    (hne : p1 ≠ p2) {t : Nat}
    (ht : t ∈ (t1Masks1.flatMap fun b => t1Masks2.map fun c => 16515072 ||| b ||| c) ++
              (t1Masks2.map fun c => 63 ||| c)) :
    t ||| (p1.2 ||| p2.2) ≠ 16777215 := by
  induction l generalizing p1 p2 with
  | nil => simp at h1
  | cons x xs ih =>
    simp only [check302Aux, Bool.and_eq_true, List.all_eq_true] at hl
    obtain ⟨hx, hxs⟩ := hl
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · exact (hne rfl).elim
    · have ha := hx p2 h2'
      simp only [hdisj, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, bne_iff_ne] at ha
      exact ha t ht
    · have h21 : p2.1 &&& p1.1 = 0 := by rw [Nat.and_comm]; exact hdisj
      have ha := hx p1 h1'
      simp only [h21, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, bne_iff_ne] at ha
      rw [Nat.or_comm p1.2 p2.2]; exact ha t ht
    · exact ih hxs h1' h2' hdisj hne

private theorem check203Go2_sound {t2s : List Nat} {p1 : Nat × Nat} {l : List (Nat × Nat)}
    (hl : check203Go2 t2s p1 l = true) {p2 p3 : Nat × Nat}
    (h2 : p2 ∈ l) (h3 : p3 ∈ l) (h12 : p1.1 &&& p2.1 = 0) (h13 : p1.1 &&& p3.1 = 0)
    (h23 : p2.1 &&& p3.1 = 0) (hne : p2 ≠ p3) {t : Nat} (ht : t ∈ t2s) :
    t ||| (p1.2 ||| p2.2 ||| p3.2) ≠ 16777215 := by
  induction l generalizing p2 p3 with
  | nil => simp at h2
  | cons x xs ih =>
    simp only [check203Go2, Bool.and_eq_true] at hl
    obtain ⟨hx, hxs⟩ := hl
    rcases List.mem_cons.mp h2 with rfl | h2' <;> rcases List.mem_cons.mp h3 with rfl | h3'
    · exact (hne rfl).elim
    · simp only [h12, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hx
      have ha := hx p3 h3'
      have he := and_or_eq_zero_of_pair h13 h23
      simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, bne_iff_ne] at ha
      exact ha t ht
    · simp only [h13, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hx
      have ha := hx p2 h2'
      have h32 : p3.1 &&& p2.1 = 0 := by rw [Nat.and_comm]; exact h23
      have he := and_or_eq_zero_of_pair h12 h32
      simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, bne_iff_ne] at ha
      have hcomm : p1.2 ||| p2.2 ||| p3.2 = p1.2 ||| p3.2 ||| p2.2 := by
        apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or]
        cases p1.2.testBit k <;> cases p2.2.testBit k <;> cases p3.2.testBit k <;> rfl
      rw [hcomm]; exact ha t ht
    · exact ih hxs h2' h3' h12 h13 h23 hne

private theorem check203Aux_sound {t2s : List Nat} {l : List (Nat × Nat)}
    (hl : check203Aux t2s l = true) {p1 p2 p3 : Nat × Nat}
    (h1 : p1 ∈ l) (h2 : p2 ∈ l) (h3 : p3 ∈ l)
    (h12 : p1.1 &&& p2.1 = 0) (h13 : p1.1 &&& p3.1 = 0) (h23 : p2.1 &&& p3.1 = 0)
    (hne12 : p1 ≠ p2) (hne13 : p1 ≠ p3) (hne23 : p2 ≠ p3) {t : Nat} (ht : t ∈ t2s) :
    t ||| (p1.2 ||| p2.2 ||| p3.2) ≠ 16777215 := by
  induction l generalizing p1 p2 p3 with
  | nil => simp at h1
  | cons x xs ih =>
    simp only [check203Aux, Bool.and_eq_true] at hl
    obtain ⟨hx, hxs⟩ := hl
    rcases List.mem_cons.mp h1 with rfl | h1' <;>
    rcases List.mem_cons.mp h2 with rfl | h2' <;>
    rcases List.mem_cons.mp h3 with rfl | h3'
    all_goals try exact (hne12 rfl).elim
    all_goals try exact (hne13 rfl).elim
    all_goals try exact (hne23 rfl).elim
    · exact check203Go2_sound hx h2' h3' h12 h13 h23 hne23 ht
    · have h21 : p2.1 &&& p1.1 = 0 := by rw [Nat.and_comm]; exact h12
      have hcomm : p1.2 ||| p2.2 ||| p3.2 = p2.2 ||| p1.2 ||| p3.2 := by
        rw [Nat.or_comm p1.2 p2.2]
      rw [hcomm]
      exact check203Go2_sound hx h1' h3' h21 h23 h13 hne13 ht
    · have h31 : p3.1 &&& p1.1 = 0 := by rw [Nat.and_comm]; exact h13
      have h32 : p3.1 &&& p2.1 = 0 := by rw [Nat.and_comm]; exact h23
      have hcomm : p1.2 ||| p2.2 ||| p3.2 = p3.2 ||| p1.2 ||| p2.2 := by
        apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or]
        cases p1.2.testBit k <;> cases p2.2.testBit k <;> cases p3.2.testBit k <;> rfl
      rw [hcomm]
      exact check203Go2_sound hx h1' h2' h31 h32 h12 hne12 ht
    · exact ih hxs h1' h2' h3' h12 h13 h23 hne12 hne13 hne23

-- Master Case B permutation-selection lemma:
private def killedB (i : Fin 24) (t1s : List Edge12)
    (m3s : List (Fin 4 × Fin 4 × Fin 4)) (m2s : List (Edge12 × Edge12)) : Bool :=
  t1s.any (fun e => colB_d i e.1 e.2 == 3) ||
  m3s.any (fun t =>
    (colB_d i 0 t.1 == colB_d i 1 t.2.1 && colB_d i 0 t.1 != 3) ||
    (colB_d i 0 t.1 == colB_d i 2 t.2.2 && colB_d i 0 t.1 != 3) ||
    (colB_d i 1 t.2.1 == colB_d i 2 t.2.2 && colB_d i 1 t.2.1 != 3)) ||
  m2s.any (fun pr => colB_d i pr.1.1 pr.1.2 == colB_d i pr.2.1 pr.2.2 && colB_d i pr.1.1 pr.1.2 != 3)

private def relabelT1 (σ : Fin 24) (t1s : List Edge12) : List Edge12 :=
  t1s.map fun e => (e.1, perm24 σ e.2)

private def relabelM3 (σ : Fin 24) (m3s : List (Fin 4 × Fin 4 × Fin 4)) :
    List (Fin 4 × Fin 4 × Fin 4) :=
  m3s.map fun t => (perm24 σ t.1, perm24 σ t.2.1, perm24 σ t.2.2)

private def relabelM2 (σ : Fin 24) (m2s : List (Edge12 × Edge12)) : List (Edge12 × Edge12) :=
  m2s.map fun pr => ((pr.1.1, perm24 σ pr.1.2), (pr.2.1, perm24 σ pr.2.2))

private theorem killedB_relabel (σ : Fin 24) (t1s : List Edge12)
    (m3s : List (Fin 4 × Fin 4 × Fin 4)) (m2s : List (Edge12 × Edge12))
    (h : ∃ i : Fin 24, killedB i (relabelT1 σ t1s) (relabelM3 σ m3s) (relabelM2 σ m2s) = false) :
    ∃ k : Fin 24, killedB k t1s m3s m2s = false := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨k, hk⟩ := perm24_comp i σ
  refine ⟨k, ?_⟩
  have hd : ∀ r q, colB_d k r q = colB_d i r (perm24 σ q) := fun r q => by
    simp [colB_d, hk]
  simpa [killedB, relabelT1, relabelM3, relabelM2, List.any_map, Function.comp_def, hd] using hi

private def m3Edges (t : Fin 4 × Fin 4 × Fin 4) : Nat :=
  edgeBit (0, t.1) ||| edgeBit (1, t.2.1) ||| edgeBit (2, t.2.2)

private def m2Edges (pr : Edge12 × Edge12) : Nat :=
  edgeBit pr.1 ||| edgeBit pr.2

private def unionMasks (t1s : List Edge12) (m3s : List (Fin 4 × Fin 4 × Fin 4))
    (m2s : List (Edge12 × Edge12)) : Nat :=
  (t1s.map fun e => t1Val e.1 e.2).foldr (· ||| ·) 0 |||
  (m3s.map fun t => m3Val t.1 t.2.1 t.2.2).foldr (· ||| ·) 0 |||
  (m2s.map fun pr => m2Val pr.1 pr.2).foldr (· ||| ·) 0

private theorem foldr_or_lt {l : List Nat} (hl : ∀ x ∈ l, x < 16777216) :
    l.foldr (· ||| ·) 0 < 16777216 := by
  induction l with
  | nil => decide
  | cons x xs ih =>
    simp only [List.foldr_cons]
    exact or_lt_24 (hl x (List.mem_cons_self ..)) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))

private theorem foldr_or_testBit {l : List Nat} (k : Nat) :
    (l.foldr (· ||| ·) 0).testBit k = l.any fun x => x.testBit k := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.foldr_cons, Nat.testBit_or, ih]

private theorem foldr_or_pop24_le {l : List Nat} {c : Nat} (hl : ∀ x ∈ l, pop24 x = c) :
    pop24 (l.foldr (· ||| ·) 0) ≤ c * l.length := by
  induction l with
  | nil => simp [pop24]
  | cons x xs ih =>
    simp only [List.foldr_cons, List.length_cons]
    have h1 := pop24_or_le x (xs.foldr (· ||| ·) 0)
    have hx := hl x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    rw [Nat.mul_succ]; omega

private theorem list_any_congr {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem unionMasks_props {t1s : List Edge12} {m3s : List (Fin 4 × Fin 4 × Fin 4)}
    {m2s : List (Edge12 × Edge12)}
    (hm3 : ∀ t ∈ m3s, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (hm2 : ∀ pr ∈ m2s, pr.1.1 ≠ pr.2.1 ∧ pr.1.2 ≠ pr.2.2) :
    unionMasks t1s m3s m2s < 16777216 ∧
    (∀ i : Fin 24, (unionMasks t1s m3s m2s).testBit i.val = killedB i t1s m3s m2s) ∧
    pop24 (unionMasks t1s m3s m2s) ≤ 6 * t1s.length + 12 * m3s.length + 6 * m2s.length := by
  have ht1lt : ∀ x ∈ t1s.map fun e => t1Val e.1 e.2, x < 16777216 := by
    intro x hx; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx; exact (t1Val_props e.1 e.2).1
  have hm3lt : ∀ x ∈ m3s.map fun t => m3Val t.1 t.2.1 t.2.2, x < 16777216 := by
    intro x hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
    have h := hm3 t ht; exact (m3Val_props t.1 t.2.1 t.2.2 h.1 h.2.1 h.2.2).1
  have hm2lt : ∀ x ∈ m2s.map fun pr => m2Val pr.1 pr.2, x < 16777216 := by
    intro x hx; obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hx
    have h := hm2 pr hpr; exact (m2Val_props pr.1.1 pr.2.1 pr.1.2 pr.2.2 h.1 h.2).1
  refine ⟨or_lt_24 (or_lt_24 (foldr_or_lt ht1lt) (foldr_or_lt hm3lt)) (foldr_or_lt hm2lt), ?_, ?_⟩
  · intro i
    simp only [unionMasks, Nat.testBit_or, foldr_or_testBit, killedB, List.any_map, Function.comp_def]
    have ha1 := list_any_congr (l := t1s) (fun e _ => t1Val_bit e.1 e.2 i)
    have ha2 := list_any_congr (l := m3s) (fun t ht => by
      have h := hm3 t ht; exact m3Val_bit t.1 t.2.1 t.2.2 h.1 h.2.1 h.2.2 i)
    have ha3 := list_any_congr (l := m2s) (fun pr hpr => by
      have h := hm2 pr hpr; exact m2Val_bit pr.1.1 pr.2.1 pr.1.2 pr.2.2 h.1 h.2 i)
    rw [ha1, ha2, ha3]
  · have h1 := pop24_or_le ((t1s.map fun e => t1Val e.1 e.2).foldr (· ||| ·) 0 |||
      (m3s.map fun t => m3Val t.1 t.2.1 t.2.2).foldr (· ||| ·) 0)
      ((m2s.map fun pr => m2Val pr.1 pr.2).foldr (· ||| ·) 0)
    have h2 := pop24_or_le ((t1s.map fun e => t1Val e.1 e.2).foldr (· ||| ·) 0)
      ((m3s.map fun t => m3Val t.1 t.2.1 t.2.2).foldr (· ||| ·) 0)
    have hp1 := foldr_or_pop24_le (l := t1s.map fun e => t1Val e.1 e.2) (c := 6) (fun x hx => by
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx; exact (t1Val_props e.1 e.2).2.1)
    rw [List.length_map] at hp1
    have hp2 := foldr_or_pop24_le (l := m3s.map fun t => m3Val t.1 t.2.1 t.2.2) (c := 12) (fun x hx => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
      have h := hm3 t ht; exact (m3Val_props t.1 t.2.1 t.2.2 h.1 h.2.1 h.2.2).2.1)
    rw [List.length_map] at hp2
    have hp3 := foldr_or_pop24_le (l := m2s.map fun pr => m2Val pr.1 pr.2) (c := 6) (fun x hx => by
      obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hx
      have h := hm2 pr hpr; exact (m2Val_props pr.1.1 pr.2.1 pr.1.2 pr.2.2 h.1 h.2).2.1)
    rw [List.length_map] at hp3
    unfold unionMasks; omega

private theorem relabel_preserves_disj (σ : Fin 24) {e1 e2 : Edge12} (h : edgeBit e1 &&& edgeBit e2 = 0) :
    edgeBit (e1.1, perm24 σ e1.2) &&& edgeBit (e2.1, perm24 σ e2.2) = 0 := by
  apply edgeBit_and_eq_zero
  intro heq
  obtain ⟨h1, h2'⟩ := Prod.mk.inj heq
  have h2 : e1.2 = e2.2 := perm24_inj σ h2'
  have he : e1 = e2 := Prod.ext h1 h2
  subst he
  have hpos : edgeBit e1 ≠ 0 := by
    have : ∀ e : Edge12, edgeBit e ≠ 0 := by decide +kernel
    exact this e1
  rw [Nat.and_self] at h
  exact hpos h

private theorem m3Edges_disj_relabel (σ : Fin 24) {a b : Fin 4 × Fin 4 × Fin 4}
    (h : m3Edges a &&& m3Edges b = 0) :
    m3Edges (perm24 σ a.1, perm24 σ a.2.1, perm24 σ a.2.2) &&&
    m3Edges (perm24 σ b.1, perm24 σ b.2.1, perm24 σ b.2.2) = 0 := by
  unfold m3Edges at h ⊢
  obtain ⟨h01, h2⟩ := and_or_left_eq_zero h
  obtain ⟨h0, h1⟩ := and_or_left_eq_zero h01
  obtain ⟨h0_01, h0_2⟩ := and_or_right_eq_zero h0
  obtain ⟨h0_0, h0_1⟩ := and_or_right_eq_zero h0_01
  obtain ⟨h1_01, h1_2⟩ := and_or_right_eq_zero h1
  obtain ⟨h1_0, h1_1⟩ := and_or_right_eq_zero h1_01
  obtain ⟨h2_01, h2_2⟩ := and_or_right_eq_zero h2
  obtain ⟨h2_0, h2_1⟩ := and_or_right_eq_zero h2_01
  apply and_or_eq_zero_of_pair
  · apply and_or_eq_zero_of_pair
    · rw [Nat.and_comm]; apply and_or_eq_zero_of_pair
      · apply and_or_eq_zero_of_pair
        · rw [Nat.and_comm]; exact relabel_preserves_disj σ h0_0
        · rw [Nat.and_comm]; exact relabel_preserves_disj σ h0_1
      · rw [Nat.and_comm]; exact relabel_preserves_disj σ h0_2
    · rw [Nat.and_comm]; apply and_or_eq_zero_of_pair
      · apply and_or_eq_zero_of_pair
        · rw [Nat.and_comm]; exact relabel_preserves_disj σ h1_0
        · rw [Nat.and_comm]; exact relabel_preserves_disj σ h1_1
      · rw [Nat.and_comm]; exact relabel_preserves_disj σ h1_2
  · rw [Nat.and_comm]; apply and_or_eq_zero_of_pair
    · apply and_or_eq_zero_of_pair
      · rw [Nat.and_comm]; exact relabel_preserves_disj σ h2_0
      · rw [Nat.and_comm]; exact relabel_preserves_disj σ h2_1
    · rw [Nat.and_comm]; exact relabel_preserves_disj σ h2_2

private theorem m3_m2_disj_relabel (σ : Fin 24) {a : Fin 4 × Fin 4 × Fin 4} {b : Edge12 × Edge12}
    (h : m3Edges a &&& m2Edges b = 0) :
    m3Edges (perm24 σ a.1, perm24 σ a.2.1, perm24 σ a.2.2) &&&
    m2Edges ((b.1.1, perm24 σ b.1.2), (b.2.1, perm24 σ b.2.2)) = 0 := by
  unfold m3Edges m2Edges at h ⊢
  obtain ⟨h1, h2⟩ := and_or_left_eq_zero h
  obtain ⟨h1a, h1b⟩ := and_or_left_eq_zero h1
  obtain ⟨h1aa, h1ab⟩ := and_or_right_eq_zero h1a
  obtain ⟨h1ba, h1bb⟩ := and_or_right_eq_zero h1b
  obtain ⟨h2a, h2b⟩ := and_or_right_eq_zero h2
  apply and_or_eq_zero_of_pair
  · apply and_or_eq_zero_of_pair
    · rw [Nat.and_comm]; apply and_or_eq_zero_of_pair
      · rw [Nat.and_comm]; exact relabel_preserves_disj σ h1aa
      · rw [Nat.and_comm]; exact relabel_preserves_disj σ h1ab
    · rw [Nat.and_comm]; apply and_or_eq_zero_of_pair
      · rw [Nat.and_comm]; exact relabel_preserves_disj σ h1ba
      · rw [Nat.and_comm]; exact relabel_preserves_disj σ h1bb
  · rw [Nat.and_comm]; apply and_or_eq_zero_of_pair
    · rw [Nat.and_comm]; exact relabel_preserves_disj σ h2a
    · rw [Nat.and_comm]; exact relabel_preserves_disj σ h2b

private theorem m2_m2_disj_relabel (σ : Fin 24) {a b : Edge12 × Edge12}
    (h : m2Edges a &&& m2Edges b = 0) :
    m2Edges ((a.1.1, perm24 σ a.1.2), (a.2.1, perm24 σ a.2.2)) &&&
    m2Edges ((b.1.1, perm24 σ b.1.2), (b.2.1, perm24 σ b.2.2)) = 0 := by
  unfold m2Edges at h ⊢
  obtain ⟨h1, h2⟩ := and_or_left_eq_zero h
  obtain ⟨h1a, h1b⟩ := and_or_right_eq_zero h1
  obtain ⟨h2a, h2b⟩ := and_or_right_eq_zero h2
  apply and_or_eq_zero_of_pair
  · rw [Nat.and_comm]; apply and_or_eq_zero_of_pair
    · rw [Nat.and_comm]; exact relabel_preserves_disj σ h1a
    · rw [Nat.and_comm]; exact relabel_preserves_disj σ h1b
  · rw [Nat.and_comm]; apply and_or_eq_zero_of_pair
    · rw [Nat.and_comm]; exact relabel_preserves_disj σ h2a
    · rw [Nat.and_comm]; exact relabel_preserves_disj σ h2b

private theorem or_reassoc4 (t a m1 m2 : Nat) :
    (t ||| a) ||| (m1 ||| m2) = a ||| m1 ||| m2 ||| t := by
  apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or]
  cases t.testBit k <;> cases a.testBit k <;> cases m1.testBit k <;> cases m2.testBit k <;> rfl

private theorem remM2Lit_pos : ∀ p ∈ remM2Lit, p.1 ≠ 0 := by decide +kernel
private theorem m2Lit_pos : ∀ p ∈ m2Lit, p.1 ≠ 0 := by decide +kernel
private theorem full24_testBit : ∀ i : Fin 24, (16777215 : Nat).testBit i.val = true := by decide +kernel
private theorem t1Val_2_0_eq : t1Val 2 0 = 4032 := by decide +kernel

private theorem check220_sound {p3 : Nat × Nat} (hp3 : p3 ∈ remM3Lit) {t : Nat}
    (ht : t ∈ (t1Masks0.flatMap fun x => t1Masks1.map fun y => x ||| y) ++
              (t1Masks0.flatMap fun x => t1Masks2.map fun y => x ||| y) ++
              (t1Masks1.flatMap fun x => t1Masks2.map fun y => x ||| y)) :
    2312107 ||| p3.2 ||| t ≠ 16777215 := by
  have h := List.all_eq_true.mp check220_ok p3 hp3
  exact bne_iff_ne.mp (List.all_eq_true.mp h t ht)

private theorem check021_sound {p3 : Nat × Nat} (hp3 : p3 ∈ remM3Lit)
    {p2 : Nat × Nat} (hp2 : p2 ∈ (0, 0) :: remM2Lit) (hd : p3.1 &&& p2.1 = 0) :
    2312107 ||| p3.2 ||| p2.2 ≠ 16777215 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp check021_ok p3 hp3) p2 hp2
  simp only [Bool.or_eq_true, bne_iff_ne] at h
  exact h.resolve_left (by simp [hd])

private theorem check311_sound {x0 x1 x2 : Nat} (hx0 : x0 ∈ t1Masks0) (hx1 : x1 ∈ t1Masks1)
    (hx2 : x2 ∈ t1Masks2) {p2 : Nat × Nat} (hp2 : p2 ∈ (0, 0) :: remM2Lit) :
    2312107 ||| x0 ||| x1 ||| x2 ||| p2.2 ≠ 16777215 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp check311_ok x0 hx0) x1 hx1) x2 hx2
  exact bne_iff_ne.mp (List.all_eq_true.mp h p2 hp2)

private theorem finish_relabel_b {t1s : List Edge12} {m3s : List (Fin 4 × Fin 4 × Fin 4)}
    {m2s : List (Edge12 × Edge12)}
    (hm3 : ∀ t ∈ m3s, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (hm2 : ∀ pr ∈ m2s, pr.1.1 ≠ pr.2.1 ∧ pr.1.2 ≠ pr.2.2)
    (σ : Fin 24)
    (hne : unionMasks (relabelT1 σ t1s) (relabelM3 σ m3s) (relabelM2 σ m2s) ≠ 16777215) :
    ∃ k : Fin 24, killedB k t1s m3s m2s = false := by
  have hσ := perm24_inj σ
  have hm3' : ∀ t ∈ relabelM3 σ m3s, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
    intro t ht; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
    have h := hm3 a ha; exact ⟨fun e => h.1 (hσ e), fun e => h.2.1 (hσ e), fun e => h.2.2 (hσ e)⟩
  have hm2' : ∀ pr ∈ relabelM2 σ m2s, pr.1.1 ≠ pr.2.1 ∧ pr.1.2 ≠ pr.2.2 := by
    intro pr hpr; obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hpr
    have h := hm2 a ha; exact ⟨h.1, fun e => h.2 (hσ e)⟩
  obtain ⟨hlt', hbit', _⟩ := unionMasks_props (t1s := relabelT1 σ t1s) hm3' hm2'
  obtain ⟨i, hi⟩ := exists_zero_bit_of_ne_full hlt' hne
  exact killedB_relabel σ t1s m3s m2s ⟨i, by rw [← hbit']; exact hi⟩

private theorem m3_relabel_mem_remM3Lit (σ : Fin 24) {a b : Fin 4 × Fin 4 × Fin 4}
    (hb : b.1 ≠ b.2.1 ∧ b.1 ≠ b.2.2 ∧ b.2.1 ≠ b.2.2)
    (hσ0 : perm24 σ a.1 = 0) (hσ1 : perm24 σ a.2.1 = 1) (hσ2 : perm24 σ a.2.2 = 2)
    (hab_disj : m3Edges a &&& m3Edges b = 0) :
    (m3Edges (perm24 σ b.1, perm24 σ b.2.1, perm24 σ b.2.2),
     m3Val (perm24 σ b.1) (perm24 σ b.2.1) (perm24 σ b.2.2)) ∈ remM3Lit := by
  have hσ := perm24_inj σ
  have hb' : perm24 σ b.1 ≠ perm24 σ b.2.1 ∧ perm24 σ b.1 ≠ perm24 σ b.2.2 ∧ perm24 σ b.2.1 ≠ perm24 σ b.2.2 :=
    ⟨fun e => hb.1 (hσ e), fun e => hb.2.1 (hσ e), fun e => hb.2.2 (hσ e)⟩
  have hb'disj : m3Edges (perm24 σ b.1, perm24 σ b.2.1, perm24 σ b.2.2) &&& 1057 = 0 := by
    have h := m3Edges_disj_relabel σ hab_disj
    rw [hσ0, hσ1, hσ2] at h
    rw [Nat.and_comm, ← m3Val_zero.2]
    exact h
  exact remM3_of_disj _ (m3Val_props (perm24 σ b.1) (perm24 σ b.2.1) (perm24 σ b.2.2) hb'.1 hb'.2.1 hb'.2.2).2.2 hb'disj

private theorem foldr_relabelM3_two (σ : Fin 24) (a b : Fin 4 × Fin 4 × Fin 4)
    (hσ0 : perm24 σ a.1 = 0) (hσ1 : perm24 σ a.2.1 = 1) (hσ2 : perm24 σ a.2.2 = 2) :
    ((relabelM3 σ [a, b]).map fun t => m3Val t.1 t.2.1 t.2.2).foldr (· ||| ·) 0 =
      2312107 ||| m3Val (perm24 σ b.1) (perm24 σ b.2.1) (perm24 σ b.2.2) := by
  change m3Val (perm24 σ a.1) (perm24 σ a.2.1) (perm24 σ a.2.2) |||
    (m3Val (perm24 σ b.1) (perm24 σ b.2.1) (perm24 σ b.2.2) ||| 0) = _
  rw [hσ0, hσ1, hσ2, m3Val_zero.1, Nat.or_zero]

private theorem caseB_m3_two_nil
    (t1s : List Edge12) (a b : Fin 4 × Fin 4 × Fin 4)
    (ht1 : t1s.Pairwise fun e1 e2 => e1.1 ≠ e2.1)
    (hm3 : ∀ t ∈ [a, b], t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (hdisj33 : ([a, b] : List _).Pairwise fun x y => m3Edges x &&& m3Edges y = 0)
    (hlen2 : t1s.length ≤ 2) :
    ∃ i : Fin 24, killedB i t1s [a, b] [] = false := by
  have ha := hm3 a (by simp)
  have hb := hm3 b (by simp)
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := perm24_exists_of_m3 a.1 a.2.1 a.2.2 ha.1 ha.2.1 ha.2.2
  apply finish_relabel_b hm3 (by simp) σ
  have hab_disj : m3Edges a &&& m3Edges b = 0 :=
    (List.pairwise_cons.mp hdisj33).1 b (List.mem_cons_self ..)
  have hb'mem := m3_relabel_mem_remM3Lit σ hb hσ0 hσ1 hσ2 hab_disj
  have h0m0 : (0 : Nat) ∈ t1Masks0 := List.mem_cons_self ..
  have h0m1 : (0 : Nat) ∈ t1Masks1 := List.mem_cons_self ..
  have ht_in : ((relabelT1 σ t1s).map fun e => t1Val e.1 e.2).foldr (· ||| ·) 0 ∈
      (t1Masks0.flatMap fun x => t1Masks1.map fun y => x ||| y) ++
      (t1Masks0.flatMap fun x => t1Masks2.map fun y => x ||| y) ++
      (t1Masks1.flatMap fun x => t1Masks2.map fun y => x ||| y) := by
    cases ht1_eq : t1s with
    | nil =>
      simp only [relabelT1, List.map_nil, List.foldr_nil]
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨0, h0m0, List.mem_map.mpr ⟨0, h0m1, rfl⟩⟩))
    | cons e1 r1 =>
      cases hr1 : r1 with
      | nil =>
        simp only [relabelT1, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
        rcases e1 with ⟨r, q⟩
        fin_cases r
        · exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨t1Val 0 (perm24 σ q), t1Val_row_mem.1 _,
              List.mem_map.mpr ⟨0, h0m1, Nat.or_zero _⟩⟩))
        · exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨0, h0m0,
              List.mem_map.mpr ⟨t1Val 1 (perm24 σ q), t1Val_row_mem.2.1 _, Nat.zero_or _⟩⟩))
        · exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨0, h0m0,
              List.mem_map.mpr ⟨t1Val 2 (perm24 σ q), t1Val_row_mem.2.2.1 _, Nat.zero_or _⟩⟩))
      | cons e2 r2 =>
        have hr2 : r2 = [] := by
          rw [ht1_eq, hr1] at hlen2; simp only [List.length_cons] at hlen2
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hr2
        have hne12 : e1.1 ≠ e2.1 := by
          rw [ht1_eq, hr1] at ht1; exact (List.pairwise_cons.mp ht1).1 e2 (List.mem_cons_self ..)
        simp only [relabelT1, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
        rcases e1 with ⟨r1', q1'⟩; rcases e2 with ⟨r2', q2'⟩
        fin_cases r1' <;> fin_cases r2' <;> simp at hne12
        · exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨_, t1Val_row_mem.1 _, List.mem_map.mpr ⟨_, t1Val_row_mem.2.1 _, rfl⟩⟩))
        · exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨_, t1Val_row_mem.1 _, List.mem_map.mpr ⟨_, t1Val_row_mem.2.2.1 _, rfl⟩⟩))
        · rw [Nat.or_comm]
          exact List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨_, t1Val_row_mem.1 _, List.mem_map.mpr ⟨_, t1Val_row_mem.2.1 _, rfl⟩⟩))
        · exact List.mem_append_right _
            (List.mem_flatMap.mpr ⟨_, t1Val_row_mem.2.1 _, List.mem_map.mpr ⟨_, t1Val_row_mem.2.2.1 _, rfl⟩⟩)
        · rw [Nat.or_comm]
          exact List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨_, t1Val_row_mem.1 _, List.mem_map.mpr ⟨_, t1Val_row_mem.2.2.1 _, rfl⟩⟩))
        · rw [Nat.or_comm]
          exact List.mem_append_right _
            (List.mem_flatMap.mpr ⟨_, t1Val_row_mem.2.1 _, List.mem_map.mpr ⟨_, t1Val_row_mem.2.2.1 _, rfl⟩⟩)
  have hok := check220_sound hb'mem ht_in
  rw [unionMasks, foldr_relabelM3_two σ a b hσ0 hσ1 hσ2]
  simp only [relabelM2, List.map_nil, List.foldr_nil, Nat.or_zero]
  rw [Nat.or_comm]
  exact hok

private theorem caseB_m3_two_cons
    (a b : Fin 4 × Fin 4 × Fin 4) (pr : Edge12 × Edge12)
    (hm3 : ∀ t ∈ [a, b], t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (hm2 : ∀ x ∈ [pr], x.1.1 ≠ x.2.1 ∧ x.1.2 ≠ x.2.2)
    (hdisj33 : ([a, b] : List _).Pairwise fun x y => m3Edges x &&& m3Edges y = 0)
    (hdisj32 : ∀ x ∈ [a, b], ∀ y ∈ [pr], m3Edges x &&& m2Edges y = 0) :
    ∃ i : Fin 24, killedB i [] [a, b] [pr] = false := by
  have ha := hm3 a (by simp)
  have hb := hm3 b (by simp)
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := perm24_exists_of_m3 a.1 a.2.1 a.2.2 ha.1 ha.2.1 ha.2.2
  apply finish_relabel_b hm3 hm2 σ
  have hσ := perm24_inj σ
  have hab_disj : m3Edges a &&& m3Edges b = 0 :=
    (List.pairwise_cons.mp hdisj33).1 b (List.mem_cons_self ..)
  have hb'mem := m3_relabel_mem_remM3Lit σ hb hσ0 hσ1 hσ2 hab_disj
  have hpr := hm2 pr (by simp)
  have hdisj_a : m3Edges a &&& m2Edges pr = 0 := hdisj32 a (by simp) pr (by simp)
  have hdisj_b : m3Edges b &&& m2Edges pr = 0 := hdisj32 b (by simp) pr (by simp)
  have hpr'disj0 : m2Edges ((pr.1.1, perm24 σ pr.1.2), (pr.2.1, perm24 σ pr.2.2)) &&& 1057 = 0 := by
    have h := m3_m2_disj_relabel σ hdisj_a
    rw [hσ0, hσ1, hσ2] at h
    rw [Nat.and_comm, ← m3Val_zero.2]
    exact h
  have hpr'disjb := m3_m2_disj_relabel σ hdisj_b
  have hpr'mem : (m2Edges ((pr.1.1, perm24 σ pr.1.2), (pr.2.1, perm24 σ pr.2.2)),
      m2Val (pr.1.1, perm24 σ pr.1.2) (pr.2.1, perm24 σ pr.2.2)) ∈ (0, 0) :: remM2Lit :=
    List.mem_cons_of_mem _ (remM2_of_disj _ (m2Val_props _ _ _ _ hpr.1 (fun e => hpr.2 (hσ e))).2.2 hpr'disj0)
  have hok := check021_sound hb'mem hpr'mem hpr'disjb
  rw [unionMasks, foldr_relabelM3_two σ a b hσ0 hσ1 hσ2]
  simp only [relabelT1, relabelM2, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
    Nat.or_zero, Nat.zero_or]
  exact hok

private theorem caseB_m3_two
    (t1s : List Edge12) (a b : Fin 4 × Fin 4 × Fin 4) (m2s : List (Edge12 × Edge12))
    (ht1 : t1s.Pairwise fun e1 e2 => e1.1 ≠ e2.1)
    (hm3 : ∀ t ∈ [a, b], t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (hm2 : ∀ pr ∈ m2s, pr.1.1 ≠ pr.2.1 ∧ pr.1.2 ≠ pr.2.2)
    (hdisj33 : ([a, b] : List _).Pairwise fun x y => m3Edges x &&& m3Edges y = 0)
    (hdisj32 : ∀ x ∈ [a, b], ∀ y ∈ m2s, m3Edges x &&& m2Edges y = 0)
    (hbud : t1s.length + 3 * ([a, b] : List _).length + 2 * m2s.length ≤ 8) :
    ∃ i : Fin 24, killedB i t1s [a, b] m2s = false := by
  have hlen2 : t1s.length + 2 * m2s.length ≤ 2 := by simp at hbud; omega
  cases hm2_eq : m2s with
  | nil => exact caseB_m3_two_nil t1s a b ht1 hm3 hdisj33 (by simp [hm2_eq] at hlen2; omega)
  | cons pr r2 =>
    have hr2nil : r2 = [] := by
      rw [hm2_eq] at hlen2; simp only [List.length_cons] at hlen2
      exact List.eq_nil_of_length_eq_zero (by omega)
    have ht1nil : t1s = [] := by
      rw [hm2_eq] at hlen2; simp only [List.length_cons] at hlen2
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hr2nil; subst ht1nil
    rw [hm2_eq] at hm2 hdisj32
    exact caseB_m3_two_cons a b pr hm3 hm2 hdisj33 hdisj32

private theorem caseB_m3_one
    (t1s : List Edge12) (a : Fin 4 × Fin 4 × Fin 4) (m2s : List (Edge12 × Edge12))
    (ht1 : t1s.Pairwise fun e1 e2 => e1.1 ≠ e2.1)
    (hm3 : ∀ t ∈ [a], t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (hm2 : ∀ pr ∈ m2s, pr.1.1 ≠ pr.2.1 ∧ pr.1.2 ≠ pr.2.2)
    (hdisj32 : ∀ x ∈ [a], ∀ y ∈ m2s, m3Edges x &&& m2Edges y = 0)
    (hdisj22 : m2s.Pairwise fun x y => m2Edges x &&& m2Edges y = 0)
    (hbud : t1s.length + 3 * ([a] : List _).length + 2 * m2s.length ≤ 8) :
    ∃ i : Fin 24, killedB i t1s [a] m2s = false := by
  have hm3_eq : ([a] : List _) = a :: [] := rfl
  have hrest3 : ([] : List (Fin 4 × Fin 4 × Fin 4)) = [] := rfl
  have ha := hm3 a (by simp)
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := perm24_exists_of_m3 a.1 a.2.1 a.2.2 ha.1 ha.2.1 ha.2.2
  apply finish_relabel_b hm3 hm2 σ
  have hσ := perm24_inj σ
  have hlen1 : t1s.length + 2 * m2s.length ≤ 5 := by simp at hbud; omega
  have hm2_rem : ∀ pr ∈ m2s,
      (m2Edges ((pr.1.1, perm24 σ pr.1.2), (pr.2.1, perm24 σ pr.2.2)),
       m2Val (pr.1.1, perm24 σ pr.1.2) (pr.2.1, perm24 σ pr.2.2)) ∈ remM2Lit := by
    intro pr hpr
    have hv := hm2 pr hpr
    have hdisj := m3_m2_disj_relabel σ (hdisj32 a (by simp) pr hpr)
    rw [hσ0, hσ1, hσ2] at hdisj
    have h0 : m2Edges ((pr.1.1, perm24 σ pr.1.2), (pr.2.1, perm24 σ pr.2.2)) &&& 1057 = 0 := by
      rw [Nat.and_comm, ← m3Val_zero.2]; exact hdisj
    exact remM2_of_disj _ (m2Val_props _ _ _ _ hv.1 (fun e => hv.2 (hσ e))).2.2 h0
  by_cases hm2le1 : m2s.length ≤ 1
  · have ht1_decomp : ∃ x0 ∈ t1Masks0, ∃ x1 ∈ t1Masks1, ∃ x2 ∈ t1Masks2,
        ((relabelT1 σ t1s).map fun e => t1Val e.1 e.2).foldr (· ||| ·) 0 = x0 ||| x1 ||| x2 := by
      let pick (r : Fin 3) : Nat :=
        match (relabelT1 σ t1s).find? (fun e => e.1 == r) with
        | none => 0
        | some e => t1Val e.1 e.2
      have hpick0 : pick 0 ∈ t1Masks0 := by
        unfold pick; cases h : (relabelT1 σ t1s).find? (fun e => e.1 == 0) with
        | none => decide
        | some e =>
          have hfs := List.find?_some h
          have hr : e.1 = 0 := beq_iff_eq.mp hfs
          dsimp only; rw [hr]; exact t1Val_row_mem.1 e.2
      have hpick1 : pick 1 ∈ t1Masks1 := by
        unfold pick; cases h : (relabelT1 σ t1s).find? (fun e => e.1 == 1) with
        | none => decide
        | some e =>
          have hfs := List.find?_some h
          have hr : e.1 = 1 := beq_iff_eq.mp hfs
          dsimp only; rw [hr]; exact t1Val_row_mem.2.1 e.2
      have hpick2 : pick 2 ∈ t1Masks2 := by
        unfold pick; cases h : (relabelT1 σ t1s).find? (fun e => e.1 == 2) with
        | none => decide
        | some e =>
          have hfs := List.find?_some h
          have hr : e.1 = 2 := beq_iff_eq.mp hfs
          dsimp only; rw [hr]; exact t1Val_row_mem.2.2.1 e.2
      refine ⟨pick 0, hpick0, pick 1, hpick1, pick 2, hpick2, ?_⟩
      apply Nat.eq_of_testBit_eq; intro k
      rw [foldr_or_testBit, Nat.testBit_or, Nat.testBit_or]
      have huniq : ∀ e1 ∈ relabelT1 σ t1s, ∀ e2 ∈ relabelT1 σ t1s, e1.1 = e2.1 → e1 = e2 :=
        pairwise_fst_unique (List.Pairwise.map _ (fun _ _ h => h) ht1)
      have hpick_bit : ∀ r : Fin 3, (pick r).testBit k =
          (relabelT1 σ t1s).any (fun e => e.1 == r && (t1Val e.1 e.2).testBit k) := by
        intro r; unfold pick
        cases hf : (relabelT1 σ t1s).find? (fun e => e.1 == r) with
        | none =>
          simp only [Nat.zero_testBit, Bool.false_eq, List.any_eq_false]
          intro e he
          have hne := List.find?_eq_none.mp hf e he
          simp [hne]
        | some e =>
          have hem := List.mem_of_find?_eq_some hf
          have hfs := List.find?_some hf
          have her : e.1 = r := beq_iff_eq.mp hfs
          apply Bool.eq_iff_iff.mpr
          simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
          constructor
          · intro hk'; exact ⟨e, hem, her, hk'⟩
          · rintro ⟨e', he', hr', hk'⟩
            have := huniq e hem e' he' (her.trans hr'.symm)
            rwa [this]
      rw [hpick_bit 0, hpick_bit 1, hpick_bit 2]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_map, Function.comp_def, Bool.or_eq_true, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨e, he, hk'⟩
        rcases e with ⟨r, q⟩
        fin_cases r
        · exact Or.inl (Or.inl ⟨(0, q), he, rfl, hk'⟩)
        · exact Or.inl (Or.inr ⟨(1, q), he, rfl, hk'⟩)
        · exact Or.inr ⟨(2, q), he, rfl, hk'⟩
      · rintro ((⟨e, he, _, hk'⟩ | ⟨e, he, _, hk'⟩) | ⟨e, he, _, hk'⟩) <;> exact ⟨e, he, hk'⟩
    obtain ⟨x0, hx0, x1, hx1, x2, hx2, hteq⟩ := ht1_decomp
    cases hm2_eq : m2s with
    | nil =>
      have hok := check311_sound hx0 hx1 hx2 (List.mem_cons_self ..)
      have heq_u : unionMasks (relabelT1 σ t1s) (relabelM3 σ [a]) (relabelM2 σ []) =
          2312107 ||| x0 ||| x1 ||| x2 ||| 0 := by
        simp only [unionMasks, hteq, relabelM3, relabelM2, List.map_cons,
          List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero, hσ0, hσ1, hσ2, m3Val_zero.1]
        rw [Nat.or_comm (x0 ||| x1 ||| x2) 2312107, ← Nat.or_assoc, ← Nat.or_assoc]
      rw [heq_u]; exact hok
    | cons pr r2 =>
      have hr2nil : r2 = [] := by
        rw [hm2_eq] at hm2le1; simp only [List.length_cons] at hm2le1
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hr2nil
      have hok := check311_sound hx0 hx1 hx2 (List.mem_cons_of_mem _ (hm2_rem pr (by simp [hm2_eq])))
      have heq_u : unionMasks (relabelT1 σ t1s) (relabelM3 σ [a]) (relabelM2 σ [pr]) =
          2312107 ||| x0 ||| x1 ||| x2 ||| m2Val (pr.1.1, perm24 σ pr.1.2) (pr.2.1, perm24 σ pr.2.2) := by
        simp only [unionMasks, hteq, relabelM3, relabelM2, List.map_cons,
          List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero, hσ0, hσ1, hσ2, m3Val_zero.1]
        rw [Nat.or_comm (x0 ||| x1 ||| x2) 2312107, ← Nat.or_assoc, ← Nat.or_assoc]
      rw [heq_u]; exact hok
  · have hm2_2 : m2s.length = 2 := by omega
    obtain ⟨pr1, pr2, hm2_eq⟩ := List.length_eq_two.mp hm2_2
    have hp1m := hm2_rem pr1 (by simp [hm2_eq])
    have hp2m := hm2_rem pr2 (by simp [hm2_eq])
    have hd12 : m2Edges pr1 &&& m2Edges pr2 = 0 := by
      rw [hm2_eq] at hdisj22; exact (List.pairwise_cons.mp hdisj22).1 pr2 (List.mem_cons_self ..)
    have hd12' := m2_m2_disj_relabel σ hd12
    have hne12 : (m2Edges ((pr1.1.1, perm24 σ pr1.1.2), (pr1.2.1, perm24 σ pr1.2.2)),
        m2Val (pr1.1.1, perm24 σ pr1.1.2) (pr1.2.1, perm24 σ pr1.2.2)) ≠
        (m2Edges ((pr2.1.1, perm24 σ pr2.1.2), (pr2.2.1, perm24 σ pr2.2.2)),
        m2Val (pr2.1.1, perm24 σ pr2.1.2) (pr2.2.1, perm24 σ pr2.2.2)) := by
      intro heq
      have he : m2Edges ((pr1.1.1, perm24 σ pr1.1.2), (pr1.2.1, perm24 σ pr1.2.2)) =
          m2Edges ((pr2.1.1, perm24 σ pr2.1.2), (pr2.2.1, perm24 σ pr2.2.2)) := congrArg Prod.fst heq
      rw [← he, Nat.and_self] at hd12'
      exact remM2Lit_pos _ hp1m hd12'
    have ht1m : ((relabelT1 σ t1s).map fun e => t1Val e.1 e.2).foldr (· ||| ·) 0 ∈ 0 :: t1Lit := by
      cases ht1_eq : t1s with
      | nil => simp [relabelT1]
      | cons e r1 =>
        have hr1 : r1 = [] := by
          rw [ht1_eq] at hlen1; simp only [List.length_cons] at hlen1
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hr1
        simp only [relabelT1, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
        exact List.mem_cons_of_mem _ (t1Val_props e.1 (perm24 σ e.2)).2.2
    have hok := check112Aux_sound check112_ok hp1m hp2m hd12' hne12 ht1m
    have hcomm : unionMasks (relabelT1 σ t1s) (relabelM3 σ [a]) (relabelM2 σ m2s) =
        2312107 ||| m2Val (pr1.1.1, perm24 σ pr1.1.2) (pr1.2.1, perm24 σ pr1.2.2) |||
        m2Val (pr2.1.1, perm24 σ pr2.1.2) (pr2.2.1, perm24 σ pr2.2.2) |||
        ((relabelT1 σ t1s).map fun e => t1Val e.1 e.2).foldr (· ||| ·) 0 := by
      simp only [unionMasks, hm2_eq, relabelM3, relabelM2, List.map_cons, List.map_nil,
        List.foldr_cons, List.foldr_nil, Nat.or_zero, hσ0, hσ1, hσ2, m3Val_zero.1]
      exact or_reassoc4 _ _ _ _
    rw [hcomm]; exact hok

private theorem caseB_m3_zero
    (t1s : List Edge12) (m2s : List (Edge12 × Edge12))
    (ht1 : t1s.Pairwise fun e1 e2 => e1.1 ≠ e2.1)
    (hm2 : ∀ pr ∈ m2s, pr.1.1 ≠ pr.2.1 ∧ pr.1.2 ≠ pr.2.2)
    (hdisj22 : m2s.Pairwise fun a b => m2Edges a &&& m2Edges b = 0)
    (hbud0 : t1s.length + 2 * m2s.length ≤ 8)
    (hsum4 : 4 ≤ t1s.length + m2s.length) :
    ∃ i : Fin 24, killedB i t1s [] m2s = false := by
  have ht1len : t1s.length ≤ 3 := by
    have hnd : (t1s.map Prod.fst).Nodup := by
      rw [List.nodup_iff_pairwise_ne]
      exact List.Pairwise.map Prod.fst (fun _ _ h => h) ht1
    have hsub : (t1s.map Prod.fst).toFinset.card ≤ 3 := (Finset.card_le_univ _).trans (by simp)
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at hsub
    exact hsub
  have hm3 : ∀ t ∈ ([] : List (Fin 4 × Fin 4 × Fin 4)), t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by simp
  obtain ⟨hult, hubit, _⟩ := unionMasks_props (t1s := t1s) hm3 hm2
  have hm3_eq : ([] : List (Fin 4 × Fin 4 × Fin 4)) = [] := rfl
  by_cases hm2_4 : m2s.length = 4
  · have ht1nil : t1s = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst ht1nil
    obtain ⟨p1, p2, p3, p4, hm2_eq⟩ := List.length_eq_four.mp hm2_4
    have hmem : ∀ pr ∈ m2s, m2Val pr.1 pr.2 ∈ m2Lit.map Prod.snd := fun pr hpr => by
      have h := hm2 pr hpr
      exact List.mem_map.mpr ⟨_, (m2Val_props _ _ _ _ h.1 h.2).2.2, rfl⟩
    have hok := check004_sound (hmem p1 (by simp [hm2_eq])) (hmem p2 (by simp [hm2_eq]))
      (hmem p3 (by simp [hm2_eq])) (hmem p4 (by simp [hm2_eq]))
    have heq : unionMasks [] [] m2s =
        m2Val p1.1 p1.2 ||| m2Val p2.1 p2.2 ||| m2Val p3.1 p3.2 ||| m2Val p4.1 p4.2 := by
      simp only [unionMasks, hm2_eq, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
        Nat.zero_or, Nat.or_zero]
      apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or, Bool.or_assoc]
    have hne : unionMasks [] [] m2s ≠ 16777215 := heq ▸ hok
    obtain ⟨i, hi⟩ := exists_zero_bit_of_ne_full hult hne
    exact ⟨i, by rw [← hubit]; exact hi⟩
  · have ht1_pos : 1 ≤ t1s.length := by omega
    have hex_min : (∃ q0, (0, q0) ∈ t1s) ∨ (¬ (∃ q0, (0, q0) ∈ t1s) ∧ ∃ q1, (1, q1) ∈ t1s) ∨
        (¬ (∃ q0, (0, q0) ∈ t1s) ∧ ¬ (∃ q1, (1, q1) ∈ t1s) ∧ ∃ q2, (2, q2) ∈ t1s) := by
      by_cases h0 : ∃ q0, (0, q0) ∈ t1s
      · exact Or.inl h0
      · by_cases h1 : ∃ q1, (1, q1) ∈ t1s
        · exact Or.inr (Or.inl ⟨h0, h1⟩)
        · right; right; refine ⟨h0, h1, ?_⟩
          cases ht1_eq : t1s with
          | nil => simp [ht1_eq] at ht1_pos
          | cons e _ =>
            rcases e with ⟨r, q⟩
            fin_cases r
            · exact (h0 ⟨q, by rw [ht1_eq]; exact List.mem_cons_self ..⟩).elim
            · exact (h1 ⟨q, by rw [ht1_eq]; exact List.mem_cons_self ..⟩).elim
            · exact ⟨q, List.mem_cons_self ..⟩
    have mono_ne' : ∀ {x y z : Nat}, z < 16777216 → (x ||| z) ||| y ≠ 16777215 → x ||| y ≠ 16777215 := by
      intro x y z hz hne heq
      apply hne
      apply Nat.eq_of_testBit_eq; intro k
      have h1 := congrArg (fun n => n.testBit k) heq
      simp only [Nat.testBit_or] at h1 ⊢
      by_cases hk : k < 24
      · have hf : (16777215 : Nat).testBit k = true := full24_testBit ⟨k, hk⟩
        rw [hf] at h1 ⊢
        cases hx : x.testBit k <;> cases hy : y.testBit k <;> simp_all
      · have hpow : (2 : Nat) ^ 24 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        have hz0 : z.testBit k = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hz hpow)
        rw [hz0, Bool.or_false]; exact h1
    have huniq_t1 : ∀ (σ : Fin 24), ∀ e1 ∈ relabelT1 σ t1s, ∀ e2 ∈ relabelT1 σ t1s, e1.1 = e2.1 → e1 = e2 :=
      fun σ => pairwise_fst_unique (List.Pairwise.map _ (fun _ _ h => h) ht1)
    have hdecomp_t1 : ∀ (σ : Fin 24),
        ∃ x0 x1 x2 : Nat,
          x0 ∈ t1Masks0 ∧ x1 ∈ t1Masks1 ∧ x2 ∈ t1Masks2 ∧
          ((0, 0) ∈ relabelT1 σ t1s → x0 = 16515072) ∧
          (¬ (∃ q, (0, q) ∈ relabelT1 σ t1s) → x0 = 0) ∧
          ((1, 0) ∈ relabelT1 σ t1s → x1 = 63) ∧
          (¬ (∃ q, (1, q) ∈ relabelT1 σ t1s) → x1 = 0) ∧
          ((2, 0) ∈ relabelT1 σ t1s → x2 = 4032) ∧
          (¬ (∃ q, (2, q) ∈ relabelT1 σ t1s) → x2 = 0) ∧
          ((relabelT1 σ t1s).map fun e => t1Val e.1 e.2).foldr (· ||| ·) 0 = x0 ||| x1 ||| x2 := by
      intro σ
      let pick (r : Fin 3) : Nat :=
        match (relabelT1 σ t1s).find? (fun e => e.1 == r) with
        | none => 0
        | some e => t1Val e.1 e.2
      have hpick_eq : ∀ r : Fin 3, ∀ q : Fin 4, (r, q) ∈ relabelT1 σ t1s → pick r = t1Val r q := by
        intro r q hm
        unfold pick
        cases hf : (relabelT1 σ t1s).find? (fun e => e.1 == r) with
        | none =>
          have hne := List.find?_eq_none.mp hf (r, q) hm
          simp at hne
        | some e =>
          have hfs := List.find?_some hf
          have he := huniq_t1 σ e (List.mem_of_find?_eq_some hf) (r, q) hm (beq_iff_eq.mp hfs)
          rw [he]
      have hpick_none : ∀ r : Fin 3, ¬ (∃ q, (r, q) ∈ relabelT1 σ t1s) → pick r = 0 := by
        intro r hno
        unfold pick
        cases hf : (relabelT1 σ t1s).find? (fun e => e.1 == r) with
        | none => rfl
        | some e =>
          have hem := List.mem_of_find?_eq_some hf
          have hfs := List.find?_some hf
          have her : e.1 = r := beq_iff_eq.mp hfs
          exact (hno ⟨e.2, by rcases e with ⟨r', q'⟩; simp at her; subst her; exact hem⟩).elim
      have h4032 : t1Val 2 0 = 4032 := t1Val_2_0_eq
      refine ⟨pick 0, pick 1, pick 2, ?_, ?_, ?_,
        fun h => (hpick_eq 0 0 h).trans t1Val_row_mem.2.2.2.1, hpick_none 0,
        fun h => (hpick_eq 1 0 h).trans t1Val_row_mem.2.2.2.2, hpick_none 1,
        fun h => (hpick_eq 2 0 h).trans h4032, hpick_none 2, ?_⟩
      · unfold pick; cases hf : (relabelT1 σ t1s).find? (fun e => e.1 == 0) with
        | none => decide
        | some e => have hfs := List.find?_some hf; dsimp only; rw [beq_iff_eq.mp hfs]; exact t1Val_row_mem.1 e.2
      · unfold pick; cases hf : (relabelT1 σ t1s).find? (fun e => e.1 == 1) with
        | none => decide
        | some e => have hfs := List.find?_some hf; dsimp only; rw [beq_iff_eq.mp hfs]; exact t1Val_row_mem.2.1 e.2
      · unfold pick; cases hf : (relabelT1 σ t1s).find? (fun e => e.1 == 2) with
        | none => decide
        | some e => have hfs := List.find?_some hf; dsimp only; rw [beq_iff_eq.mp hfs]; exact t1Val_row_mem.2.2.1 e.2
      · apply Nat.eq_of_testBit_eq; intro k
        rw [foldr_or_testBit, Nat.testBit_or, Nat.testBit_or]
        have hpb : ∀ r : Fin 3, (pick r).testBit k =
            (relabelT1 σ t1s).any (fun e => e.1 == r && (t1Val e.1 e.2).testBit k) := by
          intro r; unfold pick
          cases hf : (relabelT1 σ t1s).find? (fun e => e.1 == r) with
          | none =>
            simp only [Nat.zero_testBit, Bool.false_eq, List.any_eq_false]
            intro e he; simp [List.find?_eq_none.mp hf e he]
          | some e =>
            have hem := List.mem_of_find?_eq_some hf
            have hfs := List.find?_some hf
            have her : e.1 = r := beq_iff_eq.mp hfs
            apply Bool.eq_iff_iff.mpr
            simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
            constructor
            · intro hk'; exact ⟨e, hem, her, hk'⟩
            · rintro ⟨e', he', hr', hk'⟩
              rw [huniq_t1 σ e hem e' he' (her.trans hr'.symm)]; exact hk'
        rw [hpb 0, hpb 1, hpb 2]
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_map, Function.comp_def, Bool.or_eq_true, List.any_eq_true,
          Bool.and_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨⟨r, q⟩, he, hk'⟩
          fin_cases r
          · exact Or.inl (Or.inl ⟨(0, q), he, rfl, hk'⟩)
          · exact Or.inl (Or.inr ⟨(1, q), he, rfl, hk'⟩)
          · exact Or.inr ⟨(2, q), he, rfl, hk'⟩
        · rintro ((⟨e, he, _, hk'⟩ | ⟨e, he, _, hk'⟩) | ⟨e, he, _, hk'⟩) <;> exact ⟨e, he, hk'⟩
    have hchoose_σ : ∃ σ : Fin 24,
        (∃ t ∈ (t1Masks1.flatMap fun b => t1Masks2.map fun c => 16515072 ||| b ||| c) ++
               (t1Masks2.map fun c => 63 ||| c),
          ∃ z < 16777216, ((relabelT1 σ t1s).map fun e => t1Val e.1 e.2).foldr (· ||| ·) 0 ||| z = t) ∧
        (t1s.length ≤ 2 → ∃ t ∈ t2sLit, ∃ z < 16777216,
          ((relabelT1 σ t1s).map fun e => t1Val e.1 e.2).foldr (· ||| ·) 0 ||| z = t) := by
      rcases hex_min with ⟨q0, hq0⟩ | ⟨hno0, q1, hq1⟩ | ⟨hno0, hno1, q2, hq2⟩
      · obtain ⟨σ, hσ⟩ := perm24_exists_of_q q0
        refine ⟨σ, ?_, ?_⟩
        · obtain ⟨x0, x1, x2, _, hx1, hx2, hx0eq, _, _, _, _, _, hteq⟩ := hdecomp_t1 σ
          have h0m : (0, 0) ∈ relabelT1 σ t1s := List.mem_map.mpr ⟨(0, q0), hq0, by simp [hσ]⟩
          rw [hx0eq h0m] at hteq
          refine ⟨16515072 ||| x1 ||| x2, List.mem_append_left _
            (List.mem_flatMap.mpr ⟨x1, hx1, List.mem_map.mpr ⟨x2, hx2, rfl⟩⟩), 0, by omega, by rw [hteq]; simp⟩
        · intro hle2
          obtain ⟨x0, x1, x2, _, hx1, hx2, hx0eq, _, _, hno1', _, hno2', hteq⟩ := hdecomp_t1 σ
          have h0m : (0, 0) ∈ relabelT1 σ t1s := List.mem_map.mpr ⟨(0, q0), hq0, by simp [hσ]⟩
          rw [hx0eq h0m] at hteq
          by_cases h1e : ∃ q, (1, q) ∈ relabelT1 σ t1s
          · have h2no : ¬ ∃ q, (2, q) ∈ relabelT1 σ t1s := by
              rintro ⟨q2', hq2'⟩
              obtain ⟨q1', hq1'⟩ := h1e
              have hnd : ((relabelT1 σ t1s).map Prod.fst).Nodup := by
                rw [List.nodup_iff_pairwise_ne]
                exact List.Pairwise.map Prod.fst (fun _ _ h => h)
                  (List.Pairwise.map _ (fun _ _ h => h) ht1)
              have h3 : ({0, 1, 2} : Finset (Fin 3)) ⊆ ((relabelT1 σ t1s).map Prod.fst).toFinset := by
                intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
                rw [List.mem_toFinset, List.mem_map]
                rcases hr with rfl | rfl | rfl
                · exact ⟨(0, 0), h0m, rfl⟩
                · exact ⟨(1, q1'), hq1', rfl⟩
                · exact ⟨(2, q2'), hq2', rfl⟩
              have hc := Finset.card_le_card h3
              rw [List.toFinset_card_of_nodup hnd, List.length_map] at hc
              simp [relabelT1] at hc; omega
            rw [hno2' h2no] at hteq
            exact ⟨16515072 ||| x1, List.mem_append_left _ (List.mem_append_left _
              (List.mem_map.mpr ⟨x1, hx1, rfl⟩)), 0, by omega, by rw [hteq]; simp⟩
          · rw [hno1' h1e] at hteq
            exact ⟨16515072 ||| x2, List.mem_append_left _ (List.mem_append_right _
              (List.mem_map.mpr ⟨x2, hx2, rfl⟩)), 0, by omega, by rw [hteq]; simp⟩
      · obtain ⟨σ, hσ⟩ := perm24_exists_of_q q1
        obtain ⟨x0, x1, x2, _, _, hx2, _, hno0', hx1eq, _, _, _, hteq⟩ := hdecomp_t1 σ
        have h0no : ¬ ∃ q, (0, q) ∈ relabelT1 σ t1s := by
          rintro ⟨q, hq⟩; obtain ⟨⟨r, q'⟩, hm, he⟩ := List.mem_map.mp hq
          have : r = 0 := congrArg Prod.fst he; subst this; exact hno0 ⟨q', hm⟩
        have h1m : (1, 0) ∈ relabelT1 σ t1s := List.mem_map.mpr ⟨(1, q1), hq1, by simp [hσ]⟩
        rw [hno0' h0no, hx1eq h1m, Nat.zero_or] at hteq
        refine ⟨σ, ⟨63 ||| x2, List.mem_append_right _ (List.mem_map.mpr ⟨x2, hx2, rfl⟩),
          0, by omega, by rw [hteq]; simp⟩, fun _ =>
          ⟨63 ||| x2, List.mem_append_right _ (List.mem_map.mpr ⟨x2, hx2, rfl⟩),
            0, by omega, by rw [hteq]; simp⟩⟩
      · obtain ⟨σ, hσ⟩ := perm24_exists_of_q q2
        obtain ⟨x0, x1, x2, _, _, hx2, _, hno0', _, hno1', hx2eq, _, hteq⟩ := hdecomp_t1 σ
        have h0no : ¬ ∃ q, (0, q) ∈ relabelT1 σ t1s := by
          rintro ⟨q, hq⟩; obtain ⟨⟨r, q'⟩, hm, he⟩ := List.mem_map.mp hq
          have : r = 0 := congrArg Prod.fst he; subst this; exact hno0 ⟨q', hm⟩
        have h1no : ¬ ∃ q, (1, q) ∈ relabelT1 σ t1s := by
          rintro ⟨q, hq⟩; obtain ⟨⟨r, q'⟩, hm, he⟩ := List.mem_map.mp hq
          have : r = 1 := congrArg Prod.fst he; subst this; exact hno1 ⟨q', hm⟩
        have h2m : (2, 0) ∈ relabelT1 σ t1s := List.mem_map.mpr ⟨(2, q2), hq2, by simp [hσ]⟩
        rw [hno0' h0no, hno1' h1no, Nat.zero_or, Nat.zero_or] at hteq
        have hcomm : x2 ||| 63 = 63 ||| x2 := Nat.or_comm _ _
        refine ⟨σ, ⟨63 ||| x2, List.mem_append_right _ (List.mem_map.mpr ⟨x2, hx2, rfl⟩),
          63, by omega, by rw [hteq, hcomm]⟩, fun _ =>
          ⟨63 ||| x2, List.mem_append_right _ (List.mem_map.mpr ⟨x2, hx2, rfl⟩),
            63, by omega, by rw [hteq, hcomm]⟩⟩
    obtain ⟨σ, h302_t, h203_t⟩ := hchoose_σ
    apply finish_relabel_b hm3 hm2 σ
    have hσ := perm24_inj σ
    have hm2_mem : ∀ pr ∈ m2s,
        (m2Edges ((pr.1.1, perm24 σ pr.1.2), (pr.2.1, perm24 σ pr.2.2)),
         m2Val (pr.1.1, perm24 σ pr.1.2) (pr.2.1, perm24 σ pr.2.2)) ∈ m2Lit := by
      intro pr hpr; have hv := hm2 pr hpr
      exact (m2Val_props _ _ _ _ hv.1 (fun e => hv.2 (hσ e))).2.2
    have hm2_pos : ∀ p ∈ m2Lit, p.1 ≠ 0 := m2Lit_pos
    by_cases hm2_3 : m2s.length = 3
    · obtain ⟨t, ht, z, hz, htz⟩ := h203_t (by omega)
      obtain ⟨p1, p2, p3, hm2_eq⟩ := List.length_eq_three.mp hm2_3
      have hp1 := hm2_mem p1 (by simp [hm2_eq])
      have hp2 := hm2_mem p2 (by simp [hm2_eq])
      have hp3 := hm2_mem p3 (by simp [hm2_eq])
      rw [hm2_eq] at hdisj22
      have hpw1 := List.pairwise_cons.mp hdisj22
      have hpw2 := List.pairwise_cons.mp hpw1.2
      have hd12 := m2_m2_disj_relabel σ (hpw1.1 p2 (List.mem_cons_self ..))
      have hd13 := m2_m2_disj_relabel σ (hpw1.1 p3 (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have hd23 := m2_m2_disj_relabel σ (hpw2.1 p3 (List.mem_cons_self ..))
      have hne_of_d : ∀ {u v : Nat × Nat}, u ∈ m2Lit → u.1 &&& v.1 = 0 → u ≠ v := by
        intro u v hu hd heq; subst heq; rw [Nat.and_self] at hd; exact hm2_pos u hu hd
      have hok := check203Aux_sound check203_ok hp1 hp2 hp3 hd12 hd13 hd23
        (hne_of_d hp1 hd12) (hne_of_d hp1 hd13) (hne_of_d hp2 hd23) ht
      have heq_u : unionMasks (relabelT1 σ t1s) (relabelM3 σ []) (relabelM2 σ m2s) =
          ((relabelT1 σ t1s).map fun e => t1Val e.1 e.2).foldr (· ||| ·) 0 |||
          (m2Val (p1.1.1, perm24 σ p1.1.2) (p1.2.1, perm24 σ p1.2.2) |||
           m2Val (p2.1.1, perm24 σ p2.1.2) (p2.2.1, perm24 σ p2.2.2) |||
           m2Val (p3.1.1, perm24 σ p3.1.2) (p3.2.1, perm24 σ p3.2.2)) := by
        simp only [unionMasks, hm2_eq, relabelM3, relabelM2, List.map_cons, List.map_nil,
          List.foldr_cons, List.foldr_nil, Nat.or_zero]
        apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_or, Bool.or_assoc]
      rw [heq_u]
      exact mono_ne' hz (by rwa [htz])
    · obtain ⟨t, ht, z, hz, htz⟩ := h302_t
      have hm2_12 : m2s.length = 1 ∨ m2s.length = 2 := by omega
      rcases hm2_12 with hm2_1 | hm2_2
      · obtain ⟨p1, hm2_eq⟩ := List.length_eq_one_iff.mp hm2_1
        have hp1 := hm2_mem p1 (by simp [hm2_eq])
        have h0m : (0, 0) ∈ (0, 0) :: m2Lit := List.mem_cons_self ..
        have h1m : _ ∈ (0, 0) :: m2Lit := List.mem_cons_of_mem _ hp1
        have hne01 : (0, 0) ≠ (m2Edges ((p1.1.1, perm24 σ p1.1.2), (p1.2.1, perm24 σ p1.2.2)),
            m2Val (p1.1.1, perm24 σ p1.1.2) (p1.2.1, perm24 σ p1.2.2)) := fun h =>
          hm2_pos _ hp1 (congrArg Prod.fst h).symm
        have hok := check302Aux_sound check302_ok h0m h1m (by simp) hne01 ht
        have heq_u : unionMasks (relabelT1 σ t1s) (relabelM3 σ []) (relabelM2 σ m2s) =
            ((relabelT1 σ t1s).map fun e => t1Val e.1 e.2).foldr (· ||| ·) 0 |||
            (0 ||| m2Val (p1.1.1, perm24 σ p1.1.2) (p1.2.1, perm24 σ p1.2.2)) := by
          simp [unionMasks, hm2_eq, relabelM3, relabelM2]
        rw [heq_u]
        exact mono_ne' hz (by rwa [htz])
      · obtain ⟨p1, p2, hm2_eq⟩ := List.length_eq_two.mp hm2_2
        have hp1 := hm2_mem p1 (by simp [hm2_eq])
        have hp2 := hm2_mem p2 (by simp [hm2_eq])
        rw [hm2_eq] at hdisj22
        have hd12 := m2_m2_disj_relabel σ ((List.pairwise_cons.mp hdisj22).1 p2 (List.mem_cons_self ..))
        have hne12 : (m2Edges ((p1.1.1, perm24 σ p1.1.2), (p1.2.1, perm24 σ p1.2.2)),
            m2Val (p1.1.1, perm24 σ p1.1.2) (p1.2.1, perm24 σ p1.2.2)) ≠
            (m2Edges ((p2.1.1, perm24 σ p2.1.2), (p2.2.1, perm24 σ p2.2.2)),
            m2Val (p2.1.1, perm24 σ p2.1.2) (p2.2.1, perm24 σ p2.2.2)) := by
          intro h; have he := congrArg Prod.fst h; dsimp only at he; rw [← he, Nat.and_self] at hd12
          exact hm2_pos _ hp1 hd12
        have hok := check302Aux_sound check302_ok (List.mem_cons_of_mem _ hp1)
          (List.mem_cons_of_mem _ hp2) hd12 hne12 ht
        have heq_u : unionMasks (relabelT1 σ t1s) (relabelM3 σ []) (relabelM2 σ m2s) =
            ((relabelT1 σ t1s).map fun e => t1Val e.1 e.2).foldr (· ||| ·) 0 |||
            (m2Val (p1.1.1, perm24 σ p1.1.2) (p1.2.1, perm24 σ p1.2.2) |||
             m2Val (p2.1.1, perm24 σ p2.1.2) (p2.2.1, perm24 σ p2.2.2)) := by
          simp [unionMasks, hm2_eq, relabelM3, relabelM2]
        rw [heq_u]
        exact mono_ne' hz (by rwa [htz])

private theorem caseB_exists_perm
    (t1s : List Edge12) (m3s : List (Fin 4 × Fin 4 × Fin 4)) (m2s : List (Edge12 × Edge12))
    (ht1 : t1s.Pairwise fun e1 e2 => e1.1 ≠ e2.1)
    (hm3 : ∀ t ∈ m3s, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    (hm2 : ∀ pr ∈ m2s, pr.1.1 ≠ pr.2.1 ∧ pr.1.2 ≠ pr.2.2)
    (hdisj33 : m3s.Pairwise fun a b => m3Edges a &&& m3Edges b = 0)
    (hdisj32 : ∀ a ∈ m3s, ∀ b ∈ m2s, m3Edges a &&& m2Edges b = 0)
    (hdisj22 : m2s.Pairwise fun a b => m2Edges a &&& m2Edges b = 0)
    (hbud : t1s.length + 3 * m3s.length + 2 * m2s.length ≤ 8) :
    ∃ i : Fin 24, killedB i t1s m3s m2s = false := by
  obtain ⟨hult, hubit, hupop⟩ := unionMasks_props (t1s := t1s) hm3 hm2
  by_cases hlt24 : 6 * t1s.length + 12 * m3s.length + 6 * m2s.length < 24
  · obtain ⟨i, hi⟩ := exists_zero_bit_of_ne_full hult (ne_full_of_pop24_lt (by omega))
    exact ⟨i, by rw [← hubit]; exact hi⟩
  have hm3len : m3s.length ≤ 2 := by omega
  cases hm3_eq : m3s with
  | nil =>
    have hsum4 : 4 ≤ t1s.length + m2s.length := by rw [hm3_eq] at hlt24; simp at hlt24; omega
    have hbud0 : t1s.length + 2 * m2s.length ≤ 8 := by rw [hm3_eq] at hbud; simp at hbud; omega
    exact caseB_m3_zero t1s m2s ht1 hm2 hdisj22 hbud0 hsum4
  | cons a rest3 =>
    cases hrest3 : rest3 with
    | nil =>
      rw [hm3_eq, hrest3] at hm3 hdisj32 hbud
      exact caseB_m3_one t1s a m2s ht1 hm3 hm2 hdisj32 hdisj22 hbud
    | cons b rest3' =>
      have hnil3 : rest3' = [] := by
        rw [hm3_eq, hrest3] at hm3len; simp only [List.length_cons] at hm3len
        exact List.eq_nil_of_length_eq_zero (by omega)
      subst hnil3
      rw [hm3_eq, hrest3] at hm3 hdisj33 hdisj32 hbud
      exact caseB_m3_two t1s a b m2s ht1 hm3 hm2 hdisj33 hdisj32 hbud

/- Section 4: Universal `addMissing` (absorbs ≤ 3 missing pentad points into ≥ 12 free slots) -/

private theorem pick_diag (F : Finset (Fin 6 × Fin 4)) (hF : 7 ≤ F.card) :
    ∃ s1 ∈ F, ∃ s2 ∈ F, s1.1 ≠ s2.1 ∧ s1.2.val < s2.2.val := by
  have hne : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  have hex_q : ∃ b ∈ F, b.2 ≠ a.2 := by
    by_contra h; push Not at h
    have hsub : F ⊆ Finset.univ.image (fun c : Fin 6 => (c, a.2)) := by
      intro x hx; exact Finset.mem_image.mpr ⟨x.1, Finset.mem_univ _, Prod.ext rfl (h x hx).symm⟩
    have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
    simp at hc; omega
  obtain ⟨b, hb, hbq⟩ := hex_q
  have order_pair : ∀ u ∈ F, ∀ v ∈ F, u.1 ≠ v.1 → u.2 ≠ v.2 →
      ∃ s1 ∈ F, ∃ s2 ∈ F, s1.1 ≠ s2.1 ∧ s1.2.val < s2.2.val := by
    intro u hu v hv h1 h2
    rcases Nat.lt_or_gt_of_ne (fun h => h2 (Fin.ext h)) with hlt | hgt
    · exact ⟨u, hu, v, hv, h1, hlt⟩
    · exact ⟨v, hv, u, hu, h1.symm, hgt⟩
  by_cases hba : b.1 ≠ a.1
  · exact order_pair b hb a ha hba hbq
  · push Not at hba
    have hex_c : ∃ d ∈ F, d.1 ≠ a.1 := by
      by_contra h; push Not at h
      have hsub : F ⊆ Finset.univ.image (fun q : Fin 4 => (a.1, q)) := by
        intro x hx; exact Finset.mem_image.mpr ⟨x.2, Finset.mem_univ _, Prod.ext (h x hx).symm rfl⟩
      have hc := (Finset.card_le_card hsub).trans Finset.card_image_le
      simp at hc; omega
    obtain ⟨d, hd, hdc⟩ := hex_c
    by_cases hda : d.2 ≠ a.2
    · exact order_pair d hd a ha hdc hda
    · push Not at hda
      exact order_pair d hd b hb (hba.symm ▸ hdc) (hda.symm ▸ hbq.symm)

private theorem p_and_q_disj :
    ∀ p1 p2 : Fin 5, ∀ q1 q2 : Fin 4,
      p1 ≠ p2 → q1 ≠ q2 →
      ((1 <<< (7 + p1.val)) ||| (1 <<< (3 + q1.val))) &&&
      ((1 <<< (7 + p2.val)) ||| (1 <<< (3 + q2.val))) = 0 := by
  decide +kernel

private theorem p_q_eq_iff :
    ∀ p1 p2 : Fin 5, ∀ q1 q2 : Fin 4,
      ((1 <<< (7 + p1.val)) ||| (1 <<< (3 + q1.val))) =
      ((1 <<< (7 + p2.val)) ||| (1 <<< (3 + q2.val))) → p1 = p2 ∧ q1 = q2 := by
  decide +kernel

private theorem p_list_eq :
    ([128, 256, 512, 1024, 2048] : List Nat) = (List.finRange 5).map (fun p : Fin 5 => 1 <<< (7 + p.val)) := by
  decide +kernel

private theorem mem_coverPairs_pq :
    ∀ p : Fin 5, ∀ q1 q2 : Fin 4, q1.val < q2.val →
      ((1 <<< (7 + p.val)) ||| (1 <<< (3 + q1.val)),
       (1 <<< (7 + p.val)) ||| (1 <<< (3 + q2.val))) ∈
      E19OnePentadCore.coverPairs (1 <<< (7 + p.val)) := by
  decide +kernel

private theorem absorb_missing (ps : List (Fin 5)) (hnd : ps.Nodup)
    (F : Finset (Fin 6 × Fin 4)) (hcard : 2 * ps.length + 5 ≤ F.card) :
    ∃ extra : List (Nat × Fin 6),
      (∀ xc ∈ extra, ∃ p ∈ ps, ∃ q : Fin 4,
        xc.1 = (1 <<< (7 + p.val)) ||| (1 <<< (3 + q.val)) ∧ (xc.2, q) ∈ F) ∧
      (∀ p ∈ ps, ∃ q1 q2 : Fin 4, ∃ c1 c2 : Fin 6, q1.val < q2.val ∧
        ((1 <<< (7 + p.val)) ||| (1 <<< (3 + q1.val)), c1) ∈ extra ∧
        ((1 <<< (7 + p.val)) ||| (1 <<< (3 + q2.val)), c2) ∈ extra) ∧
      (∀ x1 c1 x2 c2, (x1, c1) ∈ extra → (x2, c2) ∈ extra →
        x1 ≠ x2 → x1 &&& x2 ≠ 0 → c1 ≠ c2) ∧
      (∀ x c1 c2, (x, c1) ∈ extra → (x, c2) ∈ extra → c1 = c2) := by
  induction ps generalizing F with
  | nil => exact ⟨[], by simp, by simp, by simp, by simp⟩
  | cons p rest ih =>
    obtain ⟨hp_not, hnd_rest⟩ := List.nodup_cons.mp hnd
    have h7 : 7 ≤ F.card := by simp at hcard; omega
    obtain ⟨s1, hs1, s2, hs2, hne_c, hlt_q⟩ := pick_diag F h7
    have hs12 : s1 ≠ s2 := fun h => hne_c (congrArg Prod.fst h)
    let F' := (F.erase s1).erase s2
    have hcard' : 2 * rest.length + 5 ≤ F'.card := by
      have hs2' : s2 ∈ F.erase s1 := Finset.mem_erase.mpr ⟨hs12.symm, hs2⟩
      have hc1 : (F.erase s1).card = F.card - 1 := Finset.card_erase_of_mem hs1
      have hc2 : F'.card = (F.erase s1).card - 1 := Finset.card_erase_of_mem hs2'
      simp at hcard; omega
    obtain ⟨extra', hex_mem, hex_cov, hex_disj, hex_uniq⟩ := ih hnd_rest F' hcard'
    let x1 : Nat := (1 <<< (7 + p.val)) ||| (1 <<< (3 + s1.2.val))
    let x2 : Nat := (1 <<< (7 + p.val)) ||| (1 <<< (3 + s2.2.val))
    have hx12 : x1 ≠ x2 := fun h => by
      have := (p_q_eq_iff p p s1.2 s2.2 h).2; omega
    have hF'sub : F' ⊆ F := Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    refine ⟨(x1, s1.1) :: (x2, s2.1) :: extra', ?_, ?_, ?_, ?_⟩
    · intro xc hxc
      rcases List.mem_cons.mp hxc with rfl | hxc
      · exact ⟨p, List.mem_cons_self .., s1.2, rfl, hs1⟩
      · rcases List.mem_cons.mp hxc with rfl | hxc
        · exact ⟨p, List.mem_cons_self .., s2.2, rfl, hs2⟩
        · obtain ⟨p', hp', q', hxq, hcq⟩ := hex_mem xc hxc
          exact ⟨p', List.mem_cons_of_mem _ hp', q', hxq, hF'sub hcq⟩
    · intro p' hp'
      rcases List.mem_cons.mp hp' with rfl | hp'
      · exact ⟨s1.2, s2.2, s1.1, s2.1, hlt_q, List.mem_cons_self ..,
          List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
      · obtain ⟨q1, q2, c1, c2, hlt, hm1, hm2⟩ := hex_cov p' hp'
        exact ⟨q1, q2, c1, c2, hlt, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm1),
          List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2)⟩
    · have hnew_old : ∀ (s : Fin 6 × Fin 4), s ∉ F' →
          ∀ y c, (y, c) ∈ extra' →
          ((1 <<< (7 + p.val)) ||| (1 <<< (3 + s.2.val))) &&& y ≠ 0 → s.1 ≠ c := by
        intro s hsnot y c hy hand hceq
        obtain ⟨p', hp', q', hyq, hcq⟩ := hex_mem (y, c) hy
        dsimp only at hyq hcq
        have hpp' : p ≠ p' := fun h => hp_not (h ▸ hp')
        have hqq' : s.2 ≠ q' := by
          intro hq
          apply hsnot
          have : s = (c, q') := Prod.ext hceq hq
          rwa [this]
        rw [hyq, p_and_q_disj p p' s.2 q' hpp' hqq'] at hand
        exact hand rfl
      have hs1_not : s1 ∉ F' := fun h => (Finset.mem_erase.mp (Finset.erase_subset _ _ h)).1 rfl
      have hs2_not : s2 ∉ F' := fun h => (Finset.mem_erase.mp h).1 rfl
      intro a ca b cb ha hb hab hand
      rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
      · cases ha; cases hb; exact (hab rfl).elim
      · cases ha
        rcases List.mem_cons.mp hb with hb | hb
        · cases hb; exact hne_c
        · exact hnew_old s1 hs1_not b cb hb hand
      · cases hb
        rcases List.mem_cons.mp ha with ha | ha
        · cases ha; exact hne_c.symm
        · rw [Nat.and_comm] at hand; exact (hnew_old s1 hs1_not a ca ha hand).symm
      · rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
        · cases ha; cases hb; exact (hab rfl).elim
        · cases ha; exact hnew_old s2 hs2_not b cb hb hand
        · cases hb; rw [Nat.and_comm] at hand; exact (hnew_old s2 hs2_not a ca ha hand).symm
        · exact hex_disj a ca b cb ha hb hab hand
    · have hnot_mem : ∀ q : Fin 4, ∀ c, ((1 <<< (7 + p.val)) ||| (1 <<< (3 + q.val)), c) ∉ extra' := by
        intro q c hm
        obtain ⟨p', hp', q', heq, _⟩ := hex_mem _ hm
        exact hp_not ((p_q_eq_iff p p' q q' heq).1 ▸ hp')
      intro x c1 c2 h1 h2
      rcases List.mem_cons.mp h1 with h1 | h1 <;> rcases List.mem_cons.mp h2 with h2 | h2
      · cases h1; cases h2; rfl
      · cases h1
        rcases List.mem_cons.mp h2 with h2 | h2
        · exact (hx12 (congrArg Prod.fst h2)).elim
        · exact (hnot_mem s1.2 c2 h2).elim
      · cases h2
        rcases List.mem_cons.mp h1 with h1 | h1
        · exact (hx12 (congrArg Prod.fst h1)).elim
        · exact (hnot_mem s1.2 c1 h1).elim
      · rcases List.mem_cons.mp h1 with h1 | h1 <;> rcases List.mem_cons.mp h2 with h2 | h2
        · cases h1; cases h2; rfl
        · cases h1; exact (hnot_mem s2.2 c2 h2).elim
        · cases h2; exact (hnot_mem s2.2 c1 h1).elim
        · exact hex_uniq x c1 c2 h1 h2

private theorem paint_of_base {tail base : List Nat} (c0 : Nat → Fin 6)
    (hnot0 : ∀ b ∈ base, b ≠ 3968 ∧ b ≠ 120)
    (hproper : ∀ a ∈ base, ∀ b ∈ base, a ≠ b → a &&& b ≠ 0 → c0 a ≠ c0 b)
    (hreq : ∀ a ∈ E19OnePentadCore.required (120 :: tail), a = 3968 ∨ a = 120 ∨ a ∈ base)
    (hnoP : ∀ p ∈ E19OnePentadCore.missing (120 :: tail), ∀ b ∈ base, p &&& b = 0)
    (hmiss3 : (E19OnePentadCore.missing (120 :: tail)).length ≤ 3)
    (hslots : 12 ≤ (Finset.univ.filter fun cq : Fin 6 × Fin 4 =>
      ∀ b ∈ base, c0 b = cq.1 → b &&& (1 <<< (3 + cq.2.val)) = 0).card) :
    E19OnePentadCore.PaintCertificate (120 :: tail) := by
  let ps : List (Fin 5) :=
    (List.finRange 5).filter fun p => (1 <<< (7 + p.val)) &&& E19OnePentadCore.masksUnion (120 :: tail) == 0
  have hmiss_eq : E19OnePentadCore.missing (120 :: tail) = ps.map (fun p : Fin 5 => 1 <<< (7 + p.val)) := by
    simp only [E19OnePentadCore.missing, p_list_eq, ps, List.filter_map]
    rfl
  have hps_nd : ps.Nodup := (List.nodup_finRange 5).filter _
  have hps_len : ps.length ≤ 3 := by rw [hmiss_eq, List.length_map] at hmiss3; exact hmiss3
  let F0 : Finset (Fin 6 × Fin 4) := Finset.univ.filter fun cq =>
    ∀ b ∈ base, c0 b = cq.1 → b &&& (1 <<< (3 + cq.2.val)) = 0
  have hF0_ge : 2 * ps.length + 5 ≤ F0.card := by
    have h12 : 12 ≤ F0.card := hslots
    omega
  obtain ⟨extra, hex_mem, hex_cov, hex_disj, hex_uniq⟩ :=
    absorb_missing ps hps_nd F0 hF0_ge
  let all := 3968 :: 120 :: (base ++ extra.map Prod.fst)
  have hex_not0 : ∀ x ∈ extra.map Prod.fst, x ≠ 3968 ∧ x ≠ 120 := by
    intro x hx
    obtain ⟨⟨x', c'⟩, hm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨p, _, q, hxq, _⟩ := hex_mem (x', c') hm
    dsimp only at hxq
    have hne : ∀ (p : Fin 5) (q : Fin 4),
        ((1 <<< (7 + p.val)) ||| (1 <<< (3 + q.val))) ≠ 3968 ∧
        ((1 <<< (7 + p.val)) ||| (1 <<< (3 + q.val))) ≠ 120 := by decide +kernel
    rw [hxq]; exact hne p q
  have hex_not_base : ∀ x ∈ extra.map Prod.fst, x ∉ base := by
    intro x hx hxb
    obtain ⟨⟨x', c'⟩, hm, rfl⟩ := List.mem_map.mp hx
    obtain ⟨p, hp, q, hxq, _⟩ := hex_mem (x', c') hm
    dsimp only at hxq
    have hpm : (1 <<< (7 + p.val)) ∈ E19OnePentadCore.missing (120 :: tail) := by
      rw [hmiss_eq]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have h0 := hnoP _ hpm x' hxb
    rw [hxq] at h0
    have hpos : ∀ (p : Fin 5) (q : Fin 4),
        (1 <<< (7 + p.val)) &&& ((1 <<< (7 + p.val)) ||| (1 <<< (3 + q.val))) ≠ 0 := by decide +kernel
    exact hpos p q h0
  have hfind_ex : ∀ x c, (x, c) ∈ extra →
      ∃ xc, extra.find? (fun y => y.1 == x) = some xc ∧ xc.2 = c := by
    intro x c hxc
    cases hf : extra.find? (fun y => y.1 == x) with
    | none =>
      have := List.find?_eq_none.mp hf (x, c) hxc
      simp at this
    | some xc =>
      have hxm : xc ∈ extra := List.mem_of_find?_eq_some hf
      have hfs := List.find?_some hf
      have hx1 : xc.1 = x := beq_iff_eq.mp hfs
      exact ⟨xc, rfl, hex_uniq x xc.2 c (by rcases xc with ⟨a, b⟩; simp at hx1; subst hx1; exact hxm) hxc⟩
  refine ⟨[all], ?_, ?_, ?_⟩
  · -- Packed [all]
    let colorOf (x : Nat) : Fin 7 :=
      if x = 3968 ∨ x = 120 then 0
      else if x ∈ base then ⟨(c0 x).val + 1, by omega⟩
      else match extra.find? (fun xc => xc.1 == x) with
        | some xc => ⟨xc.2.val + 1, by omega⟩
        | none => 0
    have hc_base : ∀ b ∈ base, colorOf b = ⟨(c0 b).val + 1, by omega⟩ := by
      intro b hb; have hn := hnot0 b hb
      simp [colorOf, hn.1, hn.2, hb]
    have hc_ex : ∀ x c, (x, c) ∈ extra → colorOf x = ⟨c.val + 1, by omega⟩ := by
      intro x c hxc
      have hxm : x ∈ extra.map Prod.fst := List.mem_map.mpr ⟨(x, c), hxc, rfl⟩
      have hn := hex_not0 x hxm
      have hnb := hex_not_base x hxm
      obtain ⟨xc, hfx, hxc2⟩ := hfind_ex x c hxc
      simp [colorOf, hn.1, hn.2, hnb, hfx, hxc2]
    refine ⟨colorOf, ?_⟩
    intro a ha b hb hab hand
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, all, List.mem_cons, List.mem_append] at ha hb
    have hbe : ∀ u ∈ base, ∀ v c, (v, c) ∈ extra → u &&& v ≠ 0 → colorOf u ≠ colorOf v := by
      intro u hu v c hvc huv heq
      rw [hc_base u hu, hc_ex v c hvc] at heq
      have hceq : c0 u = c := Fin.ext (by have hv := congrArg Fin.val heq; dsimp only at hv; omega)
      obtain ⟨p, hp, q, hvq, hcq⟩ := hex_mem (v, c) hvc
      dsimp only at hvq hcq
      have hpm : (1 <<< (7 + p.val)) ∈ E19OnePentadCore.missing (120 :: tail) := by
        rw [hmiss_eq]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
      have hup : u &&& (1 <<< (7 + p.val)) = 0 := by rw [Nat.and_comm]; exact hnoP _ hpm u hu
      have huq : u &&& (1 <<< (3 + q.val)) = 0 := (Finset.mem_filter.mp hcq).2 u hu hceq
      apply huv
      rw [hvq, Nat.and_comm]
      exact and_or_eq_zero_of_pair (by rw [Nat.and_comm]; exact hup) (by rw [Nat.and_comm]; exact huq)
    rcases ha with rfl | rfl | ha | ha <;> rcases hb with rfl | rfl | hb | hb
    · exact (hab rfl).elim
    · exact (hand (by decide)).elim
    · rw [hc_base b hb]; simp [colorOf]
    · obtain ⟨⟨b', cb⟩, hbm, rfl⟩ := List.mem_map.mp hb
      rw [hc_ex b' cb hbm]; simp [colorOf]
    · exact (hand (by decide)).elim
    · exact (hab rfl).elim
    · rw [hc_base b hb]; simp [colorOf]
    · obtain ⟨⟨b', cb⟩, hbm, rfl⟩ := List.mem_map.mp hb
      rw [hc_ex b' cb hbm]; simp [colorOf]
    · rw [hc_base a ha]; simp [colorOf]
    · rw [hc_base a ha]; simp [colorOf]
    · rw [hc_base a ha, hc_base b hb]
      intro h; exact hproper a ha b hb hab hand (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
    · obtain ⟨⟨b', cb⟩, hbm, rfl⟩ := List.mem_map.mp hb
      exact hbe a ha b' cb hbm hand
    · obtain ⟨⟨a', ca⟩, ham, rfl⟩ := List.mem_map.mp ha
      rw [hc_ex a' ca ham]; simp [colorOf]
    · obtain ⟨⟨a', ca⟩, ham, rfl⟩ := List.mem_map.mp ha
      rw [hc_ex a' ca ham]; simp [colorOf]
    · obtain ⟨⟨a', ca⟩, ham, rfl⟩ := List.mem_map.mp ha
      rw [Nat.and_comm] at hand
      exact (hbe b hb a' ca ham hand).symm
    · obtain ⟨⟨a', ca⟩, ham, rfl⟩ := List.mem_map.mp ha
      obtain ⟨⟨b', cb⟩, hbm, rfl⟩ := List.mem_map.mp hb
      rw [hc_ex a' ca ham, hc_ex b' cb hbm]
      intro h; exact hex_disj a' ca b' cb ham hbm hab hand (Fin.ext (by have hv := congrArg Fin.val h; dsimp only at hv; omega))
  · intro a ha
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, all, List.mem_cons, List.mem_append]
    rcases hreq a ha with rfl | rfl | hb
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl hb))
  · intro p hp
    rw [hmiss_eq, List.mem_map] at hp
    obtain ⟨pf, hpf, rfl⟩ := hp
    obtain ⟨q1, q2, c1, c2, hlt, hm1, hm2⟩ := hex_cov pf hpf
    refine ⟨((1 <<< (7 + pf.val)) ||| (1 <<< (3 + q1.val)),
             (1 <<< (7 + pf.val)) ||| (1 <<< (3 + q2.val))),
      mem_coverPairs_pq pf q1 q2 hlt, ?_, ?_⟩
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, all, List.mem_cons,
        List.mem_append, List.mem_map]
      exact Or.inr (Or.inr (Or.inr ⟨_, hm1, rfl⟩))
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, all, List.mem_cons,
        List.mem_append, List.mem_map]
      exact Or.inr (Or.inr (Or.inr ⟨_, hm2, rfl⟩))

/- Section 5: Bitmask classification of triples, `pairs7`, `missing ≤ 3`, and `FreeSlots ≥ 12` -/

private def mkR (r : Fin 3) : Nat := 7 ^^^ (1 <<< r.val)
private def mkRQ (r : Fin 3) (q : Fin 4) : Nat := (1 <<< r.val) ||| (1 <<< (3 + q.val))
private def mk012 (r : Fin 3) (q : Fin 4) : Nat := mkR r ||| (1 <<< (3 + q.val))
private def mk102 (r : Fin 3) (p : Fin 5) : Nat := mkR r ||| (1 <<< (7 + p.val))
private def mk111 (r : Fin 3) (q : Fin 4) (p : Fin 5) : Nat := mkRQ r q ||| (1 <<< (7 + p.val))

private def isValidTripleForm (b : Nat) : Bool :=
  b == 7 ||
  (List.finRange 3).any (fun r => (List.finRange 4).any fun q => b == mk012 r q) ||
  (List.finRange 3).any (fun r => (List.finRange 5).any fun p => b == mk102 r p) ||
  (List.finRange 3).any (fun r => (List.finRange 4).any fun q => (List.finRange 5).any fun p => b == mk111 r q p)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem validTriple_check :
    (List.range 4096).all (fun b =>
      !(E19OnePentadCore.pop b == 3 && E19OnePentadCore.pop (3968 &&& b) ≤ 1 &&
        E19OnePentadCore.pop (120 &&& b) ≤ 1) || isValidTripleForm b) = true := by
  decide +kernel

private theorem valid_triple_cases {b : Nat} (hb : b < 4096)
    (h3 : E19OnePentadCore.count12 b = 3)
    (hp : E19OnePentadCore.count12 (3968 &&& b) ≤ 1)
    (hq : E19OnePentadCore.count12 (120 &&& b) ≤ 1) :
    b = 7 ∨ (∃ r q, b = mk012 r q) ∨ (∃ r p, b = mk102 r p) ∨ (∃ r q p, b = mk111 r q p) := by
  have h1 : E19OnePentadCore.pop b = 3 := (E19OnePentadCore.pop_eq hb).trans h3
  have h2 : E19OnePentadCore.pop (3968 &&& b) ≤ 1 := by
    rw [E19OnePentadCore.pop_eq (Nat.lt_of_le_of_lt Nat.and_le_right hb)]; exact hp
  have h4 : E19OnePentadCore.pop (120 &&& b) ≤ 1 := by
    rw [E19OnePentadCore.pop_eq (Nat.lt_of_le_of_lt Nat.and_le_right hb)]; exact hq
  have hchk := List.all_eq_true.mp validTriple_check b (List.mem_range.mpr hb)
  have hcond : (E19OnePentadCore.pop b == 3 && decide (E19OnePentadCore.pop (3968 &&& b) ≤ 1) &&
      decide (E19OnePentadCore.pop (120 &&& b) ≤ 1)) = true := by
    simp [h1, h2, h4]
  rw [hcond] at hchk
  simp only [Bool.not_true, Bool.false_or, isValidTripleForm, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true, List.mem_finRange, true_and] at hchk
  rcases hchk with ((h | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private theorem pairs7_cases :
    ∀ e ∈ E19OnePentadCore.pairs7,
      (e &&& 120 = e) ∨ (∃ r : Fin 3, e = mkR r) ∨ (∃ r : Fin 3, ∃ q : Fin 4, e = mkRQ r q) := by
  decide +kernel

private theorem pairs7_lt_128 : ∀ e ∈ E19OnePentadCore.pairs7, e < 128 ∧ e ≠ 3968 ∧ e ≠ 120 := by
  decide +kernel

private theorem p_and_lt128 : ∀ p : Fin 5, ∀ e < 128, (1 <<< (7 + p.val)) &&& e = 0 := by
  intro p e he
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hk : k < 7
  · have : ((1 : Nat) <<< (7 + p.val)).testBit k = false := by
      rw [Nat.testBit_shiftLeft]; simp [show ¬ 7 + p.val ≤ k by omega]
    rw [this]; rfl
  · have hpow : (2 : Nat) ^ 7 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le he hpow)]; simp

private theorem mk012_incompat :
    ∀ r : Fin 3, ∀ q1 q2 : Fin 4, q1 ≠ q2 → 1 < E19OnePentadCore.count12 (mk012 r q1 &&& mk012 r q2) := by
  decide +kernel

private theorem mk102_incompat :
    ∀ r : Fin 3, ∀ p1 p2 : Fin 5, p1 ≠ p2 → 1 < E19OnePentadCore.count12 (mk102 r p1 &&& mk102 r p2) := by
  decide +kernel

private theorem mk012_mk102_incompat :
    ∀ r : Fin 3, ∀ q : Fin 4, ∀ p : Fin 5, 1 < E19OnePentadCore.count12 (mk012 r q &&& mk102 r p) := by
  decide +kernel

private theorem mk7_incompat_r2 :
    (∀ r : Fin 3, ∀ q : Fin 4, 1 < E19OnePentadCore.count12 (7 &&& mk012 r q)) ∧
    (∀ r : Fin 3, ∀ p : Fin 5, 1 < E19OnePentadCore.count12 (7 &&& mk102 r p)) := by
  decide +kernel

private theorem mk111_same_rq_incompat :
    ∀ r : Fin 3, ∀ q : Fin 4, ∀ p1 p2 : Fin 5, p1 ≠ p2 →
      1 < E19OnePentadCore.count12 (mk111 r q p1 &&& mk111 r q p2) := by
  decide +kernel

private theorem mk111_same_p_matching :
    ∀ r1 r2 : Fin 3, ∀ q1 q2 : Fin 4, ∀ p : Fin 5,
      (r1, q1) ≠ (r2, q2) → E19OnePentadCore.count12 (mk111 r1 q1 p &&& mk111 r2 q2 p) ≤ 1 →
      r1 ≠ r2 ∧ q1 ≠ q2 := by
  decide +kernel

private theorem mk102_mk111_same_p :
    ∀ r1 r2 : Fin 3, ∀ q : Fin 4, ∀ p : Fin 5,
      E19OnePentadCore.count12 (mk102 r1 p &&& mk111 r2 q p) ≤ 1 → r1 = r2 := by
  decide +kernel

private theorem mk102_mk102_same_p :
    ∀ r1 r2 : Fin 3, ∀ p : Fin 5, r1 ≠ r2 →
      1 < E19OnePentadCore.count12 (mk102 r1 p &&& mk102 r2 p) := by
  decide +kernel

private theorem mk_distinct_forms :
    (∀ r q, mk012 r q ≠ 7) ∧ (∀ r p, mk102 r p ≠ 7) ∧ (∀ r q p, mk111 r q p ≠ 7) ∧
    (∀ r1 q1 r2 p2, mk012 r1 q1 ≠ mk102 r2 p2) ∧
    (∀ r1 q1 r2 q2 p2, mk012 r1 q1 ≠ mk111 r2 q2 p2) ∧
    (∀ r1 p1 r2 q2 p2, mk102 r1 p1 ≠ mk111 r2 q2 p2) ∧
    (∀ r1 q1 r2 q2, mk012 r1 q1 = mk012 r2 q2 → r1 = r2 ∧ q1 = q2) ∧
    (∀ r1 p1 r2 p2, mk102 r1 p1 = mk102 r2 p2 → r1 = r2 ∧ p1 = p2) ∧
    (∀ r1 q1 p1 r2 q2 p2, mk111 r1 q1 p1 = mk111 r2 q2 p2 → r1 = r2 ∧ q1 = q2 ∧ p1 = p2) := by
  decide +kernel

private theorem mk_not_0 :
    (∀ r q, mk012 r q ≠ 3968 ∧ mk012 r q ≠ 120) ∧
    (∀ r p, mk102 r p ≠ 3968 ∧ mk102 r p ≠ 120) ∧
    (∀ r q p, mk111 r q p ≠ 3968 ∧ mk111 r q p ≠ 120) := by
  decide +kernel

private def qIdxOf (b : Nat) : Fin 4 :=
  if b.testBit 3 then 0 else if b.testBit 4 then 1 else if b.testBit 5 then 2 else 3

private def repEdgeOf (b : Nat) : Edge12 :=
  let q := qIdxOf b
  if b.testBit 0 && b.testBit 1 then (0, q)
  else if b.testBit 0 && b.testBit 2 then (0, q)
  else if b.testBit 1 && b.testBit 2 then (1, q)
  else if b.testBit 0 then (0, q)
  else if b.testBit 1 then (1, q)
  else (2, q)

private theorem q_rep_facts :
    (∀ r q, mk012 r q &&& 120 ≠ 0 ∧ qIdxOf (mk012 r q) = q ∧
      mkRQ (repEdgeOf (mk012 r q)).1 (repEdgeOf (mk012 r q)).2 &&& mk012 r q =
      mkRQ (repEdgeOf (mk012 r q)).1 (repEdgeOf (mk012 r q)).2 ∧
      ∀ q' : Fin 4, mk012 r q &&& (1 <<< (3 + q'.val)) ≠ 0 → q' = q) ∧
    (∀ r q p, mk111 r q p &&& 120 ≠ 0 ∧ qIdxOf (mk111 r q p) = q ∧
      repEdgeOf (mk111 r q p) = (r, q) ∧
      mkRQ r q &&& mk111 r q p = mkRQ r q ∧
      ∀ q' : Fin 4, mk111 r q p &&& (1 <<< (3 + q'.val)) ≠ 0 → q' = q) ∧
    (∀ r q, mkRQ r q &&& 120 ≠ 0 ∧ qIdxOf (mkRQ r q) = q ∧
      repEdgeOf (mkRQ r q) = (r, q) ∧
      mkRQ r q &&& mkRQ r q = mkRQ r q ∧
      ∀ q' : Fin 4, mkRQ r q &&& (1 <<< (3 + q'.val)) ≠ 0 → q' = q) ∧
    (∀ q' : Fin 4, 7 &&& (1 <<< (3 + q'.val)) = 0) ∧
    (∀ r p, ∀ q' : Fin 4, mk102 r p &&& (1 <<< (3 + q'.val)) = 0) ∧
    (∀ r, ∀ q' : Fin 4, mkR r &&& (1 <<< (3 + q'.val)) = 0) ∧
    (∀ r q, E19OnePentadCore.count12 (mkRQ r q) = 2) := by
  decide +kernel

private theorem inter_ge_two_of_sub {e a b : Nat} (he : E19OnePentadCore.count12 e = 2)
    (ha : e &&& a = e) (hb : e &&& b = e) : 2 ≤ E19OnePentadCore.count12 (a &&& b) := by
  have hsub : e.bitIndices ⊆ (a &&& b).bitIndices := by
    intro k hk
    rw [Nat.mem_bitIndices] at hk ⊢
    have h1 := congrArg (fun n => n.testBit k) ha
    have h2 := congrArg (fun n => n.testBit k) hb
    simp only [Nat.testBit_and] at h1 h2 ⊢
    rw [hk] at h1 h2
    have ha1 : a.testBit k = true := by cases h : a.testBit k <;> simp_all
    have hb1 : b.testBit k = true := by cases h : b.testBit k <;> simp_all
    simp [ha1, hb1]
  have hsub_fs : e.bitIndices.toFinset ⊆ (a &&& b).bitIndices.toFinset := by
    intro k hk; rw [List.mem_toFinset] at hk ⊢; exact hsub hk
  have hc := Finset.card_le_card hsub_fs
  rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup, List.toFinset_card_of_nodup Nat.bitIndices_nodup] at hc
  change e.bitIndices.length = 2 at he
  change 2 ≤ (a &&& b).bitIndices.length
  omega

private theorem slots_ge_twelve {tail : List Nat}
    (htri : ∀ b ∈ tail, b = 7 ∨ (∃ r q, b = mk012 r q) ∨ (∃ r p, b = mk102 r p) ∨ (∃ r q p, b = mk111 r q p))
    (hlin : ∀ a ∈ tail, ∀ b ∈ tail, a ≠ b → E19OnePentadCore.count12 (a &&& b) ≤ 1)
    (c0 : Nat → Fin 6) :
    let base := tail ++ E19OnePentadCore.pairs7.filter fun e => (120 :: tail).all fun a => e &&& a != e
    12 ≤ (Finset.univ.filter fun cq : Fin 6 × Fin 4 =>
      ∀ b ∈ base, c0 b = cq.1 → b &&& (1 <<< (3 + cq.2.val)) = 0).card := by
  intro base
  let F0 : Finset (Fin 6 × Fin 4) := Finset.univ.filter fun cq =>
    ∀ b ∈ base, c0 b = cq.1 → b &&& (1 <<< (3 + cq.2.val)) = 0
  let U : Finset (Fin 6 × Fin 4) := Finset.univ.filter fun cq =>
    ∃ b ∈ base, c0 b = cq.1 ∧ b &&& (1 <<< (3 + cq.2.val)) ≠ 0
  have hcomp : F0.card + U.card = 24 := by
    have hdisj : Disjoint F0 U := by
      refine Finset.disjoint_left.mpr fun cq h1 h2 => ?_
      obtain ⟨b, hb, hc, hne⟩ := (Finset.mem_filter.mp h2).2
      exact hne ((Finset.mem_filter.mp h1).2 b hb hc)
    have hunion : F0 ∪ U = Finset.univ := by
      ext cq; simp only [F0, U, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h : ∃ b ∈ base, c0 b = cq.1 ∧ b &&& (1 <<< (3 + cq.2.val)) ≠ 0
      · exact Or.inr h
      · left; push Not at h; exact h
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion] at hc; simpa using hc.symm
  let Qbase : Finset Nat := base.toFinset.filter fun b => b &&& 120 ≠ 0
  have hU_sub : U ⊆ Qbase.image (fun b => (c0 b, qIdxOf b)) := by
    intro ⟨c, q⟩ hcq
    obtain ⟨b, hb, rfl, hne⟩ := (Finset.mem_filter.mp hcq).2
    have hq_info : b &&& 120 ≠ 0 ∧ qIdxOf b = q := by
      rcases List.mem_append.mp hb with hbt | hbp
      · rcases htri b hbt with rfl | ⟨r, q', rfl⟩ | ⟨r, p, rfl⟩ | ⟨r, q', p, rfl⟩
        · exact (hne (q_rep_facts.2.2.2.1 q)).elim
        · have hqq := (q_rep_facts.1 r q').2.2.2 q hne
          exact ⟨(q_rep_facts.1 r q').1, (q_rep_facts.1 r q').2.1.trans hqq.symm⟩
        · exact (hne (q_rep_facts.2.2.2.2.1 r p q)).elim
        · have hqq := (q_rep_facts.2.1 r q' p).2.2.2.2 q hne
          exact ⟨(q_rep_facts.2.1 r q' p).1, (q_rep_facts.2.1 r q' p).2.1.trans hqq.symm⟩
      · obtain ⟨hp7, hall⟩ := List.mem_filter.mp hbp
        simp only [List.all_eq_true, bne_iff_ne] at hall
        rcases pairs7_cases b hp7 with h120 | ⟨r, rfl⟩ | ⟨r, q', rfl⟩
        · exact (hall 120 (List.mem_cons_self ..) h120).elim
        · exact (hne (q_rep_facts.2.2.2.2.2.1 r q)).elim
        · have hqq := (q_rep_facts.2.2.1 r q').2.2.2.2 q hne
          exact ⟨(q_rep_facts.2.2.1 r q').1, (q_rep_facts.2.2.1 r q').2.1.trans hqq.symm⟩
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb, hq_info.1⟩,
      Prod.ext rfl hq_info.2⟩
  have hQ_inj : Set.InjOn repEdgeOf (Qbase : Set Nat) := by
    have hcov : ∀ b ∈ Qbase, mkRQ (repEdgeOf b).1 (repEdgeOf b).2 &&& b =
        mkRQ (repEdgeOf b).1 (repEdgeOf b).2 := by
      intro b hb
      obtain ⟨hbm, h120⟩ := Finset.mem_filter.mp hb
      rw [List.mem_toFinset] at hbm
      rcases List.mem_append.mp hbm with hbt | hbp
      · rcases htri b hbt with rfl | ⟨r, q, rfl⟩ | ⟨r, p, rfl⟩ | ⟨r, q, p, rfl⟩
        · exfalso; exact h120 (by decide)
        · exact (q_rep_facts.1 r q).2.2.1
        · exfalso; exact h120 (by
            have : ∀ r p, mk102 r p &&& 120 = 0 := by decide +kernel
            exact this r p)
        · rw [(q_rep_facts.2.1 r q p).2.2.1]; exact (q_rep_facts.2.1 r q p).2.2.2.1
      · obtain ⟨hp7, hall⟩ := List.mem_filter.mp hbp
        simp only [List.all_eq_true, bne_iff_ne] at hall
        rcases pairs7_cases b hp7 with hq0 | ⟨r, rfl⟩ | ⟨r, q, rfl⟩
        · exact (hall 120 (List.mem_cons_self ..) hq0).elim
        · exfalso; exact h120 ((by decide +kernel : ∀ r, mkR r &&& 120 = 0) r)
        · rw [(q_rep_facts.2.2.1 r q).2.2.1]; exact (q_rep_facts.2.2.1 r q).2.2.2.1
    have hpair_eq : ∀ b ∈ E19OnePentadCore.pairs7.filter (fun e => (120 :: tail).all fun a => e &&& a != e),
        b &&& 120 ≠ 0 → b = mkRQ (repEdgeOf b).1 (repEdgeOf b).2 := by
      intro b hb h120
      obtain ⟨hp7, hall⟩ := List.mem_filter.mp hb
      simp only [List.all_eq_true, bne_iff_ne] at hall
      rcases pairs7_cases b hp7 with hq0 | ⟨r, rfl⟩ | ⟨r, q, rfl⟩
      · exact (hall 120 (List.mem_cons_self ..) hq0).elim
      · exfalso; exact h120 ((by decide +kernel : ∀ r, mkR r &&& 120 = 0) r)
      · rw [(q_rep_facts.2.2.1 r q).2.2.1]
    intro a ha b hb heq
    by_contra hne
    have hca := hcov a ha
    have hcb := hcov b hb
    rw [← heq] at hcb
    obtain ⟨ham, ha120⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbm, hb120⟩ := Finset.mem_filter.mp hb
    rw [List.mem_toFinset] at ham hbm
    rcases List.mem_append.mp ham with hat | hap <;> rcases List.mem_append.mp hbm with hbt | hbp
    · have h2 := inter_ge_two_of_sub (q_rep_facts.2.2.2.2.2.2 _ _) hca hcb
      have h1 := hlin a hat b hbt hne
      omega
    · have hbe := hpair_eq b hbp hb120
      rw [← heq] at hbe
      have hall := (List.mem_filter.mp hbp).2
      simp only [List.all_eq_true, bne_iff_ne] at hall
      exact hall a (List.mem_cons_of_mem _ hat) (hbe.symm ▸ hca)
    · have hae := hpair_eq a hap ha120
      have hall := (List.mem_filter.mp hap).2
      simp only [List.all_eq_true, bne_iff_ne] at hall
      exact hall b (List.mem_cons_of_mem _ hbt) (hae.symm ▸ hcb)
    · exact hne ((hpair_eq a hap ha120).trans (by rw [heq]; exact (hpair_eq b hbp hb120).symm))
  have hQ_le : Qbase.card ≤ 12 := by
    have h1 := Finset.card_image_of_injOn hQ_inj
    have h2 : (Qbase.image repEdgeOf).card ≤ (Finset.univ : Finset Edge12).card := Finset.card_le_univ _
    simp at h2; omega
  have hU_le : U.card ≤ 12 := (Finset.card_le_card hU_sub).trans (Finset.card_image_le.trans hQ_le)
  change 12 ≤ F0.card
  omega

private theorem missing_le_three {tail : List Nat}
    (hlen : 7 ≤ tail.length) (hnd : tail.Nodup)
    (htri : ∀ b ∈ tail, b = 7 ∨ (∃ r q, b = mk012 r q) ∨ (∃ r p, b = mk102 r p) ∨ (∃ r q p, b = mk111 r q p))
    (hlin : ∀ a ∈ tail, ∀ b ∈ tail, a ≠ b → E19OnePentadCore.count12 (a &&& b) ≤ 1) :
    (E19OnePentadCore.missing (120 :: tail)).length ≤ 3 := by
  let noP := tail.filter fun b => b &&& 3968 == 0
  let hasP := tail.filter fun b => b &&& 3968 != 0
  have hsplit : noP.length + hasP.length = tail.length := by
    have h : ∀ l : List Nat, (l.filter fun b => b &&& 3968 == 0).length +
        (l.filter fun b => b &&& 3968 != 0).length = l.length := by
      intro l; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.filter_cons, List.length_cons]
        cases h0 : (x &&& 3968 == 0) <;> simp_all <;> omega
    exact h tail
  have hnoP_le : noP.length ≤ 3 := by
    by_cases h7 : 7 ∈ tail
    · have hsub : noP.toFinset ⊆ ({7} : Finset Nat) := by
        intro b hb
        rw [List.mem_toFinset] at hb
        obtain ⟨hbt, hb0⟩ := List.mem_filter.mp hb
        rcases htri b hbt with rfl | ⟨r, q, rfl⟩ | ⟨r, p, rfl⟩ | ⟨r, q, p, rfl⟩
        · simp
        · exfalso
          have h1 := hlin 7 h7 (mk012 r q) hbt (mk_distinct_forms.1 r q).symm
          have h2 := mk7_incompat_r2.1 r q
          omega
        · exfalso
          have : ∀ r p, mk102 r p &&& 3968 ≠ 0 := by decide +kernel
          exact this r p (beq_iff_eq.mp hb0)
        · exfalso
          have : ∀ r q p, mk111 r q p &&& 3968 ≠ 0 := by decide +kernel
          exact this r q p (beq_iff_eq.mp hb0)
      have hc := Finset.card_le_card hsub
      have hcard_noP : noP.toFinset.card = noP.length := List.toFinset_card_of_nodup (hnd.filter _)
      rw [hcard_noP] at hc
      simp at hc; omega
    · let rOf012 (b : Nat) : Fin 3 :=
        if !b.testBit 0 then 0 else if !b.testBit 1 then 1 else 2
      have hr012 : ∀ r q, rOf012 (mk012 r q) = r := by decide +kernel
      have hinj : Set.InjOn rOf012 (noP.toFinset : Set Nat) := by
        intro a ha b hb heq
        rw [Finset.mem_coe, List.mem_toFinset] at ha hb
        obtain ⟨hat, ha0⟩ := List.mem_filter.mp ha
        obtain ⟨hbt, hb0⟩ := List.mem_filter.mp hb
        have hget : ∀ x ∈ tail, x &&& 3968 = 0 → ∃ r q, x = mk012 r q := by
          intro x hx h0
          rcases htri x hx with rfl | ⟨r, q, rfl⟩ | ⟨r, p, rfl⟩ | ⟨r, q, p, rfl⟩
          · exact (h7 hx).elim
          · exact ⟨r, q, rfl⟩
          · exact ((by decide +kernel : ∀ r p, mk102 r p &&& 3968 ≠ 0) r p h0).elim
          · exact ((by decide +kernel : ∀ r q p, mk111 r q p &&& 3968 ≠ 0) r q p h0).elim
        obtain ⟨ra, qa, rfl⟩ := hget a hat (beq_iff_eq.mp ha0)
        obtain ⟨rb, qb, rfl⟩ := hget b hbt (beq_iff_eq.mp hb0)
        rw [hr012, hr012] at heq; subst heq
        by_contra hne
        have hqne : qa ≠ qb := fun h => hne (by rw [h])
        have h1 := hlin _ hat _ hbt hne
        have h2 := mk012_incompat ra qa qb hqne
        omega
      have hc : noP.toFinset.card ≤ 3 := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_univ _).trans (by simp)
      rw [List.toFinset_card_of_nodup (hnd.filter _)] at hc
      exact hc
  have hhasP_ge4 : 4 ≤ hasP.length := by omega
  let pOfB (b : Nat) : Fin 5 :=
    if b.testBit 7 then 0 else if b.testBit 8 then 1 else if b.testBit 9 then 2
    else if b.testBit 10 then 3 else 4
  have hpOfB : (∀ r p, pOfB (mk102 r p) = p) ∧ (∀ r q p, pOfB (mk111 r q p) = p) := by decide +kernel
  have hper_p : ∀ p : Fin 5, (hasP.filter fun b => pOfB b == p).length ≤ 3 := by
    intro p
    let f := hasP.filter fun b => pOfB b == p
    have hmem_p : ∀ b ∈ f, (∃ r, b = mk102 r p) ∨ (∃ r q, b = mk111 r q p) := by
      intro b hb
      obtain ⟨hbh, hbp⟩ := List.mem_filter.mp hb
      obtain ⟨hbt, hb0⟩ := List.mem_filter.mp hbh
      have hpeq : pOfB b = p := beq_iff_eq.mp hbp
      rcases htri b hbt with rfl | ⟨r, q, rfl⟩ | ⟨r, p', rfl⟩ | ⟨r, q, p', rfl⟩
      · simp at hb0
      · exfalso; have : ∀ r q, mk012 r q &&& 3968 = 0 := by decide +kernel
        simp [this r q] at hb0
      · rw [hpOfB.1] at hpeq; subst hpeq; exact Or.inl ⟨r, rfl⟩
      · rw [hpOfB.2] at hpeq; subst hpeq; exact Or.inr ⟨r, q, rfl⟩
    let rOfP (b : Nat) : Fin 3 :=
      if b.testBit 0 && b.testBit 1 then 2 else if b.testBit 0 && b.testBit 2 then 1
      else if b.testBit 1 && b.testBit 2 then 0
      else if b.testBit 0 then 0 else if b.testBit 1 then 1 else 2
    have hrOfP : (∀ r p, rOfP (mk102 r p) = r) ∧ (∀ r q p, rOfP (mk111 r q p) = r) := by decide +kernel
    by_cases h102 : ∃ r, mk102 r p ∈ f
    · obtain ⟨r0, hr0⟩ := h102
      have huniq_111 : ∀ b1 ∈ f, b1 ≠ mk102 r0 p → ∀ b2 ∈ f, b2 ≠ mk102 r0 p → b1 = b2 := by
        intro b1 hb1 hne1 b2 hb2 hne2
        have hb1t := (List.mem_filter.mp (List.mem_filter.mp hb1).1).1
        have hb2t := (List.mem_filter.mp (List.mem_filter.mp hb2).1).1
        have hr0t := (List.mem_filter.mp (List.mem_filter.mp hr0).1).1
        have hget111 : ∀ b ∈ f, b ≠ mk102 r0 p → ∃ q, b = mk111 r0 q p := by
          intro b hb hneb
          have hbt := (List.mem_filter.mp (List.mem_filter.mp hb).1).1
          rcases hmem_p b hb with ⟨r, rfl⟩ | ⟨r, q, rfl⟩
          · have hrne : r0 ≠ r := fun h => hneb (by rw [h])
            have h1 := hlin _ hr0t _ hbt (Ne.symm hneb)
            have h2 := mk102_mk102_same_p r0 r p hrne
            omega
          · have h1 := hlin _ hr0t _ hbt (Ne.symm hneb)
            have hreq := mk102_mk111_same_p r0 r q p h1
            exact ⟨q, hreq ▸ rfl⟩
        obtain ⟨q1, rfl⟩ := hget111 b1 hb1 hne1
        obtain ⟨q2, rfl⟩ := hget111 b2 hb2 hne2
        by_contra hqne
        have h1 := hlin _ hb1t _ hb2t hqne
        have h2 := mk111_same_p_matching r0 r0 q1 q2 p (fun h => hqne (by cases h; rfl)) h1
        exact h2.1 rfl
      have hcard_f : f.toFinset.card ≤ 2 := by
        by_cases hex : ∃ b1 ∈ f, b1 ≠ mk102 r0 p
        · obtain ⟨b1, hb1, hne1⟩ := hex
          have hs : f.toFinset ⊆ {mk102 r0 p, b1} := by
            intro b hb; rw [List.mem_toFinset] at hb
            by_cases h : b = mk102 r0 p
            · simp [h]
            · simp [huniq_111 b hb h b1 hb1 hne1]
          exact (Finset.card_le_card hs).trans (Finset.card_le_two)
        · push Not at hex
          have hs : f.toFinset ⊆ {mk102 r0 p} := fun b hb => by
            simp [hex b (List.mem_toFinset.mp hb)]
          exact (Finset.card_le_card hs).trans (by simp)
      have hcard_f_eq : f.toFinset.card = f.length := List.toFinset_card_of_nodup ((hnd.filter _).filter _)
      rw [hcard_f_eq] at hcard_f
      change f.length ≤ 3; omega
    · have hinj : Set.InjOn rOfP (f.toFinset : Set Nat) := by
        intro a ha b hb heq
        rw [Finset.mem_coe, List.mem_toFinset] at ha hb
        have hat := (List.mem_filter.mp (List.mem_filter.mp ha).1).1
        have hbt := (List.mem_filter.mp (List.mem_filter.mp hb).1).1
        rcases hmem_p a ha with ⟨r, rfl⟩ | ⟨ra, qa, rfl⟩
        · exact (h102 ⟨r, ha⟩).elim
        · rcases hmem_p b hb with ⟨r, rfl⟩ | ⟨rb, qb, rfl⟩
          · exact (h102 ⟨r, hb⟩).elim
          · rw [hrOfP.2, hrOfP.2] at heq; subst heq
            by_contra hne
            have h1 := hlin _ hat _ hbt hne
            have h2 := mk111_same_p_matching ra ra qa qb p (fun h => hne (by cases h; rfl)) h1
            exact h2.1 rfl
      have hc : f.toFinset.card ≤ 3 := by
        rw [← Finset.card_image_of_injOn hinj]
        exact (Finset.card_le_univ _).trans (by simp)
      rw [List.toFinset_card_of_nodup ((hnd.filter _).filter _)] at hc
      exact hc
  let present : Finset (Fin 5) := hasP.toFinset.image pOfB
  have hpres_ge2 : 2 ≤ present.card := by
    by_contra hlt
    have hle1 : present.card ≤ 1 := by omega
    have hcard_hasP : hasP.toFinset.card ≤ 3 := by
      have hbi : hasP.toFinset ⊆ present.biUnion (fun p => (hasP.filter fun b => pOfB b == p).toFinset) := by
        intro b hb
        refine Finset.mem_biUnion.mpr ⟨pOfB b, Finset.mem_image.mpr ⟨b, hb, rfl⟩, ?_⟩
        rw [List.mem_toFinset, List.mem_filter]; exact ⟨List.mem_toFinset.mp hb, by simp⟩
      calc hasP.toFinset.card
          ≤ ∑ p ∈ present, (hasP.filter fun b => pOfB b == p).toFinset.card :=
            (Finset.card_le_card hbi).trans Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ present, 3 := Finset.sum_le_sum fun p _ => by
            rw [List.toFinset_card_of_nodup ((hnd.filter _).filter _)]; exact hper_p p
        _ = present.card * 3 := by simp
        _ ≤ 3 := by omega
    have hcard_hasP_eq : hasP.toFinset.card = hasP.length := List.toFinset_card_of_nodup (hnd.filter _)
    rw [hcard_hasP_eq] at hcard_hasP
    omega
  let ps : List (Fin 5) :=
    (List.finRange 5).filter fun p => (1 <<< (7 + p.val)) &&& E19OnePentadCore.masksUnion (120 :: tail) == 0
  have hmiss_eq : E19OnePentadCore.missing (120 :: tail) = ps.map (fun p : Fin 5 => 1 <<< (7 + p.val)) := by
    simp only [E19OnePentadCore.missing, p_list_eq, ps, List.filter_map]; rfl
  have hdisj : Disjoint ps.toFinset present := by
    refine Finset.disjoint_left.mpr fun p hpm hpp => ?_
    rw [List.mem_toFinset] at hpm
    have h0 : (1 <<< (7 + p.val)) &&& E19OnePentadCore.masksUnion (120 :: tail) = 0 :=
      beq_iff_eq.mp (List.mem_filter.mp hpm).2
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hpp
    rw [List.mem_toFinset] at hb
    obtain ⟨hbt, hb3968⟩ := List.mem_filter.mp hb
    have hbit_b : b.testBit (7 + (pOfB b).val) = true := by
      rcases htri b hbt with rfl | ⟨r, q, rfl⟩ | ⟨r, p', rfl⟩ | ⟨r, q, p', rfl⟩
      · simp at hb3968
      · exfalso
        have h012 : mk012 r q &&& 3968 = 0 := (by decide +kernel : ∀ r q, mk012 r q &&& 3968 = 0) r q
        simp [h012] at hb3968
      · rw [hpOfB.1]; exact (by decide +kernel : ∀ r p', (mk102 r p').testBit (7 + p'.val) = true) r p'
      · rw [hpOfB.2]; exact (by decide +kernel : ∀ r q p', (mk111 r q p').testBit (7 + p'.val) = true) r q p'
    have hu_bit : (E19OnePentadCore.masksUnion (120 :: tail)).testBit (7 + (pOfB b).val) = true :=
      (E19OnePentadCore.masksUnion_bit _ _).mpr ⟨b, List.mem_cons_of_mem _ hbt, hbit_b⟩
    have h1 := congrArg (fun n => n.testBit (7 + (pOfB b).val)) h0
    rw [Nat.testBit_and, hu_bit, Bool.and_true, Nat.zero_testBit] at h1
    have hself : ∀ q : Fin 5, ((1 : Nat) <<< (7 + q.val)).testBit (7 + q.val) = true := by decide +kernel
    rw [hself] at h1; cases h1
  have hsum_le : ps.toFinset.card + present.card ≤ 5 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans (by simp)
  have hps_card : ps.toFinset.card = ps.length := List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)
  rw [hps_card] at hsum_le
  rw [hmiss_eq, List.length_map]; omega

/- Section 6: Assemble Case A (`7 ∈ tail`) and Case B (`7 ∉ tail`) into `Branch 120` -/

private theorem noP_base {tail : List Nat} :
    let base := tail ++ E19OnePentadCore.pairs7.filter fun e => (120 :: tail).all fun a => e &&& a != e
    ∀ p ∈ E19OnePentadCore.missing (120 :: tail), ∀ b ∈ base, p &&& b = 0 := by
  intro base p hp b hb
  rw [E19OnePentadCore.missing, p_list_eq, List.filter_map, List.mem_map] at hp
  obtain ⟨pf, hpf, rfl⟩ := hp
  have h0 : (1 <<< (7 + pf.val)) &&& E19OnePentadCore.masksUnion (120 :: tail) = 0 :=
    beq_iff_eq.mp (List.mem_filter.mp hpf).2
  rcases List.mem_append.mp hb with hbt | hbp
  · apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.zero_testBit]
    have hk := congrArg (fun n => n.testBit k) h0
    rw [Nat.testBit_and, Nat.zero_testBit] at hk
    cases h1 : ((1 : Nat) <<< (7 + pf.val)).testBit k
    · rfl
    · simp only [h1, Bool.true_and] at hk ⊢
      cases h2 : b.testBit k
      · rfl
      · have hu := (E19OnePentadCore.masksUnion_bit (120 :: tail) k).mpr
          ⟨b, List.mem_cons_of_mem _ hbt, h2⟩
        rw [hu] at hk; cases hk
  · exact p_and_lt128 pf b (pairs7_lt_128 b (List.mem_filter.mp hbp).1).1

private theorem branch120_caseA {tail : List Nat}
    (hlen : 7 ≤ tail.length) (hhi : tail.length ≤ 8) (hnd : tail.Nodup) (h7 : 7 ∈ tail)
    (htri : ∀ b ∈ tail, b = 7 ∨ (∃ r q, b = mk012 r q) ∨ (∃ r p, b = mk102 r p) ∨ (∃ r q p, b = mk111 r q p))
    (hlin : ∀ a ∈ tail, ∀ b ∈ tail, a ≠ b → E19OnePentadCore.count12 (a &&& b) ≤ 1) :
    E19OnePentadCore.PaintCertificate (120 :: tail) := by
  have hall111 : ∀ b ∈ tail, b ≠ 7 → ∃ r q p, b = mk111 r q p := by
    intro b hb hne7
    rcases htri b hb with rfl | ⟨r, q, rfl⟩ | ⟨r, p, rfl⟩ | ⟨r, q, p, rfl⟩
    · exact (hne7 rfl).elim
    · exfalso; have := hlin 7 h7 _ hb hne7.symm; have := mk7_incompat_r2.1 r q; omega
    · exfalso; have := hlin 7 h7 _ hb hne7.symm; have := mk7_incompat_r2.2 r p; omega
    · exact ⟨r, q, p, rfl⟩
  let rOf111 (b : Nat) : Fin 3 := if b.testBit 0 then 0 else if b.testBit 1 then 1 else 2
  let qOf111 (b : Nat) : Fin 4 := qIdxOf b
  let pOf111 (b : Nat) : Fin 5 :=
    if b.testBit 7 then 0 else if b.testBit 8 then 1 else if b.testBit 9 then 2
    else if b.testBit 10 then 3 else 4
  have h111_inv : ∀ r q p,
      rOf111 (mk111 r q p) = r ∧ qOf111 (mk111 r q p) = q ∧ pOf111 (mk111 r q p) = p := by
    decide +kernel
  let tail' := tail.erase 7
  have htail'_nd : tail'.Nodup := hnd.erase 7
  have htail'_len : tail'.length ≤ 7 := by rw [List.length_erase_of_mem h7]; omega
  have htail'_mem : ∀ b ∈ tail', b ∈ tail ∧ b ≠ 7 := fun b hb => by
    have h1 := List.mem_of_mem_erase hb
    have hnot7 : ∀ l : List Nat, l.Nodup → 7 ∉ l.erase 7 := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ih =>
        obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
        by_cases hx7 : x = 7
        · subst hx7; simp [hx]
        · have hxne : ¬ (x == 7) = true := by simp [hx7]
          simp [List.erase_cons_tail hxne, Ne.symm hx7, ih hxs]
    have hb' : b ∈ tail.erase 7 := hb
    have h2 : b ≠ 7 := fun heq => hnot7 tail hnd (heq ▸ hb')
    exact ⟨h1, h2⟩
  let M (p : Fin 5) : List Edge12 :=
    (tail'.filter fun b => pOf111 b == p).map fun b => (rOf111 b, qOf111 b)
  have hM_iff : ∀ (p : Fin 5) (r : Fin 3) (q : Fin 4), (r, q) ∈ M p ↔ mk111 r q p ∈ tail := by
    intro p r q; constructor
    · intro h
      obtain ⟨b, hb, he⟩ := List.mem_map.mp h
      obtain ⟨hbt', hbp⟩ := List.mem_filter.mp hb
      have ⟨hbt, hne7⟩ := htail'_mem b hbt'
      obtain ⟨r', q', p', rfl⟩ := hall111 b hbt hne7
      have hi := h111_inv r' q' p'
      simp [hi.1, hi.2.1, hi.2.2] at hbp he
      rcases he with ⟨rfl, rfl⟩; subst hbp; exact hbt
    · intro hm
      have hne7 : mk111 r q p ≠ 7 := mk_distinct_forms.2.2.1 r q p
      have hmt' : mk111 r q p ∈ tail' := (List.mem_erase_of_ne hne7).mpr hm
      have hi := h111_inv r q p
      exact List.mem_map.mpr ⟨mk111 r q p, List.mem_filter.mpr ⟨hmt', by simp [hi.2.2]⟩,
        Prod.ext hi.1 hi.2.1⟩
  have hM_match : ∀ p : Fin 5, ∀ e1 ∈ M p, ∀ e2 ∈ M p, e1 ≠ e2 → e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 := by
    intro p ⟨r1, q1⟩ h1 ⟨r2, q2⟩ h2 hne
    have hm1 := (hM_iff p r1 q1).mp h1
    have hm2 := (hM_iff p r2 q2).mp h2
    have hneb : mk111 r1 q1 p ≠ mk111 r2 q2 p := fun h => by
      have := mk_distinct_forms.2.2.2.2.2.2.2.2 r1 q1 p r2 q2 p h
      exact hne (Prod.ext this.1 this.2.1)
    exact mk111_same_p_matching r1 r2 q1 q2 p hne (hlin _ hm1 _ hm2 hneb)
  have hM_nd : ∀ p : Fin 5, (M p).Nodup := by
    intro p
    rw [List.nodup_map_iff_inj_on (htail'_nd.filter _)]
    intro a ha b hb heq
    have ⟨hat, hne1⟩ := htail'_mem a (List.mem_filter.mp ha).1
    have ⟨hbt, hne2⟩ := htail'_mem b (List.mem_filter.mp hb).1
    obtain ⟨ra, qa, pa, rfl⟩ := hall111 a hat hne1
    obtain ⟨rb, qb, pb, rfl⟩ := hall111 b hbt hne2
    have hpa : pa = p := by have := beq_iff_eq.mp (List.mem_filter.mp ha).2; rwa [(h111_inv ra qa pa).2.2] at this
    have hpb : pb = p := by have := beq_iff_eq.mp (List.mem_filter.mp hb).2; rwa [(h111_inv rb qb pb).2.2] at this
    have hi1 := h111_inv ra qa pa; have hi2 := h111_inv rb qb pb
    rw [hi1.1, hi1.2.1, hi2.1, hi2.2.1] at heq
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; subst hpa; subst hpb; rfl
  have hM_disj : ∀ p1 p2 : Fin 5, p1 ≠ p2 → ∀ e ∈ M p1, e ∉ M p2 := by
    intro p1 p2 hp ⟨r, q⟩ h1 h2
    have hm1 := (hM_iff p1 r q).mp h1
    have hm2 := (hM_iff p2 r q).mp h2
    have hneb : mk111 r q p1 ≠ mk111 r q p2 := fun h => hp (mk_distinct_forms.2.2.2.2.2.2.2.2 r q p1 r q p2 h).2.2
    have h1' := hlin _ hm1 _ hm2 hneb
    have h2' := mk111_same_rq_incompat r q p1 p2 hp
    omega
  have hM_sum : ((List.finRange 5).map fun p => (M p).length).sum ≤ 7 := by
    have hEq : ((List.finRange 5).map fun p => (M p).length).sum = tail'.length := by
      have hgen : ∀ l : List Nat, ((List.finRange 5).map fun p => (l.filter fun b => pOf111 b == p).length).sum = l.length := by
        intro l; induction l with
        | nil => decide
        | cons x xs ih =>
          have hfin5 : List.finRange 5 = [0, 1, 2, 3, 4] := by decide
          rw [hfin5] at ih ⊢
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.filter_cons] at ih ⊢
          cases hpx : pOf111 x with
          | mk v hv =>
            interval_cases v <;> simp <;> omega
      simpa only [M, List.length_map] using hgen tail'
    omega
  obtain ⟨i, hi⟩ := caseA_exists_perm M hM_match hM_nd hM_disj hM_sum
  let prs := (List.finRange 5).flatMap fun p => pairsOf (M p)
  let bads := prs.filter fun pr => colA i pr.1.1 pr.1.2 == colA i pr.2.1 pr.2.2
  let exc : Option Edge12 := match bads with | [] => none | pr :: _ => some pr.1
  let base := tail ++ E19OnePentadCore.pairs7.filter fun e => (120 :: tail).all fun a => e &&& a != e
  let c0 (b : Nat) : Fin 6 :=
    if b = 7 then 0
    else if exc = some (rOf111 b, qOf111 b) ∧ b ∈ tail then 5
    else ⟨colA i (rOf111 b) (qOf111 b) + 1, by unfold colA; omega⟩
  have hcol_rq : ∀ r q, rOf111 (mkRQ r q) = r ∧ qOf111 (mkRQ r q) = q := by decide +kernel
  have hr_ne7 : ∀ r, mkR r &&& 7 = mkR r := by decide +kernel
  have hbase_forms : ∀ b ∈ base, b = 7 ∨ (∃ r q p, b = mk111 r q p ∧ b ∈ tail) ∨
      (∃ r q, b = mkRQ r q ∧ b ∉ tail ∧ ∀ a ∈ tail, mkRQ r q &&& a ≠ mkRQ r q) := by
    intro b hb
    rcases List.mem_append.mp hb with hbt | hbp
    · by_cases h7b : b = 7
      · exact Or.inl h7b
      · obtain ⟨r, q, p, rfl⟩ := hall111 b hbt h7b
        exact Or.inr (Or.inl ⟨r, q, p, rfl, hbt⟩)
    · obtain ⟨hp7, hall⟩ := List.mem_filter.mp hbp
      simp only [List.all_eq_true, bne_iff_ne] at hall
      rcases pairs7_cases b hp7 with h120 | ⟨r, rfl⟩ | ⟨r, q, rfl⟩
      · exact (hall 120 (List.mem_cons_self ..) h120).elim
      · exact (hall 7 (List.mem_cons_of_mem _ h7) (hr_ne7 r)).elim
      · right; right; refine ⟨r, q, rfl, ?_, fun a ha => hall a (List.mem_cons_of_mem _ ha)⟩
        intro hmem; exact hall (mkRQ r q) (List.mem_cons_of_mem _ hmem) (Nat.and_self _)
  have hproper : ∀ a ∈ base, ∀ b ∈ base, a ≠ b → a &&& b ≠ 0 → c0 a ≠ c0 b := by
    have h111_inter : ∀ r1 q1 p1 r2 q2 p2, mk111 r1 q1 p1 &&& mk111 r2 q2 p2 ≠ 0 →
        r1 = r2 ∨ q1 = q2 ∨ p1 = p2 := by decide +kernel
    have h111_rq_inter : ∀ r1 q1 p1 r2 q2, mk111 r1 q1 p1 &&& mkRQ r2 q2 ≠ 0 →
        r1 = r2 ∨ q1 = q2 := by decide +kernel
    have hrq_rq_inter : ∀ r1 q1 r2 q2, mkRQ r1 q1 &&& mkRQ r2 q2 ≠ 0 →
        r1 = r2 ∨ q1 = q2 := by decide +kernel
    have hcolA_inj : ∀ r1 r2 : Fin 3, ∀ q1 q2 : Fin 4,
        (r1 = r2 ∨ q1 = q2) → (r1, q1) ≠ (r2, q2) → colA i r1 q1 ≠ colA i r2 q2 := by
      intro r1 r2 q1 q2 hor hne heq
      unfold colA at heq
      rcases hor with rfl | rfl
      · have hq : (perm24 i q1).val = (perm24 i q2).val := by omega
        exact hne (Prod.ext rfl (perm24_inj i (Fin.ext hq)))
      · have hr : r1.val = r2.val := by omega
        exact hne (Prod.ext (Fin.ext hr) rfl)
    have hmkRQ_ne7 : ∀ r q, mkRQ r q ≠ 7 := by decide +kernel
    intro a ha b hb hab hand
    rcases hbase_forms a ha with rfl | ⟨ra, qa, pa, rfl, hat⟩ | ⟨ra, qa, rfl, hanot, hanc⟩ <;>
    rcases hbase_forms b hb with rfl | ⟨rb, qb, pb, rfl, hbt⟩ | ⟨rb, qb, rfl, hbnot, hbnc⟩
    · exact (hab rfl).elim
    · have hne := mk_distinct_forms.2.2.1 rb qb pb
      simp only [c0, ↓reduceIte, hne]; split_ifs <;>
        (intro h; have hv := congrArg Fin.val h; simp at hv)
    · have hne := hmkRQ_ne7 rb qb
      simp only [c0, ↓reduceIte, hne]; split_ifs <;>
        (intro h; have hv := congrArg Fin.val h; simp at hv)
    · have hne := mk_distinct_forms.2.2.1 ra qa pa
      simp only [c0, ↓reduceIte, hne]; split_ifs <;>
        (intro h; have hv := congrArg Fin.val h; simp at hv)
    · have hne1 := mk_distinct_forms.2.2.1 ra qa pa
      have hne2 := mk_distinct_forms.2.2.1 rb qb pb
      have hi1 := h111_inv ra qa pa; have hi2 := h111_inv rb qb pb
      have hrq_ne : (ra, qa) ≠ (rb, qb) := by
        intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hpa_pb : pa ≠ pb := fun h => hab (by rw [h])
        have h1 := hlin _ hat _ hbt hab
        have h2 := mk111_same_rq_incompat ra qa pa pb hpa_pb
        omega
      simp only [c0, hne1, hne2, ↓reduceIte, hi1.1, hi1.2.1, hi2.1, hi2.2.1, hat, hbt, and_true]
      by_cases h1e : exc = some (ra, qa) <;> by_cases h2e : exc = some (rb, qb)
      · rw [h1e] at h2e; exact (hrq_ne (Option.some.inj h2e)).elim
      · rw [if_pos h1e, if_neg h2e]; intro h; have hv := congrArg Fin.val h; dsimp only at hv; unfold colA at hv; omega
      · rw [if_neg h1e, if_pos h2e]; intro h; have hv := congrArg Fin.val h; dsimp only at hv; unfold colA at hv; omega
      · rw [if_neg h1e, if_neg h2e]
        intro h
        have hce : colA i ra qa = colA i rb qb := by have hv := congrArg Fin.val h; dsimp only at hv; omega
        rcases h111_inter ra qa pa rb qb pb hand with rfl | rfl | rfl
        · exact hcolA_inj ra ra qa qb (Or.inl rfl) hrq_ne hce
        · exact hcolA_inj ra rb qa qa (Or.inr rfl) hrq_ne hce
        · have hm1 : (ra, qa) ∈ M pa := (hM_iff pa ra qa).mpr hat
          have hm2 : (rb, qb) ∈ M pa := (hM_iff pa rb qb).mpr hbt
          have hmem_bads : ((ra, qa), (rb, qb)) ∈ bads ∨ ((rb, qb), (ra, qa)) ∈ bads := by
            rcases mem_pairsOf_of_distinct hm1 hm2 hrq_ne with h | h
            · left; exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨pa, List.mem_finRange _, h⟩,
                beq_iff_eq.mpr hce⟩
            · right; exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨pa, List.mem_finRange _, h⟩,
                beq_iff_eq.mpr hce.symm⟩
          have hi' : bads.length ≤ 1 := hi
          cases hbads : bads with
          | nil => rw [hbads] at hmem_bads; simp at hmem_bads
          | cons pr rest =>
            have hnil : rest = [] := by
              rw [hbads] at hi'; simp only [List.length_cons] at hi'
              exact List.eq_nil_of_length_eq_zero (by omega)
            subst hnil
            rw [hbads] at hmem_bads
            simp only [List.mem_singleton] at hmem_bads
            rcases hmem_bads with h | h
            · exact h1e (by simp only [exc, hbads, ← h])
            · exact h2e (by simp only [exc, hbads, ← h])
    · have hne1 := mk_distinct_forms.2.2.1 ra qa pa
      have hne2 := hmkRQ_ne7 rb qb
      have hi1 := h111_inv ra qa pa; have hi2 := hcol_rq rb qb
      have hrq_ne : (ra, qa) ≠ (rb, qb) := by
        intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hbnc _ hat (q_rep_facts.2.1 ra qa pa).2.2.2.1
      simp only [c0, hne1, hne2, ↓reduceIte, hi1.1, hi1.2.1, hi2.1, hi2.2, hat, hbnot, and_true, and_false]
      by_cases h1e : exc = some (ra, qa)
      · rw [if_pos h1e]; intro h; have hv := congrArg Fin.val h; dsimp only at hv; unfold colA at hv; omega
      · rw [if_neg h1e]; intro h
        have hce : colA i ra qa = colA i rb qb := by have hv := congrArg Fin.val h; dsimp only at hv; omega
        exact hcolA_inj ra rb qa qb (h111_rq_inter ra qa pa rb qb hand) hrq_ne hce
    · have hne := hmkRQ_ne7 ra qa
      simp only [c0, ↓reduceIte, hne]; split_ifs <;>
        (intro h; have hv := congrArg Fin.val h; simp at hv)
    · have hne1 := hmkRQ_ne7 ra qa
      have hne2 := mk_distinct_forms.2.2.1 rb qb pb
      have hi1 := hcol_rq ra qa; have hi2 := h111_inv rb qb pb
      have hrq_ne : (ra, qa) ≠ (rb, qb) := by
        intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hanc _ hbt (q_rep_facts.2.1 ra qa pb).2.2.2.1
      simp only [c0, hne1, hne2, ↓reduceIte, hi1.1, hi1.2, hi2.1, hi2.2.1, hanot, hbt, and_true, and_false]
      by_cases h2e : exc = some (rb, qb)
      · rw [if_pos h2e]; intro h; have hv := congrArg Fin.val h; dsimp only at hv; unfold colA at hv; omega
      · rw [if_neg h2e]; intro h
        have hce : colA i ra qa = colA i rb qb := by have hv := congrArg Fin.val h; dsimp only at hv; omega
        rw [Nat.and_comm] at hand
        exact hcolA_inj ra rb qa qb (Or.imp Eq.symm Eq.symm (h111_rq_inter rb qb pb ra qa hand)) hrq_ne hce
    · have hne1 := hmkRQ_ne7 ra qa
      have hne2 := hmkRQ_ne7 rb qb
      have hi1 := hcol_rq ra qa; have hi2 := hcol_rq rb qb
      have hrq_ne : (ra, qa) ≠ (rb, qb) := fun heq => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hab rfl
      simp only [c0, hne1, hne2, ↓reduceIte, hi1.1, hi1.2, hi2.1, hi2.2, hanot, hbnot, and_false]
      intro h
      have hce : colA i ra qa = colA i rb qb := by have hv := congrArg Fin.val h; dsimp only at hv; omega
      exact hcolA_inj ra rb qa qb (hrq_rq_inter ra qa rb qb hand) hrq_ne hce
  refine paint_of_base c0 ?_ hproper ?_ noP_base (missing_le_three hlen hnd htri hlin)
    (slots_ge_twelve htri hlin c0)
  · intro b hb
    rcases hbase_forms b hb with rfl | ⟨r, q, p, rfl, _⟩ | ⟨r, q, rfl, _, _⟩
    · decide
    · exact mk_not_0.2.2 r q p
    · exact (by decide +kernel : ∀ r q, mkRQ r q ≠ 3968 ∧ mkRQ r q ≠ 120) r q
  · intro a ha
    simp only [E19OnePentadCore.required, List.cons_append, List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ha)

private def colB (i : Fin 24) (r : Fin 3) (q : Fin 4) : Fin 6 :=
  let d := colB_d i r q
  if h : d = 3 then ⟨2 - r.val, by omega⟩
  else ⟨3 + d, by
    have hd : d < 4 := by dsimp [d, colB_d]; omega
    omega⟩

private def colB_r (r : Fin 3) : Fin 6 := ⟨2 - r.val, by omega⟩

private theorem colB_properties (i : Fin 24) :
    (∀ r : Fin 3, ∀ q : Fin 4, colB i r q = colB_r r ↔ colB_d i r q = 3) ∧
    (∀ r1 r2 : Fin 3, ∀ q1 _q2 : Fin 4, r1 ≠ r2 → colB i r1 q1 = colB_r r2 → False) ∧
    (∀ r1 r2 : Fin 3, ∀ q1 q2 : Fin 4, (r1 = r2 ∨ q1 = q2) → (r1, q1) ≠ (r2, q2) →
      colB i r1 q1 ≠ colB i r2 q2) ∧
    (∀ r1 r2 : Fin 3, ∀ q1 q2 : Fin 4, r1 ≠ r2 → q1 ≠ q2 →
      colB i r1 q1 = colB i r2 q2 → colB_d i r1 q1 = colB_d i r2 q2 ∧ colB_d i r1 q1 ≠ 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r q; simp only [colB, colB_r]; split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · constructor
      · intro heq; have hv := Fin.mk.inj heq; omega
      · intro heq; exact (h heq).elim
  · intro r1 r2 q1 _q2 hne heq
    simp only [colB, colB_r] at heq
    split_ifs at heq with h
    · have hv := Fin.mk.inj heq; exact hne (Fin.ext (by omega))
    · have hv := Fin.mk.inj heq; omega
  · intro r1 r2 q1 q2 hor hne heq
    simp only [colB] at heq
    rcases hor with rfl | rfl
    · split_ifs at heq with h1 h2
      · unfold colB_d at h1 h2
        have hq : (perm24 i q1).val = (perm24 i q2).val := by omega
        exact hne (Prod.ext rfl (perm24_inj i (Fin.ext hq)))
      · have hv := Fin.mk.inj heq; omega
      · have hv := Fin.mk.inj heq; omega
      · have hd : colB_d i r1 q1 = colB_d i r1 q2 := by have hv := Fin.mk.inj heq; omega
        unfold colB_d at hd
        have hq : (perm24 i q1).val = (perm24 i q2).val := by omega
        exact hne (Prod.ext rfl (perm24_inj i (Fin.ext hq)))
    · split_ifs at heq with h1 h2
      · have hv := Fin.mk.inj heq; have := r1.isLt; have := r2.isLt
        exact hne (by congr 1; exact Fin.ext (by omega))
      · have hv := Fin.mk.inj heq; omega
      · have hv := Fin.mk.inj heq; omega
      · have hd : colB_d i r1 q1 = colB_d i r2 q1 := by have hv := Fin.mk.inj heq; omega
        unfold colB_d at hd
        have hr : r1.val = r2.val := by omega
        exact hne (Prod.ext (Fin.ext hr) rfl)
  · intro r1 r2 q1 q2 hr hq heq
    simp only [colB] at heq
    split_ifs at heq with h1 h2
    · have hv := Fin.mk.inj heq; exact (hr (Fin.ext (by omega))).elim
    · have hv := Fin.mk.inj heq; omega
    · have hv := Fin.mk.inj heq; omega
    · exact ⟨by have hv := Fin.mk.inj heq; omega, h1⟩

private theorem branch120_caseB {tail : List Nat}
    (hlen : 7 ≤ tail.length) (hhi : tail.length ≤ 8) (hnd : tail.Nodup) (h7 : 7 ∉ tail)
    (htri : ∀ b ∈ tail, b = 7 ∨ (∃ r q, b = mk012 r q) ∨ (∃ r p, b = mk102 r p) ∨ (∃ r q p, b = mk111 r q p))
    (hlin : ∀ a ∈ tail, ∀ b ∈ tail, a ≠ b → E19OnePentadCore.count12 (a &&& b) ≤ 1) :
    E19OnePentadCore.PaintCertificate (120 :: tail) := by
  have hallB : ∀ b ∈ tail, (∃ r q, b = mk012 r q) ∨ (∃ r p, b = mk102 r p) ∨ (∃ r q p, b = mk111 r q p) := by
    intro b hb
    rcases htri b hb with rfl | h | h | h
    · exact (h7 hb).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  let t1Opt (r : Fin 3) : Option Edge12 :=
    match (List.finRange 4).find? fun q => tail.contains (mk012 r q) with
    | some q => some (r, q)
    | none =>
      match (List.finRange 5).find? fun p => tail.contains (mk102 r p) with
      | none => none
      | some p =>
        match (List.finRange 4).find? fun q => tail.contains (mk111 r q p) with
        | some q => some (r, q)
        | none => none
  let t1s : List Edge12 := (List.finRange 3).filterMap t1Opt
  let pEdges (p : Fin 5) : List Edge12 :=
    (List.finRange 3).filterMap fun r =>
      ((List.finRange 4).find? fun q => tail.contains (mk111 r q p)).map fun q => (r, q)
  let has102 (p : Fin 5) : Bool := (List.finRange 3).any fun r => tail.contains (mk102 r p)
  let m3Opt (p : Fin 5) : Option (Fin 4 × Fin 4 × Fin 4) :=
    if has102 p then none
    else match pEdges p with
      | [(0, q0), (1, q1), (2, q2)] => some (q0, q1, q2)
      | _ => none
  let m2Opt (p : Fin 5) : Option (Edge12 × Edge12) :=
    if has102 p then none
    else match pEdges p with
      | [e1, e2] => some (e1, e2)
      | _ => none
  let m3s : List (Fin 4 × Fin 4 × Fin 4) := (List.finRange 5).filterMap m3Opt
  let m2s : List (Edge12 × Edge12) := (List.finRange 5).filterMap m2Opt
  have hpEdges_mem : ∀ p r q, (r, q) ∈ pEdges p ↔ mk111 r q p ∈ tail := by
    intro p r q; constructor
    · intro h
      obtain ⟨r', _, hf⟩ := List.mem_filterMap.mp h
      cases hq : (List.finRange 4).find? (fun q' => tail.contains (mk111 r' q' p)) with
      | none => simp only [hq, Option.map_none, reduceCtorEq] at hf
      | some q' =>
        simp only [hq, Option.map_some, Option.some.injEq] at hf
        rcases Prod.mk.inj hf with ⟨rfl, rfl⟩
        have hfs := List.find?_some hq
        exact List.contains_iff_mem.mp hfs
    · intro hm
      refine List.mem_filterMap.mpr ⟨r, List.mem_finRange r, ?_⟩
      cases hq : (List.finRange 4).find? (fun q' => tail.contains (mk111 r q' p)) with
      | none =>
        have := List.find?_eq_none.mp hq q (List.mem_finRange q)
        exact (this (List.contains_iff_mem.mpr hm)).elim
      | some q' =>
        have hfs := List.find?_some hq
        have hq'm : mk111 r q' p ∈ tail := List.contains_iff_mem.mp hfs
        have hqq : q' = q := by
          by_contra hne
          have h1 := hlin _ hq'm _ hm (fun h => hne (mk_distinct_forms.2.2.2.2.2.2.2.2 r q' p r q p h).2.1)
          have h2 := mk111_same_p_matching r r q' q p (fun h => hne (Prod.mk.inj h).2) h1
          exact h2.1 rfl
        simp [hqq]
  have hpEdges_match : ∀ p e1 e2, e1 ∈ pEdges p → e2 ∈ pEdges p → e1 ≠ e2 → e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2 := by
    intro p ⟨r1, q1⟩ ⟨r2, q2⟩ h1 h2 hne
    have hm1 := (hpEdges_mem p r1 q1).mp h1
    have hm2 := (hpEdges_mem p r2 q2).mp h2
    exact mk111_same_p_matching r1 r2 q1 q2 p hne
      (hlin _ hm1 _ hm2 fun h => by
        have := mk_distinct_forms.2.2.2.2.2.2.2.2 r1 q1 p r2 q2 p h
        exact hne (Prod.ext this.1 this.2.1))
  have hpEdges_disj_p : ∀ p1 p2, p1 ≠ p2 → ∀ e, e ∈ pEdges p1 → e ∉ pEdges p2 := by
    intro p1 p2 hp ⟨r, q⟩ h1 h2
    have hm1 := (hpEdges_mem p1 r q).mp h1
    have hm2 := (hpEdges_mem p2 r q).mp h2
    have h1' := hlin _ hm1 _ hm2 (fun h => hp (mk_distinct_forms.2.2.2.2.2.2.2.2 r q p1 r q p2 h).2.2)
    have h2' := mk111_same_rq_incompat r q p1 p2 hp
    omega
  have hpEdges_order : ∀ p, (pEdges p).Pairwise fun e1 e2 => e1.1.val < e2.1.val := by
    intro p
    have hfin3 : List.finRange 3 = [0, 1, 2] := by decide
    simp only [pEdges, hfin3, List.filterMap_cons, List.filterMap_nil]
    cases (List.finRange 4).find? (fun q => tail.contains (mk111 0 q p)) <;>
    cases (List.finRange 4).find? (fun q => tail.contains (mk111 1 q p)) <;>
    cases (List.finRange 4).find? (fun q => tail.contains (mk111 2 q p)) <;>
    simp
  have hpEdges_3 : ∀ p, (pEdges p).length = 3 → ∃ q0 q1 q2, pEdges p = [(0, q0), (1, q1), (2, q2)] := by
    intro p hlen3
    obtain ⟨⟨r0, q0⟩, ⟨r1, q1⟩, ⟨r2, q2⟩, heq⟩ := List.length_eq_three.mp hlen3
    have hord := hpEdges_order p
    rw [heq] at hord
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hord
    have hr0 : r0 = 0 := Fin.ext (by omega)
    have hr1 : r1 = 1 := Fin.ext (by omega)
    have hr2 : r2 = 2 := Fin.ext (by omega)
    subst hr0; subst hr1; subst hr2
    exact ⟨q0, q1, q2, heq⟩
  have ht1_pw : t1s.Pairwise fun e1 e2 => e1.1 ≠ e2.1 := by
    have ht1_r : ∀ r e, t1Opt r = some e → e.1 = r := by
      intro r e h; unfold t1Opt at h
      cases h1 : (List.finRange 4).find? (fun q => tail.contains (mk012 r q)) with
      | some q => rw [h1] at h; dsimp only at h; simp only [Option.some.injEq] at h; rw [← h]
      | none =>
        rw [h1] at h; dsimp only at h
        cases h2 : (List.finRange 5).find? (fun p => tail.contains (mk102 r p)) with
        | none => rw [h2] at h; simp at h
        | some p =>
          rw [h2] at h; dsimp only at h
          cases h3 : (List.finRange 4).find? (fun q => tail.contains (mk111 r q p)) with
          | none => rw [h3] at h; simp at h
          | some q => rw [h3] at h; dsimp only at h; simp only [Option.some.injEq] at h; rw [← h]
    have hgen : ∀ l : List (Fin 3), l.Nodup → (l.filterMap t1Opt).Pairwise fun e1 e2 => e1.1 ≠ e2.1 := by
      intro l hl
      induction l with
      | nil => simp
      | cons r rs ih =>
        obtain ⟨hr, hrs⟩ := List.nodup_cons.mp hl
        simp only [List.filterMap_cons]
        cases hopt : t1Opt r with
        | none => exact ih hrs
        | some e =>
          refine List.pairwise_cons.mpr ⟨fun e' he' heq => ?_, ih hrs⟩
          obtain ⟨r', hr', hopt'⟩ := List.mem_filterMap.mp he'
          rw [ht1_r r e hopt, ht1_r r' e' hopt'] at heq
          exact hr (heq ▸ hr')
    exact hgen (List.finRange 3) (List.nodup_finRange 3)
  have hm3_valid : ∀ t ∈ m3s, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
    intro t ht
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp ht
    unfold m3Opt at hp
    split at hp
    · simp at hp
    · split at hp
      · rename_i q0 q1 q2 heq
        simp only [Option.some.injEq] at hp; subst hp
        have h0 : (0, q0) ∈ pEdges p := by rw [heq]; simp
        have h1 : (1, q1) ∈ pEdges p := by rw [heq]; simp
        have h2 : (2, q2) ∈ pEdges p := by rw [heq]; simp
        exact ⟨(hpEdges_match p _ _ h0 h1 (by intro h; cases h)).2,
               (hpEdges_match p _ _ h0 h2 (by intro h; cases h)).2,
               (hpEdges_match p _ _ h1 h2 (by intro h; cases h)).2⟩
      · simp at hp
  have hm2_valid : ∀ pr ∈ m2s, pr.1.1 ≠ pr.2.1 ∧ pr.1.2 ≠ pr.2.2 := by
    intro pr hpr
    obtain ⟨p, _, hp⟩ := List.mem_filterMap.mp hpr
    unfold m2Opt at hp
    split at hp
    · simp at hp
    · split at hp
      · rename_i e1 e2 heq
        simp only [Option.some.injEq] at hp; subst hp
        have h1 : e1 ∈ pEdges p := by rw [heq]; simp
        have h2 : e2 ∈ pEdges p := by rw [heq]; simp
        have hord := hpEdges_order p; rw [heq] at hord
        have hne : e1 ≠ e2 := fun h => by
          have := (List.pairwise_cons.mp hord).1 e2 (List.mem_cons_self ..); rw [h] at this; omega
        exact hpEdges_match p e1 e2 h1 h2 hne
      · simp at hp
  have hm3_origin : ∀ p t, m3Opt p = some t →
      (0, t.1) ∈ pEdges p ∧ (1, t.2.1) ∈ pEdges p ∧ (2, t.2.2) ∈ pEdges p ∧ has102 p = false := by
    intro p t ht; unfold m3Opt at ht
    split at ht
    · simp at ht
    · rename_i hno
      split at ht
      · rename_i q0 q1 q2 heq
        simp only [Option.some.injEq] at ht; subst ht
        refine ⟨by rw [heq]; simp, by rw [heq]; simp, by rw [heq]; simp, by simp [hno]⟩
      · simp at ht
  have hm2_origin : ∀ p pr, m2Opt p = some pr →
      pr.1 ∈ pEdges p ∧ pr.2 ∈ pEdges p ∧ has102 p = false := by
    intro p pr hpr; unfold m2Opt at hpr
    split at hpr
    · simp at hpr
    · rename_i hno
      split at hpr
      · rename_i e1 e2 heq
        simp only [Option.some.injEq] at hpr; subst hpr
        exact ⟨by rw [heq]; simp, by rw [heq]; simp, by simp [hno]⟩
      · simp at hpr
  have hdisj33 : m3s.Pairwise fun a b => m3Edges a &&& m3Edges b = 0 := by
    have hgen : ∀ l : List (Fin 5), l.Nodup → (l.filterMap m3Opt).Pairwise fun a b => m3Edges a &&& m3Edges b = 0 := by
      intro l hl; induction l with
      | nil => simp
      | cons p ps ih =>
        obtain ⟨hp, hps⟩ := List.nodup_cons.mp hl
        simp only [List.filterMap_cons]
        cases hopt : m3Opt p with
        | none => exact ih hps
        | some a =>
          refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih hps⟩
          obtain ⟨p', hp', hopt'⟩ := List.mem_filterMap.mp hb
          have hpp : p ≠ p' := fun h => hp (h ▸ hp')
          have ha := hm3_origin p a hopt
          have hb' := hm3_origin p' b hopt'
          have hd : ∀ e1 ∈ pEdges p, ∀ e2 ∈ pEdges p', edgeBit e1 &&& edgeBit e2 = 0 := fun e1 h1 e2 h2 =>
            edgeBit_and_eq_zero e1 e2 (fun h => hpEdges_disj_p p p' hpp e1 h1 (h ▸ h2))
          unfold m3Edges
          apply and_or_eq_zero_of_pair
          · apply and_or_eq_zero_of_pair
            · rw [Nat.and_comm]; apply and_or_eq_zero_of_pair
              · apply and_or_eq_zero_of_pair
                · rw [Nat.and_comm]; exact hd _ ha.1 _ hb'.1
                · rw [Nat.and_comm]; exact hd _ ha.1 _ hb'.2.1
              · rw [Nat.and_comm]; exact hd _ ha.1 _ hb'.2.2.1
            · rw [Nat.and_comm]; apply and_or_eq_zero_of_pair
              · apply and_or_eq_zero_of_pair
                · rw [Nat.and_comm]; exact hd _ ha.2.1 _ hb'.1
                · rw [Nat.and_comm]; exact hd _ ha.2.1 _ hb'.2.1
              · rw [Nat.and_comm]; exact hd _ ha.2.1 _ hb'.2.2.1
          · rw [Nat.and_comm]; apply and_or_eq_zero_of_pair
            · apply and_or_eq_zero_of_pair
              · rw [Nat.and_comm]; exact hd _ ha.2.2.1 _ hb'.1
              · rw [Nat.and_comm]; exact hd _ ha.2.2.1 _ hb'.2.1
            · rw [Nat.and_comm]; exact hd _ ha.2.2.1 _ hb'.2.2.1
    exact hgen (List.finRange 5) (List.nodup_finRange 5)
  have hdisj32 : ∀ a ∈ m3s, ∀ b ∈ m2s, m3Edges a &&& m2Edges b = 0 := by
    intro a ha b hb
    obtain ⟨pa, _, hopta⟩ := List.mem_filterMap.mp ha
    obtain ⟨pb, _, hoptb⟩ := List.mem_filterMap.mp hb
    have hpp : pa ≠ pb := by
      intro heq; subst heq
      unfold m3Opt at hopta; unfold m2Opt at hoptb
      split at hopta
      · simp at hopta
      · split at hoptb
        · simp at hoptb
        · split at hopta <;> split at hoptb <;> simp_all
    have ha' := hm3_origin pa a hopta
    have hb' := hm2_origin pb b hoptb
    have hd : ∀ e1 ∈ pEdges pa, ∀ e2 ∈ pEdges pb, edgeBit e1 &&& edgeBit e2 = 0 := fun e1 h1 e2 h2 =>
      edgeBit_and_eq_zero e1 e2 (fun h => hpEdges_disj_p pa pb hpp e1 h1 (h ▸ h2))
    unfold m3Edges m2Edges
    apply and_or_eq_zero_of_pair
    · apply and_or_eq_zero_of_pair
      · rw [Nat.and_comm]; apply and_or_eq_zero_of_pair
        · rw [Nat.and_comm]; exact hd _ ha'.1 _ hb'.1
        · rw [Nat.and_comm]; exact hd _ ha'.1 _ hb'.2.1
      · rw [Nat.and_comm]; apply and_or_eq_zero_of_pair
        · rw [Nat.and_comm]; exact hd _ ha'.2.1 _ hb'.1
        · rw [Nat.and_comm]; exact hd _ ha'.2.1 _ hb'.2.1
    · rw [Nat.and_comm]; apply and_or_eq_zero_of_pair
      · rw [Nat.and_comm]; exact hd _ ha'.2.2.1 _ hb'.1
      · rw [Nat.and_comm]; exact hd _ ha'.2.2.1 _ hb'.2.1
  have hdisj22 : m2s.Pairwise fun a b => m2Edges a &&& m2Edges b = 0 := by
    have hgen : ∀ l : List (Fin 5), l.Nodup → (l.filterMap m2Opt).Pairwise fun a b => m2Edges a &&& m2Edges b = 0 := by
      intro l hl; induction l with
      | nil => simp
      | cons p ps ih =>
        obtain ⟨hp, hps⟩ := List.nodup_cons.mp hl
        simp only [List.filterMap_cons]
        cases hopt : m2Opt p with
        | none => exact ih hps
        | some a =>
          refine List.pairwise_cons.mpr ⟨fun b hb => ?_, ih hps⟩
          obtain ⟨p', hp', hopt'⟩ := List.mem_filterMap.mp hb
          have hpp : p ≠ p' := fun h => hp (h ▸ hp')
          have ha := hm2_origin p a hopt
          have hb' := hm2_origin p' b hopt'
          have hd : ∀ e1 ∈ pEdges p, ∀ e2 ∈ pEdges p', edgeBit e1 &&& edgeBit e2 = 0 := fun e1 h1 e2 h2 =>
            edgeBit_and_eq_zero e1 e2 (fun h => hpEdges_disj_p p p' hpp e1 h1 (h ▸ h2))
          unfold m2Edges
          apply and_or_eq_zero_of_pair
          · rw [Nat.and_comm]; apply and_or_eq_zero_of_pair
            · rw [Nat.and_comm]; exact hd _ ha.1 _ hb'.1
            · rw [Nat.and_comm]; exact hd _ ha.1 _ hb'.2.1
          · rw [Nat.and_comm]; apply and_or_eq_zero_of_pair
            · rw [Nat.and_comm]; exact hd _ ha.2.1 _ hb'.1
            · rw [Nat.and_comm]; exact hd _ ha.2.1 _ hb'.2.1
    exact hgen (List.finRange 5) (List.nodup_finRange 5)
  have hbud : t1s.length + 3 * m3s.length + 2 * m2s.length ≤ 8 := by
    let S1 : Finset Nat := (List.finRange 3).toFinset.biUnion fun r =>
      match (List.finRange 4).find? fun q => tail.contains (mk012 r q) with
      | some q => {mk012 r q}
      | none =>
        match (List.finRange 5).find? fun p => tail.contains (mk102 r p) with
        | none => ∅
        | some p =>
          match (List.finRange 4).find? fun q => tail.contains (mk111 r q p) with
          | some _ => {mk102 r p}
          | none => ∅
    let S3 : Finset Nat := (List.finRange 5).toFinset.biUnion fun p =>
      match m3Opt p with
      | none => ∅
      | some t => {mk111 0 t.1 p, mk111 1 t.2.1 p, mk111 2 t.2.2 p}
    let S2 : Finset Nat := (List.finRange 5).toFinset.biUnion fun p =>
      match m2Opt p with
      | none => ∅
      | some pr => {mk111 pr.1.1 pr.1.2 p, mk111 pr.2.1 pr.2.2 p}
    have hS1_sub : S1 ⊆ tail.toFinset := by
      intro x hx
      obtain ⟨r, _, hxr⟩ := Finset.mem_biUnion.mp hx
      cases h1 : (List.finRange 4).find? (fun q => tail.contains (mk012 r q)) with
      | some q =>
        rw [h1] at hxr; dsimp only at hxr; simp only [Finset.mem_singleton] at hxr; subst hxr
        have hfs := List.find?_some h1
        exact List.mem_toFinset.mpr (List.contains_iff_mem.mp hfs)
      | none =>
        rw [h1] at hxr; dsimp only at hxr
        cases h2 : (List.finRange 5).find? (fun p => tail.contains (mk102 r p)) with
        | none => rw [h2] at hxr; simp at hxr
        | some p =>
          rw [h2] at hxr; dsimp only at hxr
          cases h3 : (List.finRange 4).find? (fun q => tail.contains (mk111 r q p)) with
          | none => rw [h3] at hxr; simp at hxr
          | some q =>
            rw [h3] at hxr; dsimp only at hxr; simp only [Finset.mem_singleton] at hxr; subst hxr
            have hfs := List.find?_some h2
            exact List.mem_toFinset.mpr (List.contains_iff_mem.mp hfs)
    have hS3_sub : S3 ⊆ tail.toFinset := by
      intro x hx
      obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hx
      cases hm : m3Opt p with
      | none => simp [hm] at hxp
      | some t =>
        simp only [hm, Finset.mem_insert, Finset.mem_singleton] at hxp
        have ho := hm3_origin p t hm
        rcases hxp with rfl | rfl | rfl
        · exact List.mem_toFinset.mpr ((hpEdges_mem p 0 t.1).mp ho.1)
        · exact List.mem_toFinset.mpr ((hpEdges_mem p 1 t.2.1).mp ho.2.1)
        · exact List.mem_toFinset.mpr ((hpEdges_mem p 2 t.2.2).mp ho.2.2.1)
    have hS2_sub : S2 ⊆ tail.toFinset := by
      intro x hx
      obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hx
      cases hm : m2Opt p with
      | none => simp [hm] at hxp
      | some pr =>
        simp only [hm, Finset.mem_insert, Finset.mem_singleton] at hxp
        have ho := hm2_origin p pr hm
        rcases hxp with rfl | rfl
        · exact List.mem_toFinset.mpr ((hpEdges_mem p pr.1.1 pr.1.2).mp ho.1)
        · exact List.mem_toFinset.mpr ((hpEdges_mem p pr.2.1 pr.2.2).mp ho.2.1)
    have hS1_forms : ∀ x ∈ S1, (∃ r q, x = mk012 r q) ∨ (∃ r p, x = mk102 r p) := by
      intro x hx; obtain ⟨r, _, hxr⟩ := Finset.mem_biUnion.mp hx
      cases h1 : (List.finRange 4).find? (fun q => tail.contains (mk012 r q)) with
      | some q => rw [h1] at hxr; dsimp only at hxr; simp only [Finset.mem_singleton] at hxr; exact Or.inl ⟨r, q, hxr⟩
      | none =>
        rw [h1] at hxr; dsimp only at hxr
        cases h2 : (List.finRange 5).find? (fun p => tail.contains (mk102 r p)) with
        | none => rw [h2] at hxr; simp at hxr
        | some p =>
          rw [h2] at hxr; dsimp only at hxr
          cases h3 : (List.finRange 4).find? (fun q => tail.contains (mk111 r q p)) with
          | none => rw [h3] at hxr; simp at hxr
          | some q => rw [h3] at hxr; dsimp only at hxr; simp only [Finset.mem_singleton] at hxr; exact Or.inr ⟨r, p, hxr⟩
    have hS3_forms : ∀ x ∈ S3, ∃ r q p, x = mk111 r q p ∧ (m3Opt p).isSome = true := by
      intro x hx; obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hx
      cases hm : m3Opt p with
      | none => simp [hm] at hxp
      | some t =>
        simp only [hm, Finset.mem_insert, Finset.mem_singleton] at hxp
        rcases hxp with rfl | rfl | rfl
        · exact ⟨0, t.1, p, rfl, by simp [hm]⟩
        · exact ⟨1, t.2.1, p, rfl, by simp [hm]⟩
        · exact ⟨2, t.2.2, p, rfl, by simp [hm]⟩
    have hS2_forms : ∀ x ∈ S2, ∃ r q p, x = mk111 r q p ∧ (m2Opt p).isSome = true := by
      intro x hx; obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.mp hx
      cases hm : m2Opt p with
      | none => simp [hm] at hxp
      | some pr =>
        simp only [hm, Finset.mem_insert, Finset.mem_singleton] at hxp
        rcases hxp with rfl | rfl
        · exact ⟨pr.1.1, pr.1.2, p, rfl, by simp [hm]⟩
        · exact ⟨pr.2.1, pr.2.2, p, rfl, by simp [hm]⟩
    have hd13 : Disjoint S1 S3 := Finset.disjoint_left.mpr fun x h1 h3 => by
      obtain ⟨r, q, p, rfl, _⟩ := hS3_forms x h3
      rcases hS1_forms _ h1 with ⟨r', q', he⟩ | ⟨r', p', he⟩
      · exact mk_distinct_forms.2.2.2.2.1 r' q' r q p he.symm
      · exact mk_distinct_forms.2.2.2.2.2.1 r' p' r q p he.symm
    have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨r, q, p, rfl, _⟩ := hS2_forms x h2
      rcases hS1_forms _ h1 with ⟨r', q', he⟩ | ⟨r', p', he⟩
      · exact mk_distinct_forms.2.2.2.2.1 r' q' r q p he.symm
      · exact mk_distinct_forms.2.2.2.2.2.1 r' p' r q p he.symm
    have hd32 : Disjoint S3 S2 := Finset.disjoint_left.mpr fun x h3 h2 => by
      obtain ⟨r1, q1, p1, rfl, hm3'⟩ := hS3_forms x h3
      obtain ⟨r2, q2, p2, he, hm2'⟩ := hS2_forms _ h2
      have hp := (mk_distinct_forms.2.2.2.2.2.2.2.2 r1 q1 p1 r2 q2 p2 he).2.2
      subst hp
      unfold m3Opt at hm3'; unfold m2Opt at hm2'
      cases h102 : has102 p1
      · simp only [h102, Bool.false_eq_true, ↓reduceIte] at hm3' hm2'
        cases hpe : pEdges p1 with
        | nil => rw [hpe] at hm3'; simp at hm3'
        | cons e1 r1 =>
          cases r1 with
          | nil => rw [hpe] at hm3'; simp at hm3'
          | cons e2 r2 =>
            cases r2 with
            | nil => rw [hpe] at hm3'; simp at hm3'
            | cons e3 r3 => rw [hpe] at hm2'; simp at hm2'
      · simp only [h102, ↓reduceIte] at hm3'; simp at hm3'
    have hS1_card : S1.card = t1s.length := by
      have hpw : ((List.finRange 3).toFinset : Set (Fin 3)).PairwiseDisjoint (fun r =>
          match (List.finRange 4).find? fun q => tail.contains (mk012 r q) with
          | some q => ({mk012 r q} : Finset Nat)
          | none => match (List.finRange 5).find? fun p => tail.contains (mk102 r p) with
            | none => ∅
            | some p => match (List.finRange 4).find? fun q => tail.contains (mk111 r q p) with
              | some _ => {mk102 r p}
              | none => ∅) := by
        intro r1 _ r2 _ hne
        refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
        have hr_of : ∀ r, x ∈ (match (List.finRange 4).find? fun q => tail.contains (mk012 r q) with
            | some q => ({mk012 r q} : Finset Nat)
            | none => match (List.finRange 5).find? fun p => tail.contains (mk102 r p) with
              | none => ∅
              | some p => match (List.finRange 4).find? fun q => tail.contains (mk111 r q p) with
                | some _ => {mk102 r p}
                | none => ∅) → (∃ q, x = mk012 r q) ∨ (∃ p, x = mk102 r p) := by
          intro r hx
          cases hf1 : (List.finRange 4).find? (fun q => tail.contains (mk012 r q)) with
          | some q => rw [hf1] at hx; dsimp only at hx; simp only [Finset.mem_singleton] at hx; exact Or.inl ⟨q, hx⟩
          | none =>
            rw [hf1] at hx; dsimp only at hx
            cases hf2 : (List.finRange 5).find? (fun p => tail.contains (mk102 r p)) with
            | none => rw [hf2] at hx; simp at hx
            | some p =>
              rw [hf2] at hx; dsimp only at hx
              cases hf3 : (List.finRange 4).find? (fun q => tail.contains (mk111 r q p)) with
              | none => rw [hf3] at hx; simp at hx
              | some q => rw [hf3] at hx; dsimp only at hx; simp only [Finset.mem_singleton] at hx; exact Or.inr ⟨p, hx⟩
        rcases hr_of r1 h1 with ⟨q1, rfl⟩ | ⟨p1, rfl⟩ <;> rcases hr_of r2 h2 with ⟨q2, he⟩ | ⟨p2, he⟩
        · exact hne (mk_distinct_forms.2.2.2.2.2.2.1 r1 q1 r2 q2 he).1
        · exact mk_distinct_forms.2.2.2.1 r1 q1 r2 p2 he
        · exact mk_distinct_forms.2.2.2.1 r2 q2 r1 p1 he.symm
        · exact hne (mk_distinct_forms.2.2.2.2.2.2.2.1 r1 p1 r2 p2 he).1
      rw [Finset.card_biUnion hpw]
      have hfm : ∀ l : List (Fin 3), l.Nodup →
          (∑ r ∈ l.toFinset, (if (t1Opt r).isSome then 1 else 0)) = (l.filterMap t1Opt).length := by
        intro l hl; induction l with
        | nil => simp
        | cons r rs ih =>
          obtain ⟨hr, hrs⟩ := List.nodup_cons.mp hl
          rw [List.toFinset_cons, Finset.sum_insert (by simpa using hr), ih hrs, List.filterMap_cons]
          cases t1Opt r <;> simp; omega
      rw [← hfm (List.finRange 3) (List.nodup_finRange 3)]
      apply Finset.sum_congr rfl; intro r _
      unfold t1Opt
      have hcard_r : ∀ (o1 : Option (Fin 4)) (o2 : Option (Fin 5)) (o3 : Fin 5 → Option (Fin 4)),
          (match o1 with
           | some q => ({mk012 r q} : Finset Nat)
           | none => match o2 with
             | none => ∅
             | some p => match o3 p with
               | some _ => {mk102 r p}
               | none => ∅).card =
          if (match o1 with
              | some q => some (r, q)
              | none => match o2 with
                | none => none
                | some p => match o3 p with
                  | some q => some (r, q)
                  | none => none).isSome then 1 else 0 := by
        intro o1 o2 o3
        cases o1 with
        | some q => simp
        | none =>
          cases o2 with
          | none => simp
          | some p =>
            dsimp only
            have h3 : ∀ x : Option (Fin 4),
                (match x with | some _ => ({mk102 r p} : Finset Nat) | none => ∅).card =
                if (match x with | some q => some (r, q) | none => none).isSome then 1 else 0 := by
              intro x; cases x <;> simp
            exact h3 (o3 p)
      exact hcard_r _ _ _
    have hS3_card : S3.card = 3 * m3s.length := by
      have hpw : ((List.finRange 5).toFinset : Set (Fin 5)).PairwiseDisjoint (fun p =>
          match m3Opt p with
          | none => (∅ : Finset Nat)
          | some t => {mk111 0 t.1 p, mk111 1 t.2.1 p, mk111 2 t.2.2 p}) := by
        intro p1 _ p2 _ hne
        refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
        cases hm1 : m3Opt p1 with
        | none => simp [hm1] at h1
        | some t1 =>
          cases hm2 : m3Opt p2 with
          | none => simp [hm2] at h2
          | some t2 =>
            simp only [hm1, Finset.mem_insert, Finset.mem_singleton] at h1
            simp only [hm2, Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h1 with rfl | rfl | rfl <;> rcases h2 with he | he | he <;>
              exact hne (mk_distinct_forms.2.2.2.2.2.2.2.2 _ _ p1 _ _ p2 he).2.2
      rw [Finset.card_biUnion hpw]
      have hfm : ∀ l : List (Fin 5), l.Nodup →
          (∑ p ∈ l.toFinset, (if (m3Opt p).isSome then 3 else 0)) = 3 * (l.filterMap m3Opt).length := by
        intro l hl; induction l with
        | nil => simp
        | cons p ps ih =>
          obtain ⟨hp, hps⟩ := List.nodup_cons.mp hl
          rw [List.toFinset_cons, Finset.sum_insert (by simpa using hp), ih hps, List.filterMap_cons]
          cases m3Opt p <;> simp; omega
      rw [← hfm (List.finRange 5) (List.nodup_finRange 5)]
      apply Finset.sum_congr rfl; intro p _
      cases hm : m3Opt p with
      | none => simp
      | some t =>
        have hne01 : mk111 0 t.1 p ≠ mk111 1 t.2.1 p := fun h => by
          have := (mk_distinct_forms.2.2.2.2.2.2.2.2 0 t.1 p 1 t.2.1 p h).1; simp at this
        have hne02 : mk111 0 t.1 p ≠ mk111 2 t.2.2 p := fun h => by
          have := (mk_distinct_forms.2.2.2.2.2.2.2.2 0 t.1 p 2 t.2.2 p h).1; simp at this
        have hne12 : mk111 1 t.2.1 p ≠ mk111 2 t.2.2 p := fun h => by
          have := (mk_distinct_forms.2.2.2.2.2.2.2.2 1 t.2.1 p 2 t.2.2 p h).1; simp at this
        simp [hne01, hne02, hne12]
    have hS2_card : S2.card = 2 * m2s.length := by
      have hpw : ((List.finRange 5).toFinset : Set (Fin 5)).PairwiseDisjoint (fun p =>
          match m2Opt p with
          | none => (∅ : Finset Nat)
          | some pr => {mk111 pr.1.1 pr.1.2 p, mk111 pr.2.1 pr.2.2 p}) := by
        intro p1 _ p2 _ hne
        refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
        cases hm1 : m2Opt p1 with
        | none => simp [hm1] at h1
        | some pr1 =>
          cases hm2 : m2Opt p2 with
          | none => simp [hm2] at h2
          | some pr2 =>
            simp only [hm1, Finset.mem_insert, Finset.mem_singleton] at h1
            simp only [hm2, Finset.mem_insert, Finset.mem_singleton] at h2
            rcases h1 with rfl | rfl <;> rcases h2 with he | he <;>
              exact hne (mk_distinct_forms.2.2.2.2.2.2.2.2 _ _ p1 _ _ p2 he).2.2
      rw [Finset.card_biUnion hpw]
      have hfm : ∀ l : List (Fin 5), l.Nodup →
          (∑ p ∈ l.toFinset, (if (m2Opt p).isSome then 2 else 0)) = 2 * (l.filterMap m2Opt).length := by
        intro l hl; induction l with
        | nil => simp
        | cons p ps ih =>
          obtain ⟨hp, hps⟩ := List.nodup_cons.mp hl
          rw [List.toFinset_cons, Finset.sum_insert (by simpa using hp), ih hps, List.filterMap_cons]
          cases m2Opt p <;> simp; omega
      rw [← hfm (List.finRange 5) (List.nodup_finRange 5)]
      apply Finset.sum_congr rfl; intro p _
      cases hm : m2Opt p with
      | none => simp
      | some pr =>
        have hv := hm2_valid pr (List.mem_filterMap.mpr ⟨p, List.mem_finRange p, hm⟩)
        have hne : mk111 pr.1.1 pr.1.2 p ≠ mk111 pr.2.1 pr.2.2 p := fun h =>
          hv.1 (mk_distinct_forms.2.2.2.2.2.2.2.2 _ _ p _ _ p h).1
        simp [hne]
    have hunion : (S1 ∪ S3 ∪ S2).card = S1.card + S3.card + S2.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd12, hd32⟩),
          Finset.card_union_of_disjoint hd13]
    have hsub_all : S1 ∪ S3 ∪ S2 ⊆ tail.toFinset :=
      Finset.union_subset (Finset.union_subset hS1_sub hS3_sub) hS2_sub
    have hc := Finset.card_le_card hsub_all
    rw [List.toFinset_card_of_nodup hnd, hunion, hS1_card, hS3_card, hS2_card] at hc
    omega
  obtain ⟨i, hi⟩ := caseB_exists_perm t1s m3s m2s ht1_pw hm3_valid hm2_valid hdisj33 hdisj32 hdisj22 hbud
  simp only [killedB, Bool.or_eq_false_iff, List.any_eq_false, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, bne_iff_ne, not_or, not_and] at hi
  obtain ⟨⟨hno_t1, hno_m3⟩, hno_m2⟩ := hi
  let rOf2 (b : Nat) : Fin 3 := if !b.testBit 0 then 0 else if !b.testBit 1 then 1 else 2
  let rOf1 (b : Nat) : Fin 3 := if b.testBit 0 then 0 else if b.testBit 1 then 1 else 2
  let isR2 (b : Nat) : Bool := (b &&& 7) == 3 || (b &&& 7) == 5 || (b &&& 7) == 6
  let base := tail ++ E19OnePentadCore.pairs7.filter fun e => (120 :: tail).all fun a => e &&& a != e
  let c0 (b : Nat) : Fin 6 :=
    if isR2 b then colB_r (rOf2 b) else colB i (rOf1 b) (qIdxOf b)
  have hdec_b :
      (∀ r q, isR2 (mk012 r q) = true ∧ rOf2 (mk012 r q) = r) ∧
      (∀ r p, isR2 (mk102 r p) = true ∧ rOf2 (mk102 r p) = r) ∧
      (∀ r, isR2 (mkR r) = true ∧ rOf2 (mkR r) = r) ∧
      (∀ r q p, isR2 (mk111 r q p) = false ∧ rOf1 (mk111 r q p) = r ∧ qIdxOf (mk111 r q p) = q) ∧
      (∀ r q, isR2 (mkRQ r q) = false ∧ rOf1 (mkRQ r q) = r ∧ qIdxOf (mkRQ r q) = q) := by
    decide +kernel
  have hbase_forms : ∀ b ∈ base,
      (∃ r q, b = mk012 r q ∧ b ∈ tail) ∨
      (∃ r p, b = mk102 r p ∧ b ∈ tail) ∨
      (∃ r q p, b = mk111 r q p ∧ b ∈ tail) ∨
      (∃ r, b = mkR r ∧ ∀ a ∈ tail, mkR r &&& a ≠ mkR r) ∨
      (∃ r q, b = mkRQ r q ∧ ∀ a ∈ tail, mkRQ r q &&& a ≠ mkRQ r q) := by
    intro b hb
    rcases List.mem_append.mp hb with hbt | hbp
    · rcases hallB b hbt with ⟨r, q, rfl⟩ | ⟨r, p, rfl⟩ | ⟨r, q, p, rfl⟩
      · exact Or.inl ⟨r, q, rfl, hbt⟩
      · exact Or.inr (Or.inl ⟨r, p, rfl, hbt⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨r, q, p, rfl, hbt⟩))
    · obtain ⟨hp7, hall⟩ := List.mem_filter.mp hbp
      simp only [List.all_eq_true, bne_iff_ne] at hall
      rcases pairs7_cases b hp7 with h120 | ⟨r, rfl⟩ | ⟨r, q, rfl⟩
      · exact (hall 120 (List.mem_cons_self ..) h120).elim
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨r, rfl, fun a ha => hall a (List.mem_cons_of_mem _ ha)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r, q, rfl, fun a ha => hall a (List.mem_cons_of_mem _ ha)⟩)))
  have ht1_of_012 : ∀ r q, mk012 r q ∈ tail → (r, q) ∈ t1s := by
    intro r q hm
    refine List.mem_filterMap.mpr ⟨r, List.mem_finRange r, ?_⟩
    unfold t1Opt
    cases hf : (List.finRange 4).find? (fun q' => tail.contains (mk012 r q')) with
    | none =>
      have := List.find?_eq_none.mp hf q (List.mem_finRange q)
      exact (this (List.contains_iff_mem.mpr hm)).elim
    | some q' =>
      have hfs := List.find?_some hf
      have hm' : mk012 r q' ∈ tail := List.contains_iff_mem.mp hfs
      have hqq : q' = q := by
        by_contra hne
        have h1 := hlin _ hm' _ hm (fun h => hne (mk_distinct_forms.2.2.2.2.2.2.1 r q' r q h).2)
        have h2 := mk012_incompat r q' q hne
        omega
      simp [hqq]
  have ht1_of_102_111 : ∀ r q p, mk102 r p ∈ tail → mk111 r q p ∈ tail → (r, q) ∈ t1s := by
    intro r q p hm1 hm2
    refine List.mem_filterMap.mpr ⟨r, List.mem_finRange r, ?_⟩
    unfold t1Opt
    cases hf1 : (List.finRange 4).find? (fun q' => tail.contains (mk012 r q')) with
    | some q' =>
      exfalso
      have hfs := List.find?_some hf1
      have hm' := List.contains_iff_mem.mp hfs
      have h1 := hlin _ hm' _ hm1 (mk_distinct_forms.2.2.2.1 r q' r p)
      have h2 := mk012_mk102_incompat r q' p
      omega
    | none =>
      cases hf2 : (List.finRange 5).find? (fun p' => tail.contains (mk102 r p')) with
      | none =>
        have := List.find?_eq_none.mp hf2 p (List.mem_finRange p)
        exact (this (List.contains_iff_mem.mpr hm1)).elim
      | some p' =>
        have hfs2 := List.find?_some hf2
        have hm' := List.contains_iff_mem.mp hfs2
        have hpp : p' = p := by
          by_contra hne
          have h1 := hlin _ hm' _ hm1 (fun h => hne (mk_distinct_forms.2.2.2.2.2.2.2.1 r p' r p h).2)
          have h2 := mk102_incompat r p' p hne
          omega
        subst hpp
        cases hf3 : (List.finRange 4).find? (fun q' => tail.contains (mk111 r q' p')) with
        | none =>
          have := List.find?_eq_none.mp hf3 q (List.mem_finRange q)
          exact (this (List.contains_iff_mem.mpr hm2)).elim
        | some q' =>
          have hfs3 := List.find?_some hf3
          have hm3' := List.contains_iff_mem.mp hfs3
          have hqq : q' = q := by
            by_contra hne
            have h1 := hlin _ hm3' _ hm2 (fun h => hne (mk_distinct_forms.2.2.2.2.2.2.2.2 r q' p' r q p' h).2.1)
            have h2 := mk111_same_p_matching r r q' q p' (fun h => hne (Prod.mk.inj h).2) h1
            exact h2.1 rfl
          dsimp only; rw [hf3]; dsimp only; rw [hqq]
  have h111_same_p_col : ∀ r1 r2 : Fin 3, ∀ q1 q2 : Fin 4, ∀ p : Fin 5,
      mk111 r1 q1 p ∈ tail → mk111 r2 q2 p ∈ tail → (r1, q1) ≠ (r2, q2) →
      colB i r1 q1 ≠ colB i r2 q2 := by
    intro r1 r2 q1 q2 p hm1 hm2 hne heq
    have hmatch := mk111_same_p_matching r1 r2 q1 q2 p hne
      (hlin _ hm1 _ hm2 fun h => by
        have := mk_distinct_forms.2.2.2.2.2.2.2.2 r1 q1 p r2 q2 p h
        exact hne (Prod.ext this.1 this.2.1))
    have hcol_eq := (colB_properties i).2.2.2 r1 r2 q1 q2 hmatch.1 hmatch.2 heq
    have hmem1 : (r1, q1) ∈ pEdges p := (hpEdges_mem p r1 q1).mpr hm1
    have hmem2 : (r2, q2) ∈ pEdges p := (hpEdges_mem p r2 q2).mpr hm2
    have hno102 : has102 p = false := by
      cases h102 : has102 p
      · rfl
      · exfalso
        obtain ⟨r0, _, hr0⟩ := List.any_eq_true.mp h102
        have hr0m := List.contains_iff_mem.mp hr0
        have hr1 := mk102_mk111_same_p r0 r1 q1 p (hlin _ hr0m _ hm1 (mk_distinct_forms.2.2.2.2.2.1 r0 p r1 q1 p))
        have hr2 := mk102_mk111_same_p r0 r2 q2 p (hlin _ hr0m _ hm2 (mk_distinct_forms.2.2.2.2.2.1 r0 p r2 q2 p))
        exact hmatch.1 (hr1.symm.trans hr2)
    have hlen_le3 : (pEdges p).length ≤ 3 :=
      (List.length_filterMap_le ..).trans (by simp)
    have hlen_ge2 : 2 ≤ (pEdges p).length := by
      cases hpe : pEdges p with
      | nil => rw [hpe] at hmem1; simp at hmem1
      | cons x xs =>
        cases xs with
        | nil =>
          rw [hpe] at hmem1 hmem2; simp at hmem1 hmem2
          exact (hne (hmem1.trans hmem2.symm)).elim
        | cons _ _ => simp
    have hcases : (pEdges p).length = 2 ∨ (pEdges p).length = 3 := by omega
    rcases hcases with h2 | h3
    · obtain ⟨e1, e2, heq2⟩ := List.length_eq_two.mp h2
      have hm2_mem : (e1, e2) ∈ m2s := List.mem_filterMap.mpr ⟨p, List.mem_finRange p, by
        simp [m2Opt, hno102, heq2]⟩
      have hfail := hno_m2 (e1, e2) hm2_mem
      rw [heq2] at hmem1 hmem2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem1 hmem2
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exact hne (h1.trans h2.symm)
      · rw [← h1, ← h2] at hfail; exact hfail hcol_eq.1 hcol_eq.2
      · rw [← h2, ← h1] at hfail; exact hfail hcol_eq.1.symm (fun h => hcol_eq.2 (hcol_eq.1.trans h))
      · exact hne (h1.trans h2.symm)
    · obtain ⟨q0, q1', q2', heq3⟩ := hpEdges_3 p h3
      have hm3_mem : (q0, q1', q2') ∈ m3s := List.mem_filterMap.mpr ⟨p, List.mem_finRange p, by
        simp [m3Opt, hno102, heq3]⟩
      obtain ⟨⟨hf01, hf02⟩, hf12⟩ := hno_m3 (q0, q1', q2') hm3_mem
      rw [heq3] at hmem1 hmem2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem1 hmem2
      rcases hmem1 with h1 | h1 | h1 <;> rcases hmem2 with h2 | h2 | h2
      all_goals try exact (hne (h1.trans h2.symm)).elim
      all_goals rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      · exact hf01 hcol_eq.1 hcol_eq.2
      · exact hf02 hcol_eq.1 hcol_eq.2
      · exact hf01 hcol_eq.1.symm (fun h => hcol_eq.2 (hcol_eq.1.trans h))
      · exact hf12 hcol_eq.1 hcol_eq.2
      · exact hf02 hcol_eq.1.symm (fun h => hcol_eq.2 (hcol_eq.1.trans h))
      · exact hf12 hcol_eq.1.symm (fun h => hcol_eq.2 (hcol_eq.1.trans h))
  have hproper : ∀ a ∈ base, ∀ b ∈ base, a ≠ b → a &&& b ≠ 0 → c0 a ≠ c0 b := by
    have hr_inj : ∀ r1 r2 : Fin 3, colB_r r1 = colB_r r2 → r1 = r2 := fun r1 r2 h => by
      have := congrArg Fin.val h; simp [colB_r] at this; exact Fin.ext (by omega)
    have h012_111_inter : ∀ r1 q1 r2 q2 p2, mk012 r1 q1 &&& mk111 r2 q2 p2 ≠ 0 → r1 ≠ r2 ∨ q1 = q2 := by decide +kernel
    have h012_rq_inter : ∀ r1 q1 r2 q2, mk012 r1 q1 &&& mkRQ r2 q2 ≠ 0 → r1 ≠ r2 ∨ q1 = q2 := by decide +kernel
    have h102_111_inter : ∀ r1 p1 r2 q2 p2, mk102 r1 p1 &&& mk111 r2 q2 p2 ≠ 0 → r1 ≠ r2 ∨ p1 = p2 := by decide +kernel
    have h102_rq_inter : ∀ r1 p1 r2 q2, mk102 r1 p1 &&& mkRQ r2 q2 ≠ 0 → r1 ≠ r2 := by decide +kernel
    have hmkR_111_inter : ∀ r1 r2 q2 p2, mkR r1 &&& mk111 r2 q2 p2 ≠ 0 → r1 ≠ r2 := by decide +kernel
    have hmkR_rq_inter : ∀ r1 r2 q2, mkR r1 &&& mkRQ r2 q2 ≠ 0 → r1 ≠ r2 := by decide +kernel
    have h111_inter : ∀ r1 q1 p1 r2 q2 p2, mk111 r1 q1 p1 &&& mk111 r2 q2 p2 ≠ 0 →
        r1 = r2 ∨ q1 = q2 ∨ p1 = p2 := by decide +kernel
    have h111_rq_inter : ∀ r1 q1 p1 r2 q2, mk111 r1 q1 p1 &&& mkRQ r2 q2 ≠ 0 →
        r1 = r2 ∨ q1 = q2 := by decide +kernel
    have hrq_rq_inter : ∀ r1 q1 r2 q2, mkRQ r1 q1 &&& mkRQ r2 q2 ≠ 0 →
        r1 = r2 ∨ q1 = q2 := by decide +kernel
    have hmkR_cov : (∀ r q, mkR r &&& mk012 r q = mkR r) ∧ (∀ r p, mkR r &&& mk102 r p = mkR r) := by decide +kernel
    have hR2_K34 : ∀ (u v : Nat),
        ((∃ r q, u = mk012 r q ∧ u ∈ tail) ∨ (∃ r p, u = mk102 r p ∧ u ∈ tail) ∨
         (∃ r, u = mkR r ∧ ∀ a ∈ tail, mkR r &&& a ≠ mkR r)) →
        ((∃ r q p, v = mk111 r q p ∧ v ∈ tail) ∨ (∃ r q, v = mkRQ r q ∧ ∀ a ∈ tail, mkRQ r q &&& a ≠ mkRQ r q)) →
        u &&& v ≠ 0 → c0 u ≠ c0 v := by
      intro u v hu hv huv heq
      rcases hu with ⟨r1, q1, rfl, hu1⟩ | ⟨r1, p1, rfl, hu1⟩ | ⟨r1, rfl, hu1⟩ <;>
      rcases hv with ⟨r2, q2, p2, rfl, hv1⟩ | ⟨r2, q2, rfl, hv1⟩
      · simp only [c0, hdec_b.1, hdec_b.2.2.2.1, ↓reduceIte] at heq
        by_cases hrr : r1 = r2
        · subst hrr
          have hqq : q1 = q2 := (h012_111_inter r1 q1 r1 q2 p2 huv).resolve_left (fun h => h rfl)
          subst hqq
          exact hno_t1 (r1, q1) (ht1_of_012 r1 q1 hu1) ((colB_properties i).1 r1 q1 |>.mp heq.symm)
        · exact (colB_properties i).2.1 r2 r1 q2 q2 (Ne.symm hrr) heq.symm
      · simp only [c0, hdec_b.1, hdec_b.2.2.2.2, ↓reduceIte] at heq
        by_cases hrr : r1 = r2
        · subst hrr
          have hqq : q1 = q2 := (h012_rq_inter r1 q1 r1 q2 huv).resolve_left (fun h => h rfl)
          subst hqq
          exact hno_t1 (r1, q1) (ht1_of_012 r1 q1 hu1) ((colB_properties i).1 r1 q1 |>.mp heq.symm)
        · exact (colB_properties i).2.1 r2 r1 q2 q2 (Ne.symm hrr) heq.symm
      · simp only [c0, hdec_b.2.1, hdec_b.2.2.2.1, ↓reduceIte] at heq
        by_cases hrr : r1 = r2
        · subst hrr
          have hpp : p1 = p2 := (h102_111_inter r1 p1 r1 q2 p2 huv).resolve_left (fun h => h rfl)
          subst hpp
          exact hno_t1 (r1, q2) (ht1_of_102_111 r1 q2 p1 hu1 hv1) ((colB_properties i).1 r1 q2 |>.mp heq.symm)
        · exact (colB_properties i).2.1 r2 r1 q2 q2 (Ne.symm hrr) heq.symm
      · simp only [c0, hdec_b.2.1, hdec_b.2.2.2.2, ↓reduceIte] at heq
        exact (colB_properties i).2.1 r2 r1 q2 q2 (Ne.symm (h102_rq_inter r1 p1 r2 q2 huv)) heq.symm
      · simp only [c0, hdec_b.2.2.1, hdec_b.2.2.2.1, ↓reduceIte] at heq
        exact (colB_properties i).2.1 r2 r1 q2 q2 (Ne.symm (hmkR_111_inter r1 r2 q2 p2 huv)) heq.symm
      · simp only [c0, hdec_b.2.2.1, hdec_b.2.2.2.2, ↓reduceIte] at heq
        exact (colB_properties i).2.1 r2 r1 q2 q2 (Ne.symm (hmkR_rq_inter r1 r2 q2 huv)) heq.symm
    intro a ha b hb hab hand
    rcases hbase_forms a ha with ha1 | ha2 | ha3 | ha4 | ha5 <;>
    rcases hbase_forms b hb with hb1 | hb2 | hb3 | hb4 | hb5
    · obtain ⟨r1, q1, rfl, h1⟩ := ha1; obtain ⟨r2, q2, rfl, h2⟩ := hb1
      simp only [c0, hdec_b.1, ↓reduceIte]; intro h; have := hr_inj r1 r2 h; subst this
      have h1' := hlin _ h1 _ h2 hab
      have h2' := mk012_incompat r1 q1 q2 (fun hq => hab (by rw [hq]))
      omega
    · obtain ⟨r1, q1, rfl, h1⟩ := ha1; obtain ⟨r2, p2, rfl, h2⟩ := hb2
      simp only [c0, hdec_b.1, hdec_b.2.1, ↓reduceIte]; intro h; have := hr_inj r1 r2 h; subst this
      have h1' := hlin _ h1 _ h2 hab; have h2' := mk012_mk102_incompat r1 q1 p2; omega
    · exact hR2_K34 a b (Or.inl ha1) (Or.inl hb3) hand
    · obtain ⟨r1, q1, rfl, h1⟩ := ha1; obtain ⟨r2, rfl, h2⟩ := hb4
      simp only [c0, hdec_b.1, hdec_b.2.2.1, ↓reduceIte]; intro h; have := hr_inj r1 r2 h; subst this
      exact h2 _ h1 (hmkR_cov.1 r1 q1)
    · exact hR2_K34 a b (Or.inl ha1) (Or.inr hb5) hand
    · obtain ⟨r1, p1, rfl, h1⟩ := ha2; obtain ⟨r2, q2, rfl, h2⟩ := hb1
      simp only [c0, hdec_b.2.1, hdec_b.1, ↓reduceIte]; intro h; have := hr_inj r1 r2 h; subst this
      have h1' := hlin _ h2 _ h1 hab.symm; have h2' := mk012_mk102_incompat r1 q2 p1; omega
    · obtain ⟨r1, p1, rfl, h1⟩ := ha2; obtain ⟨r2, p2, rfl, h2⟩ := hb2
      simp only [c0, hdec_b.2.1, ↓reduceIte]; intro h; have := hr_inj r1 r2 h; subst this
      have h1' := hlin _ h1 _ h2 hab
      have h2' := mk102_incompat r1 p1 p2 (fun hp => hab (by rw [hp]))
      omega
    · exact hR2_K34 a b (Or.inr (Or.inl ha2)) (Or.inl hb3) hand
    · obtain ⟨r1, p1, rfl, h1⟩ := ha2; obtain ⟨r2, rfl, h2⟩ := hb4
      simp only [c0, hdec_b.2.1, hdec_b.2.2.1, ↓reduceIte]; intro h; have := hr_inj r1 r2 h; subst this
      exact h2 _ h1 (hmkR_cov.2 r1 p1)
    · exact hR2_K34 a b (Or.inr (Or.inl ha2)) (Or.inr hb5) hand
    · rw [Nat.and_comm] at hand; exact (hR2_K34 b a (Or.inl hb1) (Or.inl ha3) hand).symm
    · rw [Nat.and_comm] at hand; exact (hR2_K34 b a (Or.inr (Or.inl hb2)) (Or.inl ha3) hand).symm
    · obtain ⟨r1, q1, p1, rfl, h1⟩ := ha3; obtain ⟨r2, q2, p2, rfl, h2⟩ := hb3
      simp only [c0, hdec_b.2.2.2.1]
      have hrq_ne : (r1, q1) ≠ (r2, q2) := by
        intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have h1' := hlin _ h1 _ h2 hab
        have h2' := mk111_same_rq_incompat r1 q1 p1 p2 (fun hp => hab (by rw [hp]))
        omega
      rcases h111_inter r1 q1 p1 r2 q2 p2 hand with rfl | rfl | rfl
      · exact (colB_properties i).2.2.1 r1 r1 q1 q2 (Or.inl rfl) hrq_ne
      · exact (colB_properties i).2.2.1 r1 r2 q1 q1 (Or.inr rfl) hrq_ne
      · exact h111_same_p_col r1 r2 q1 q2 p1 h1 h2 hrq_ne
    · rw [Nat.and_comm] at hand; exact (hR2_K34 b a (Or.inr (Or.inr hb4)) (Or.inl ha3) hand).symm
    · obtain ⟨r1, q1, p1, rfl, h1⟩ := ha3; obtain ⟨r2, q2, rfl, h2⟩ := hb5
      simp only [c0, hdec_b.2.2.2.1, hdec_b.2.2.2.2]
      have hrq_ne : (r1, q1) ≠ (r2, q2) := by
        intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact h2 _ h1 (q_rep_facts.2.1 r1 q1 p1).2.2.2.1
      exact (colB_properties i).2.2.1 r1 r2 q1 q2 (h111_rq_inter r1 q1 p1 r2 q2 hand) hrq_ne
    · obtain ⟨r1, rfl, h1⟩ := ha4; obtain ⟨r2, q2, rfl, h2⟩ := hb1
      simp only [c0, hdec_b.2.2.1, hdec_b.1, ↓reduceIte]; intro h; have := hr_inj r1 r2 h; subst this
      exact h1 _ h2 (hmkR_cov.1 r1 q2)
    · obtain ⟨r1, rfl, h1⟩ := ha4; obtain ⟨r2, p2, rfl, h2⟩ := hb2
      simp only [c0, hdec_b.2.2.1, hdec_b.2.1, ↓reduceIte]; intro h; have := hr_inj r1 r2 h; subst this
      exact h1 _ h2 (hmkR_cov.2 r1 p2)
    · exact hR2_K34 a b (Or.inr (Or.inr ha4)) (Or.inl hb3) hand
    · obtain ⟨r1, rfl, _⟩ := ha4; obtain ⟨r2, rfl, _⟩ := hb4
      simp only [c0, hdec_b.2.2.1, ↓reduceIte]; intro h; exact hab (by rw [hr_inj r1 r2 h])
    · exact hR2_K34 a b (Or.inr (Or.inr ha4)) (Or.inr hb5) hand
    · rw [Nat.and_comm] at hand; exact (hR2_K34 b a (Or.inl hb1) (Or.inr ha5) hand).symm
    · rw [Nat.and_comm] at hand; exact (hR2_K34 b a (Or.inr (Or.inl hb2)) (Or.inr ha5) hand).symm
    · obtain ⟨r1, q1, rfl, h1⟩ := ha5; obtain ⟨r2, q2, p2, rfl, h2⟩ := hb3
      simp only [c0, hdec_b.2.2.2.2, hdec_b.2.2.2.1]
      have hrq_ne : (r1, q1) ≠ (r2, q2) := by
        intro heq; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact h1 _ h2 (q_rep_facts.2.1 r1 q1 p2).2.2.2.1
      rw [Nat.and_comm] at hand
      exact (colB_properties i).2.2.1 r1 r2 q1 q2
        (Or.imp Eq.symm Eq.symm (h111_rq_inter r2 q2 p2 r1 q1 hand)) hrq_ne
    · rw [Nat.and_comm] at hand; exact (hR2_K34 b a (Or.inr (Or.inr hb4)) (Or.inr ha5) hand).symm
    · obtain ⟨r1, q1, rfl, _⟩ := ha5; obtain ⟨r2, q2, rfl, _⟩ := hb5
      simp only [c0, hdec_b.2.2.2.2]
      have hrq_ne : (r1, q1) ≠ (r2, q2) := fun heq => by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hab rfl
      exact (colB_properties i).2.2.1 r1 r2 q1 q2 (hrq_rq_inter r1 q1 r2 q2 hand) hrq_ne
  refine paint_of_base c0 ?_ hproper ?_ noP_base (missing_le_three hlen hnd htri hlin)
    (slots_ge_twelve htri hlin c0)
  · intro b hb
    rcases hbase_forms b hb with ⟨r, q, rfl, _⟩ | ⟨r, p, rfl, _⟩ | ⟨r, q, p, rfl, _⟩ | ⟨r, rfl, _⟩ | ⟨r, q, rfl, _⟩
    · exact mk_not_0.1 r q
    · exact mk_not_0.2.1 r p
    · exact mk_not_0.2.2 r q p
    · exact (by decide +kernel : ∀ r, mkR r ≠ 3968 ∧ mkR r ≠ 120) r
    · exact (by decide +kernel : ∀ r q, mkRQ r q ≠ 3968 ∧ mkRQ r q ≠ 120) r q
  · intro a ha
    simp only [E19OnePentadCore.required, List.cons_append, List.mem_cons] at ha
    rcases ha with rfl | rfl | ha
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ha)

theorem branch120_direct : E19OnePentadCore.Branch 120 := by
  intro tail hs _
  have hlo : 7 ≤ tail.length := by
    have := E19OnePentadCore.Shape.lo hs
    simp only [List.cons_append, List.nil_append, List.length_cons] at this; omega
  have hhi : tail.length ≤ 8 := by
    have h1 := E19OnePentadCore.Shape.hi hs
    have hnq := E19OnePentadCore.Shape.noQuad hs
    simp only [List.cons_append, List.nil_append, List.length_cons] at h1 hnq
    by_contra hgt
    have h11 : tail.length + 1 + 1 = 11 := by omega
    have h4 : E19OnePentadCore.count12 120 = 4 := by decide
    exact hnq h11 120 (by simp) h4
  have hnd_all := E19OnePentadCore.Shape.nodup hs
  simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons] at hnd_all
  obtain ⟨h3968_not, h120_not, hnd⟩ := hnd_all
  have hpw := E19OnePentadCore.Shape.linear hs
  simp only [List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons] at hpw
  obtain ⟨hlin3968, hlin120, hlin_tail⟩ := hpw
  have hlin : ∀ a ∈ tail, ∀ b ∈ tail, a ≠ b → E19OnePentadCore.count12 (a &&& b) ≤ 1 := by
    intro a ha b hb hab
    have hgen : ∀ l : List Nat, (l.Pairwise fun x y => E19OnePentadCore.count12 (x &&& y) ≤ 1) →
        ∀ x ∈ l, ∀ y ∈ l, x ≠ y → E19OnePentadCore.count12 (x &&& y) ≤ 1 := by
      intro l hl
      induction l with
      | nil => intro _ hx; simp at hx
      | cons z zs ih =>
        obtain ⟨hz, hzs⟩ := List.pairwise_cons.mp hl
        intro x hx y hy hxy
        rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
        · exact (hxy rfl).elim
        · exact hz y hy'
        · rw [Nat.and_comm]; exact hz x hx'
        · exact ih hzs x hx' y hy' hxy
    exact hgen tail hlin_tail a ha b hb hab
  have htri : ∀ b ∈ tail, b = 7 ∨ (∃ r q, b = mk012 r q) ∨ (∃ r p, b = mk102 r p) ∨ (∃ r q p, b = mk111 r q p) := by
    intro b hb
    have hmem : b ∈ [3968, 120] ++ tail := by simp [hb]
    have hbd := E19OnePentadCore.Shape.bound hs b hmem
    have hsz := E19OnePentadCore.Shape.size hs b hmem
    have hne3968 : b ≠ 3968 := fun h => h3968_not (Or.inr (h ▸ hb))
    have hne120 : b ≠ 120 := fun h => h120_not (h ▸ hb)
    have h3 : E19OnePentadCore.count12 b = 3 := by
      rcases hsz with h | h | h
      · exact h
      · exfalso
        have hq := E19OnePentadCore.Shape.quad hs 120 b (by simp) hmem (by decide) h
        exact hne120 hq.symm
      · exact (hne3968 h).elim
    have hlp : E19OnePentadCore.count12 (3968 &&& b) ≤ 1 := hlin3968 b (Or.inr hb)
    have hlq : E19OnePentadCore.count12 (120 &&& b) ≤ 1 := hlin120 b hb
    exact valid_triple_cases hbd h3 hlp hlq
  by_cases h7 : 7 ∈ tail
  · exact branch120_caseA hlo hhi hnd h7 htri hlin
  · exact branch120_caseB hlo hhi hnd h7 htri hlin

end E19Branch120Struct

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1.H2 :=
  E19Branch120Struct.branch120_direct

