import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos23.erdos_23.variants.n5.R3.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @theSoenke

/-!
Reduction `Erdos23.erdos_23.variants.n5.R3.H2.R1.H2.R1.H2.R1.H2.R1` of step
`Erdos23.erdos_23.variants.n5.R3.H2.R1.H2.R1.H2.R1.H2` (`Fin 24`, dense with minimum degree `≤ 7`).

For every maximal triangle-free graph `H` on `Fin 24` satisfying the `H2` hypotheses with `d ≤ 8`,
we prove:
- `H` contains a `C_5` (using maximality and `noC5`),
- `H` has no homomorphism to the Grötzsch graph (via the 5 edge-disjoint 4-edge cuts plus the
  inner-`C_5` cut, certified over all `D_5`-canonical fiber profiles by a kernel-verified Farkas
  certificate, with zero fibers on vertex `10` folding to `C_5` and zero fibers on `0..4` folding
  to `W_8`),
- an improved edge-cut obstruction: for every edge `uv` and every 2-coloring `cR` of
  `R = (N(u) ∪ N(v))ᶜ`, `52 - 2 * (d / 2) ≤ bad(H[R], cR) + e(R, N(u) ∪ N(v))`,
- `d(u) + d(v) ≤ 19` for every edge `uv` (eliminating `d(u) + d(v) = 20` across all `d ≤ 8` via
  4-vertex bipartiteness when `e(R) ≥ 1` and pure algebraic bounds on the 3-coloring `(A, B, R)`
  when `e(R) = 0`),
- `e(H) ≤ 111` for all `d ≤ 8` (via independence of `V_{≥ 10}` and `δ(H) ≤ 7`),
- `Δ(H) ≤ 11` when `d = 8`.

Eliminating the parameter `d` splits the step into three parameter-free subgoals:
- `H1` (`d = 8`, `δ(H) = 7`, `Δ(H) ≤ 11`, `92 ≤ e(H) ≤ 111`, goal `bad24 H c ≤ 42`),
- `H2` (`d ∈ {6, 7}`, `δ(H) ∈ {5, 6, 7}`, `93 ≤ e(H) ≤ 111`, goal `bad24 H c ≤ 44`),
- `H3` (`d ≤ 5`, `δ(H) ≤ 7`, `95 ≤ e(H) ≤ 111`, goal `bad24 H c ≤ 46`).
-/

section ReductionCore
open Finset SimpleGraph
open scoped Classical

private noncomputable def bad24 (H : SimpleGraph (Fin 24)) (c : Fin 24 → Bool) : ℕ :=
  ∑ u, ∑ v, if H.Adj u v ∧ c u = c v then 1 else 0

private lemma tf24 {H : SimpleGraph (Fin 24)} (h : H.CliqueFree 3) {a b c : Fin 24}
    (hab : H.Adj a b) (hac : H.Adj a c) (hbc : H.Adj b c) : False :=
  h {a, b, c} (is3Clique_triple_iff.2 ⟨hab, hac, hbc⟩)

private lemma bad24_even (H : SimpleGraph (Fin 24)) (c : Fin 24 → Bool) :
    2 ∣ bad24 H c := by
  have h := R3H2Dense24.bad24_eq_twice_card H c
  change bad24 H c = _ at h
  rw [h]
  exact dvd_mul_right _ _

/- ## Part 1: Grötzsch homomorphism cut (`≤ 42`) -/

private def Adj8 (i j : Fin 8) : Prop := j = i + 3 ∨ j = i + 4 ∨ j = i + 5
private instance (i j : Fin 8) : Decidable (Adj8 i j) := by unfold Adj8; infer_instance

private def GAdj (a b : Fin 11) : Prop :=
  ((a.val < 5 ∨ b.val < 5) ∧ a.val < 10 ∧ b.val < 10 ∧
    ((a.val + 1) % 5 = b.val % 5 ∨ (b.val + 1) % 5 = a.val % 5)) ∨
  (a.val = 10 ∧ 5 ≤ b.val ∧ b.val < 10) ∨
  (b.val = 10 ∧ 5 ≤ a.val ∧ a.val < 10)

private instance (a b : Fin 11) : Decidable (GAdj a b) := by unfold GAdj; infer_instance

private def foldG10 (a : Fin 11) : Fin 5 := ⟨a.val % 5, Nat.mod_lt _ (by decide)⟩

private lemma foldG10_ok : ∀ a b : Fin 11, a ≠ 10 → b ≠ 10 → GAdj a b →
    foldG10 a + 1 = foldG10 b ∨ foldG10 b + 1 = foldG10 a := by decide +kernel

private def foldG0 (a : Fin 11) : Fin 8 := ![0, 0, 3, 7, 2, 5, 6, 4, 6, 4, 1] a

private lemma foldG0_ok : ∀ a b : Fin 11, a ≠ 0 → b ≠ 0 → GAdj a b →
    Adj8 (foldG0 a) (foldG0 b) := by decide +kernel

private def rotG (s : Fin 5) (a : Fin 11) : Fin 11 :=
  if a.val < 5 then ⟨(a.val + s.val) % 5, by omega⟩
  else if a.val < 10 then ⟨5 + (a.val - 5 + s.val) % 5, by omega⟩
  else 10

private def refG (a : Fin 11) : Fin 11 :=
  if a.val < 5 then ⟨(5 - a.val) % 5, by omega⟩
  else if a.val < 10 then ⟨5 + (5 - (a.val - 5)) % 5, by omega⟩
  else 10

private lemma rotG_adj : ∀ s : Fin 5, ∀ a b : Fin 11, GAdj a b → GAdj (rotG s a) (rotG s b) := by
  decide +kernel

private lemma refG_adj : ∀ a b : Fin 11, GAdj a b → GAdj (refG a) (refG b) := by
  decide +kernel

private lemma rotG_zero_ne : ∀ s : Fin 5, ∀ a : Fin 11,
    a ≠ ⟨s.val, by omega⟩ → rotG (-s) a ≠ 0 := by decide +kernel

private lemma rotG_bijective (s : Fin 5) : Function.Bijective (rotG s) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, rfl⟩
  have h : ∀ s : Fin 5, ∀ a b : Fin 11, rotG s a = rotG s b → a = b := by decide +kernel
  exact h s

private lemma refG_bijective : Function.Bijective refG := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, rfl⟩
  have h : ∀ a b : Fin 11, refG a = refG b → a = b := by decide +kernel
  exact h

private lemma rotG_val_lt5 : ∀ s : Fin 5, ∀ k : Fin 5,
    rotG (-s) ⟨(k.val + s.val) % 5, by omega⟩ = ⟨k.val, by omega⟩ := by decide +kernel

private lemma rotG_10 : ∀ s : Fin 5, rotG s 10 = 10 := by decide +kernel

private lemma refG_vals :
    refG 0 = 0 ∧ refG 1 = 4 ∧ refG 2 = 3 ∧ refG 3 = 2 ∧ refG 4 = 1 ∧ refG 10 = 10 := by
  decide +kernel

private def cutG (s : Fin 5) : Fin 11 → Bool :=
  match s with
  | 0 => ![false, false, true, false, true, true, true, true, false, true, false]
  | 1 => ![true, false, false, true, false, true, true, true, true, false, false]
  | 2 => ![false, true, false, false, true, false, true, true, true, true, false]
  | 3 => ![true, false, true, false, false, true, false, true, true, true, false]
  | 4 => ![false, true, false, true, false, true, true, false, true, true, false]

private def cutGin : Fin 11 → Bool :=
  ![false, false, false, false, false, true, true, true, true, true, false]

private def costG (w : Fin 11 → ℕ) (s : Fin 5) : ℕ :=
  match s with
  | 0 => w 0 * w 1 + w 5 * w 4 + w 6 * w 2 + w 10 * w 8
  | 1 => w 1 * w 2 + w 6 * w 0 + w 7 * w 3 + w 10 * w 9
  | 2 => w 2 * w 3 + w 7 * w 1 + w 8 * w 4 + w 10 * w 5
  | 3 => w 3 * w 4 + w 8 * w 2 + w 9 * w 0 + w 10 * w 6
  | 4 => w 4 * w 0 + w 5 * w 1 + w 9 * w 3 + w 10 * w 7

private def costGin (w : Fin 11 → ℕ) : ℕ :=
  w 0 * w 1 + w 1 * w 2 + w 2 * w 3 + w 3 * w 4 + w 4 * w 0

private def cutPairsG (s : Fin 5) : Finset (Fin 11 × Fin 11) :=
  match s with
  | 0 => {(0, 1), (1, 0), (5, 4), (4, 5), (6, 2), (2, 6), (10, 8), (8, 10)}
  | 1 => {(1, 2), (2, 1), (6, 0), (0, 6), (7, 3), (3, 7), (10, 9), (9, 10)}
  | 2 => {(2, 3), (3, 2), (7, 1), (1, 7), (8, 4), (4, 8), (10, 5), (5, 10)}
  | 3 => {(3, 4), (4, 3), (8, 2), (2, 8), (9, 0), (0, 9), (10, 6), (6, 10)}
  | 4 => {(4, 0), (0, 4), (5, 1), (1, 5), (9, 3), (3, 9), (10, 7), (7, 10)}

private def cutPairsGin : Finset (Fin 11 × Fin 11) :=
  {(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (4, 0), (0, 4)}

private lemma mem_cutPairsG : ∀ s : Fin 5, ∀ a b : Fin 11,
    (a, b) ∈ cutPairsG s ↔ GAdj a b ∧ cutG s a = cutG s b := by decide +kernel

private lemma mem_cutPairsGin : ∀ a b : Fin 11,
    (a, b) ∈ cutPairsGin ↔ GAdj a b ∧ cutGin a = cutGin b := by decide +kernel

private lemma expandG (w : Fin 11 → ℕ) (s : Fin 5) :
    (∑ a : Fin 11, ∑ b : Fin 11,
      w a * w b * (if GAdj a b ∧ cutG s a = cutG s b then 1 else 0)) =
      2 * costG w s := by
  rw [← Fintype.sum_prod_type']
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have hfilt : univ.filter (fun p : Fin 11 × Fin 11 => GAdj p.1 p.2 ∧ cutG s p.1 = cutG s p.2) =
      cutPairsG s := by
    ext ⟨a, b⟩; simp [mem_cutPairsG]
  rw [hfilt]
  unfold cutPairsG costG
  fin_cases s <;>
    simp (disch := decide) only [sum_insert, sum_singleton] <;>
    ring

private lemma expandGin (w : Fin 11 → ℕ) :
    (∑ a : Fin 11, ∑ b : Fin 11,
      w a * w b * (if GAdj a b ∧ cutGin a = cutGin b then 1 else 0)) =
      2 * costGin w := by
  rw [← Fintype.sum_prod_type']
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  have hfilt : univ.filter (fun p : Fin 11 × Fin 11 => GAdj p.1 p.2 ∧ cutGin p.1 = cutGin p.2) =
      cutPairsGin := by
    ext ⟨a, b⟩; simp [mem_cutPairsGin]
  rw [hfilt]
  unfold cutPairsGin costGin
  simp (disch := decide) only [sum_insert, sum_singleton]
  ring

private lemma sum_fin11 (w : Fin 11 → ℕ) :
    ∑ a : Fin 11, w a =
      w 0 + w 1 + w 2 + w 3 + w 4 + (w 5 + w 6 + w 7 + w 8 + w 9) + w 10 := by
  have hu : (univ : Finset (Fin 11)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [hu]
  simp (disch := decide) only [sum_insert, sum_singleton]
  omega

private def gWeights : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 1, 1, 1, 1), (1, 2, 0, 0, 2), (1, 2, 1, 1, 1), (2, 1, 0, 0, 1), (1, 2, 1, 1, 2),
   (1, 1, 0, 0, 1), (2, 1, 1, 2, 1), (1, 2, 0, 2, 1), (2, 2, 1, 2, 2), (2, 2, 0, 2, 1),
   (2, 1, 2, 0, 1), (0, 2, 1, 1, 2), (2, 2, 2, 0, 1), (2, 1, 1, 2, 2), (1, 2, 0, 2, 2),
   (2, 2, 1, 2, 0), (1, 1, 1, 0, 1), (2, 2, 1, 1, 2), (2, 2, 1, 2, 1), (0, 0, 1, 1, 2),
   (1, 1, 2, 0, 2), (1, 2, 0, 0, 1), (1, 2, 1, 2, 1), (2, 1, 2, 0, 2), (0, 0, 0, 0, 1),
   (0, 0, 0, 1, 2), (1, 1, 0, 0, 0), (1, 1, 1, 0, 2), (1, 2, 0, 1, 1), (2, 1, 1, 1, 0),
   (2, 3, 2, 3, 3), (4, 3, 3, 4, 3), (2, 3, 3, 1, 3), (3, 2, 0, 0, 0), (0, 0, 0, 2, 3),
   (2, 2, 0, 3, 1), (2, 2, 1, 3, 0), (3, 4, 0, 3, 0)]

private def killsG (u : ℕ × ℕ × ℕ × ℕ × ℕ) (x0 x1 x2 x3 x4 z Y : ℕ) : Bool :=
  let (u0, u1, u2, u3, u4) := u
  let c0 := u0 * x4 + u2 * z + u4 * x1
  let c1 := u0 * x2 + u1 * x0 + u3 * z
  let c2 := u1 * x3 + u2 * x1 + u4 * z
  let c3 := u0 * z + u2 * x4 + u3 * x2
  let c4 := u1 * z + u3 * x0 + u4 * x3
  let m := max c0 (max c1 (max c2 (max c3 c4)))
  decide (u0 * (x0 * x1) + u1 * (x1 * x2) + u2 * (x2 * x3) + u3 * (x3 * x4) + u4 * (x4 * x0) +
    Y * m < 22 * (u0 + u1 + u2 + u3 + u4))

private def checkG_xz (x0 x1 x2 x3 x4 z Y : ℕ) : Bool :=
  decide (x0 * x1 + x1 * x2 + x2 * x3 + x3 * x4 + x4 * x0 < 22) ||
  gWeights.any (fun u => killsG u x0 x1 x2 x3 x4 z Y)

private def allNatRange (lo hi : ℕ) (p : ℕ → Bool) : Bool :=
  let rec go (k : ℕ) (cur : ℕ) : Bool :=
    match k with
    | 0 => true
    | k' + 1 => p cur && go k' (cur + 1)
  go (hi + 1 - lo) lo

private lemma allNatRange_get {lo hi x : ℕ} {p : ℕ → Bool}
    (h : allNatRange lo hi p = true) (hlo : lo ≤ x) (hhi : x ≤ hi) : p x = true := by
  unfold allNatRange at h
  suffices ∀ k cur, allNatRange.go p k cur = true → cur ≤ x → x < cur + k → p x = true from
    this (hi + 1 - lo) lo h hlo (by omega)
  intro k
  induction k with
  | zero => intro cur _ h1 h2; omega
  | succ k ih =>
    intro cur hgo h1 h2
    simp only [allNatRange.go, Bool.and_eq_true] at hgo
    by_cases hEq : cur = x
    · subst hEq; exact hgo.1
    · exact ih (cur + 1) hgo.2 (by omega) (by omega)

private def checkG_x0 (x0 : ℕ) : Bool :=
  allNatRange x0 (23 - x0) fun x1 =>
  allNatRange x0 (23 - x0 - x1) fun x2 =>
  allNatRange x0 (23 - x0 - x1 - x2) fun x3 =>
  allNatRange x1 (23 - x0 - x1 - x2 - x3) fun x4 =>
    let X := x0 + x1 + x2 + x3 + x4
    if 24 ≤ X then true
    else allNatRange 1 (24 - X) fun z => checkG_xz x0 x1 x2 x3 x4 z (24 - X - z)

private lemma certG_1 : checkG_x0 1 = true := by decide +kernel
private lemma certG_2 : checkG_x0 2 = true := by decide +kernel
private lemma certG_3 : checkG_x0 3 = true := by decide +kernel
private lemma certG_4 : checkG_x0 4 = true := by decide +kernel

private lemma killsG_sound {u : ℕ × ℕ × ℕ × ℕ × ℕ} {w : Fin 11 → ℕ}
    (hsum : ∑ a : Fin 11, w a = 24)
    (hk : killsG u (w 0) (w 1) (w 2) (w 3) (w 4) (w 10)
      (24 - (w 0 + w 1 + w 2 + w 3 + w 4) - w 10) = true) :
    ∃ s : Fin 5, costG w s ≤ 21 := by
  rcases u with ⟨u0, u1, u2, u3, u4⟩
  have h11 := sum_fin11 w
  have hY : w 5 + w 6 + w 7 + w 8 + w 9 = 24 - (w 0 + w 1 + w 2 + w 3 + w 4) - w 10 := by omega
  simp only [killsG, decide_eq_true_eq] at hk
  rw [← hY] at hk
  by_contra hno
  push Not at hno
  have h0 : 22 ≤ costG w 0 := hno 0
  have h1 : 22 ≤ costG w 1 := hno 1
  have h2 : 22 ≤ costG w 2 := hno 2
  have h3 : 22 ≤ costG w 3 := hno 3
  have h4 : 22 ≤ costG w 4 := hno 4
  have hcomb : 22 * (u0 + u1 + u2 + u3 + u4) ≤
      u0 * costG w 0 + u1 * costG w 1 + u2 * costG w 2 + u3 * costG w 3 + u4 * costG w 4 := by
    calc 22 * (u0 + u1 + u2 + u3 + u4)
        = u0 * 22 + u1 * 22 + u2 * 22 + u3 * 22 + u4 * 22 := by ring
      _ ≤ u0 * costG w 0 + u1 * costG w 1 + u2 * costG w 2 + u3 * costG w 3 + u4 * costG w 4 := by
          gcongr
  set c0 := u0 * w 4 + u2 * w 10 + u4 * w 1
  set c1 := u0 * w 2 + u1 * w 0 + u3 * w 10
  set c2 := u1 * w 3 + u2 * w 1 + u4 * w 10
  set c3 := u0 * w 10 + u2 * w 4 + u3 * w 2
  set c4 := u1 * w 10 + u3 * w 0 + u4 * w 3
  set m := max c0 (max c1 (max c2 (max c3 c4)))
  have hm0 : c0 ≤ m := le_max_left _ _
  have hm1 : c1 ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have hm2 : c2 ≤ m := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hm3 : c3 ≤ m := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hm4 : c4 ≤ m := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hid : u0 * costG w 0 + u1 * costG w 1 + u2 * costG w 2 + u3 * costG w 3 + u4 * costG w 4 =
      u0 * (w 0 * w 1) + u1 * (w 1 * w 2) + u2 * (w 2 * w 3) + u3 * (w 3 * w 4) + u4 * (w 4 * w 0) +
      (c0 * w 5 + c1 * w 6 + c2 * w 7 + c3 * w 8 + c4 * w 9) := by
    simp only [costG, c0, c1, c2, c3, c4]; ring
  have hle : c0 * w 5 + c1 * w 6 + c2 * w 7 + c3 * w 8 + c4 * w 9 ≤
      (w 5 + w 6 + w 7 + w 8 + w 9) * m := by
    calc c0 * w 5 + c1 * w 6 + c2 * w 7 + c3 * w 8 + c4 * w 9
        ≤ m * w 5 + m * w 6 + m * w 7 + m * w 8 + m * w 9 := by gcongr
      _ = (w 5 + w 6 + w 7 + w 8 + w 9) * m := by ring
  omega

private lemma small_costG_canon (w : Fin 11 → ℕ) (hsum : ∑ a : Fin 11, w a = 24)
    (hx0 : 1 ≤ w 0) (hz : 1 ≤ w 10)
    (hmin1 : w 0 ≤ w 1) (hmin2 : w 0 ≤ w 2) (hmin3 : w 0 ≤ w 3) (hmin4 : w 0 ≤ w 4)
    (h14 : w 1 ≤ w 4) :
    costGin w ≤ 21 ∨ ∃ s : Fin 5, costG w s ≤ 21 := by
  have h11 := sum_fin11 w
  have hx0_le4 : w 0 ≤ 4 := by omega
  have hcert : checkG_x0 (w 0) = true := by
    have : w 0 = 1 ∨ w 0 = 2 ∨ w 0 = 3 ∨ w 0 = 4 := by omega
    rcases this with h | h | h | h <;> rw [h]
    · exact certG_1
    · exact certG_2
    · exact certG_3
    · exact certG_4
  have h1 := allNatRange_get hcert hmin1 (by omega)
  have h2 := allNatRange_get h1 hmin2 (by omega)
  have h3 := allNatRange_get h2 hmin3 (by omega)
  have h4 := allNatRange_get h3 h14 (by omega)
  have hlt24 : ¬ 24 ≤ w 0 + w 1 + w 2 + w 3 + w 4 := by omega
  simp only [hlt24, ↓reduceIte] at h4
  have h5 := allNatRange_get h4 hz (by omega)
  simp only [checkG_xz, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at h5
  rcases h5 with hin | ⟨u, _, hu⟩
  · left; unfold costGin; omega
  · right; exact killsG_sound hsum hu

private lemma grotzsch_cut24 (H : SimpleGraph (Fin 24))
    (hnoC5 : ∀ y : Fin 24, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → H.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u)
    (hnoW8 : ¬ ∃ f : Fin 24 → Fin 8, ∀ u v, H.Adj u v → Adj8 (f u) (f v))
    (f : Fin 24 → Fin 11) (hf : ∀ u v, H.Adj u v → GAdj (f u) (f v)) :
    ∃ c : Fin 24 → Bool, bad24 H c ≤ 42 := by
  let fiber (g : Fin 24 → Fin 11) (a : Fin 11) : ℕ := (univ.filter (fun u : Fin 24 => g u = a)).card
  have hsum_fiber : ∀ g : Fin 24 → Fin 11, ∑ a : Fin 11, fiber g a = 24 := fun g => by
    have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin 24)))
      (t := (univ : Finset (Fin 11))) (f := g) (fun _ _ => mem_univ _)
    simpa [fiber] using h.symm
  have hpos10 : 1 ≤ fiber f 10 := by
    by_contra h0
    have hnone : ∀ u : Fin 24, f u ≠ 10 := by
      intro u hu
      have hpos : 0 < fiber f 10 := card_pos.2 ⟨u, mem_filter.2 ⟨mem_univ _, hu⟩⟩
      omega
    exact hnoC5 0 ⟨fun u => foldG10 (f u), fun u v _ _ huv =>
      foldG10_ok (f u) (f v) (hnone u) (hnone v) (hf u v huv)⟩
  have hpos5 : ∀ s : Fin 5, 1 ≤ fiber f ⟨s.val, by omega⟩ := by
    intro s
    by_contra h0
    have hnone : ∀ u : Fin 24, f u ≠ ⟨s.val, by omega⟩ := by
      intro u hu
      have hpos : 0 < fiber f ⟨s.val, by omega⟩ := card_pos.2 ⟨u, mem_filter.2 ⟨mem_univ _, hu⟩⟩
      omega
    exact hnoW8 ⟨fun u => foldG0 (rotG (-s) (f u)), fun u v huv =>
      foldG0_ok _ _ (rotG_zero_ne s (f u) (hnone u)) (rotG_zero_ne s (f v) (hnone v))
        (rotG_adj (-s) (f u) (f v) (hf u v huv))⟩
  obtain ⟨s, -, hsmin⟩ := exists_min_image (univ : Finset (Fin 5))
    (fun k : Fin 5 => fiber f ⟨k.val, by omega⟩) univ_nonempty
  let f1 : Fin 24 → Fin 11 := fun u => rotG (-s) (f u)
  have hf1 : ∀ u v, H.Adj u v → GAdj (f1 u) (f1 v) :=
    fun u v huv => rotG_adj (-s) (f u) (f v) (hf u v huv)
  have hrot_eq : ∀ k : Fin 5, fiber f1 ⟨k.val, by omega⟩ =
      fiber f ⟨(k.val + s.val) % 5, by omega⟩ := by
    intro k
    have hbij := (rotG_bijective (-s)).1
    have hval := rotG_val_lt5 s k
    apply congrArg Finset.card; ext u
    simp only [mem_filter, mem_univ, true_and, f1]
    constructor
    · intro h; exact hbij (h.trans hval.symm)
    · intro h; rw [h]; exact hval
  have hrot10 : fiber f1 10 = fiber f 10 := by
    have hbij := (rotG_bijective (-s)).1
    have h10 := rotG_10 (-s)
    apply congrArg Finset.card; ext u
    simp only [mem_filter, mem_univ, true_and, f1]
    constructor
    · intro h; exact hbij (h.trans h10.symm)
    · intro h; rw [h]; exact h10
  have hf1_min : ∀ k : Fin 5, fiber f1 0 ≤ fiber f1 ⟨k.val, by omega⟩ := by
    intro k
    have h0 := hrot_eq 0
    have hk := hrot_eq k
    have hs0 : (⟨((0 : Fin 5).val + s.val) % 5, by omega⟩ : Fin 11) = ⟨s.val, by omega⟩ := by
      ext; simp [Nat.mod_eq_of_lt s.isLt]
    rw [hs0] at h0
    change fiber f1 ⟨(0 : Fin 5).val, by omega⟩ ≤ _
    rw [h0, hk]
    exact hsmin ⟨(k.val + s.val) % 5, Nat.mod_lt _ (by decide)⟩ (mem_univ _)
  have hf1_pos0 : 1 ≤ fiber f1 0 := by
    have h0 := hrot_eq 0
    have hs0 : (⟨((0 : Fin 5).val + s.val) % 5, by omega⟩ : Fin 11) = ⟨s.val, by omega⟩ := by
      ext; simp [Nat.mod_eq_of_lt s.isLt]
    rw [hs0] at h0
    change 1 ≤ fiber f1 ⟨(0 : Fin 5).val, by omega⟩
    rw [h0]
    exact hpos5 s
  have hf1_pos10 : 1 ≤ fiber f1 10 := by rw [hrot10]; exact hpos10
  -- Choose f2 = f1 or refG ∘ f1 so that fiber f2 1 ≤ fiber f2 4
  have hex_f2 : ∃ f2 : Fin 24 → Fin 11, (∀ u v, H.Adj u v → GAdj (f2 u) (f2 v)) ∧
      1 ≤ fiber f2 0 ∧ 1 ≤ fiber f2 10 ∧
      fiber f2 0 ≤ fiber f2 1 ∧ fiber f2 0 ≤ fiber f2 2 ∧
      fiber f2 0 ≤ fiber f2 3 ∧ fiber f2 0 ≤ fiber f2 4 ∧
      fiber f2 1 ≤ fiber f2 4 := by
    by_cases h14 : fiber f1 1 ≤ fiber f1 4
    · exact ⟨f1, hf1, hf1_pos0, hf1_pos10, hf1_min 1, hf1_min 2, hf1_min 3, hf1_min 4, h14⟩
    · refine ⟨fun u => refG (f1 u), fun u v huv => refG_adj _ _ (hf1 u v huv), ?_⟩
      have href_eq : ∀ a b : Fin 11, refG a = b →
          fiber (fun u => refG (f1 u)) b = fiber f1 a := by
        intro a b hab
        apply congrArg Finset.card; ext u
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => refG_bijective.1 (h.trans hab.symm), fun h => by rw [h, hab]⟩
      have hv := refG_vals
      rw [href_eq 0 0 hv.1, href_eq 10 10 hv.2.2.2.2.2, href_eq 4 1 hv.2.2.2.2.1,
        href_eq 3 2 hv.2.2.2.1, href_eq 2 3 hv.2.2.1, href_eq 1 4 hv.2.1]
      exact ⟨hf1_pos0, hf1_pos10, hf1_min 4, hf1_min 3, hf1_min 2, hf1_min 1, by omega⟩
  obtain ⟨f2, hf2, h0, h10, hm1, hm2, hm3, hm4, h14⟩ := hex_f2
  have h2sum : ∀ (P : Fin 11 → Fin 11 → ℕ),
      (∑ u : Fin 24, ∑ v : Fin 24, P (f2 u) (f2 v)) =
      ∑ a : Fin 11, ∑ b : Fin 11, fiber f2 a * fiber f2 b * P a b := by
    intro P
    have hinner : ∀ u : Fin 24, (∑ v : Fin 24, P (f2 u) (f2 v)) =
        ∑ b : Fin 11, fiber f2 b * P (f2 u) b := fun u =>
      R3H2Dense24.weighted_sum univ f2 (fun b => P (f2 u) b)
    simp_rw [hinner]
    rw [R3H2Dense24.weighted_sum univ f2 (fun a => ∑ b : Fin 11, fiber f2 b * P a b)]
    apply sum_congr rfl; intro a _
    rw [mul_sum]
    apply sum_congr rfl; intro b _; ring
  have hsmall := small_costG_canon (fiber f2) (hsum_fiber f2) h0 h10 hm1 hm2 hm3 hm4 h14
  rcases hsmall with hin | ⟨t, ht⟩
  · refine ⟨fun u => cutGin (f2 u), ?_⟩
    have hle : bad24 H (fun u => cutGin (f2 u)) ≤
        ∑ u : Fin 24, ∑ v : Fin 24,
          if GAdj (f2 u) (f2 v) ∧ cutGin (f2 u) = cutGin (f2 v) then (1 : ℕ) else 0 := by
      apply sum_le_sum; intro u _; apply sum_le_sum; intro v _
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 ⟨hf2 u v h1.1, h1.2⟩).elim
      · exact Nat.zero_le _
      · exact le_rfl
    have heq := h2sum (fun a b => if GAdj a b ∧ cutGin a = cutGin b then (1 : ℕ) else 0)
    have hexp := expandGin (fiber f2)
    omega
  · refine ⟨fun u => cutG t (f2 u), ?_⟩
    have hle : bad24 H (fun u => cutG t (f2 u)) ≤
        ∑ u : Fin 24, ∑ v : Fin 24,
          if GAdj (f2 u) (f2 v) ∧ cutG t (f2 u) = cutG t (f2 v) then (1 : ℕ) else 0 := by
      apply sum_le_sum; intro u _; apply sum_le_sum; intro v _
      split_ifs with h1 h2
      · exact le_rfl
      · exact (h2 ⟨hf2 u v h1.1, h1.2⟩).elim
      · exact Nat.zero_le _
      · exact le_rfl
    have heq := h2sum (fun a b => if GAdj a b ∧ cutG t a = cutG t b then (1 : ℕ) else 0)
    have hexp := expandG (fiber f2) t
    omega

/- ## Part 2: `C_5` existence in every non-bipartite maximal triangle-free graph -/

private lemma exists_C5_of_max24 (H : SimpleGraph (Fin 24))
    (hmax : H.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), H ≤ K → K.CliqueFree 3 → K = H)
    (hnoC5 : ∀ y : Fin 24, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → H.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u)
    (hedge : 1 ≤ H.edgeFinset.card) :
    ∃ cyc : Fin 5 → Fin 24, ∀ i : Fin 5, H.Adj (cyc i) (cyc (i + 1)) := by
  by_contra hno
  have w5 : ∀ {a b c d e : Fin 24}, H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d e →
      H.Adj e a → False := by
    intro a b c d e h1 h2 h3 h4 h5
    apply hno
    refine ⟨![a, b, c, d, e], fun i => ?_⟩
    fin_cases i <;> simpa
  have hne : H.edgeFinset.Nonempty := card_pos.1 (by omega)
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | h u v =>
    have huv : H.Adj u v := mem_edgeFinset.1 he
    have F1 : ∀ x, ¬ H.Adj v x → ¬ H.Adj u x →
        (∃ a, H.Adj v a ∧ H.Adj x a) ∨ (∃ b, H.Adj u b ∧ H.Adj x b) := by
      intro x hvx hux
      have hxv : x ≠ v := by rintro rfl; exact hux huv
      obtain ⟨a, ha1, ha2⟩ := R3H2Dense24.common_nbr_of_max24 hmax hxv (fun h => hvx h.symm)
      exact Or.inl ⟨a, ha2, ha1⟩
    let c : Fin 24 → Bool := fun x => decide (H.Adj v x ∨ ∃ b, H.Adj u b ∧ H.Adj x b)
    have hproper : ∀ x y, H.Adj x y → c x ≠ c y := by
      intro x y hxy
      have i1 : ¬ ((H.Adj v x ∨ ∃ b, H.Adj u b ∧ H.Adj x b) ∧
          (H.Adj v y ∨ ∃ b, H.Adj u b ∧ H.Adj y b)) := by
        rintro ⟨hx | ⟨b1, hb1, hxb1⟩, hy | ⟨b2, hb2, hyb2⟩⟩
        · exact tf24 hmax.1 hxy hx.symm hy.symm
        · exact w5 hxy hyb2 hb2.symm huv hx
        · exact w5 hxy.symm hxb1 hb1.symm huv hy
        · exact w5 hxy hyb2 hb2.symm hb1 hxb1.symm
      have i2 : (H.Adj v x ∨ ∃ b, H.Adj u b ∧ H.Adj x b) ∨
          (H.Adj v y ∨ ∃ b, H.Adj u b ∧ H.Adj y b) := by
        by_contra hcon
        push Not at hcon
        obtain ⟨⟨hvx, hnx⟩, ⟨hvy, hny⟩⟩ := hcon
        have hux : ¬ H.Adj u x := fun hh => hny x hh hxy.symm
        have huy : ¬ H.Adj u y := fun hh => hnx y hh hxy
        rcases F1 x hvx hux with ⟨a, ha, hxa⟩ | ⟨b, hb, hxb⟩
        · rcases F1 y hvy huy with ⟨a', ha', hya⟩ | ⟨b, hb, hyb⟩
          · exact w5 hxy hya ha'.symm ha hxa.symm
          · exact hny b hb hyb
        · exact hnx b hb hxb
      dsimp only [c]
      by_cases hx : H.Adj v x ∨ ∃ b, H.Adj u b ∧ H.Adj x b
      · have hy : ¬ (H.Adj v y ∨ ∃ b, H.Adj u b ∧ H.Adj y b) := fun hy => i1 ⟨hx, hy⟩
        simp [hx, hy]
      · have hy : H.Adj v y ∨ ∃ b, H.Adj u b ∧ H.Adj y b := i2.resolve_left hx
        simp [hx, hy]
    apply hnoC5 0
    refine ⟨fun x => if c x then (0 : Fin 5) else 1, fun x y _ _ hxy => ?_⟩
    have hp := hproper x y hxy
    cases hx : c x <;> cases hy : c y <;> simp_all

/- ## Part 3: Improved edge-cut obstruction (`edge_cut_opt24`) -/

private lemma edge_cut_opt24 (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3)
    {u v : Fin 24} (huv : H.Adj u v) (cR : Fin 24 → Bool) :
    let W := H.neighborFinset u ∪ H.neighborFinset v
    let R := Wᶜ
    ∃ c : Fin 24 → Bool,
      bad24 H c ≤
        (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ cR x = cR y then 1 else 0) +
        (∑ x ∈ R, ∑ y ∈ W, if H.Adj x y then 1 else 0) := by
  intro W R
  let A := H.neighborFinset u
  let B := H.neighborFinset v
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]; intro w hwu hwv
    exact tf24 tri huv ((mem_neighborFinset _ _ _).1 hwu) ((mem_neighborFinset _ _ _).1 hwv)
  have hWR_disj : Disjoint W R := disjoint_compl_right
  have hWR_union : W ∪ R = univ := union_compl W
  let c1 (x : Fin 24) : Bool := if x ∈ A then true else if x ∈ B then false else cR x
  let c2 (x : Fin 24) : Bool := if x ∈ A then true else if x ∈ B then false else !(cR x)
  have hW_zero : ∀ c : Fin 24 → Bool,
      (∀ x ∈ A, c x = true) → (∀ x ∈ B, c x = false) →
      (∑ x ∈ W, ∑ y ∈ W, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = 0 := by
    intro c hcA hcB
    apply sum_eq_zero; intro x hx; apply sum_eq_zero; intro y hy
    suffices ¬ (H.Adj x y ∧ c x = c y) by simp [this]
    rintro ⟨hxy, hcxy⟩
    rcases mem_union.1 hx with hxA | hxB <;> rcases mem_union.1 hy with hyA | hyB
    · exact tf24 tri ((mem_neighborFinset _ _ _).1 hxA) ((mem_neighborFinset _ _ _).1 hyA) hxy
    · rw [hcA x hxA, hcB y hyB] at hcxy; exact Bool.noConfusion hcxy
    · rw [hcB x hxB, hcA y hyA] at hcxy; exact Bool.noConfusion hcxy
    · exact tf24 tri ((mem_neighborFinset _ _ _).1 hxB) ((mem_neighborFinset _ _ _).1 hyB) hxy
  have hc1A : ∀ x ∈ A, c1 x = true := fun x hx => by simp [c1, hx]
  have hc1B : ∀ x ∈ B, c1 x = false := fun x hx => by
    have hxnA : x ∉ A := Finset.disjoint_right.1 hAB hx
    simp [c1, hxnA, hx]
  have hc2A : ∀ x ∈ A, c2 x = true := fun x hx => by simp [c2, hx]
  have hc2B : ∀ x ∈ B, c2 x = false := fun x hx => by
    have hxnA : x ∉ A := Finset.disjoint_right.1 hAB hx
    simp [c2, hxnA, hx]
  have hc1R : ∀ x ∈ R, c1 x = cR x := fun x hx => by
    have hxW : x ∉ W := mem_compl.1 hx
    have hxA : x ∉ A := fun h => hxW (mem_union_left B h)
    have hxB : x ∉ B := fun h => hxW (mem_union_right A h)
    simp [c1, hxA, hxB]
  have hc2R : ∀ x ∈ R, c2 x = !(cR x) := fun x hx => by
    have hxW : x ∉ W := mem_compl.1 hx
    have hxA : x ∉ A := fun h => hxW (mem_union_left B h)
    have hxB : x ∉ B := fun h => hxW (mem_union_right A h)
    simp [c2, hxA, hxB]
  have hsplit : ∀ c : Fin 24 → Bool,
      (∀ x ∈ A, c x = true) → (∀ x ∈ B, c x = false) →
      bad24 H c =
        (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) +
        2 * (∑ x ∈ R, ∑ y ∈ W, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) := by
    intro c hcA hcB
    unfold bad24
    rw [← hWR_union, sum_union hWR_disj]
    simp_rw [sum_union hWR_disj]
    rw [sum_add_distrib, sum_add_distrib, hW_zero c hcA hcB, zero_add]
    have hsym : (∑ x ∈ W, ∑ y ∈ R, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
        ∑ x ∈ R, ∑ y ∈ W, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
      exact if_congr (by rw [H.adj_comm y x, eq_comm]) rfl rfl
    rw [hsym]; omega
  have hRR1 : (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ c1 x = c1 y then (1 : ℕ) else 0) =
      ∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ cR x = cR y then 1 else 0 := by
    apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
    rw [hc1R x hx, hc1R y hy]
  have hRR2 : (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ c2 x = c2 y then (1 : ℕ) else 0) =
      ∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ cR x = cR y then 1 else 0 := by
    apply sum_congr rfl; intro x hx; apply sum_congr rfl; intro y hy
    rw [hc2R x hx, hc2R y hy]
    simp
  have hRW_sum :
      (∑ x ∈ R, ∑ y ∈ W, if H.Adj x y ∧ c1 x = c1 y then (1 : ℕ) else 0) +
      (∑ x ∈ R, ∑ y ∈ W, if H.Adj x y ∧ c2 x = c2 y then (1 : ℕ) else 0) =
      ∑ x ∈ R, ∑ y ∈ W, if H.Adj x y then 1 else 0 := by
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro x hx
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro y hy
    rw [hc1R x hx, hc2R x hx]
    have hy_eq : c1 y = c2 y := by
      rcases mem_union.1 hy with hyA | hyB
      · rw [hc1A y hyA, hc2A y hyA]
      · rw [hc1B y hyB, hc2B y hyB]
    rw [← hy_eq]
    by_cases hxy : H.Adj x y
    · cases cR x <;> cases c1 y <;> simp [hxy]
    · simp [hxy]
  have htot : bad24 H c1 + bad24 H c2 =
      2 * ((∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ cR x = cR y then 1 else 0) +
           (∑ x ∈ R, ∑ y ∈ W, if H.Adj x y then 1 else 0)) := by
    rw [hsplit c1 hc1A hc1B, hsplit c2 hc2A hc2B, hRR1, hRR2]
    omega
  by_cases hle : bad24 H c1 ≤ bad24 H c2
  · exact ⟨c1, by omega⟩
  · exact ⟨c2, by omega⟩

/- ## Part 4: Eliminating `d(u) + d(v) = 20` across all `d ≤ 8` -/

private lemma bipartite_fin4_tf (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3)
    (R : Finset (Fin 24)) (hR : R.card = 4) :
    ∃ cR : Fin 24 → Bool, (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ cR x = cR y then 1 else 0) = 0 := by
  by_cases hedge : ∃ x ∈ R, ∃ y ∈ R, H.Adj x y
  · obtain ⟨x, hx, y, hy, hxy⟩ := hedge
    have hne : x ≠ y := hxy.ne
    let R' := (R.erase x).erase y
    have hR' : R'.card = 2 := by
      have hy' : y ∈ R.erase x := mem_erase.2 ⟨hne.symm, hy⟩
      rw [card_erase_of_mem hy', card_erase_of_mem hx, hR]
    obtain ⟨z, w, hzw, hR'eq⟩ := card_eq_two.1 hR'
    have hzR' : z ∈ R' := hR'eq ▸ mem_insert_self z {w}
    have hwR' : w ∈ R' := hR'eq ▸ mem_insert_of_mem (mem_singleton_self w)
    have hzy : z ≠ y := (mem_erase.1 hzR').1
    have hzx : z ≠ x := (mem_erase.1 (mem_erase.1 hzR').2).1
    have hwy : w ≠ y := (mem_erase.1 hwR').1
    have hwx : w ≠ x := (mem_erase.1 (mem_erase.1 hwR').2).1
    have hR_mem : ∀ a ∈ R, a = x ∨ a = y ∨ a = z ∨ a = w := by
      intro a ha
      by_cases hax : a = x
      · exact Or.inl hax
      · by_cases hay : a = y
        · exact Or.inr (Or.inl hay)
        · have ha' : a ∈ R' := mem_erase.2 ⟨hay, mem_erase.2 ⟨hax, ha⟩⟩
          rw [hR'eq, mem_insert, mem_singleton] at ha'
          exact Or.inr (Or.inr ha')
    by_cases hbad : ¬ H.Adj x z ∧ ¬ H.Adj x w ∧ H.Adj z w
    · by_cases hyz : H.Adj y z
      · have hyw : ¬ H.Adj y w := fun h => tf24 tri hyz h hbad.2.2
        refine ⟨fun a => decide (a = y ∨ a = w), ?_⟩
        apply sum_eq_zero; intro a ha; apply sum_eq_zero; intro b hb
        refine if_neg ?_
        rintro ⟨hab, hcab⟩
        rcases hR_mem a ha with rfl | rfl | rfl | rfl <;>
          rcases hR_mem b hb with rfl | rfl | rfl | rfl
        all_goals first
          | exact H.loopless.irrefl _ hab
          | exact hyw hab
          | exact hyw hab.symm
          | exact hbad.1 hab
          | exact hbad.1 hab.symm
          | simp_all
      · refine ⟨fun a => decide (a = y ∨ a = z), ?_⟩
        apply sum_eq_zero; intro a ha; apply sum_eq_zero; intro b hb
        refine if_neg ?_
        rintro ⟨hab, hcab⟩
        rcases hR_mem a ha with rfl | rfl | rfl | rfl <;>
          rcases hR_mem b hb with rfl | rfl | rfl | rfl
        all_goals first
          | exact H.loopless.irrefl _ hab
          | exact hyz hab
          | exact hyz hab.symm
          | exact hbad.2.1 hab
          | exact hbad.2.1 hab.symm
          | simp_all
    · refine ⟨fun a => decide (H.Adj x a), ?_⟩
      apply sum_eq_zero; intro a ha; apply sum_eq_zero; intro b hb
      refine if_neg ?_
      rintro ⟨hab, hcab⟩
      dsimp only at hcab
      by_cases hxa : H.Adj x a
      · have hxb : H.Adj x b := of_decide_eq_true (by rw [← hcab, decide_eq_true hxa])
        exact tf24 tri hxa hxb hab
      · have hxb : ¬ H.Adj x b := fun h => hxa (of_decide_eq_true (by rw [hcab, decide_eq_true h]))
        rcases hR_mem a ha with rfl | rfl | rfl | rfl
        · exact hxb hab
        · exact hxa hxy
        · rcases hR_mem b hb with rfl | rfl | rfl | rfl
          · exact hxa hab.symm
          · exact hxb hxy
          · exact H.loopless.irrefl _ hab
          · exact hbad ⟨hxa, hxb, hab⟩
        · rcases hR_mem b hb with rfl | rfl | rfl | rfl
          · exact hxa hab.symm
          · exact hxb hxy
          · exact hbad ⟨hxb, hxa, hab.symm⟩
          · exact H.loopless.irrefl _ hab
  · push Not at hedge
    refine ⟨fun _ => false, sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_⟩
    simp [hedge a ha b hb]

private lemma bipartite_tf_edge_cap (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3)
    (P Q : Finset (Fin 24)) (x : Fin 24) :
    (P.filter (H.Adj x)).card * (Q.filter (H.Adj x)).card +
      (∑ a ∈ P, ∑ b ∈ Q, if H.Adj a b then (1 : ℕ) else 0) ≤ P.card * Q.card := by
  let Px := P.filter (H.Adj x)
  let Qx := Q.filter (H.Adj x)
  have hprod : Px.card * Qx.card =
      ∑ a ∈ P, ∑ b ∈ Q, if a ∈ Px ∧ b ∈ Qx then (1 : ℕ) else 0 := by
    have h1 : ∀ a ∈ P, (∑ b ∈ Q, if a ∈ Px ∧ b ∈ Qx then (1 : ℕ) else 0) =
        if a ∈ Px then Qx.card else 0 := by
      intro a _
      by_cases ha : a ∈ Px
      · simp only [ha, true_and, ↓reduceIte, ← card_filter]
        apply congrArg Finset.card; ext b; simp only [mem_filter, Qx]; tauto
      · simp [ha]
    rw [sum_congr rfl h1, ← sum_filter, sum_const, smul_eq_mul]
    apply congrArg (· * Qx.card); apply congrArg Finset.card
    ext a; simp [Px]
  rw [hprod, ← sum_add_distrib]
  calc ∑ a ∈ P, ((∑ b ∈ Q, if a ∈ Px ∧ b ∈ Qx then (1 : ℕ) else 0) +
          ∑ b ∈ Q, if H.Adj a b then 1 else 0)
      = ∑ a ∈ P, ∑ b ∈ Q, ((if a ∈ Px ∧ b ∈ Qx then (1 : ℕ) else 0) +
          if H.Adj a b then 1 else 0) :=
        sum_congr rfl fun a _ => (sum_add_distrib).symm
    _ ≤ ∑ _a ∈ P, ∑ _b ∈ Q, (1 : ℕ) := by
        apply sum_le_sum; intro a _; apply sum_le_sum; intro b _
        by_cases h1 : a ∈ Px ∧ b ∈ Qx
        · have hno : ¬ H.Adj a b := fun hab =>
            tf24 tri (mem_filter.1 h1.1).2 (mem_filter.1 h1.2).2 hab
          simp [h1, hno]
        · simp [h1]; split_ifs <;> omega
    _ = P.card * Q.card := by simp

private lemma deg20_arith_44
    (d' e00' e01' e10' M00' M01' M10' Sp0' Sq0' Sp1' Sq1' Smn' Sg0' : ℕ)
    (hd4' : 4 ≤ d') (hd8' : d' ≤ 8)
    (he00' : e00' + M00' = 16) (he01' : e01' + M01' = 24) (he10' : e10' + M10' = 24)
    (hmn' : 26 - d' / 2 ≤ 6 + Smn') (hmn18' : Smn' ≤ 18)
    (hg0' : 26 - d' / 2 ≤ e00' + Sg0') (hg1' : Sg0' ≤ Sp0' + Sq0') (hg2' : Sg0' ≤ Sp1' + Sq1')
    (hq0' : 26 - d' / 2 ≤ e01' + Sq0') (hp0' : 26 - d' / 2 ≤ e10' + Sp0')
    (hA1' : 6 * (d' - 1) ≤ e10' + 6 + Sp1') (hB1' : 6 * (d' - 1) ≤ e01' + 6 + Sq1')
    (hS' : Sp1' + Sp0' + Sq1' + Sq0' ≤ 36)
    (helo' : 100 - d' ≤ e00' + e01' + e10' + 12 + (Sp1' + Sp0' + Sq1' + Sq0'))
    (h6p' : 6 * Sp0' ≤ 3 * (M00' + M01') + 3 * (18 - Smn'))
    (h6q' : 6 * Sq0' ≤ 3 * (M00' + M10') + 3 * (18 - Smn'))
    (h6s6' : 6 * (Sp0' + Sq0') ≤ 3 * (2 * M00' + M01' + M10') + 6 * (18 - Smn'))
    (h6s5' : M00' < 9 →
      6 * (Sp0' + Sq0') ≤ 3 * (2 * M00' + M01' + M10') + 5 * (18 - Smn')) :
    d' = 6 ∧ M00' = 5 ∧ (M01' = 6 ∧ M10' = 7 ∨ M01' = 7 ∧ M10' = 6) := by
  by_cases hM : M00' < 9
  · have h5 := h6s5' hM
    interval_cases d' <;> omega
  · interval_cases d' <;> omega

private lemma deg20_arith_53
    (d' e00' e01' e10' M00' M01' M10' Sp0' Sq0' Sp1' Sq1' Smn' Sg0' : ℕ)
    (hd4' : 4 ≤ d') (hd8' : d' ≤ 8)
    (he00' : e00' + M00' = 15) (he01' : e01' + M01' = 30) (he10' : e10' + M10' = 18)
    (hmn' : 26 - d' / 2 ≤ 6 + Smn') (hmn18' : Smn' ≤ 18)
    (hg0' : 26 - d' / 2 ≤ e00' + Sg0') (hg1' : Sg0' ≤ Sp0' + Sq0') (hg2' : Sg0' ≤ Sp1' + Sq1')
    (hq0' : 26 - d' / 2 ≤ e01' + Sq0') (hp0' : 26 - d' / 2 ≤ e10' + Sp0')
    (hA1' : 6 * (d' - 1) ≤ e10' + 6 + Sp1') (hB1' : 6 * (d' - 1) ≤ e01' + 6 + Sq1')
    (hS' : Sp1' + Sp0' + Sq1' + Sq0' ≤ 36)
    (helo' : 100 - d' ≤ e00' + e01' + e10' + 12 + (Sp1' + Sp0' + Sq1' + Sq0'))
    (h6p' : 6 * Sp0' ≤ 3 * (M00' + M01') + 4 * (18 - Smn'))
    (h6q' : 6 * Sq0' ≤ 3 * (M00' + M10') + 2 * (18 - Smn'))
    (h6s6' : 6 * (Sp0' + Sq0') ≤ 3 * (2 * M00' + M01' + M10') + 6 * (18 - Smn'))
    (h6s5' : M00' < 8 →
      6 * (Sp0' + Sq0') ≤ 3 * (2 * M00' + M01' + M10') + 5 * (18 - Smn')) : False := by
  by_cases hM : M00' < 8
  · have h5 := h6s5' hM
    interval_cases d' <;> omega
  · interval_cases d' <;> omega

private lemma deg20_arith_62
    (d' e00' e01' e10' M00' M01' M10' Sp0' Sq0' Sp1' Sq1' Smn' Sg0' : ℕ)
    (hd4' : 4 ≤ d') (hd8' : d' ≤ 8)
    (he00' : e00' + M00' = 12) (he01' : e01' + M01' = 36) (he10' : e10' + M10' = 12)
    (hmn' : 26 - d' / 2 ≤ 6 + Smn') (hmn18' : Smn' ≤ 18)
    (hg0' : 26 - d' / 2 ≤ e00' + Sg0') (hg1' : Sg0' ≤ Sp0' + Sq0') (hg2' : Sg0' ≤ Sp1' + Sq1')
    (hq0' : 26 - d' / 2 ≤ e01' + Sq0') (hp0' : 26 - d' / 2 ≤ e10' + Sp0')
    (hA1' : 6 * (d' - 1) ≤ e10' + 6 + Sp1') (hB1' : 6 * (d' - 1) ≤ e01' + 6 + Sq1')
    (hS' : Sp1' + Sp0' + Sq1' + Sq0' ≤ 36)
    (helo' : 100 - d' ≤ e00' + e01' + e10' + 12 + (Sp1' + Sp0' + Sq1' + Sq0'))
    (h6p' : 6 * Sp0' ≤ 3 * (M00' + M01') + 5 * (18 - Smn'))
    (h6q' : 6 * Sq0' ≤ 3 * (M00' + M10') + 1 * (18 - Smn'))
    (h6s6' : 6 * (Sp0' + Sq0') ≤ 3 * (2 * M00' + M01' + M10') + 6 * (18 - Smn'))
    (h6s5' : M00' < 5 →
      6 * (Sp0' + Sq0') ≤ 3 * (2 * M00' + M01' + M10') + 5 * (18 - Smn')) : False := by
  by_cases hM : M00' < 5
  · have h5 := h6s5' hM
    interval_cases d' <;> omega
  · interval_cases d' <;> omega

private lemma deg20_sum_bounds (R' : Finset (Fin 24)) (p1 p0 q1 q0 : Fin 24 → ℕ)
    (a0 b0 M00 M01 M10 : ℕ) (hR' : R'.card = 3)
    (hdeg12 : ∀ x ∈ R', p1 x + p0 x + q1 x + q0 x ≤ 12)
    (hp0_le : ∀ x ∈ R', p0 x ≤ a0 - 1) (hq0_le : ∀ x ∈ R', q0 x ≤ b0 - 1)
    (hM00 : ∀ x ∈ R', p0 x * q0 x ≤ M00)
    (hM01 : ∀ x ∈ R', p0 x * q1 x ≤ M01)
    (hM10 : ∀ x ∈ R', p1 x * q0 x ≤ M10) :
    let Sp0 := ∑ x ∈ R', p0 x
    let Sq0 := ∑ x ∈ R', q0 x
    let Smn := ∑ x ∈ R', min (p1 x + p0 x) (q1 x + q0 x)
    (6 * Sp0 ≤ 3 * (M00 + M01) + (a0 - 1) * (18 - Smn)) ∧
    (6 * Sq0 ≤ 3 * (M00 + M10) + (b0 - 1) * (18 - Smn)) ∧
    (∀ cap0 : ℕ, (∀ x ∈ R', p0 x + q0 x ≤ cap0) →
      6 * (Sp0 + Sq0) ≤ 3 * (2 * M00 + M01 + M10) + cap0 * (18 - Smn)) := by
  intro Sp0 Sq0 Smn
  have hsub18 : ∑ x ∈ R', (6 - min (p1 x + p0 x) (q1 x + q0 x)) = 18 - Smn := by
    have hle6 : ∀ x ∈ R', min (p1 x + p0 x) (q1 x + q0 x) ≤ 6 := fun x hx => by
      have := hdeg12 x hx; omega
    have hadd : (∑ x ∈ R', (6 - min (p1 x + p0 x) (q1 x + q0 x))) + Smn = 18 := by
      rw [← sum_add_distrib]
      calc _ = ∑ _x ∈ R', (6 : ℕ) := sum_congr rfl fun x hx => Nat.sub_add_cancel (hle6 x hx)
        _ = 18 := by rw [sum_const, hR', smul_eq_mul]
    omega
  refine ⟨?_, ?_, ?_⟩
  · have hper : ∀ x ∈ R', 6 * p0 x ≤ (M00 + M01) + (a0 - 1) * (6 - min (p1 x + p0 x) (q1 x + q0 x)) := by
      intro x hx
      have hdeg := hdeg12 x hx; have hp0 := hp0_le x hx
      have h1 := hM00 x hx; have h2 := hM01 x hx
      set mn := min (p1 x + p0 x) (q1 x + q0 x)
      have hmn_le6 : mn ≤ 6 := by omega
      have hmn_q : mn ≤ q0 x + q1 x := by omega
      have hmul : p0 x * mn ≤ M00 + M01 := by
        calc p0 x * mn ≤ p0 x * (q0 x + q1 x) := Nat.mul_le_mul_left _ hmn_q
          _ = p0 x * q0 x + p0 x * q1 x := Nat.mul_add _ _ _
          _ ≤ M00 + M01 := Nat.add_le_add h1 h2
      have hdiff : p0 x * (6 - mn) ≤ (a0 - 1) * (6 - mn) := Nat.mul_le_mul_right _ hp0
      have hsplit6 : p0 x * mn + p0 x * (6 - mn) = 6 * p0 x := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hmn_le6, mul_comm]
      omega
    have hsum := sum_le_sum hper
    rw [← mul_sum, sum_add_distrib, sum_const, hR', smul_eq_mul, ← mul_sum, hsub18] at hsum
    exact hsum
  · have hper : ∀ x ∈ R', 6 * q0 x ≤ (M00 + M10) + (b0 - 1) * (6 - min (p1 x + p0 x) (q1 x + q0 x)) := by
      intro x hx
      have hdeg := hdeg12 x hx; have hq0 := hq0_le x hx
      have h1 := hM00 x hx; have h2 := hM10 x hx
      set mn := min (p1 x + p0 x) (q1 x + q0 x)
      have hmn_le6 : mn ≤ 6 := by omega
      have hmn_p : mn ≤ p0 x + p1 x := by omega
      have hmul : q0 x * mn ≤ M00 + M10 := by
        calc q0 x * mn ≤ q0 x * (p0 x + p1 x) := Nat.mul_le_mul_left _ hmn_p
          _ = p0 x * q0 x + p1 x * q0 x := by ring
          _ ≤ M00 + M10 := Nat.add_le_add h1 h2
      have hdiff : q0 x * (6 - mn) ≤ (b0 - 1) * (6 - mn) := Nat.mul_le_mul_right _ hq0
      have hsplit6 : q0 x * mn + q0 x * (6 - mn) = 6 * q0 x := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hmn_le6, mul_comm]
      omega
    have hsum := sum_le_sum hper
    rw [← mul_sum, sum_add_distrib, sum_const, hR', smul_eq_mul, ← mul_sum, hsub18] at hsum
    exact hsum
  · intro cap0 hcap
    have hper : ∀ x ∈ R',
        6 * (p0 x + q0 x) ≤ (2 * M00 + M01 + M10) + cap0 * (6 - min (p1 x + p0 x) (q1 x + q0 x)) := by
      intro x hx
      have hdeg := hdeg12 x hx; have h1 := hM00 x hx; have h2 := hM01 x hx; have h3 := hM10 x hx
      set mn := min (p1 x + p0 x) (q1 x + q0 x)
      have hmn_le6 : mn ≤ 6 := by omega
      have hmn_p : mn ≤ p0 x + p1 x := by omega
      have hmn_q : mn ≤ q0 x + q1 x := by omega
      have hmul1 : p0 x * mn ≤ M00 + M01 := by
        calc p0 x * mn ≤ p0 x * (q0 x + q1 x) := Nat.mul_le_mul_left _ hmn_q
          _ = p0 x * q0 x + p0 x * q1 x := Nat.mul_add _ _ _
          _ ≤ M00 + M01 := Nat.add_le_add h1 h2
      have hmul2 : q0 x * mn ≤ M00 + M10 := by
        calc q0 x * mn ≤ q0 x * (p0 x + p1 x) := Nat.mul_le_mul_left _ hmn_p
          _ = p0 x * q0 x + p1 x * q0 x := by ring
          _ ≤ M00 + M10 := Nat.add_le_add h1 h3
      have hmul : (p0 x + q0 x) * mn ≤ 2 * M00 + M01 + M10 := by rw [Nat.add_mul]; omega
      have hdiff : (p0 x + q0 x) * (6 - mn) ≤ cap0 * (6 - mn) := Nat.mul_le_mul_right _ (hcap x hx)
      have hsplit6 : (p0 x + q0 x) * mn + (p0 x + q0 x) * (6 - mn) = 6 * (p0 x + q0 x) := by
        rw [← Nat.mul_add, Nat.add_sub_cancel' hmn_le6, mul_comm]
      omega
    have hsum := sum_le_sum hper
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, hR', smul_eq_mul, ← mul_sum, hsub18] at hsum
    exact hsum

private lemma deg20_special_d6 (R' : Finset (Fin 24)) (p1 p0 q1 q0 : Fin 24 → ℕ)
    (M00 M01 M10 : ℕ) (hR' : R'.card = 3)
    (hM5 : M00 = 5) (hM13 : M01 + M10 = 13)
    (hdeg12 : ∀ x ∈ R', p1 x + p0 x + q1 x + q0 x ≤ 12)
    (hp0_le : ∀ x ∈ R', p0 x ≤ 3) (hq0_le : ∀ x ∈ R', q0 x ≤ 3)
    (hM00 : ∀ x ∈ R', p0 x * q0 x ≤ M00)
    (hM01 : ∀ x ∈ R', p0 x * q1 x ≤ M01)
    (hM10 : ∀ x ∈ R', p1 x * q0 x ≤ M10)
    (hS36 : (∑ x ∈ R', p1 x) + (∑ x ∈ R', p0 x) + (∑ x ∈ R', q1 x) + (∑ x ∈ R', q0 x) = 36)
    (hS0_ge : 12 ≤ (∑ x ∈ R', p0 x) + (∑ x ∈ R', q0 x))
    (hSmn_ge : 17 ≤ ∑ x ∈ R', min (p1 x + p0 x) (q1 x + q0 x)) : False := by
  have hcap4 : ∀ x ∈ R', p0 x + q0 x ≤ 4 := fun x hx => by
    have hp := hp0_le x hx; have hq := hq0_le x hx; have hmul := hM00 x hx
    by_contra! hgt
    have : (p0 x = 3 ∧ 2 ≤ q0 x) ∨ (2 ≤ p0 x ∧ q0 x = 3) := by omega
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have hS0_12 : (∑ x ∈ R', p0 x) + (∑ x ∈ R', q0 x) = 12 := by
    have hle12 : (∑ x ∈ R', p0 x) + (∑ x ∈ R', q0 x) ≤ 12 := by
      rw [← sum_add_distrib]
      calc _ ≤ ∑ _x ∈ R', (4 : ℕ) := sum_le_sum hcap4
        _ = 12 := by rw [sum_const, hR', smul_eq_mul]
    omega
  have hall12 : ∀ x ∈ R', p1 x + p0 x + q1 x + q0 x = 12 := by
    intro x hx
    by_contra hne
    have hlt : p1 x + p0 x + q1 x + q0 x ≤ 11 := by have := hdeg12 x hx; omega
    have htot : ∑ y ∈ R', (p1 y + p0 y + q1 y + q0 y) = 36 := by
      simp only [sum_add_distrib]; exact hS36
    have hrest : ∑ y ∈ R'.erase x, (p1 y + p0 y + q1 y + q0 y) ≤ 24 := by
      calc _ ≤ ∑ _y ∈ R'.erase x, (12 : ℕ) := sum_le_sum fun y hy => hdeg12 y (mem_of_mem_erase hy)
        _ = 24 := by rw [sum_const, card_erase_of_mem hx, hR', smul_eq_mul]
    rw [← add_sum_erase R' _ hx] at htot
    omega
  have hall4 : ∀ x ∈ R', p0 x + q0 x = 4 := by
    intro x hx
    by_contra hne
    have hlt : p0 x + q0 x ≤ 3 := by have := hcap4 x hx; omega
    have htot : ∑ y ∈ R', (p0 y + q0 y) = 12 := by
      simp only [sum_add_distrib]; exact hS0_12
    have hrest : ∑ y ∈ R'.erase x, (p0 y + q0 y) ≤ 8 := by
      calc _ ≤ ∑ _y ∈ R'.erase x, (4 : ℕ) := sum_le_sum fun y hy => hcap4 y (mem_of_mem_erase hy)
        _ = 8 := by rw [sum_const, card_erase_of_mem hx, hR', smul_eq_mul]
    rw [← add_sum_erase R' _ hx] at htot
    omega
  have h70 : 36 + 2 * ∑ x ∈ R', min (p1 x + p0 x) (q1 x + q0 x) ≤ 3 * (2 * M00 + M01 + M10) := by
    have hper : ∀ x ∈ R', 12 + 2 * min (p1 x + p0 x) (q1 x + q0 x) ≤ 2 * M00 + M01 + M10 := by
      intro x hx
      have hp := hp0_le x hx; have hq := hq0_le x hx
      have h12 := hall12 x hx; have h4 := hall4 x hx
      have h1 := hM00 x hx; have h2 := hM01 x hx; have h3 := hM10 x hx
      have hp_cases : p0 x = 1 ∨ p0 x = 2 ∨ p0 x = 3 := by omega
      rcases hp_cases with hp1 | hp2 | hp3
      · have hq3 : q0 x = 3 := by omega
        simp only [hp1, hq3] at h1 h2 h3 h12 ⊢; omega
      · have hq2 : q0 x = 2 := by omega
        simp only [hp2, hq2] at h1 h2 h3 h12 ⊢; omega
      · have hq1 : q0 x = 1 := by omega
        simp only [hp3, hq1] at h1 h2 h3 h12 ⊢; omega
    have hsum := sum_le_sum hper
    rw [sum_add_distrib, sum_const, hR', smul_eq_mul, ← mul_sum,
      sum_const, hR', smul_eq_mul] at hsum
    omega
  omega

private lemma deg20_cut_one_side (H : SimpleGraph (Fin 24)) (m : ℕ)
    (hbad_ge : ∀ c : Fin 24 → Bool, 2 * m ≤ bad24 H c)
    (A A1 A0 B B1 B0 R : Finset (Fin 24))
    (hAB_disj : Disjoint A B) (hAR_disj : Disjoint A R) (hBR_disj : Disjoint B R)
    (hpart : A ∪ B ∪ R = univ)
    (hA_disj : Disjoint A1 A0) (hA_un : A1 ∪ A0 = A)
    (hB1_sub : B1 ⊆ B) (hB0_sub : B0 ⊆ B) (hB_disj : Disjoint B1 B0) (hB_un : B1 ∪ B0 = B)
    (hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y)
    (hB_ind : ∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y)
    (hR_ind : ∀ x ∈ R, ∀ y ∈ R, ¬ H.Adj x y)
    (hA1B1_no : ∀ a ∈ A1, ∀ b ∈ B1, ¬ H.Adj a b) :
    m ≤ (∑ a ∈ A0, ∑ b ∈ B1, if H.Adj a b then (1 : ℕ) else 0) +
      ∑ x ∈ R, (B0.filter (H.Adj x)).card := by
  let T1 := A ∪ B1
  let T0 := B0 ∪ R
  have hT_disj : Disjoint T1 T0 := disjoint_union_left.2
    ⟨disjoint_union_right.2 ⟨hAB_disj.mono le_rfl hB0_sub, hAR_disj⟩,
     disjoint_union_right.2 ⟨hB_disj, hBR_disj.mono hB1_sub le_rfl⟩⟩
  have hT_un : T1 ∪ T0 = univ := by
    ext w; simp only [T1, T0, mem_union, mem_univ, iff_true]
    have hw : w ∈ A ∪ B ∪ R := hpart ▸ mem_univ w
    rcases mem_union.1 hw with hwAB | hwR
    · rcases mem_union.1 hwAB with hwA | hwB
      · exact Or.inl (Or.inl hwA)
      · rcases mem_union.1 (hB_un.symm ▸ hwB) with h1 | h0
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inl h0)
    · exact Or.inr (Or.inr hwR)
  have hpair_sym : ∀ S T : Finset (Fin 24),
      (∑ x ∈ S, ∑ y ∈ T, if H.Adj x y then (1 : ℕ) else 0) =
      ∑ y ∈ T, ∑ x ∈ S, if H.Adj y x then 1 else 0 := fun S T => by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp [H.adj_comm x y]
  have hind_zero : ∀ S : Finset (Fin 24), (∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y) →
      (∑ x ∈ S, ∑ y ∈ S, if H.Adj x y then (1 : ℕ) else 0) = 0 := fun S hS =>
    sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg (hS x hx y hy)
  let c (w : Fin 24) : Bool := decide (w ∈ T1)
  have hbad := hbad_ge c
  have hc1 : ∀ w ∈ T1, c w = true := fun w hw => by simp [c, hw]
  have hc0 : ∀ w ∈ T0, c w = false := fun w hw => by
    have hwn : w ∉ T1 := Finset.disjoint_right.1 hT_disj hw
    simp [c, hwn]
  have hT1_bad : (∑ x ∈ T1, ∑ y ∈ T1, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
      2 * (∑ a ∈ A0, ∑ b ∈ B1, if H.Adj a b then (1 : ℕ) else 0) := by
    have h1 : (∑ x ∈ T1, ∑ y ∈ T1, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
        ∑ x ∈ T1, ∑ y ∈ T1, if H.Adj x y then 1 else 0 :=
      sum_congr rfl fun x hx => sum_congr rfl fun y hy => by simp [hc1 x hx, hc1 y hy]
    rw [h1]
    dsimp only [T1]
    have hAB1 : Disjoint A B1 := hAB_disj.mono le_rfl hB1_sub
    rw [sum_union hAB1]; simp_rw [sum_union hAB1]
    rw [sum_add_distrib, sum_add_distrib, hind_zero A hA_ind,
      hind_zero B1 (fun x hx y hy => hB_ind x (hB1_sub hx) y (hB1_sub hy)),
      zero_add, add_zero, hpair_sym B1 A]
    have hAB1_eq : (∑ x ∈ A, ∑ y ∈ B1, if H.Adj x y then (1 : ℕ) else 0) =
        ∑ a ∈ A0, ∑ b ∈ B1, if H.Adj a b then (1 : ℕ) else 0 := by
      rw [← hA_un, sum_union hA_disj]
      have z11 : (∑ x ∈ A1, ∑ y ∈ B1, if H.Adj x y then (1 : ℕ) else 0) = 0 :=
        sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg (hA1B1_no x hx y hy)
      rw [z11, zero_add]
    rw [hAB1_eq]; omega
  have hT0_bad : (∑ x ∈ T0, ∑ y ∈ T0, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
      2 * ∑ x ∈ R, (B0.filter (H.Adj x)).card := by
    have h1 : (∑ x ∈ T0, ∑ y ∈ T0, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
        ∑ x ∈ T0, ∑ y ∈ T0, if H.Adj x y then 1 else 0 :=
      sum_congr rfl fun x hx => sum_congr rfl fun y hy => by simp [hc0 x hx, hc0 y hy]
    rw [h1]
    dsimp only [T0]
    have hB0R : Disjoint B0 R := hBR_disj.mono hB0_sub le_rfl
    rw [sum_union hB0R]; simp_rw [sum_union hB0R]
    rw [sum_add_distrib, sum_add_distrib,
      hind_zero B0 (fun x hx y hy => hB_ind x (hB0_sub hx) y (hB0_sub hy)),
      hind_zero R hR_ind, zero_add, add_zero, hpair_sym B0 R]
    have hf : (∑ x ∈ R, ∑ y ∈ B0, if H.Adj x y then (1 : ℕ) else 0) =
        ∑ x ∈ R, (B0.filter (H.Adj x)).card := sum_congr rfl fun x _ => (card_filter _ _).symm
    rw [hf]; omega
  have z10 : (∑ x ∈ T1, ∑ y ∈ T0, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [hc1 x hx, hc0 y hy]
  have z01 : (∑ x ∈ T0, ∑ y ∈ T1, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = 0 :=
    sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [hc0 x hx, hc1 y hy]
  unfold bad24 at hbad
  rw [← hT_un, sum_union hT_disj] at hbad
  simp_rw [sum_union hT_disj] at hbad
  rw [sum_add_distrib, sum_add_distrib, hT1_bad, hT0_bad, z10, z01] at hbad
  omega

private lemma deg20_deg_side (H : SimpleGraph (Fin 24)) (d : ℕ)
    (hmin : ∀ w : Fin 24, d - 1 ≤ H.degree w)
    (A A1 B B1 B0 R : Finset (Fin 24))
    (hAB_disj : Disjoint A B) (hAR_disj : Disjoint A R) (hBR_disj : Disjoint B R)
    (hpart : A ∪ B ∪ R = univ)
    (hA1_sub : A1 ⊆ A) (hA1_card : A1.card = 6)
    (hB_disj : Disjoint B1 B0) (hB_un : B1 ∪ B0 = B)
    (hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y)
    (hA1B1_no : ∀ a ∈ A1, ∀ b ∈ B1, ¬ H.Adj a b) :
    6 * (d - 1) ≤ (∑ a ∈ A1, ∑ b ∈ B0, if H.Adj a b then (1 : ℕ) else 0) +
      ∑ x ∈ R, (A1.filter (H.Adj x)).card := by
  have hlo : 6 * (d - 1) ≤ ∑ w ∈ A1, H.degree w := by
    calc 6 * (d - 1) = ∑ _w ∈ A1, (d - 1) := by rw [sum_const, hA1_card, smul_eq_mul]
      _ ≤ ∑ w ∈ A1, H.degree w := sum_le_sum fun w _ => hmin w
  have heq : ∑ w ∈ A1, H.degree w =
      (∑ a ∈ A1, ∑ b ∈ B0, if H.Adj a b then (1 : ℕ) else 0) +
      ∑ x ∈ R, (A1.filter (H.Adj x)).card := by
    have h1 : ∀ w ∈ A1, H.degree w = (∑ y ∈ B0, if H.Adj w y then (1 : ℕ) else 0) +
        (∑ y ∈ R, if H.Adj w y then (1 : ℕ) else 0) := by
      intro w hw
      rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, card_filter]
      have hAB_R_disj : Disjoint (A ∪ B) R := disjoint_union_left.2 ⟨hAR_disj, hBR_disj⟩
      rw [← hpart, sum_union hAB_R_disj, sum_union hAB_disj, ← hB_un, sum_union hB_disj]
      have zA : (∑ y ∈ A, if H.Adj w y then (1 : ℕ) else 0) = 0 :=
        sum_eq_zero fun y hy => if_neg (hA_ind w (hA1_sub hw) y hy)
      have zB1 : (∑ y ∈ B1, if H.Adj w y then (1 : ℕ) else 0) = 0 :=
        sum_eq_zero fun y hy => if_neg (hA1B1_no w hw y hy)
      rw [zA, zB1]; omega
    rw [sum_congr rfl h1, sum_add_distrib]
    have hsym : (∑ w ∈ A1, ∑ y ∈ R, if H.Adj w y then (1 : ℕ) else 0) =
        ∑ x ∈ R, (A1.filter (H.Adj x)).card := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => by
        rw [card_filter]
        exact sum_congr rfl fun w _ => by simp [H.adj_comm w x]
    rw [hsym]
  omega

private lemma deg20_indep_impossible (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3) (d : ℕ)
    (hd4 : 4 ≤ d) (hd8 : d ≤ 8)
    (hmaxdeg : ∀ w : Fin 24, H.degree w ≤ 12)
    (hedge_lo : 100 - d ≤ H.edgeFinset.card)
    (hmin : ∀ w : Fin 24, d - 1 ≤ H.degree w)
    (hcore : ∀ c : Fin 24 → Bool, 50 < bad24 H c + 2 * (d / 2))
    (A B R : Finset (Fin 24)) (u v : Fin 24)
    (hAB_disj : Disjoint A B) (hAR_disj : Disjoint A R) (hBR_disj : Disjoint B R)
    (hpart : A ∪ B ∪ R = univ)
    (hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y)
    (hB_ind : ∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y)
    (hR_ind : ∀ x ∈ R, ∀ y ∈ R, ¬ H.Adj x y)
    (hAB_card : A.card + B.card = 20) (hBA_le : B.card ≤ A.card) (hA_le12 : A.card ≤ 12)
    (hR_card : R.card = 4)
    (huB : u ∈ B) (hvA : v ∈ A)
    (huR : ∀ x ∈ R, ¬ H.Adj x u) (hvR : ∀ x ∈ R, ¬ H.Adj x v)
    (x1 : Fin 24) (hx1R : x1 ∈ R)
    (hx1A : (A.filter (H.Adj x1)).card = 6) (hx1B : (B.filter (H.Adj x1)).card = 6) :
    False := by
  let m := 26 - d / 2
  have hm_bounds : 22 ≤ m ∧ m ≤ 24 := by omega
  have hbad_ge : ∀ c : Fin 24 → Bool, 2 * m ≤ bad24 H c := fun c => by
    have hc := hcore c
    have hev := bad24_even H c
    omega
  let A1 := A.filter (H.Adj x1)
  let A0 := A \ A1
  let B1 := B.filter (H.Adj x1)
  let B0 := B \ B1
  let R' := R.erase x1
  have hA1_sub : A1 ⊆ A := filter_subset _ _
  have hA0_sub : A0 ⊆ A := sdiff_subset
  have hB1_sub : B1 ⊆ B := filter_subset _ _
  have hB0_sub : B0 ⊆ B := sdiff_subset
  have hA_disj : Disjoint A1 A0 := disjoint_sdiff
  have hB_disj : Disjoint B1 B0 := disjoint_sdiff
  have hA_un : A1 ∪ A0 = A := union_sdiff_of_subset hA1_sub
  have hB_un : B1 ∪ B0 = B := union_sdiff_of_subset hB1_sub
  have hA1_card : A1.card = 6 := hx1A
  have hB1_card : B1.card = 6 := hx1B
  set a0 := A0.card
  set b0 := B0.card
  have ha0_eq : 6 + a0 = A.card := by
    rw [← hA1_card, ← card_union_of_disjoint hA_disj, hA_un]
  have hb0_eq : 6 + b0 = B.card := by
    rw [← hB1_card, ← card_union_of_disjoint hB_disj, hB_un]
  have hab0_sum : a0 + b0 = 8 := by omega
  have hab0_cases : (a0 = 4 ∧ b0 = 4) ∨ (a0 = 5 ∧ b0 = 3) ∨ (a0 = 6 ∧ b0 = 2) := by omega
  have hR'_card : R'.card = 3 := by rw [card_erase_of_mem hx1R, hR_card]
  have hA1B1_no : ∀ a ∈ A1, ∀ b ∈ B1, ¬ H.Adj a b := fun a ha b hb hab =>
    tf24 tri (mem_filter.1 ha).2 (mem_filter.1 hb).2 hab
  have hvA0 : v ∈ A0 := mem_sdiff.2 ⟨hvA, fun h => hvR x1 hx1R (mem_filter.1 h).2⟩
  have huB0 : u ∈ B0 := mem_sdiff.2 ⟨huB, fun h => huR x1 hx1R (mem_filter.1 h).2⟩
  -- Per-vertex counts for x ∈ R'
  let p1 (x : Fin 24) := (A1.filter (H.Adj x)).card
  let p0 (x : Fin 24) := (A0.filter (H.Adj x)).card
  let q1 (x : Fin 24) := (B1.filter (H.Adj x)).card
  let q0 (x : Fin 24) := (B0.filter (H.Adj x)).card
  have hdeg_split : ∀ x ∈ R, p1 x + p0 x + q1 x + q0 x = H.degree x := by
    intro x hx
    have hsub : H.neighborFinset x = (A1.filter (H.Adj x) ∪ A0.filter (H.Adj x)) ∪
        (B1.filter (H.Adj x) ∪ B0.filter (H.Adj x)) := by
      ext w
      simp only [mem_neighborFinset, mem_union, mem_filter]
      constructor
      · intro hxw
        have hw : w ∈ A ∪ B ∪ R := hpart ▸ mem_univ w
        rcases mem_union.1 hw with hwAB | hwR
        · rcases mem_union.1 hwAB with hwA | hwB
          · left
            rcases mem_union.1 (hA_un.symm ▸ hwA) with h1 | h0
            · exact Or.inl ⟨h1, hxw⟩
            · exact Or.inr ⟨h0, hxw⟩
          · right
            rcases mem_union.1 (hB_un.symm ▸ hwB) with h1 | h0
            · exact Or.inl ⟨h1, hxw⟩
            · exact Or.inr ⟨h0, hxw⟩
        · exact (hR_ind x hx w hwR hxw).elim
      · rintro ((⟨_, h⟩ | ⟨_, h⟩) | (⟨_, h⟩ | ⟨_, h⟩)) <;> exact h
    have hd1 : Disjoint (A1.filter (H.Adj x)) (A0.filter (H.Adj x)) :=
      hA_disj.mono (filter_subset _ _) (filter_subset _ _)
    have hd2 : Disjoint (B1.filter (H.Adj x)) (B0.filter (H.Adj x)) :=
      hB_disj.mono (filter_subset _ _) (filter_subset _ _)
    have hd3 : Disjoint (A1.filter (H.Adj x) ∪ A0.filter (H.Adj x))
        (B1.filter (H.Adj x) ∪ B0.filter (H.Adj x)) := by
      refine hAB_disj.mono ?_ ?_
      · exact union_subset ((filter_subset _ _).trans hA1_sub) ((filter_subset _ _).trans hA0_sub)
      · exact union_subset ((filter_subset _ _).trans hB1_sub) ((filter_subset _ _).trans hB0_sub)
    rw [← H.card_neighborFinset_eq_degree, hsub, card_union_of_disjoint hd3,
      card_union_of_disjoint hd1, card_union_of_disjoint hd2]
    dsimp only [p1, p0, q1, q0]; omega
  have hp1_le : ∀ x, p1 x ≤ 6 := fun x => (card_filter_le _ _).trans (by rw [hA1_card])
  have hq1_le : ∀ x, q1 x ≤ 6 := fun x => (card_filter_le _ _).trans (by rw [hB1_card])
  have hp0_le : ∀ x ∈ R, p0 x ≤ a0 - 1 := fun x hx => by
    have hsub : A0.filter (H.Adj x) ⊆ A0.erase v := by
      intro w hw; rw [mem_filter] at hw
      exact mem_erase.2 ⟨fun h => hvR x hx (h ▸ hw.2), hw.1⟩
    have := card_le_card hsub
    rw [card_erase_of_mem hvA0] at this; exact this
  have hq0_le : ∀ x ∈ R, q0 x ≤ b0 - 1 := fun x hx => by
    have hsub : B0.filter (H.Adj x) ⊆ B0.erase u := by
      intro w hw; rw [mem_filter] at hw
      exact mem_erase.2 ⟨fun h => huR x hx (h ▸ hw.2), hw.1⟩
    have := card_le_card hsub
    rw [card_erase_of_mem huB0] at this; exact this
  have hx1_p0 : p0 x1 = 0 := by
    dsimp only [p0]; rw [card_eq_zero, filter_eq_empty_iff]
    intro w hw; exact fun h => (mem_sdiff.1 hw).2 (mem_filter.2 ⟨(mem_sdiff.1 hw).1, h⟩)
  have hx1_q0 : q0 x1 = 0 := by
    dsimp only [q0]; rw [card_eq_zero, filter_eq_empty_iff]
    intro w hw; exact fun h => (mem_sdiff.1 hw).2 (mem_filter.2 ⟨(mem_sdiff.1 hw).1, h⟩)
  have hx1_p1 : p1 x1 = 6 := by
    dsimp only [p1]
    have : A1.filter (H.Adj x1) = A1 := filter_true_of_mem fun w hw => (mem_filter.1 hw).2
    rw [this, hA1_card]
  have hx1_q1 : q1 x1 = 6 := by
    dsimp only [q1]
    have : B1.filter (H.Adj x1) = B1 := filter_true_of_mem fun w hw => (mem_filter.1 hw).2
    rw [this, hB1_card]
  -- Edges inside A × B
  set e00 := ∑ a ∈ A0, ∑ b ∈ B0, if H.Adj a b then (1 : ℕ) else 0
  set e01 := ∑ a ∈ A0, ∑ b ∈ B1, if H.Adj a b then (1 : ℕ) else 0
  set e10 := ∑ a ∈ A1, ∑ b ∈ B0, if H.Adj a b then (1 : ℕ) else 0
  -- Pairwise ordered-sum helper
  have hpair_sym : ∀ S T : Finset (Fin 24),
      (∑ x ∈ S, ∑ y ∈ T, if H.Adj x y then (1 : ℕ) else 0) =
      ∑ y ∈ T, ∑ x ∈ S, if H.Adj y x then 1 else 0 := fun S T => by
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp [H.adj_comm x y]
  have hind_zero : ∀ S : Finset (Fin 24), (∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y) →
      (∑ x ∈ S, ∑ y ∈ S, if H.Adj x y then (1 : ℕ) else 0) = 0 := fun S hS =>
    sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg (hS x hx y hy)
  -- Helper: sum over S ⊆ univ of (∑ y ∈ T, if H.Adj x y then 1 else 0) = ∑ x ∈ S, (T.filter (H.Adj x)).card
  have hsum_filt : ∀ S T : Finset (Fin 24),
      (∑ x ∈ S, ∑ y ∈ T, if H.Adj x y then (1 : ℕ) else 0) =
      ∑ x ∈ S, (T.filter (H.Adj x)).card := fun S T =>
    sum_congr rfl fun x _ => (card_filter _ _).symm
  -- Total edge count: e(H) = e00 + e01 + e10 + 12 + ∑ x ∈ R', (p1 x + p0 x + q1 x + q0 x)
  have hAB_edges : (∑ a ∈ A, ∑ b ∈ B, if H.Adj a b then (1 : ℕ) else 0) = e00 + e01 + e10 := by
    rw [← hA_un, sum_union hA_disj]
    simp_rw [← hB_un, sum_union hB_disj]
    rw [sum_add_distrib, sum_add_distrib]
    have h11 : (∑ a ∈ A1, ∑ b ∈ B1, if H.Adj a b then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun a ha => sum_eq_zero fun b hb => if_neg (hA1B1_no a ha b hb)
    rw [h11, zero_add]; omega
  have hAR_BR : (∑ x ∈ R, ∑ y ∈ A ∪ B, if H.Adj x y then (1 : ℕ) else 0) =
      12 + ∑ x ∈ R', (p1 x + p0 x + q1 x + q0 x) := by
    have h1 : ∀ x ∈ R, (∑ y ∈ A ∪ B, if H.Adj x y then (1 : ℕ) else 0) =
        p1 x + p0 x + q1 x + q0 x := by
      intro x _
      rw [sum_union hAB_disj, ← hA_un, sum_union hA_disj, ← hB_un, sum_union hB_disj]
      simp only [card_filter, p1, p0, q1, q0]; omega
    rw [sum_congr rfl h1, ← add_sum_erase R _ hx1R, hx1_p1, hx1_p0, hx1_q1, hx1_q0]
  have hedge_eq : H.edgeFinset.card = e00 + e01 + e10 + 12 +
      ∑ x ∈ R', (p1 x + p0 x + q1 x + q0 x) := by
    have htot := OMA.R_Erdos23_erdos_23_variants_n5_R3.edge_sum H
    have hAB_R_disj : Disjoint (A ∪ B) R := disjoint_union_left.2 ⟨hAR_disj, hBR_disj⟩
    rw [← hpart, sum_union hAB_R_disj] at htot
    simp_rw [sum_union hAB_R_disj] at htot
    rw [sum_add_distrib, sum_add_distrib, hind_zero R hR_ind, add_zero] at htot
    have hAB_AB : (∑ x ∈ A ∪ B, ∑ y ∈ A ∪ B, if H.Adj x y then (1 : ℕ) else 0) =
        2 * (e00 + e01 + e10) := by
      rw [sum_union hAB_disj]
      simp_rw [sum_union hAB_disj]
      rw [sum_add_distrib, sum_add_distrib, hind_zero A hA_ind, hind_zero B hB_ind,
        zero_add, add_zero, hpair_sym B A, hAB_edges]; omega
    rw [hAB_AB, hpair_sym (A ∪ B) R, hAR_BR] at htot
    omega
  -- Cut 1: A vs B, greedy R -> m ≤ 6 + ∑ x ∈ R', min (p1 x + p0 x) (q1 x + q0 x)
  have hcut_AB : m ≤ 6 + ∑ x ∈ R', min (p1 x + p0 x) (q1 x + q0 x) := by
    let c (w : Fin 24) : Bool :=
      if w ∈ A then true else if w ∈ B then false else decide (p1 w + p0 w < q1 w + q0 w)
    have hbad := hbad_ge c
    have hAB_R_disj : Disjoint (A ∪ B) R := disjoint_union_left.2 ⟨hAR_disj, hBR_disj⟩
    have hcA : ∀ w ∈ A, c w = true := fun w hw => by simp [c, hw]
    have hcB : ∀ w ∈ B, c w = false := fun w hw => by
      have hwnA : w ∉ A := Finset.disjoint_right.1 hAB_disj hw
      simp [c, hwnA, hw]
    have hAB0 : (∑ x ∈ A ∪ B, ∑ y ∈ A ∪ B, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = 0 := by
      apply sum_eq_zero; intro x hx; apply sum_eq_zero; intro y hy
      suffices ¬ (H.Adj x y ∧ c x = c y) by simp [this]
      rintro ⟨hxy, hcxy⟩
      rcases mem_union.1 hx with hxA | hxB <;> rcases mem_union.1 hy with hyA | hyB
      · exact hA_ind x hxA y hyA hxy
      · rw [hcA x hxA, hcB y hyB] at hcxy; exact Bool.noConfusion hcxy
      · rw [hcB x hxB, hcA y hyA] at hcxy; exact Bool.noConfusion hcxy
      · exact hB_ind x hxB y hyB hxy
    have hR0 : (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg fun h => hR_ind x hx y hy h.1
    have hRAB : (∑ x ∈ R, ∑ y ∈ A ∪ B, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
        ∑ x ∈ R, min (p1 x + p0 x) (q1 x + q0 x) := by
      apply sum_congr rfl; intro x hx
      have hxA : x ∉ A := Finset.disjoint_right.1 hAR_disj hx
      have hxB : x ∉ B := Finset.disjoint_right.1 hBR_disj hx
      have hcx : c x = decide (p1 x + p0 x < q1 x + q0 x) := by simp [c, hxA, hxB]
      rw [sum_union hAB_disj]
      have hA_c : (∑ y ∈ A, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
          if c x = true then p1 x + p0 x else 0 := by
        by_cases ht : c x = true
        · simp only [ht, ↓reduceIte]
          calc (∑ y ∈ A, if H.Adj x y ∧ true = c y then (1 : ℕ) else 0)
              = ∑ y ∈ A, if H.Adj x y then 1 else 0 :=
                sum_congr rfl fun y hy => by simp [hcA y hy]
            _ = p1 x + p0 x := by
                rw [← hA_un, sum_union hA_disj, ← card_filter, ← card_filter]
        · simp only [ht]
          exact sum_eq_zero fun y hy => by simp [hcA y hy]
      have hB_c : (∑ y ∈ B, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
          if c x = false then q1 x + q0 x else 0 := by
        by_cases hf : c x = false
        · simp only [hf, ↓reduceIte]
          calc (∑ y ∈ B, if H.Adj x y ∧ false = c y then (1 : ℕ) else 0)
              = ∑ y ∈ B, if H.Adj x y then 1 else 0 :=
                sum_congr rfl fun y hy => by simp [hcB y hy]
            _ = q1 x + q0 x := by
                rw [← hB_un, sum_union hB_disj, ← card_filter, ← card_filter]
        · simp only [hf]
          exact sum_eq_zero fun y hy => by simp [hcB y hy]
      rw [hA_c, hB_c, hcx]
      by_cases hlt : p1 x + p0 x < q1 x + q0 x <;> simp [hlt] <;> omega
    have hsym : (∑ x ∈ A ∪ B, ∑ y ∈ R, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
        ∑ x ∈ R, ∑ y ∈ A ∪ B, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
        if_congr (by rw [H.adj_comm y x, eq_comm]) rfl rfl
    unfold bad24 at hbad
    rw [← hpart, sum_union hAB_R_disj] at hbad
    simp_rw [sum_union hAB_R_disj] at hbad
    rw [sum_add_distrib, sum_add_distrib, hAB0, hR0, hsym, hRAB] at hbad
    have hr1 : ∑ x ∈ R, min (p1 x + p0 x) (q1 x + q0 x) =
        6 + ∑ x ∈ R', min (p1 x + p0 x) (q1 x + q0 x) := by
      rw [← add_sum_erase R _ hx1R, hx1_p1, hx1_p0, hx1_q1, hx1_q0]; rfl
    omega
  -- Cut 2: (A1 ∪ B1) vs (A0 ∪ B0), greedy R -> m ≤ e00 + ∑ x ∈ R', min (p0 x + q0 x) (p1 x + q1 x)
  have hcut_00 : m ≤ e00 + ∑ x ∈ R', min (p0 x + q0 x) (p1 x + q1 x) := by
    let S1 := A1 ∪ B1
    let S0 := A0 ∪ B0
    have hS1_S0 : Disjoint S1 S0 := disjoint_union_left.2
      ⟨disjoint_union_right.2 ⟨hA_disj, hAB_disj.mono hA1_sub hB0_sub⟩,
       disjoint_union_right.2 ⟨hAB_disj.symm.mono hB1_sub hA0_sub, hB_disj⟩⟩
    have hS10_eq : S1 ∪ S0 = A ∪ B := by
      ext w; simp only [S1, S0, mem_union]
      constructor
      · rintro ((h | h) | (h | h))
        · exact Or.inl (hA1_sub h)
        · exact Or.inr (hB1_sub h)
        · exact Or.inl (hA0_sub h)
        · exact Or.inr (hB0_sub h)
      · rintro (h | h)
        · rcases mem_union.1 (hA_un.symm ▸ h) with h1 | h0
          · exact Or.inl (Or.inl h1)
          · exact Or.inr (Or.inl h0)
        · rcases mem_union.1 (hB_un.symm ▸ h) with h1 | h0
          · exact Or.inl (Or.inr h1)
          · exact Or.inr (Or.inr h0)
    let c (w : Fin 24) : Bool :=
      if w ∈ S1 then true else if w ∈ S0 then false else decide (p1 w + q1 w < p0 w + q0 w)
    have hbad := hbad_ge c
    have hAB_R_disj : Disjoint (A ∪ B) R := disjoint_union_left.2 ⟨hAR_disj, hBR_disj⟩
    have hcS1 : ∀ w ∈ S1, c w = true := fun w hw => by simp [c, hw]
    have hcS0 : ∀ w ∈ S0, c w = false := fun w hw => by
      have hwn1 : w ∉ S1 := Finset.disjoint_right.1 hS1_S0 hw
      simp [c, hwn1, hw]
    have hS1_ind : ∀ x ∈ S1, ∀ y ∈ S1, ¬ H.Adj x y := by
      intro x hx y hy hxy
      rcases mem_union.1 hx with hx1 | hx2 <;> rcases mem_union.1 hy with hy1 | hy2
      · exact hA_ind x (hA1_sub hx1) y (hA1_sub hy1) hxy
      · exact hA1B1_no x hx1 y hy2 hxy
      · exact hA1B1_no y hy1 x hx2 hxy.symm
      · exact hB_ind x (hB1_sub hx2) y (hB1_sub hy2) hxy
    have hS10_bad : (∑ x ∈ A ∪ B, ∑ y ∈ A ∪ B, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
        2 * e00 := by
      rw [← hS10_eq, sum_union hS1_S0]
      simp_rw [sum_union hS1_S0]
      rw [sum_add_distrib, sum_add_distrib]
      have z11 : (∑ x ∈ S1, ∑ y ∈ S1, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = 0 :=
        sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg fun h => hS1_ind x hx y hy h.1
      have z10 : (∑ x ∈ S1, ∑ y ∈ S0, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = 0 :=
        sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [hcS1 x hx, hcS0 y hy]
      have z01 : (∑ x ∈ S0, ∑ y ∈ S1, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = 0 :=
        sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [hcS0 x hx, hcS1 y hy]
      have e00_eq : (∑ x ∈ S0, ∑ y ∈ S0, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = 2 * e00 := by
        have h1 : (∑ x ∈ S0, ∑ y ∈ S0, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
            ∑ x ∈ S0, ∑ y ∈ S0, if H.Adj x y then 1 else 0 :=
          sum_congr rfl fun x hx => sum_congr rfl fun y hy => by simp [hcS0 x hx, hcS0 y hy]
        rw [h1]
        have hA0B0_disj : Disjoint A0 B0 := hAB_disj.mono hA0_sub hB0_sub
        dsimp only [S0]
        rw [sum_union hA0B0_disj]; simp_rw [sum_union hA0B0_disj]
        rw [sum_add_distrib, sum_add_distrib,
          hind_zero A0 (fun x hx y hy => hA_ind x (hA0_sub hx) y (hA0_sub hy)),
          hind_zero B0 (fun x hx y hy => hB_ind x (hB0_sub hx) y (hB0_sub hy)),
          zero_add, add_zero, hpair_sym B0 A0]; omega
      rw [z11, z10, z01, e00_eq]; omega
    have hR0 : (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = 0 :=
      sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg fun h => hR_ind x hx y hy h.1
    have hRAB : (∑ x ∈ R, ∑ y ∈ A ∪ B, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
        ∑ x ∈ R, min (p0 x + q0 x) (p1 x + q1 x) := by
      apply sum_congr rfl; intro x hx
      have hxAB : x ∉ A ∪ B := Finset.disjoint_right.1 hAB_R_disj hx
      have hxS1 : x ∉ S1 := fun h => hxAB (hS10_eq ▸ mem_union_left S0 h)
      have hxS0 : x ∉ S0 := fun h => hxAB (hS10_eq ▸ mem_union_right S1 h)
      have hcx : c x = decide (p1 x + q1 x < p0 x + q0 x) := by simp [c, hxS1, hxS0]
      rw [← hS10_eq, sum_union hS1_S0]
      have h1 : (∑ y ∈ S1, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
          if c x = true then p1 x + q1 x else 0 := by
        by_cases ht : c x = true
        · simp only [ht, ↓reduceIte]
          calc (∑ y ∈ S1, if H.Adj x y ∧ true = c y then (1 : ℕ) else 0)
              = ∑ y ∈ S1, if H.Adj x y then 1 else 0 :=
                sum_congr rfl fun y hy => by simp [hcS1 y hy]
            _ = p1 x + q1 x := by
                rw [sum_union (hAB_disj.mono hA1_sub hB1_sub), ← card_filter, ← card_filter]
        · simp only [ht]
          exact sum_eq_zero fun y hy => by simp [hcS1 y hy]
      have h0 : (∑ y ∈ S0, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
          if c x = false then p0 x + q0 x else 0 := by
        by_cases hf : c x = false
        · simp only [hf, ↓reduceIte]
          calc (∑ y ∈ S0, if H.Adj x y ∧ false = c y then (1 : ℕ) else 0)
              = ∑ y ∈ S0, if H.Adj x y then 1 else 0 :=
                sum_congr rfl fun y hy => by simp [hcS0 y hy]
            _ = p0 x + q0 x := by
                rw [sum_union (hAB_disj.mono hA0_sub hB0_sub), ← card_filter, ← card_filter]
        · simp only [hf]
          exact sum_eq_zero fun y hy => by simp [hcS0 y hy]
      rw [h1, h0, hcx]
      by_cases hlt : p1 x + q1 x < p0 x + q0 x <;> simp [hlt] <;> omega
    have hsym : (∑ x ∈ A ∪ B, ∑ y ∈ R, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
        ∑ x ∈ R, ∑ y ∈ A ∪ B, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
        if_congr (by rw [H.adj_comm y x, eq_comm]) rfl rfl
    unfold bad24 at hbad
    rw [← hpart, sum_union hAB_R_disj] at hbad
    simp_rw [sum_union hAB_R_disj] at hbad
    rw [sum_add_distrib, sum_add_distrib, hS10_bad, hR0, hsym, hRAB] at hbad
    have hr0 : ∑ x ∈ R, min (p0 x + q0 x) (p1 x + q1 x) =
        ∑ x ∈ R', min (p0 x + q0 x) (p1 x + q1 x) := by
      rw [← add_sum_erase R _ hx1R, hx1_p0, hx1_q0]; simp; rfl
    omega
  -- Cut 3 & Cut 4 via deg20_cut_one_side
  have hcut_01 : m ≤ e01 + ∑ x ∈ R', q0 x := by
    have h := deg20_cut_one_side H m hbad_ge A A1 A0 B B1 B0 R
      hAB_disj hAR_disj hBR_disj hpart hA_disj hA_un hB1_sub hB0_sub hB_disj hB_un
      hA_ind hB_ind hR_ind hA1B1_no
    have hq_eq : ∑ x ∈ R, (B0.filter (H.Adj x)).card = ∑ x ∈ R', q0 x := by
      change ∑ x ∈ R, q0 x = _
      rw [← add_sum_erase R q0 hx1R, hx1_q0, zero_add]
    rw [hq_eq] at h; exact h
  have hcut_10 : m ≤ e10 + ∑ x ∈ R', p0 x := by
    have h := deg20_cut_one_side H m hbad_ge B B1 B0 A A1 A0 R
      hAB_disj.symm hBR_disj hAR_disj (by rw [union_comm B A]; exact hpart)
      hB_disj hB_un hA1_sub hA0_sub hA_disj hA_un
      hB_ind hA_ind hR_ind (fun b hb a ha hba => hA1B1_no a ha b hb hba.symm)
    have hp_eq : ∑ x ∈ R, (A0.filter (H.Adj x)).card = ∑ x ∈ R', p0 x := by
      change ∑ x ∈ R, p0 x = _
      rw [← add_sum_erase R p0 hx1R, hx1_p0, zero_add]
    have he10_sym : (∑ b ∈ B0, ∑ a ∈ A1, if H.Adj b a then (1 : ℕ) else 0) = e10 :=
      hpair_sym B0 A1
    rw [hp_eq, he10_sym] at h; exact h
  -- Degree-sum lower bounds on A1 and B1 via deg20_deg_side
  have hdeg_A1 : 6 * (d - 1) ≤ e10 + 6 + ∑ x ∈ R', p1 x := by
    have h := deg20_deg_side H d hmin A A1 B B1 B0 R
      hAB_disj hAR_disj hBR_disj hpart hA1_sub hA1_card hB_disj hB_un hA_ind hA1B1_no
    have hp1_eq : ∑ x ∈ R, (A1.filter (H.Adj x)).card = 6 + ∑ x ∈ R', p1 x := by
      change ∑ x ∈ R, p1 x = _
      rw [← add_sum_erase R p1 hx1R, hx1_p1]
    rw [hp1_eq] at h; change 6 * (d - 1) ≤ e10 + (6 + ∑ x ∈ R', p1 x) at h; omega
  have hdeg_B1 : 6 * (d - 1) ≤ e01 + 6 + ∑ x ∈ R', q1 x := by
    have h := deg20_deg_side H d hmin B B1 A A1 A0 R
      hAB_disj.symm hBR_disj hAR_disj (by rw [union_comm B A]; exact hpart)
      hB1_sub hB1_card hA_disj hA_un hB_ind (fun b hb a ha hba => hA1B1_no a ha b hb hba.symm)
    have hq1_eq : ∑ x ∈ R, (B1.filter (H.Adj x)).card = 6 + ∑ x ∈ R', q1 x := by
      change ∑ x ∈ R, q1 x = _
      rw [← add_sum_erase R q1 hx1R, hx1_q1]
    have he01_sym : (∑ b ∈ B1, ∑ a ∈ A0, if H.Adj b a then (1 : ℕ) else 0) = e01 :=
      hpair_sym B1 A0
    rw [hq1_eq, he01_sym] at h; omega
  -- Triangle-free missing-edge caps
  have he00_le : e00 ≤ a0 * b0 := by
    have h := bipartite_tf_edge_cap H tri A0 B0 x1
    change _ + e00 ≤ a0 * b0 at h; omega
  have he01_le : e01 ≤ 6 * a0 := by
    have h := bipartite_tf_edge_cap H tri A0 B1 x1
    rw [hB1_card] at h; change _ + e01 ≤ a0 * 6 at h; omega
  have he10_le : e10 ≤ 6 * b0 := by
    have h := bipartite_tf_edge_cap H tri A1 B0 x1
    rw [hA1_card] at h; change _ + e10 ≤ 6 * b0 at h; omega
  set M00 := a0 * b0 - e00
  set M01 := 6 * a0 - e01
  set M10 := 6 * b0 - e10
  have hM00 : ∀ x ∈ R', p0 x * q0 x ≤ M00 := fun x _ => by
    have h := bipartite_tf_edge_cap H tri A0 B0 x
    change p0 x * q0 x + e00 ≤ a0 * b0 at h; omega
  have hM01 : ∀ x ∈ R', p0 x * q1 x ≤ M01 := fun x _ => by
    have h := bipartite_tf_edge_cap H tri A0 B1 x
    rw [hB1_card] at h; change p0 x * q1 x + e01 ≤ a0 * 6 at h; omega
  have hM10 : ∀ x ∈ R', p1 x * q0 x ≤ M10 := fun x _ => by
    have h := bipartite_tf_edge_cap H tri A1 B0 x
    rw [hA1_card] at h; change p1 x * q0 x + e10 ≤ 6 * b0 at h; omega
  -- Aggregate sums over R'
  set Sp0 := ∑ x ∈ R', p0 x
  set Sq0 := ∑ x ∈ R', q0 x
  set Sp1 := ∑ x ∈ R', p1 x
  set Sq1 := ∑ x ∈ R', q1 x
  set Smn := ∑ x ∈ R', min (p1 x + p0 x) (q1 x + q0 x)
  set Sg0 := ∑ x ∈ R', min (p0 x + q0 x) (p1 x + q1 x)
  have hS_le : Sp1 + Sp0 + Sq1 + Sq0 ≤ 36 := by
    have h1 : Sp1 + Sp0 + Sq1 + Sq0 = ∑ x ∈ R', (p1 x + p0 x + q1 x + q0 x) := by
      simp only [Sp1, Sp0, Sq1, Sq0, sum_add_distrib]
    rw [h1]
    calc _ ≤ ∑ _x ∈ R', (12 : ℕ) := sum_le_sum fun x hx => by
          have := hdeg_split x (mem_of_mem_erase hx)
          have := hmaxdeg x; omega
      _ = 36 := by rw [sum_const, hR'_card, smul_eq_mul]
  have hSg0_le1 : Sg0 ≤ Sp0 + Sq0 := by
    rw [← sum_add_distrib]; exact sum_le_sum fun x _ => min_le_left _ _
  have hSg0_le2 : Sg0 ≤ Sp1 + Sq1 := by
    rw [← sum_add_distrib]; exact sum_le_sum fun x _ => min_le_right _ _
  have hSmn_le18 : Smn ≤ 18 := by
    calc Smn ≤ ∑ _x ∈ R', (6 : ℕ) := sum_le_sum fun x hx => by
          have := hdeg_split x (mem_of_mem_erase hx)
          have := hmaxdeg x; omega
      _ = 18 := by rw [sum_const, hR'_card, smul_eq_mul]
  have he_lo_sum : 100 - d ≤ e00 + e01 + e10 + 12 + (Sp1 + Sp0 + Sq1 + Sq0) := by
    have h1 : Sp1 + Sp0 + Sq1 + Sq0 = ∑ x ∈ R', (p1 x + p0 x + q1 x + q0 x) := by
      simp only [Sp1, Sp0, Sq1, Sq0, sum_add_distrib]
    omega
  -- Per-vertex product identities summed over R' via deg20_sum_bounds
  have hdeg12_R' : ∀ x ∈ R', p1 x + p0 x + q1 x + q0 x ≤ 12 := fun x hx => by
    have := hdeg_split x (mem_of_mem_erase hx); have := hmaxdeg x; omega
  obtain ⟨h6Sp0, h6Sq0, h6S0_cap⟩ := deg20_sum_bounds R' p1 p0 q1 q0 a0 b0 M00 M01 M10 hR'_card
    hdeg12_R' (fun x hx => hp0_le x (mem_of_mem_erase hx))
    (fun x hx => hq0_le x (mem_of_mem_erase hx)) hM00 hM01 hM10
  have h6S0_6 : 6 * (Sp0 + Sq0) ≤ 3 * (2 * M00 + M01 + M10) + 6 * (18 - Smn) :=
    h6S0_cap 6 fun x hx => by
      have := hp0_le x (mem_of_mem_erase hx); have := hq0_le x (mem_of_mem_erase hx); omega
  have h5cap : M00 < (a0 - 1) * (b0 - 1) →
      6 * (Sp0 + Sq0) ≤ 3 * (2 * M00 + M01 + M10) + 5 * (18 - Smn) := by
    intro hM
    refine h6S0_cap 5 fun x hx => ?_
    have hp := hp0_le x (mem_of_mem_erase hx)
    have hq := hq0_le x (mem_of_mem_erase hx)
    have hmul := hM00 x hx
    by_contra! hgt
    have : p0 x = a0 - 1 ∧ q0 x = b0 - 1 := by omega
    rw [this.1, this.2] at hmul; omega
  have hspec : d = 6 ∧ a0 = 4 ∧ b0 = 4 ∧ M00 = 5 ∧ (M01 = 6 ∧ M10 = 7 ∨ M01 = 7 ∧ M10 = 6) := by
    have he00_add : e00 + M00 = a0 * b0 := Nat.add_sub_cancel' he00_le
    have he01_add : e01 + M01 = 6 * a0 := Nat.add_sub_cancel' he01_le
    have he10_add : e10 + M10 = 6 * b0 := Nat.add_sub_cancel' he10_le
    rcases hab0_cases with ⟨ha4, hb4⟩ | ⟨ha5, hb3⟩ | ⟨ha6, hb2⟩
    · have h := deg20_arith_44 d e00 e01 e10 M00 M01 M10 Sp0 Sq0 Sp1 Sq1 Smn Sg0
        hd4 hd8 (by rw [he00_add, ha4, hb4]) (by rw [he01_add, ha4])
        (by rw [he10_add, hb4]) hcut_AB hSmn_le18 hcut_00 hSg0_le1 hSg0_le2
        hcut_01 hcut_10 hdeg_A1 hdeg_B1 hS_le he_lo_sum
        (by rw [ha4] at h6Sp0; exact h6Sp0) (by rw [hb4] at h6Sq0; exact h6Sq0) h6S0_6
        (fun hM => h5cap (by rw [ha4, hb4]; exact hM))
      exact ⟨h.1, ha4, hb4, h.2.1, h.2.2⟩
    · exact (deg20_arith_53 d e00 e01 e10 M00 M01 M10 Sp0 Sq0 Sp1 Sq1 Smn Sg0
        hd4 hd8 (by rw [he00_add, ha5, hb3]) (by rw [he01_add, ha5])
        (by rw [he10_add, hb3]) hcut_AB hSmn_le18 hcut_00 hSg0_le1 hSg0_le2
        hcut_01 hcut_10 hdeg_A1 hdeg_B1 hS_le he_lo_sum
        (by rw [ha5] at h6Sp0; exact h6Sp0) (by rw [hb3] at h6Sq0; exact h6Sq0) h6S0_6
        (fun hM => h5cap (by rw [ha5, hb3]; exact hM))).elim
    · exact (deg20_arith_62 d e00 e01 e10 M00 M01 M10 Sp0 Sq0 Sp1 Sq1 Smn Sg0
        hd4 hd8 (by rw [he00_add, ha6, hb2]) (by rw [he01_add, ha6])
        (by rw [he10_add, hb2]) hcut_AB hSmn_le18 hcut_00 hSg0_le1 hSg0_le2
        hcut_01 hcut_10 hdeg_A1 hdeg_B1 hS_le he_lo_sum
        (by rw [ha6] at h6Sp0; exact h6Sp0) (by rw [hb2] at h6Sq0; exact h6Sq0) h6S0_6
        (fun hM => h5cap (by rw [ha6, hb2]; exact hM))).elim
  rcases hspec with ⟨rfl, ha4, hb4, hM5, hM67⟩
  have he00_add : e00 + M00 = 16 := by rw [Nat.add_sub_cancel' he00_le, ha4, hb4]
  have he01_add : e01 + M01 = 24 := by rw [Nat.add_sub_cancel' he01_le, ha4]
  have he10_add : e10 + M10 = 24 := by rw [Nat.add_sub_cancel' he10_le, hb4]
  exact deg20_special_d6 R' p1 p0 q1 q0 M00 M01 M10 hR'_card hM5 (by omega)
    hdeg12_R' (fun x hx => by have := hp0_le x (mem_of_mem_erase hx); omega)
    (fun x hx => by have := hq0_le x (mem_of_mem_erase hx); omega)
    hM00 hM01 hM10 (by omega) (by omega) (by omega)

private lemma edge_deg_sum_le19 (H : SimpleGraph (Fin 24)) (tri : H.CliqueFree 3) (d : ℕ)
    (hd8 : d ≤ 8)
    (hmaxdeg : ∀ w : Fin 24, H.degree w ≤ 12)
    (hedgesum20 : ∀ u v : Fin 24, H.Adj u v → H.degree u + H.degree v ≤ 20)
    (hedge_lo : 100 - d ≤ H.edgeFinset.card)
    (hmin : ∀ w : Fin 24, d - 1 ≤ H.degree w)
    (hcore : ∀ c : Fin 24 → Bool, 50 < bad24 H c + 2 * (d / 2))
    {u v : Fin 24} (huv : H.Adj u v) : H.degree u + H.degree v ≤ 19 := by
  by_contra! hgt
  have hsum20 : H.degree u + H.degree v = 20 := by have := hedgesum20 u v huv; omega
  let A := H.neighborFinset u
  let B := H.neighborFinset v
  let W := A ∪ B
  let R := Wᶜ
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro w hwu hwv
    exact tf24 tri huv ((mem_neighborFinset _ _ _).1 hwu) ((mem_neighborFinset _ _ _).1 hwv)
  have hA_card : A.card = H.degree u := H.card_neighborFinset_eq_degree u
  have hB_card : B.card = H.degree v := H.card_neighborFinset_eq_degree v
  have hW_card : W.card = 20 := by rw [card_union_of_disjoint hAB_disj, hA_card, hB_card, hsum20]
  have hR_card : R.card = 4 := by
    rw [card_compl, Fintype.card_fin, hW_card]
  have hWR_disj : Disjoint W R := disjoint_compl_right
  have hWR_un : W ∪ R = univ := union_compl W
  by_cases hRedge : ∃ x ∈ R, ∃ y ∈ R, H.Adj x y
  · obtain ⟨x, hx, y, hy, hxy⟩ := hRedge
    obtain ⟨cR, hcR⟩ := bipartite_fin4_tf H tri R hR_card
    obtain ⟨c, hc⟩ := edge_cut_opt24 H tri huv cR
    change bad24 H c ≤
      (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ cR x = cR y then 1 else 0) +
      (∑ x ∈ R, ∑ y ∈ W, if H.Adj x y then 1 else 0) at hc
    rw [hcR, zero_add] at hc
    have hRW_split : (∑ r ∈ R, ∑ w ∈ W, if H.Adj r w then (1 : ℕ) else 0) +
        (∑ r ∈ R, ∑ s ∈ R, if H.Adj r s then (1 : ℕ) else 0) = ∑ r ∈ R, H.degree r := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro r _
      rw [← sum_union hWR_disj, hWR_un, ← H.card_neighborFinset_eq_degree,
        H.neighborFinset_eq_filter, card_filter]
    have hRR_ge2 : 2 ≤ ∑ r ∈ R, ∑ s ∈ R, if H.Adj r s then (1 : ℕ) else 0 := by
      have hne : x ≠ y := hxy.ne
      have hx_term : 1 ≤ ∑ s ∈ R, if H.Adj x s then (1 : ℕ) else 0 := by
        calc 1 = if H.Adj x y then (1 : ℕ) else 0 := by simp [hxy]
          _ ≤ ∑ s ∈ R, if H.Adj x s then (1 : ℕ) else 0 :=
              single_le_sum (f := fun s => if H.Adj x s then (1 : ℕ) else 0)
                (fun _ _ => Nat.zero_le _) hy
      have hy_term : 1 ≤ ∑ s ∈ R, if H.Adj y s then (1 : ℕ) else 0 := by
        calc 1 = if H.Adj y x then (1 : ℕ) else 0 := by simp [hxy.symm]
          _ ≤ ∑ s ∈ R, if H.Adj y s then (1 : ℕ) else 0 :=
              single_le_sum (f := fun s => if H.Adj y s then (1 : ℕ) else 0)
                (fun _ _ => Nat.zero_le _) hx
      have hpair : ({x, y} : Finset (Fin 24)) ⊆ R := by
        intro z hz; rcases mem_insert.1 hz with rfl | hz
        · exact hx
        · rw [mem_singleton.1 hz]; exact hy
      have hle := sum_le_sum_of_subset_of_nonneg
        (f := fun r => ∑ s ∈ R, if H.Adj r s then (1 : ℕ) else 0) hpair (fun _ _ _ => Nat.zero_le _)
      rw [sum_pair hne] at hle
      omega
    have hdeg_R : ∑ r ∈ R, H.degree r ≤ 44 := by
      have hne : x ≠ y := hxy.ne
      have hy' : y ∈ R.erase x := mem_erase.2 ⟨hne.symm, hy⟩
      rw [← add_sum_erase R _ hx, ← add_sum_erase (R.erase x) _ hy']
      have hrest : ∑ r ∈ (R.erase x).erase y, H.degree r ≤ 24 := by
        calc _ ≤ ∑ _r ∈ (R.erase x).erase y, (12 : ℕ) := sum_le_sum fun r _ => hmaxdeg r
          _ = 24 := by rw [sum_const, card_erase_of_mem hy', card_erase_of_mem hx, hR_card, smul_eq_mul]
      have hxy20 := hedgesum20 x y hxy
      omega
    have hbad := hcore c
    omega
  · push Not at hRedge
    -- R is independent of size 4!
    have hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y := fun x hx y hy hxy =>
      tf24 tri ((mem_neighborFinset _ _ _).1 hx) ((mem_neighborFinset _ _ _).1 hy) hxy
    have hB_ind : ∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y := fun x hx y hy hxy =>
      tf24 tri ((mem_neighborFinset _ _ _).1 hx) ((mem_neighborFinset _ _ _).1 hy) hxy
    have hAR_disj : Disjoint A R := hWR_disj.mono_left subset_union_left
    have hBR_disj : Disjoint B R := hWR_disj.mono_left subset_union_right
    -- Compute A vs B greedy R cut to get sum_{x ∈ R} min(deg_A x, deg_B x) ≥ 26 - d/2
    let aR (x : Fin 24) := (A.filter (H.Adj x)).card
    let bR (x : Fin 24) := (B.filter (H.Adj x)).card
    have hab_deg : ∀ x ∈ R, aR x + bR x = H.degree x := by
      intro x hx
      have hsub : H.neighborFinset x = A.filter (H.Adj x) ∪ B.filter (H.Adj x) := by
        ext w; simp only [mem_neighborFinset, mem_union, mem_filter]
        constructor
        · intro hxw
          rcases mem_union.1 (hWR_un ▸ mem_univ w) with hwW | hwR
          · rcases mem_union.1 hwW with hwA | hwB
            · exact Or.inl ⟨hwA, hxw⟩
            · exact Or.inr ⟨hwB, hxw⟩
          · exact (hRedge x hx w hwR hxw).elim
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      rw [← H.card_neighborFinset_eq_degree, hsub,
        card_union_of_disjoint (hAB_disj.mono (filter_subset _ _) (filter_subset _ _))]
    have hsum_min : 26 - d / 2 ≤ ∑ x ∈ R, min (aR x) (bR x) := by
      let c (w : Fin 24) : Bool :=
        if w ∈ A then true else if w ∈ B then false else decide (aR w < bR w)
      have hbad := hcore c
      have hev := bad24_even H c
      have hcA : ∀ w ∈ A, c w = true := fun w hw => by simp [c, hw]
      have hcB : ∀ w ∈ B, c w = false := fun w hw => by
        have hwnA : w ∉ A := Finset.disjoint_right.1 hAB_disj hw
        simp [c, hwnA, hw]
      have hW0 : (∑ x ∈ W, ∑ y ∈ W, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = 0 := by
        apply sum_eq_zero; intro x hx; apply sum_eq_zero; intro y hy
        suffices ¬ (H.Adj x y ∧ c x = c y) by simp [this]
        rintro ⟨hxy, hcxy⟩
        rcases mem_union.1 hx with hxA | hxB <;> rcases mem_union.1 hy with hyA | hyB
        · exact hA_ind x hxA y hyA hxy
        · rw [hcA x hxA, hcB y hyB] at hcxy; exact Bool.noConfusion hcxy
        · rw [hcB x hxB, hcA y hyA] at hcxy; exact Bool.noConfusion hcxy
        · exact hB_ind x hxB y hyB hxy
      have hR0 : (∑ x ∈ R, ∑ y ∈ R, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = 0 :=
        sum_eq_zero fun x hx => sum_eq_zero fun y hy => if_neg fun h => hRedge x hx y hy h.1
      have hRW : (∑ x ∈ R, ∑ y ∈ W, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
          ∑ x ∈ R, min (aR x) (bR x) := by
        apply sum_congr rfl; intro x hx
        have hxA : x ∉ A := Finset.disjoint_right.1 hAR_disj hx
        have hxB : x ∉ B := Finset.disjoint_right.1 hBR_disj hx
        have hcx : c x = decide (aR x < bR x) := by simp [c, hxA, hxB]
        rw [sum_union hAB_disj]
        have h1 : (∑ y ∈ A, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
            if c x = true then aR x else 0 := by
          by_cases ht : c x = true
          · simp only [ht, ↓reduceIte, aR, card_filter]
            exact sum_congr rfl fun y hy => by simp [hcA y hy]
          · simp only [ht]
            exact sum_eq_zero fun y hy => by simp [hcA y hy]
        have h2 : (∑ y ∈ B, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
            if c x = false then bR x else 0 := by
          by_cases hf : c x = false
          · simp only [hf, ↓reduceIte, bR, card_filter]
            exact sum_congr rfl fun y hy => by simp [hcB y hy]
          · simp only [hf]
            exact sum_eq_zero fun y hy => by simp [hcB y hy]
        rw [h1, h2, hcx]
        by_cases hlt : aR x < bR x <;> simp [hlt] <;> omega
      have hsym : (∑ x ∈ W, ∑ y ∈ R, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
          ∑ x ∈ R, ∑ y ∈ W, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0 := by
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
          if_congr (by rw [H.adj_comm y x, eq_comm]) rfl rfl
      unfold bad24 at hbad
      rw [← hWR_un, sum_union hWR_disj] at hbad
      simp_rw [sum_union hWR_disj] at hbad
      rw [sum_add_distrib, sum_add_distrib, hW0, hR0, hsym, hRW] at hbad
      omega
    have hmin_le6 : ∀ x ∈ R, min (aR x) (bR x) ≤ 6 := fun x hx => by
      have := hab_deg x hx; have := hmaxdeg x; omega
    have hsum_le24 : ∑ x ∈ R, min (aR x) (bR x) ≤ 24 := by
      calc _ ≤ ∑ _x ∈ R, (6 : ℕ) := sum_le_sum hmin_le6
        _ = 24 := by rw [sum_const, hR_card, smul_eq_mul]
    have hd4 : 4 ≤ d := by omega
    have hRne : R.Nonempty := card_pos.1 (by omega)
    obtain ⟨x1, hx1R, hx1max⟩ := exists_max_image R (fun x => min (aR x) (bR x)) hRne
    have hx1_ge6 : 6 ≤ min (aR x1) (bR x1) := by
      have h4 : ∑ x ∈ R, min (aR x) (bR x) ≤ 4 * min (aR x1) (bR x1) := by
        calc _ ≤ ∑ _x ∈ R, min (aR x1) (bR x1) := sum_le_sum fun x hx => hx1max x hx
          _ = 4 * min (aR x1) (bR x1) := by rw [sum_const, hR_card, smul_eq_mul]
      omega
    have hx1_ab : aR x1 = 6 ∧ bR x1 = 6 := by
      have := hab_deg x1 hx1R; have := hmaxdeg x1; omega
    have huB : u ∈ B := (mem_neighborFinset _ _ _).2 huv.symm
    have hvA : v ∈ A := (mem_neighborFinset _ _ _).2 huv
    have huR : ∀ x ∈ R, ¬ H.Adj x u := fun x hx h =>
      (mem_compl.1 hx) (mem_union_left B ((mem_neighborFinset _ _ _).2 h.symm))
    have hvR : ∀ x ∈ R, ¬ H.Adj x v := fun x hx h =>
      (mem_compl.1 hx) (mem_union_right A ((mem_neighborFinset _ _ _).2 h.symm))
    by_cases hBA : B.card ≤ A.card
    · exact deg20_indep_impossible H tri d hd4 hd8 hmaxdeg hedge_lo hmin hcore
        A B R u v hAB_disj hAR_disj hBR_disj hWR_un hA_ind hB_ind hRedge
        (by omega) hBA (by rw [hA_card]; exact hmaxdeg u) hR_card huB hvA huR hvR
        x1 hx1R hx1_ab.1 hx1_ab.2
    · exact deg20_indep_impossible H tri d hd4 hd8 hmaxdeg hedge_lo hmin hcore
        B A R v u hAB_disj.symm hBR_disj hAR_disj (by rw [union_comm B A]; exact hWR_un)
        hB_ind hA_ind hRedge (by omega) (by omega) (by rw [hB_card]; exact hmaxdeg v) hR_card
        hvA huB hvR huR x1 hx1R hx1_ab.2 hx1_ab.1

/- ## Part 5: Edge upper bound `e(H) ≤ 111` (from `d(u) + d(v) ≤ 19` and `δ(H) ≤ 7`) -/

private lemma edge_le_111 (H : SimpleGraph (Fin 24))
    (h7 : ∃ y : Fin 24, H.degree y ≤ 7)
    (hmaxdeg : ∀ v : Fin 24, H.degree v ≤ 12)
    (hedgesum19 : ∀ u v : Fin 24, H.Adj u v → H.degree u + H.degree v ≤ 19)
    (hindep22 : ∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
      (∑ u ∈ I, H.degree u) + 22 ≤ H.edgeFinset.card) :
    H.edgeFinset.card ≤ 111 := by
  let Vhi := univ.filter (fun v : Fin 24 => 10 ≤ H.degree v)
  let Vlo := univ.filter (fun v : Fin 24 => H.degree v ≤ 9)
  have hdisj : Disjoint Vhi Vlo := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Vhi, Vlo, mem_filter] at h1 h2; omega
  have hunion : Vhi ∪ Vlo = univ := by
    ext v; simp only [Vhi, Vlo, mem_union, mem_filter, mem_univ, true_and, iff_true]; omega
  have hcard : Vhi.card + Vlo.card = 24 := by
    rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
  have hVhi_ind : ∀ u ∈ Vhi, ∀ v ∈ Vhi, ¬ H.Adj u v := by
    intro u hu v hv huv
    have h1 := hedgesum19 u v huv
    simp only [Vhi, mem_filter] at hu hv; omega
  have hS_cap : (∑ v ∈ Vhi, H.degree v) + 22 ≤ H.edgeFinset.card := hindep22 Vhi hVhi_ind
  have htot : (∑ v ∈ Vhi, H.degree v) + (∑ v ∈ Vlo, H.degree v) = 2 * H.edgeFinset.card := by
    rw [← sum_union hdisj, hunion, H.sum_degrees_eq_twice_card_edges]
  by_cases h12 : ∃ v : Fin 24, H.degree v = 12
  · obtain ⟨v0, hv0⟩ := h12
    have hNv0_sub : H.neighborFinset v0 ⊆ Vlo := by
      intro w hw
      have := hedgesum19 v0 w ((mem_neighborFinset _ _ _).1 hw)
      exact mem_filter.2 ⟨mem_univ _, by omega⟩
    have hNv0_le7 : ∀ w ∈ H.neighborFinset v0, H.degree w ≤ 7 := fun w hw => by
      have := hedgesum19 v0 w ((mem_neighborFinset _ _ _).1 hw); omega
    have hVlo_sum : ∑ w ∈ Vlo, H.degree w + 24 ≤ 9 * Vlo.card := by
      have hsplit := sum_sdiff hNv0_sub (f := fun w => H.degree w)
      have h1 : ∑ w ∈ H.neighborFinset v0, H.degree w ≤ 84 := by
        calc _ ≤ ∑ _w ∈ H.neighborFinset v0, (7 : ℕ) := sum_le_sum hNv0_le7
          _ = 84 := by rw [sum_const, H.card_neighborFinset_eq_degree, hv0, smul_eq_mul]
      have h2 : ∑ w ∈ Vlo \ H.neighborFinset v0, H.degree w ≤ 9 * (Vlo \ H.neighborFinset v0).card := by
        calc _ ≤ ∑ _w ∈ Vlo \ H.neighborFinset v0, (9 : ℕ) :=
              sum_le_sum fun w hw => (mem_filter.1 (mem_sdiff.1 hw).1).2
          _ = 9 * (Vlo \ H.neighborFinset v0).card := by rw [sum_const, smul_eq_mul]; ring
      have hc2 : (Vlo \ H.neighborFinset v0).card + 12 = Vlo.card := by
        have h := card_sdiff_add_card_eq_card hNv0_sub
        rw [H.card_neighborFinset_eq_degree, hv0] at h; exact h
      omega
    have hhi_bound : 4 * (∑ v ∈ Vhi, H.degree v) ≤ 36 * Vhi.card + (∑ v ∈ Vhi, H.degree v) := by
      have hper : ∀ v ∈ Vhi, 4 * H.degree v ≤ 36 + H.degree v := fun v hv => by
        have := hmaxdeg v; omega
      have h := sum_le_sum hper
      rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul] at h
      omega
    omega
  · push Not at h12
    have hle11 : ∀ v : Fin 24, H.degree v ≤ 11 := fun v => by
      have := hmaxdeg v; have := h12 v; omega
    by_cases h11 : ∃ v : Fin 24, H.degree v = 11
    · obtain ⟨v0, hv0⟩ := h11
      obtain ⟨y, hy⟩ := h7
      have hNv0_sub : H.neighborFinset v0 ⊆ Vlo := by
        intro w hw
        have := hedgesum19 v0 w ((mem_neighborFinset _ _ _).1 hw)
        exact mem_filter.2 ⟨mem_univ _, by omega⟩
      have hNv0_le8 : ∀ w ∈ H.neighborFinset v0, H.degree w ≤ 8 := fun w hw => by
        have := hedgesum19 v0 w ((mem_neighborFinset _ _ _).1 hw); omega
      have hy_Vlo : y ∈ Vlo := mem_filter.2 ⟨mem_univ _, by omega⟩
      have hVlo_sum : ∑ w ∈ Vlo, H.degree w + 12 ≤ 9 * Vlo.card := by
        have hsplit := sum_sdiff hNv0_sub (f := fun w => H.degree w)
        have hc2 : (Vlo \ H.neighborFinset v0).card + 11 = Vlo.card := by
          have h := card_sdiff_add_card_eq_card hNv0_sub
          rw [H.card_neighborFinset_eq_degree, hv0] at h; exact h
        by_cases hyN : y ∈ H.neighborFinset v0
        · have h1 : ∑ w ∈ H.neighborFinset v0, H.degree w ≤ 87 := by
            rw [← add_sum_erase _ _ hyN]
            have hrest : ∑ w ∈ (H.neighborFinset v0).erase y, H.degree w ≤ 80 := by
              calc _ ≤ ∑ _w ∈ (H.neighborFinset v0).erase y, (8 : ℕ) :=
                    sum_le_sum fun w hw => hNv0_le8 w (mem_of_mem_erase hw)
                _ = 80 := by
                    rw [sum_const, card_erase_of_mem hyN, H.card_neighborFinset_eq_degree, hv0,
                      smul_eq_mul]
            omega
          have h2 : ∑ w ∈ Vlo \ H.neighborFinset v0, H.degree w ≤ 9 * (Vlo \ H.neighborFinset v0).card := by
            calc _ ≤ ∑ _w ∈ Vlo \ H.neighborFinset v0, (9 : ℕ) :=
                  sum_le_sum fun w hw => (mem_filter.1 (mem_sdiff.1 hw).1).2
              _ = 9 * (Vlo \ H.neighborFinset v0).card := by rw [sum_const, smul_eq_mul]; ring
          omega
        · have h1 : ∑ w ∈ H.neighborFinset v0, H.degree w ≤ 88 := by
            calc _ ≤ ∑ _w ∈ H.neighborFinset v0, (8 : ℕ) := sum_le_sum hNv0_le8
              _ = 88 := by rw [sum_const, H.card_neighborFinset_eq_degree, hv0, smul_eq_mul]
          have hyS : y ∈ Vlo \ H.neighborFinset v0 := mem_sdiff.2 ⟨hy_Vlo, hyN⟩
          have h2 : ∑ w ∈ Vlo \ H.neighborFinset v0, H.degree w + 2 ≤
              9 * (Vlo \ H.neighborFinset v0).card := by
            rw [← add_sum_erase _ _ hyS]
            have hrest : ∑ w ∈ (Vlo \ H.neighborFinset v0).erase y, H.degree w ≤
                9 * ((Vlo \ H.neighborFinset v0).card - 1) := by
              calc _ ≤ ∑ _w ∈ (Vlo \ H.neighborFinset v0).erase y, (9 : ℕ) :=
                    sum_le_sum fun w hw => (mem_filter.1 (mem_sdiff.1 (mem_of_mem_erase hw)).1).2
                _ = 9 * ((Vlo \ H.neighborFinset v0).card - 1) := by
                    rw [sum_const, card_erase_of_mem hyS, smul_eq_mul]; ring
            have hpos : 1 ≤ (Vlo \ H.neighborFinset v0).card := card_pos.2 ⟨y, hyS⟩
            omega
          omega
      have hhi_bound : 11 * (∑ v ∈ Vhi, H.degree v) ≤ 99 * Vhi.card + 2 * (∑ v ∈ Vhi, H.degree v) := by
        have hper : ∀ v ∈ Vhi, 11 * H.degree v ≤ 99 + 2 * H.degree v := fun v _ => by
          have := hle11 v; omega
        have h := sum_le_sum hper
        rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at h
        omega
      omega
    · push Not at h11
      have hle10 : ∀ v : Fin 24, H.degree v ≤ 10 := fun v => by
        have := hle11 v; have := h11 v; omega
      obtain ⟨y, hy⟩ := h7
      have hy_Vlo : y ∈ Vlo := mem_filter.2 ⟨mem_univ _, by omega⟩
      have hVlo_sum : ∑ w ∈ Vlo, H.degree w + 2 ≤ 9 * Vlo.card := by
        rw [← add_sum_erase _ _ hy_Vlo]
        have hrest : ∑ w ∈ Vlo.erase y, H.degree w ≤ 9 * (Vlo.card - 1) := by
          calc _ ≤ ∑ _w ∈ Vlo.erase y, (9 : ℕ) :=
                sum_le_sum fun w hw => (mem_filter.1 (mem_of_mem_erase hw)).2
            _ = 9 * (Vlo.card - 1) := by rw [sum_const, card_erase_of_mem hy_Vlo, smul_eq_mul]; ring
        have hpos : 1 ≤ Vlo.card := card_pos.2 ⟨y, hy_Vlo⟩
        omega
      have hhi_eq : ∑ v ∈ Vhi, H.degree v = 10 * Vhi.card := by
        have h1 : ∀ v ∈ Vhi, H.degree v = 10 := fun v hv => by
          have := (mem_filter.1 hv).2; have := hle10 v; omega
        rw [sum_congr rfl h1, sum_const, smul_eq_mul]; ring
      omega

end ReductionCore

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H2_R1
open Finset SimpleGraph
open scoped Classical

/-- Subgoal 1 (`Fin 24`, `d = 8`, minimum degree `7`): maximal triangle-free graph on 24 vertices
with degrees in `[7, 11]`, minimum degree `7`, at most 8 degree-7 vertices, `d(u) + d(v) ≤ 19` for
every edge, `92 ≤ e(H) ≤ 111`, containing a `C_5`, no deleted-`C_5` / `W_8` / `And(4)` / Grötzsch
homomorphism, `α(H) ≤ 13`, at least 3 neighborhood classes per neighborhood, independent-set
degree-sum cap `22`, and optimal edge-cut obstruction `44`. Goal: `bad24 H c ≤ 42`. -/
def H1 : Prop := ∀ H : SimpleGraph (Fin 24),
  (H.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), H ≤ K → K.CliqueFree 3 → K = H) →
  (∀ v : Fin 24, 7 ≤ H.degree v) →
  (∃ y : Fin 24, H.degree y = 7) →
  (univ.filter (fun v : Fin 24 => H.degree v = 7)).card ≤ 8 →
  (∀ v : Fin 24, H.degree v ≤ 11) →
  (∀ u v : Fin 24, H.Adj u v → H.degree u + H.degree v ≤ 19) →
  92 ≤ H.edgeFinset.card →
  H.edgeFinset.card ≤ 111 →
  (∃ cyc : Fin 5 → Fin 24, ∀ i : Fin 5, H.Adj (cyc i) (cyc (i + 1))) →
  (∀ y : Fin 24, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → H.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  (¬ ∃ f : Fin 24 → Fin 8, ∀ u v, H.Adj u v →
    (f v = f u + 3 ∨ f v = f u + 4 ∨ f v = f u + 5)) →
  (¬ ∃ f : Fin 24 → Fin 11, ∀ u v, H.Adj u v →
    (f v = f u + 4 ∨ f v = f u + 5 ∨ f v = f u + 6 ∨ f v = f u + 7)) →
  (¬ ∃ f : Fin 24 → Fin 11, ∀ u v, H.Adj u v →
    (((f u).val < 5 ∨ (f v).val < 5) ∧ (f u).val < 10 ∧ (f v).val < 10 ∧
      (((f u).val + 1) % 5 = (f v).val % 5 ∨ ((f v).val + 1) % 5 = (f u).val % 5)) ∨
    ((f u).val = 10 ∧ 5 ≤ (f v).val ∧ (f v).val < 10) ∨
    ((f v).val = 10 ∧ 5 ≤ (f u).val ∧ (f u).val < 10)) →
  (∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) → I.card ≤ 13) →
  (∀ v : Fin 24, 3 ≤ ((H.neighborFinset v).image (fun u => H.neighborFinset u)).card) →
  (∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
    (∑ u ∈ I, H.degree u) + 22 ≤ H.edgeFinset.card) →
  (∀ u v : Fin 24, H.Adj u v → ∀ cR : Fin 24 → Bool,
    let W := H.neighborFinset u ∪ H.neighborFinset v
    44 ≤ (∑ x ∈ Wᶜ, ∑ y ∈ Wᶜ, if H.Adj x y ∧ cR x = cR y then 1 else 0 : ℕ) +
      (∑ x ∈ Wᶜ, ∑ y ∈ W, if H.Adj x y then 1 else 0 : ℕ)) →
  ∃ c : Fin 24 → Bool, (∑ u, ∑ v, if H.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 42

/-- Subgoal 2 (`Fin 24`, `d ∈ {6, 7}`, minimum degree `5..7`): maximal triangle-free graph on 24
vertices with degrees in `[5, 12]`, `δ(H) ≤ 7`, at most 6 degree-5 vertices, `d(u) + d(v) ≤ 19` for
every edge, `93 ≤ e(H) ≤ 111`, containing a `C_5`, no deleted-`C_5` / `W_8` / `And(4)` / Grötzsch
homomorphism, `α(H) ≤ 13`, at least 3 neighborhood classes per neighborhood, independent-set
degree-sum cap `23`, and optimal edge-cut obstruction `46`. Goal: `bad24 H c ≤ 44`. -/
def H2 : Prop := ∀ H : SimpleGraph (Fin 24),
  (H.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), H ≤ K → K.CliqueFree 3 → K = H) →
  (∀ v : Fin 24, 5 ≤ H.degree v) →
  (∃ y : Fin 24, H.degree y ≤ 7) →
  (univ.filter (fun v : Fin 24 => H.degree v = 5)).card ≤ 6 →
  (∀ v : Fin 24, H.degree v ≤ 12) →
  (∀ u v : Fin 24, H.Adj u v → H.degree u + H.degree v ≤ 19) →
  93 ≤ H.edgeFinset.card →
  H.edgeFinset.card ≤ 111 →
  (∃ cyc : Fin 5 → Fin 24, ∀ i : Fin 5, H.Adj (cyc i) (cyc (i + 1))) →
  (∀ y : Fin 24, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → H.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  (¬ ∃ f : Fin 24 → Fin 8, ∀ u v, H.Adj u v →
    (f v = f u + 3 ∨ f v = f u + 4 ∨ f v = f u + 5)) →
  (¬ ∃ f : Fin 24 → Fin 11, ∀ u v, H.Adj u v →
    (f v = f u + 4 ∨ f v = f u + 5 ∨ f v = f u + 6 ∨ f v = f u + 7)) →
  (¬ ∃ f : Fin 24 → Fin 11, ∀ u v, H.Adj u v →
    (((f u).val < 5 ∨ (f v).val < 5) ∧ (f u).val < 10 ∧ (f v).val < 10 ∧
      (((f u).val + 1) % 5 = (f v).val % 5 ∨ ((f v).val + 1) % 5 = (f u).val % 5)) ∨
    ((f u).val = 10 ∧ 5 ≤ (f v).val ∧ (f v).val < 10) ∨
    ((f v).val = 10 ∧ 5 ≤ (f u).val ∧ (f u).val < 10)) →
  (∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) → I.card ≤ 13) →
  (∀ v : Fin 24, 3 ≤ ((H.neighborFinset v).image (fun u => H.neighborFinset u)).card) →
  (∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
    (∑ u ∈ I, H.degree u) + 23 ≤ H.edgeFinset.card) →
  (∀ u v : Fin 24, H.Adj u v → ∀ cR : Fin 24 → Bool,
    let W := H.neighborFinset u ∪ H.neighborFinset v
    46 ≤ (∑ x ∈ Wᶜ, ∑ y ∈ Wᶜ, if H.Adj x y ∧ cR x = cR y then 1 else 0 : ℕ) +
      (∑ x ∈ Wᶜ, ∑ y ∈ W, if H.Adj x y then 1 else 0 : ℕ)) →
  ∃ c : Fin 24 → Bool, (∑ u, ∑ v, if H.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 44

/-- Subgoal 3 (`Fin 24`, `d ≤ 5`, minimum degree `≤ 7`): maximal triangle-free graph on 24 vertices
with `δ(H) ≤ 7`, `Δ(H) ≤ 12`, `d(u) + d(v) ≤ 19` for every edge, `95 ≤ e(H) ≤ 111`, containing a
`C_5`, no deleted-`C_5` / `W_8` / `And(4)` / Grötzsch homomorphism, `α(H) ≤ 13`, at least 3
neighborhood classes per neighborhood, independent-set degree-sum cap `24`, and optimal edge-cut
obstruction `48`. Goal: `bad24 H c ≤ 46`. -/
def H3 : Prop := ∀ H : SimpleGraph (Fin 24),
  (H.CliqueFree 3 ∧ ∀ K : SimpleGraph (Fin 24), H ≤ K → K.CliqueFree 3 → K = H) →
  (∃ y : Fin 24, H.degree y ≤ 7) →
  (∀ v : Fin 24, H.degree v ≤ 12) →
  (∀ u v : Fin 24, H.Adj u v → H.degree u + H.degree v ≤ 19) →
  95 ≤ H.edgeFinset.card →
  H.edgeFinset.card ≤ 111 →
  (∃ cyc : Fin 5 → Fin 24, ∀ i : Fin 5, H.Adj (cyc i) (cyc (i + 1))) →
  (∀ y : Fin 24, ¬ ∃ g : Fin 24 → Fin 5, ∀ u v, u ≠ y → v ≠ y → H.Adj u v →
    g u + 1 = g v ∨ g v + 1 = g u) →
  (¬ ∃ f : Fin 24 → Fin 8, ∀ u v, H.Adj u v →
    (f v = f u + 3 ∨ f v = f u + 4 ∨ f v = f u + 5)) →
  (¬ ∃ f : Fin 24 → Fin 11, ∀ u v, H.Adj u v →
    (f v = f u + 4 ∨ f v = f u + 5 ∨ f v = f u + 6 ∨ f v = f u + 7)) →
  (¬ ∃ f : Fin 24 → Fin 11, ∀ u v, H.Adj u v →
    (((f u).val < 5 ∨ (f v).val < 5) ∧ (f u).val < 10 ∧ (f v).val < 10 ∧
      (((f u).val + 1) % 5 = (f v).val % 5 ∨ ((f v).val + 1) % 5 = (f u).val % 5)) ∨
    ((f u).val = 10 ∧ 5 ≤ (f v).val ∧ (f v).val < 10) ∨
    ((f v).val = 10 ∧ 5 ≤ (f u).val ∧ (f u).val < 10)) →
  (∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) → I.card ≤ 13) →
  (∀ v : Fin 24, 3 ≤ ((H.neighborFinset v).image (fun u => H.neighborFinset u)).card) →
  (∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
    (∑ u ∈ I, H.degree u) + 24 ≤ H.edgeFinset.card) →
  (∀ u v : Fin 24, H.Adj u v → ∀ cR : Fin 24 → Bool,
    let W := H.neighborFinset u ∪ H.neighborFinset v
    48 ≤ (∑ x ∈ Wᶜ, ∑ y ∈ Wᶜ, if H.Adj x y ∧ cR x = cR y then 1 else 0 : ℕ) +
      (∑ x ∈ Wᶜ, ∑ y ∈ W, if H.Adj x y then 1 else 0 : ℕ)) →
  ∃ c : Fin 24 → Bool, (∑ u, ∑ v, if H.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 46

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 H d hmax hd8 h7 hmaxdeg hedgesum20 hnoC5 hnoW8 hnoAnd4
    halpha13 h3cls hedge_lo _hquad hmin hfew hindep_cap _hecut
  by_contra hno
  push Not at hno
  have hcore : ∀ c : Fin 24 → Bool, 50 < bad24 H c + 2 * (d / 2) := fun c => hno c
  have hcyc : ∃ cyc : Fin 5 → Fin 24, ∀ i : Fin 5, H.Adj (cyc i) (cyc (i + 1)) :=
    exists_C5_of_max24 H hmax hnoC5 (by omega)
  have hnoG : ¬ ∃ f : Fin 24 → Fin 11, ∀ u v, H.Adj u v → GAdj (f u) (f v) := by
    rintro ⟨f, hf⟩
    obtain ⟨c, hc⟩ := grotzsch_cut24 H hnoC5 hnoW8 f hf
    have := hcore c; omega
  have hedgesum19 : ∀ u v : Fin 24, H.Adj u v → H.degree u + H.degree v ≤ 19 :=
    fun u v huv => edge_deg_sum_le19 H hmax.1 d hd8 hmaxdeg hedgesum20 hedge_lo hmin hcore huv
  have hindep22 : ∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
      (∑ u ∈ I, H.degree u) + 22 ≤ H.edgeFinset.card :=
    fun I hI => by have := hindep_cap I hI; omega
  have hedge111 : H.edgeFinset.card ≤ 111 :=
    edge_le_111 H h7 hmaxdeg hedgesum19 hindep22
  have hedge_opt : ∀ u v : Fin 24, H.Adj u v → ∀ cR : Fin 24 → Bool,
      let W := H.neighborFinset u ∪ H.neighborFinset v
      52 - 2 * (d / 2) ≤
        (∑ x ∈ Wᶜ, ∑ y ∈ Wᶜ, if H.Adj x y ∧ cR x = cR y then 1 else 0 : ℕ) +
        (∑ x ∈ Wᶜ, ∑ y ∈ W, if H.Adj x y then 1 else 0 : ℕ) := by
    intro u v huv cR
    obtain ⟨c, hc⟩ := edge_cut_opt24 H hmax.1 huv cR
    have hb := hcore c
    have hev := bad24_even H c
    omega
  by_cases hd_eq8 : d = 8
  · subst hd_eq8
    have hge7 : ∀ v : Fin 24, 7 ≤ H.degree v := fun v => by have := hmin v; omega
    obtain ⟨y, hy⟩ := h7
    have hy7 : ∃ y : Fin 24, H.degree y = 7 := ⟨y, by have := hge7 y; omega⟩
    have hfew7 : (univ.filter (fun v : Fin 24 => H.degree v = 7)).card ≤ 8 := by
      calc _ ≤ (univ.filter (fun v : Fin 24 => H.degree v < 8)).card :=
            card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, by have := (mem_filter.1 hv).2; omega⟩
        _ ≤ 8 := hfew
    have hle11 : ∀ v : Fin 24, H.degree v ≤ 11 := by
      intro v
      by_contra! hgt
      have hv12 : H.degree v = 12 := by have := hmaxdeg v; omega
      have hsub : H.neighborFinset v ⊆ univ.filter (fun w : Fin 24 => H.degree w < 8) := by
        intro w hw
        have := hedgesum19 v w ((mem_neighborFinset _ _ _).1 hw)
        exact mem_filter.2 ⟨mem_univ _, by omega⟩
      have hle := card_le_card hsub
      rw [H.card_neighborFinset_eq_degree, hv12] at hle
      omega
    obtain ⟨c, hc⟩ := h1 H hmax hge7 hy7 hfew7 hle11 hedgesum19 (by omega) hedge111
      hcyc hnoC5 hnoW8 hnoAnd4 hnoG halpha13 h3cls hindep22
      (fun u v huv cR => by have := hedge_opt u v huv cR; omega)
    have := hcore c; unfold bad24 at this; omega
  · by_cases hd67 : 6 ≤ d
    · have hge5 : ∀ v : Fin 24, 5 ≤ H.degree v := fun v => by have := hmin v; omega
      have hfew5 : (univ.filter (fun v : Fin 24 => H.degree v = 5)).card ≤ 6 := by
        by_cases hd6 : d = 6
        · subst hd6
          calc _ ≤ (univ.filter (fun v : Fin 24 => H.degree v < 6)).card :=
                card_le_card fun v hv => mem_filter.2 ⟨mem_univ _, by have := (mem_filter.1 hv).2; omega⟩
            _ ≤ 6 := hfew
        · have hd7 : d = 7 := by omega
          subst hd7
          have hemp : univ.filter (fun v : Fin 24 => H.degree v = 5) = ∅ := by
            rw [filter_eq_empty_iff]; intro v _; have := hmin v; omega
          rw [hemp, card_empty]; omega
      have hindep23 : ∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
          (∑ u ∈ I, H.degree u) + 23 ≤ H.edgeFinset.card :=
        fun I hI => by have := hindep_cap I hI; omega
      obtain ⟨c, hc⟩ := h2 H hmax hge5 h7 hfew5 hmaxdeg hedgesum19 (by omega) hedge111
        hcyc hnoC5 hnoW8 hnoAnd4 hnoG halpha13 h3cls hindep23
        (fun u v huv cR => by have := hedge_opt u v huv cR; omega)
      have := hcore c; unfold bad24 at this; omega
    · have hindep24 : ∀ I : Finset (Fin 24), (∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v) →
          (∑ u ∈ I, H.degree u) + 24 ≤ H.edgeFinset.card :=
        fun I hI => by have := hindep_cap I hI; omega
      obtain ⟨c, hc⟩ := h3 H hmax h7 hmaxdeg hedgesum19 (by omega) hedge111
        hcyc hnoC5 hnoW8 hnoAnd4 hnoG halpha13 h3cls hindep24
        (fun u v huv cR => by have := hedge_opt u v huv cR; omega)
      have := hcore c; unfold bad24 at this; omega

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H2_R1_H2_R1
