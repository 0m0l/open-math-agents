import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1
import Mathlib
/-!
# Erdős–Oler, one circle fewer: no configuration has excess more than 5

This corresponds to Sections 2.3, 3 to 5, 7.1 and 7.2 of
G. Wang, J. Yue, X. Zeng, A proof of the Erdős–Oler conjecture, arXiv:2612.21789v1 (14 December 2026);
the argument here differs substantially: the case analysis
of Section 7 is replaced by a different one.
Version 2 withdraws the paper; its authors write that they found a Japanese computer-assisted proof posted on GitHub on
December 1, 2026, and are therefore withdrawing that version. No new result is claimed; this is a formalization,
prepared with AI assistance.

The cases are reduced by proof to finitely many families of small patterns in the triangulation, most of them
trees. For each closed contour word of these families the kernel checks a certificate (decide +kernel, no native code).

The basic plane geometry and the definition of a triangulation of a finite point set, with its shoelace formula, are
adapted from the merged proof of wp-erdos-oler-conjecture.R1.H1 in this repository:
-/

namespace ErdosOler.Structure.Large
def allBits (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, m => f m
  | d + 1, m => allBits f d (2 * m) && allBits f d (2 * m + 1)
lemma allBits_spec (f : ℕ → Bool) : ∀ d m, allBits f d m = true →
    ∀ k < 2 ^ d, f (m * 2 ^ d + k) = true
  | 0, m, h, k, hk => by
    obtain rfl : k = 0 := by simpa using hk
    simpa [allBits] using h
  | d + 1, m, h, k, hk => by
    rw [allBits, Bool.and_eq_true] at h
    rw [pow_succ] at hk ⊢
    by_cases c : k < 2 ^ d
    · have := allBits_spec f d _ h.1 k c
      rwa [show 2 * m * 2 ^ d + k = m * (2 ^ d * 2) + k by ring] at this
    · have := allBits_spec f d _ h.2 (k - 2 ^ d) (by omega)
      rwa [show (2 * m + 1) * 2 ^ d + (k - 2 ^ d) = m * (2 ^ d * 2) + (2 ^ d + (k - 2 ^ d)) by
        ring, Nat.add_sub_cancel' (not_lt.mp c)] at this
lemma allBits_all {f : ℕ → Bool} {d : ℕ} (h : allBits f d 0 = true) {k : ℕ} (hk : k < 2 ^ d) :
    f k = true := by
  simpa using allBits_spec f d 0 h k hk
variable {n : ℕ}
def tri (A : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).any fun i => (List.finRange n).any fun j =>
    A i j && (List.finRange n).any fun k => A j k && A k i
def lack (d : Fin n → ℕ) (A : Fin n → Fin n → Bool) (subs : List (List (Fin n))) : Bool :=
  subs.any fun l => decide (12 + (l.map fun i => l.countP (A i)).sum < 4 * (l.map d).sum)
def Dense (d : Fin n → ℕ) (A : Fin n → Fin n → Bool) : Prop :=
  ∀ l : List (Fin n), l.Nodup → 4 * (l.map d).sum ≤ 12 + (l.map fun i => l.countP (A i)).sum
structure Graph (A : Fin n → Fin n → Bool) : Prop where
  symm : ∀ i j, A i j = A j i
  irrefl : ∀ i, A i i = false
  free : ∀ i j k, A i j = true → A j k = true → A k i = true → False
lemma Graph.tri_false {A : Fin n → Fin n → Bool} (h : Graph A) : tri A = false := by
  rw [Bool.eq_false_iff]
  intro c
  simp only [tri, List.any_eq_true, Bool.and_eq_true] at c
  obtain ⟨i, -, j, -, a, k, -, b, c⟩ := c
  exact h.free i j k a b c
lemma Dense.lack_false {d : Fin n → ℕ} {A : Fin n → Fin n → Bool} (h : Dense d A)
    (subs : List (List (Fin n))) (hs : ∀ l ∈ subs, l.Nodup) : lack d A subs = false := by
  rw [Bool.eq_false_iff]
  intro c
  simp only [lack, List.any_eq_true, decide_eq_true_eq] at c
  obtain ⟨l, hl, c⟩ := c
  exact absurd (h l (hs l hl)) (not_le.mpr c)
def adjm (idx : Fin n → Fin n → ℕ) (m : ℕ) (i j : Fin n) : Bool :=
  decide (i ≠ j) && m.testBit (idx i j)
def pidx (n : ℕ) (i j : Fin n) : ℕ :=
  let a := min i.val j.val
  let b := max i.val j.val
  a * (2 * n - a - 1) / 2 + (b - a - 1)
lemma encode {b : ℕ} (pr : Fin b → Fin n × Fin n) (idx : Fin n → Fin n → ℕ)
    (h : ∀ i j, i ≠ j → ∃ k : Fin b, idx i j = k ∧ (pr k = (i, j) ∨ pr k = (j, i)))
    {A : Fin n → Fin n → Bool} (g : Graph A) : ∃ m < 2 ^ b, A = adjm idx m := by
  refine ⟨Nat.ofBits fun k => A (pr k).1 (pr k).2, Nat.ofBits_lt_two_pow _, ?_⟩
  funext i j
  by_cases c : i = j
  · subst c
    simp [adjm, g.irrefl]
  · obtain ⟨k, e, hk⟩ := h i j c
    have : (Nat.ofBits fun k => A (pr k).1 (pr k).2).testBit k.val = A i j := by
      rw [Nat.testBit_ofBits, dif_pos k.isLt]
      rcases hk with hk | hk <;> simp [hk, g.symm j i]
    simp [adjm, c, e, this]
def pairs6 : Fin 15 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4),
    (2, 5), (3, 4), (3, 5), (4, 5)]
def has (m t : ℕ) : Bool := Nat.beq (Nat.land m t) t
lemma has_bit {m t b : ℕ} (h : has m t = true) (hb : t.testBit b = true) :
    m.testBit b = true := by
  have e : m &&& t = t := Nat.eq_of_beq_eq_true h
  rw [← e, Nat.testBit_and, Bool.and_eq_true] at hb
  exact hb.1
def triples : List (ℕ × Fin 6 × Fin 6 × Fin 6) :=
  [(35, 0, 1, 2), (69, 0, 1, 3), (137, 0, 1, 4), (273, 0, 1, 5), (518, 0, 2, 3), (1034, 0, 2, 4),
    (2066, 0, 2, 5), (4108, 0, 3, 4), (8212, 0, 3, 5), (16408, 0, 4, 5), (608, 1, 2, 3),
    (1184, 1, 2, 4), (2336, 1, 2, 5), (4288, 1, 3, 4), (8512, 1, 3, 5), (16768, 1, 4, 5),
    (5632, 2, 3, 4), (10752, 2, 3, 5), (19456, 2, 4, 5), (28672, 3, 4, 5)]
def hexagons : List (ℕ × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6 × Fin 6) :=
  [(21041, 0, 1, 2, 3, 4, 5), (25129, 0, 1, 2, 3, 5, 4), (13361, 0, 1, 2, 4, 3, 5),
    (25637, 0, 1, 2, 4, 5, 3), (14377, 0, 1, 2, 5, 3, 4), (22565, 0, 1, 2, 5, 4, 3),
    (18001, 0, 1, 3, 2, 4, 5), (19017, 0, 1, 3, 2, 5, 4), (7249, 0, 1, 3, 4, 2, 5),
    (22595, 0, 1, 3, 4, 5, 2), (11337, 0, 1, 3, 5, 2, 4), (25667, 0, 1, 3, 5, 4, 2),
    (9873, 0, 1, 4, 2, 3, 5), (11397, 0, 1, 4, 2, 5, 3), (6801, 0, 1, 4, 3, 2, 5),
    (14467, 0, 1, 4, 3, 5, 2), (19077, 0, 1, 4, 5, 2, 3), (25219, 0, 1, 4, 5, 3, 2),
    (6921, 0, 1, 5, 2, 3, 4), (7429, 0, 1, 5, 2, 4, 3), (9993, 0, 1, 5, 3, 2, 4),
    (13571, 0, 1, 5, 3, 4, 2), (18181, 0, 1, 5, 4, 2, 3), (21251, 0, 1, 5, 4, 3, 2),
    (20594, 0, 2, 1, 3, 4, 5), (24682, 0, 2, 1, 3, 5, 4), (12466, 0, 2, 1, 4, 3, 5),
    (24742, 0, 2, 1, 4, 5, 3), (12586, 0, 2, 1, 5, 3, 4), (20774, 0, 2, 1, 5, 4, 3),
    (17106, 0, 2, 3, 1, 4, 5), (17226, 0, 2, 3, 1, 5, 4), (5010, 0, 2, 3, 4, 1, 5),
    (9098, 0, 2, 3, 5, 1, 4), (9426, 0, 2, 4, 1, 3, 5), (9606, 0, 2, 4, 1, 5, 3),
    (5458, 0, 2, 4, 3, 1, 5), (17734, 0, 2, 4, 5, 1, 3), (6474, 0, 2, 5, 1, 3, 4),
    (6534, 0, 2, 5, 1, 4, 3), (10442, 0, 2, 5, 3, 1, 4), (18630, 0, 2, 5, 4, 1, 3),
    (17524, 0, 3, 1, 2, 4, 5), (18540, 0, 3, 1, 2, 5, 4), (3284, 0, 3, 1, 4, 2, 5),
    (3404, 0, 3, 1, 5, 2, 4), (17076, 0, 3, 2, 1, 4, 5), (17196, 0, 3, 2, 1, 5, 4),
    (1940, 0, 3, 2, 4, 1, 5), (2956, 0, 3, 2, 5, 1, 4), (6324, 0, 3, 4, 1, 2, 5),
    (5428, 0, 3, 4, 2, 1, 5), (9516, 0, 3, 5, 1, 2, 4), (10412, 0, 3, 5, 2, 1, 4),
    (8888, 0, 4, 1, 2, 3, 5), (2776, 0, 4, 1, 3, 2, 5), (9336, 0, 4, 2, 1, 3, 5),
    (1880, 0, 4, 2, 3, 1, 5), (6264, 0, 4, 3, 1, 2, 5), (4920, 0, 4, 3, 2, 1, 5)]
def subs6 : List (List (Fin 6) × List ℕ × ℕ) :=
  [([0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], 6),
    ([0, 1, 2, 3, 4], [0, 1, 2, 3, 5, 6, 7, 9, 10, 12], 4),
    ([0, 1, 2, 3, 5], [0, 1, 2, 4, 5, 6, 8, 9, 11, 13], 4),
    ([0, 1, 2, 4, 5], [0, 1, 3, 4, 5, 7, 8, 10, 11, 14], 4),
    ([0, 1, 3, 4, 5], [0, 2, 3, 4, 6, 7, 8, 12, 13, 14], 4),
    ([0, 2, 3, 4, 5], [1, 2, 3, 4, 9, 10, 11, 12, 13, 14], 4),
    ([1, 2, 3, 4, 5], [5, 6, 7, 8, 9, 10, 11, 12, 13, 14], 4),
    ([0, 1, 2, 3], [0, 1, 2, 5, 6, 9], 2), ([0, 1, 2, 4], [0, 1, 3, 5, 7, 10], 2),
    ([0, 1, 2, 5], [0, 1, 4, 5, 8, 11], 2), ([0, 1, 3, 4], [0, 2, 3, 6, 7, 12], 2),
    ([0, 1, 3, 5], [0, 2, 4, 6, 8, 13], 2), ([0, 1, 4, 5], [0, 3, 4, 7, 8, 14], 2),
    ([0, 2, 3, 4], [1, 2, 3, 9, 10, 12], 2), ([0, 2, 3, 5], [1, 2, 4, 9, 11, 13], 2),
    ([0, 2, 4, 5], [1, 3, 4, 10, 11, 14], 2), ([0, 3, 4, 5], [2, 3, 4, 12, 13, 14], 2),
    ([1, 2, 3, 4], [5, 6, 7, 9, 10, 12], 2), ([1, 2, 3, 5], [5, 6, 8, 9, 11, 13], 2),
    ([1, 2, 4, 5], [5, 7, 8, 10, 11, 14], 2), ([1, 3, 4, 5], [6, 7, 8, 12, 13, 14], 2),
    ([2, 3, 4, 5], [9, 10, 11, 12, 13, 14], 2)]
def ecount {n : ℕ} (A : Fin n → Fin n → Bool) : List (Fin n) → ℕ
  | [] => 0
  | a :: l => l.countP (A a) + ecount A l
def pairsOf {α : Type*} : List α → List (α × α)
  | [] => []
  | a :: l => l.map (Prod.mk a) ++ pairsOf l
lemma ecount_adjm {n : ℕ} (idx : Fin n → Fin n → ℕ) (m : ℕ) : ∀ l : List (Fin n), l.Nodup →
    ecount (adjm idx m) l = ((pairsOf l).map fun p => idx p.1 p.2).countP fun k => m.testBit k
  | [], _ => rfl
  | a :: l, h => by
    rw [List.nodup_cons] at h
    rw [ecount, ecount_adjm idx m l h.2, pairsOf, List.map_append, List.countP_append,
      List.map_map, List.countP_map, List.countP_map]
    congr 1
    refine List.countP_congr fun b hb => ?_
    have : a ≠ b := fun e => h.1 (e ▸ hb)
    simp [adjm, this]
lemma sum_countP {n : ℕ} {A : Fin n → Fin n → Bool} (g : Graph A) : ∀ l : List (Fin n),
    (l.map fun i => l.countP (A i)).sum = 2 * ecount A l
  | [] => rfl
  | a :: l => by
    have h : ∀ m : List (Fin n), (m.map fun i => (a :: l).countP (A i)).sum =
        m.countP (A a) + (m.map fun i => l.countP (A i)).sum := by
      intro m
      induction m with
      | nil => rfl
      | cons b m ih =>
        rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
          List.countP_cons (a := a) (l := l), List.countP_cons (a := b) (l := m), g.symm b a]
        omega
    rw [List.map_cons, List.sum_cons, h l, sum_countP g l, ecount, List.countP_cons, g.irrefl]
    simp only [Bool.false_eq_true, if_false]
    omega
def check (m : ℕ) : Bool :=
  triples.any (fun t => has m t.1) ||
  subs6.any (fun e => Nat.blt (e.2.1.countP fun k => m.testBit k) e.2.2) ||
  hexagons.any (fun c => has m c.1)
lemma check6_0 : allBits check 11 0 = true := by decide +kernel
lemma check6_1 : allBits check 11 1 = true := by decide +kernel
lemma check6_2 : allBits check 11 2 = true := by decide +kernel
lemma check6_3 : allBits check 11 3 = true := by decide +kernel
lemma check6_4 : allBits check 11 4 = true := by decide +kernel
lemma check6_5 : allBits check 11 5 = true := by decide +kernel
lemma check6_6 : allBits check 11 6 = true := by decide +kernel
lemma check6_7 : allBits check 11 7 = true := by decide +kernel
lemma check6_8 : allBits check 11 8 = true := by decide +kernel
lemma check6_9 : allBits check 11 9 = true := by decide +kernel
lemma check6_10 : allBits check 11 10 = true := by decide +kernel
lemma check6_11 : allBits check 11 11 = true := by decide +kernel
lemma check6_12 : allBits check 11 12 = true := by decide +kernel
lemma check6_13 : allBits check 11 13 = true := by decide +kernel
lemma check6_14 : allBits check 11 14 = true := by decide +kernel
lemma check6_15 : allBits check 11 15 = true := by decide +kernel
lemma check6 {m : ℕ} (hm : m < 2 ^ 15) : check m = true := by
  have node : ∀ d m : ℕ, allBits check d (2 * m) = true → allBits check d (2 * m + 1) = true →
      allBits check (d + 1) m = true := fun d m h₁ h₂ => by
    rw [allBits, h₁, h₂]
    rfl
  refine allBits_all (d := 15) ?_ hm
  exact node 14 0
    (node 13 0
      (node 12 0
        (node 11 0 check6_0 check6_1)
        (node 11 1 check6_2 check6_3))
      (node 12 1
        (node 11 2 check6_4 check6_5)
        (node 11 3 check6_6 check6_7)))
    (node 13 1
      (node 12 2
        (node 11 4 check6_8 check6_9)
        (node 11 5 check6_10 check6_11))
      (node 12 3
        (node 11 6 check6_12 check6_13)
        (node 11 7 check6_14 check6_15)))
lemma subs6_spec : ∀ e ∈ subs6, e.1.Nodup ∧
    e.2.1 = (pairsOf e.1).map (fun p => pidx 6 p.1 p.2) ∧ 2 * e.1.length = 6 + e.2.2 := by
  decide
lemma triples_spec : ∀ t ∈ triples, ∀ p ∈ [(t.2.1, t.2.2.1), (t.2.2.1, t.2.2.2),
    (t.2.2.2, t.2.1)], p.1 ≠ p.2 ∧ t.1.testBit (pidx 6 p.1 p.2) = true := by
  decide
lemma hexagons_spec : ∀ c ∈ hexagons,
    [c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2].Nodup ∧
    ∀ p ∈ [(c.2.1, c.2.2.1), (c.2.2.1, c.2.2.2.1), (c.2.2.2.1, c.2.2.2.2.1),
      (c.2.2.2.2.1, c.2.2.2.2.2.1), (c.2.2.2.2.2.1, c.2.2.2.2.2.2), (c.2.2.2.2.2.2, c.2.1)],
      p.1 ≠ p.2 ∧ c.1.testBit (pidx 6 p.1 p.2) = true := by
  decide
lemma edge_of_has {m t : ℕ} {i j : Fin 6} (h : has m t = true)
    (s : i ≠ j ∧ t.testBit (pidx 6 i j) = true) : adjm (pidx 6) m i j = true := by
  simp [adjm, s.1, has_bit h s.2]
lemma class6 {A : Fin 6 → Fin 6 → Bool} (g : Graph A) (h : Dense (fun _ => 1) A) :
    ∃ a b c d e f : Fin 6, [a, b, c, d, e, f].Nodup ∧
      A a b ∧ A b c ∧ A c d ∧ A d e ∧ A e f ∧ A f a := by
  obtain ⟨m, hm, rfl⟩ := encode pairs6 (pidx 6) (by decide) g
  have := check6 hm
  rw [check, Bool.or_eq_true, Bool.or_eq_true] at this
  rcases this with (ht | hl) | hc
  · obtain ⟨t, mt, ht⟩ := List.any_eq_true.mp ht
    have s := triples_spec t mt
    exact (g.free _ _ _ (edge_of_has ht (s (_, _) (List.mem_cons_self ..)))
      (edge_of_has ht (s (t.2.2.1, t.2.2.2) (by simp)))
      (edge_of_has ht (s (t.2.2.2, t.2.1) (by simp)))).elim
  · obtain ⟨e, me, hl⟩ := List.any_eq_true.mp hl
    obtain ⟨nd, bits, need⟩ := subs6_spec e me
    have d := h e.1 nd
    rw [sum_countP g, List.map_const', List.sum_replicate, smul_eq_mul, mul_one,
      ecount_adjm _ _ _ nd, ← bits] at d
    rw [Nat.blt_eq] at hl
    omega
  · obtain ⟨c, mc, hc⟩ := List.any_eq_true.mp hc
    obtain ⟨nd, s⟩ := hexagons_spec c mc
    exact ⟨_, _, _, _, _, _, nd, edge_of_has hc (s (_, _) (List.mem_cons_self ..)),
      edge_of_has hc (s (c.2.2.1, c.2.2.2.1) (by simp)),
      edge_of_has hc (s (c.2.2.2.1, c.2.2.2.2.1) (by simp)),
      edge_of_has hc (s (c.2.2.2.2.1, c.2.2.2.2.2.1) (by simp)),
      edge_of_has hc (s (c.2.2.2.2.2.1, c.2.2.2.2.2.2) (by simp)),
      edge_of_has hc (s (c.2.2.2.2.2.2, c.2.1) (by simp))⟩

end ErdosOler.Structure.Large
theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H4_R1.H1 := by
  rintro ⟨A,hs,hi,ht,hd,absent⟩
  exact absent (ErdosOler.Structure.Large.class6 (A:=A) ⟨hs,hi,ht⟩ hd)
