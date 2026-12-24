import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H3_R1
import Mathlib
/-!
# Erdős–Oler, one circle fewer: no configuration has excess 5 in which every point of degree
above 6 has a neighbour of degree above 6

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
def perms {α : Type*} : List α → List (List α)
  | [] => [[]]
  | a :: l => (perms l).flatMap fun o =>
      (List.range (o.length + 1)).map fun i => o.take i ++ a :: o.drop i
lemma perm_of_mem_perms {α : Type*} : ∀ {l o : List α}, o ∈ perms l → o.Perm l
  | [], o, h => by
    rw [perms, List.mem_singleton] at h
    rw [h]
  | a :: l, o, h => by
    rw [perms, List.mem_flatMap] at h
    obtain ⟨p, hp, ho⟩ := h
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ho
    refine List.perm_middle.trans (List.Perm.cons a ?_)
    rw [List.take_append_drop]
    exact perm_of_mem_perms hp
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
def subs5 : List (List (Fin 5)) :=
  List.finRange 5 :: (List.finRange 5).map fun v => (List.finRange 5).erase v
def found5 (A : Fin 5 → Fin 5 → Bool) : Bool :=
  (perms (List.finRange 5)).any fun
    | [a, b, c, d, e] => (A a b && A b c && A c d && A d e && !A a e) ||
        (A a b && A b c && A c d && A d e && A e a) ||
        (!A a b && !A a c && !A a d && !A a e && A b c && A c d && A d e && A e b)
    | _ => false
def pairs5 : Fin 10 → Fin 5 × Fin 5 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
lemma check5 : allBits (fun m => tri (adjm (pidx 5) m) ||
    lack (fun _ => 1) (adjm (pidx 5) m) subs5 || found5 (adjm (pidx 5) m)) 10 0 = true := by
  decide +kernel
lemma class5 {A : Fin 5 → Fin 5 → Bool} (g : Graph A) (h : Dense (fun _ => 1) A) :
    ∃ a b c d e : Fin 5, [a, b, c, d, e].Nodup ∧
      ((A a b ∧ A b c ∧ A c d ∧ A d e ∧ A a e = false) ∨
      (A a b ∧ A b c ∧ A c d ∧ A d e ∧ A e a) ∨
      (A a b = false ∧ A a c = false ∧ A a d = false ∧ A a e = false ∧
        A b c ∧ A c d ∧ A d e ∧ A e b)) := by
  obtain ⟨m, hm, rfl⟩ := encode pairs5 (pidx 5) (by decide) g
  have := allBits_all check5 hm
  rw [g.tri_false, h.lack_false subs5 (by decide), Bool.false_or, Bool.false_or, found5,
    List.any_eq_true] at this
  obtain ⟨o, ho, this⟩ := this
  have hn := (perm_of_mem_perms ho).nodup_iff.mpr (List.nodup_finRange 5)
  split at this
  · refine ⟨_, _, _, _, _, hn, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this
    rcases this with (h1 | h1) | h1
    · exact Or.inl (by tauto)
    · exact Or.inr (Or.inl (by tauto))
    · exact Or.inr (Or.inr (by tauto))
  · simp at this

end ErdosOler.Structure.Large
theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H3_R1.H1 := by
  rintro ⟨A,hs,hi,ht,hd,absent⟩
  exact absent (ErdosOler.Structure.Large.class5 (A:=A) ⟨hs,hi,ht⟩ hd)
