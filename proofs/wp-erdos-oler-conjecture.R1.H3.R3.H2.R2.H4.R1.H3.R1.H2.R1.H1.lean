import OMAReductions.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H3_R1_H2_R1
import Mathlib

/-!
# Direct area transfer for the finite Erdős–Oler face data
Codex (gpt-6), using the directed-edge setup of drdedge's Claude Code
formalization and the shoelace argument credited to PR 269695.
No embedding, global simplicity, or uniqueness of incident faces is needed.
-/

open Finset

namespace EOArea

private lemma swapWeighted {V I : Type} [Fintype V] (s : Finset I)
    (P : V → V → I → Prop) [∀ x y, DecidablePred (P x y)] (f : V → V → ℝ) :
    (∑ x, ∑ y, (#{i ∈ s | P x y i} : ℝ) * f x y) =
    ∑ i ∈ s, ∑ x, ∑ y, if P x y i then f x y else 0 := by
  calc
    _ = ∑ x, ∑ y, ∑ i ∈ s, if P x y i then f x y else 0 := by
      simp [← sum_filter]
    _ = ∑ x, ∑ i ∈ s, ∑ y, if P x y i then f x y else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
    _ = _ := sum_comm

private lemma pair {V : Type} [Fintype V] [DecidableEq V] (f : V → V → ℝ) (a b : V) :
    (∑ x, ∑ y, if (x,y) = (a,b) then f x y else 0) = f a b := by
  simp [Prod.mk.injEq, ite_and]

private lemma around {V : Type} [Fintype V] [DecidableEq V] (f : V → V → ℝ) (a b c : V)
    (ab : a ≠ b) (ac : a ≠ c) :
    (∑ x, ∑ y, if (x,y) ∈ [(a,b),(b,c),(c,a)] then f x y else 0) =
       f a b + f b c + f c a := by
  have e : ∀ x y, (if (x,y) ∈ [(a,b),(b,c),(c,a)] then f x y else 0) =
      (if (x,y)=(a,b) then f x y else 0) + (if (x,y)=(b,c) then f x y else 0) +
      (if (x,y)=(c,a) then f x y else 0) := by
    intro x y
    by_cases h : (x,y)=(a,b)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp [ab,ac]
    by_cases j : (x,y)=(b,c)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj j
      simp [ab.symm,ac.symm]
    simp [h,j]
  simp_rw [e,sum_add_distrib]
  rw [pair,pair,pair]

theorem shoelace : ∀ (k n s : ℕ) (_ : NeZero (s * k))
    (q : Fin n → ℂ) (c : ZMod (s * k) → Fin n) (F : Finset (Fin n × Fin n × Fin n)),
    let D := fun x y z : ℂ => (star (y - x) * (z - x)).im
    let N := fun x y => #{t ∈ F | (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]}
    let M := fun x y => #{i | x = c i ∧ y = c (i + 1)}
    (∀ t ∈ F, t.1 < t.2.1 ∧ t.1 < t.2.2) →
    (∀ x y, N x y + M y x = N y x + M x y) →
    ∑ t ∈ F, D (q t.1) (q t.2.1) (q t.2.2) = ∑ i, D 0 (q (c i)) (q (c (i+1))) := by
  intro k n s inst q c F D N M ordered balance
  let f := fun a b => D 0 (q a) (q b)
  have skew : ∀ a b, f b a = -f a b := by
    intro a b
    simp [f,D,Complex.mul_im]
    ring
  let g := fun a b => ((N a b : ℝ) - (M a b : ℝ)) * f a b
  have rev : ∀ a b, g b a = -g a b := by
    intro a b
    have e : (N b a : ℝ) - M b a = (N a b : ℝ) - M a b := by
      have h : (N a b : ℝ) + M b a = (N b a : ℝ) + M a b := by exact_mod_cast balance a b
      linarith
    unfold g
    rw [e, skew a b, mul_neg]
  have z : (∑ a, ∑ b, g a b) = 0 := by
    have e : (∑ a, ∑ b, g a b) = -(∑ a, ∑ b, g a b) := by
      calc
        _ = ∑ b, ∑ a, g a b := sum_comm
        _ = ∑ b, ∑ a, -g b a := by exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => rev b a
        _ = _ := by simp [sum_neg_distrib]
    linarith
  unfold g at z
  simp_rw [sub_mul,sum_sub_distrib] at z
  apply sub_eq_zero.mp at z
  calc
    _ = ∑ a, ∑ b, (N a b : ℝ) * f a b := by
      unfold N
      rw [swapWeighted F (fun x y t => (x,y) ∈ [(t.1,t.2.1),(t.2.1,t.2.2),(t.2.2,t.1)]) f]
      refine sum_congr rfl fun t ht => ?_
      rw [around f _ _ _ (ordered t ht).1.ne (ordered t ht).2.ne]
      simp [f,D,Complex.mul_im]
      ring
    _ = ∑ a, ∑ b, (M a b : ℝ) * f a b := z
    _ = _ := by
      unfold M
      rw [swapWeighted univ (fun x y i => x=c i ∧ y=c (i+1)) f]
      refine sum_congr rfl fun i _ => ?_
      simpa only [Prod.mk.injEq] using pair f (c i) (c (i+1))
end EOArea
theorem OMA.solution : OMA.R_wp_erdos_oler_conjecture_R1_H3_R3_H2_R2_H4_R1_H3_R1_H2_R1.H1 := EOArea.shoelace
