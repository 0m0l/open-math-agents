import OMAReductions.R_opg_4_flow_conjecture_R3
import Mathlib

/-!
# From simple cubic edge colourings to integer flows on multigraphs

Credit: @TheBeems
Uses the orientation and conservation lemmas from the parent (PR #285248).

H1 asks for two disjoint perfect matchings on a simple cubic graph,
equivalently a Tait colouring. No connectedness assumption is imposed.
H2 is purely structural. Replace vertices by gadgets so that each old edge
survives exactly once and each added edge stays in a single fibre. One
possible route is to replace each cubic vertex by a triangle of ports.
In particular, Petersen-minor exclusion in the expansion needs proof.

The complements of two disjoint perfect matchings are even and cover
every edge. Combine their signed unit circulations with weights 1 and 2.
Summing conservation over a fibre then cancels all newly added edges.
-/

namespace OMA.R_opg_4_flow_conjecture_R3_H1_R1

open Finset OMA.S_opg_4_flow_conjecture
open private orient cons_iff from OMAReductions.R_opg_4_flow_conjecture_R3

def H1 : Prop :=
  ∀ (W G : Type) [Fintype W] [Fintype G] [DecidableEq W] (s t : G → W),
    Bridgeless s t → ¬ HasMinor s t petersen →
    (∀ e, s e ≠ t e) →
    (∀ e d, ((s e = s d ∧ t e = t d) ∨ (s e = t d ∧ t e = s d)) → e = d) →
    (∀ v, (univ.filter (fun e => s e = v)).card +
      (univ.filter (fun e => t e = v)).card = 3) →
    ∃ A B : Finset G, Disjoint A B ∧
      (∀ v, (A.filter (fun e => s e = v)).card + (A.filter (fun e => t e = v)).card = 1) ∧
      (∀ v, (B.filter (fun e => s e = v)).card + (B.filter (fun e => t e = v)).card = 1)

def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    Bridgeless tail head → ¬ HasMinor tail head petersen →
    (∀ v, (univ.filter (fun e => tail e = v)).card +
      (univ.filter (fun e => head e = v)).card = 3) →
    ∃ w m : ℕ, ∃ (p : Fin w → V) (s t : E ⊕ Fin m → Fin w),
      (∀ e, p (s (.inl e)) = tail e) ∧ (∀ e, p (t (.inl e)) = head e) ∧
      (∀ i, p (s (.inr i)) = p (t (.inr i))) ∧
      Bridgeless s t ∧ ¬ HasMinor s t petersen ∧
      (∀ e, s e ≠ t e) ∧
      (∀ e d, ((s e = s d ∧ t e = t d) ∨ (s e = t d ∧ t e = s d)) → e = d) ∧
      (∀ v, (univ.filter (fun e => s e = v)).card +
        (univ.filter (fun e => t e = v)).card = 3)

lemma flow_of_two_matchings {V E : Type} [Fintype E] [DecidableEq E] [DecidableEq V]
    (s t : E → V) (A B : Finset E) (hd : Disjoint A B)
    (hc : ∀ v, (univ.filter (fun e => s e = v)).card +
      (univ.filter (fun e => t e = v)).card = 3)
    (ha : ∀ v, (A.filter (fun e => s e = v)).card + (A.filter (fun e => t e = v)).card = 1)
    (hb : ∀ v, (B.filter (fun e => s e = v)).card + (B.filter (fun e => t e = v)).card = 1) :
    ∃ f : E → ℤ, IsNowhereZeroFlow s t 4 f := by
  have even_compl (M : Finset E)
      (hm : ∀ v, (M.filter (fun e => s e = v)).card +
        (M.filter (fun e => t e = v)).card = 1) (v : V) :
      Even (∑ e ∈ univ \ M, ((if s e = v then 1 else 0) +
        (if t e = v then 1 else 0) : ℤ)) := by
    let w (e : E) : ℤ := (if s e = v then 1 else 0) + (if t e = v then 1 else 0)
    have all : ∑ e, w e = 3 := by
      dsimp only [w]
      rw [sum_add_distrib, sum_boole, sum_boole]
      exact_mod_cast hc v
    have one : ∑ e ∈ M, w e = 1 := by
      dsimp only [w]
      rw [sum_add_distrib, sum_boole, sum_boole]
      exact_mod_cast hm v
    have eq : (∑ e ∈ univ \ M, w e) + ∑ e ∈ M, w e = ∑ e, w e :=
      Finset.sum_sdiff (Finset.subset_univ M)
    rw [one, all] at eq
    change Even (∑ e ∈ univ \ M, w e)
    exact ⟨1, by omega⟩
  obtain ⟨g, hg, gz, gc⟩ := orient t _ s (univ \ A) rfl (even_compl A ha)
  obtain ⟨h, hh, hz, hcons⟩ := orient t _ s (univ \ B) rfl (even_compl B hb)
  refine ⟨fun e => g e + 2 * h e, fun e => ?_, fun v => ?_⟩
  · by_cases h₁ : e ∈ univ \ A
    · by_cases h₂ : e ∈ univ \ B
      · rcases hg e h₁ with eq | eq <;> rcases hh e h₂ with eh | eh <;>
          simp only [eq, eh] <;> norm_num
      · rcases hg e h₁ with eq | eq <;> simp only [eq, hz e h₂] <;> norm_num
    · have he : e ∈ A := by simpa using h₁
      have h₂ : e ∈ univ \ B := mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp hd he⟩
      rcases hh e h₂ with eh | eh <;> simp only [gz e h₁, eh] <;> norm_num
  · have hgc := cons_iff s t g v
    have hhc := cons_iff s t h v
    rw [gc v] at hgc
    rw [hcons v] at hhc
    rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith

lemma descend_flow {V W E F : Type} [Fintype W] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq W] (tail head : E → V) (p : W → V)
    (s t : E ⊕ F → W) (hs : ∀ e, p (s (.inl e)) = tail e)
    (ht : ∀ e, p (t (.inl e)) = head e)
    (hi : ∀ i, p (s (.inr i)) = p (t (.inr i)))
    (f : E ⊕ F → ℤ) (hf : IsNowhereZeroFlow s t 4 f) :
    IsNowhereZeroFlow tail head 4 (fun e => f (.inl e)) := by
  refine ⟨fun e => hf.1 (.inl e), fun v => ?_⟩
  let D := univ.filter (fun w => p w = v)
  have eq : (∑ w ∈ D, ∑ e ∈ univ.filter (fun e => t e = w), f e) =
      ∑ w ∈ D, ∑ e ∈ univ.filter (fun e => s e = w), f e :=
    sum_congr rfl (fun w _ => hf.2 w)
  rw [sum_fiberwise_eq_sum_filter, sum_fiberwise_eq_sum_filter] at eq
  simp only [sum_filter, Fintype.sum_sum_type, D, mem_filter, mem_univ,
    true_and, hs, ht, hi, add_left_inj] at eq
  simpa only [sum_filter] using eq

theorem main : H1 → H2 → OMA.R_opg_4_flow_conjecture_R3.H1 := by
  classical
  intro colour expand V E _ _ _ tail head hbr hno _ hc
  obtain ⟨w, m, p, s, t, hs, ht, hi, hbr', hno', hl, hp, hc'⟩ :=
    expand V E tail head hbr hno hc
  obtain ⟨A, B, hd, ha, hb⟩ := colour (Fin w) (E ⊕ Fin m) s t hbr' hno' hl hp hc'
  obtain ⟨f, hf⟩ := flow_of_two_matchings s t A B hd hc' ha hb
  exact ⟨_, descend_flow tail head p s t hs ht hi f hf⟩

end OMA.R_opg_4_flow_conjecture_R3_H1_R1
