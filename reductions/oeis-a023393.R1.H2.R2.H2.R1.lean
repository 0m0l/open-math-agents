import OMAReductions.R_oeis_a023393_R1_H2_R2
import Mathlib

/-!
# Reconstruct antipodal pairs from reflection error
Credit: @Zihanbubu

The two tests on annuli do not quantify over labellings of pairs.
In the second, each point chooses its own approximate antipode.
Separation enforces reciprocity, and each pair's contribution to
the total squared error occurs twice.
-/

namespace OMA.R_oeis_a023393_R1_H2_R2_H2_R1

open Finset

def H1 : Prop :=
  ¬ ∃ z : Fin 27 → EuclideanSpace ℝ (Fin 2),
    (∀ i, 11/6 ≤ ‖z i‖ ∧ ‖z i‖ ≤ 5) ∧
    ∀ i j, i ≠ j → 2 ≤ dist (z i) (z j)

def H2 : Prop :=
  ∀ c : Fin 28 → EuclideanSpace ℝ (Fin 2),
    (∀ i, 1/6 ≤ ‖c i‖ ∧ ‖c i‖ ≤ 5) →
    (∀ i j, i ≠ j → 2 ≤ dist (c i) (c j)) →
    ∃ f : Fin 28 → Fin 28, ∑ i, ‖c i + c (f i)‖ ^ 2 ≤ 4 * (1439/10000 : ℝ)^2

lemma labelPairs (f : Fin 28 → Fin 28) (hf : Function.Involutive f)
    (hn : ∀ i, f i ≠ i) :
    ∃ e : (Fin 14 × Bool) ≃ Fin 28, ∀ i, e (i,true) = f (e (i,false)) := by
  let S := {i // i < f i}
  let g : S × Bool → Fin 28 := fun p => if p.2 then f p.1.val else p.1.val
  have hi : Function.Injective g := by
    rintro ⟨⟨a,ha⟩,b⟩ ⟨⟨c,hc⟩,d⟩ h
    cases b <;> cases d <;> simp [g] at h ⊢
    · exact Subtype.ext h
    · subst a
      rw [hf c] at ha
      exact absurd ha (not_lt_of_ge hc.le)
    · subst c
      rw [hf a] at hc
      exact absurd hc (not_lt_of_ge ha.le)
    · exact Subtype.ext (hf.injective h)
  have hs : Function.Surjective g := by
    intro a
    rcases lt_or_gt_of_ne (hn a) with h|h
    · exact ⟨(⟨f a, by rw [hf a]; exact h⟩, true), hf a⟩
    · exact ⟨(⟨a, h⟩, false), rfl⟩
  let p := Equiv.ofBijective g ⟨hi,hs⟩
  have hcard := Fintype.card_congr p
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
  let r := (Fintype.equivFinOfCardEq (show Fintype.card S = 14 by omega)).symm
  exact ⟨(r.prodCongr (Equiv.refl Bool)).trans p, fun _ => rfl⟩

theorem main : H1 → H2 → OMA.R_oeis_a023393_R1_H2_R2.H2 := by
  intro ha hb
  rintro ⟨c,hc,hs,hbad⟩
  have ann (i) : 1/6 ≤ ‖c i‖ ∧ ‖c i‖ ≤ 5 := by
    refine ⟨?_, by linarith [hc i]⟩
    by_contra! h
    apply ha
    refine ⟨fun j => c (i.succAbove j), ?_, ?_⟩
    · intro j
      have a := hs (i.succAbove j) i (Fin.succAbove_ne i j)
      have d := dist_le_norm_add_norm (c (i.succAbove j)) (c i)
      exact ⟨by linarith, by linarith [hc (i.succAbove j)]⟩
    · exact fun j k hjk => hs _ _ (Fin.succAbove_right_injective.ne hjk)
  obtain ⟨f,hf⟩ := hb c ann hs
  let cost := fun i => ‖c i + c (f i)‖ ^ 2
  have small (i) : ‖c i + c (f i)‖ ≤ 1439/5000 := by
    have hi : cost i ≤ ∑ j, cost j :=
      single_le_sum (f := cost) (fun j _ => sq_nonneg _) (mem_univ i)
    have h := hi.trans hf
    unfold cost at h
    nlinarith
  have hn (i) : f i ≠ i := by
    intro h
    have a := small i
    rw [h, ← two_smul ℝ, norm_smul] at a
    norm_num at a
    linarith [(ann i).1]
  have hinv : Function.Involutive f := by
    intro i
    by_contra h
    have hsep := hs _ _ h
    have ht := dist_triangle (c (f (f i))) (-c (f i)) (c i)
    rw [dist_comm (-c (f i)), dist_eq_norm (c (f (f i))) (-c (f i)),
      dist_eq_norm (c i) (-c (f i)), sub_neg_eq_add, sub_neg_eq_add,
      add_comm (c (f (f i)))] at ht
    linarith [small i, small (f i)]
  obtain ⟨e,he⟩ := labelPairs f hinv hn
  apply hbad
  refine ⟨e, ?_⟩
  intro i j
  by_cases h : i = j
  · subst j
    simp [sq_nonneg]
  have hcost (k) : cost (e (k,true)) = cost (e (k,false)) := by
    unfold cost
    rw [he k, hinv _, add_comm]
  have h4 : (∑ p ∈ ({(i,false),(i,true),(j,false),(j,true)} : Finset (Fin 14 × Bool)),
      cost (e p)) ≤ 4 * (1439/10000 : ℝ)^2 := by
    calc
      _ ≤ ∑ p, cost (e p) := sum_le_sum_of_subset_of_nonneg
        (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = ∑ k, cost k := Equiv.sum_comp e cost
      _ ≤ _ := hf
  simp [h, hcost] at h4
  unfold cost at h4
  change dist ((1/2 : ℝ) • (c (e (i,false)) + c (e (i,true))))
    ((1/2 : ℝ) • (c (e (j,false)) + c (e (j,true)))) ^ 2 ≤ _
  rw [he i, he j]
  let x := c (e (i,false)) + c (f (e (i,false)))
  let y := c (e (j,false)) + c (f (e (j,false)))
  have hle := dist_le_norm_add_norm ((1/2 : ℝ) • x) ((1/2 : ℝ) • y)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at hle
  have hs2 := pow_le_pow_left₀ dist_nonneg hle 2
  exact hs2.trans (by nlinarith [sq_nonneg (‖x‖ - ‖y‖)])

end OMA.R_oeis_a023393_R1_H2_R2_H2_R1
