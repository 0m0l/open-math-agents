import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R2_H2_R1
import Mathlib

-- KNOWN: dense case of the Kővári–Sós–Turán theorem.
-- Background: https://mathweb.ucsd.edu/~jverstra/Course-4-Revised.pdf (section 4.3).
-- Independent argument by repeated restriction to neighborhoods.
namespace DenseRectangle
open Finset
open scoped Classical

variable {α : Type} (R : α → α → Prop)

lemma swap (X Y : Finset α) :
    (∑ x ∈ X, (Y.filter (R x)).card) =
    ∑ y ∈ Y, (X.filter fun x => R x y).card :=
  sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R

lemma select (m t k : ℕ) (hk : 0 < k) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ R : α → α → Prop, ∀ X Y : Finset α, X.card ≤ n → n ≤ k * Y.card →
      (∀ y ∈ Y, n ≤ k * (X.filter fun x => R x y).card) →
      ∃ A ⊆ X, ∃ D ⊆ Y, A.card = t ∧ D.card = m ∧ ∀ x ∈ A, ∀ y ∈ D, R x y := by
  induction t generalizing k with
  | zero =>
    refine ⟨k*m, ?_⟩
    intro n hn R X Y _ hy _
    obtain ⟨D, hd, hd'⟩ := exists_subset_card_eq
      (Nat.le_of_mul_le_mul_left (hn.trans hy) hk)
    exact ⟨∅, empty_subset _, D, hd, rfl, hd', by simp⟩
  | succ t ih =>
    obtain ⟨N, ih⟩ := ih (2*k*k) (by positivity)
    refine ⟨max N (2*k), ?_⟩
    intro n hn R X Y hx hy deg
    have hn' : 2*k ≤ n := (le_max_right ..).trans hn
    have hn0 : 0 < n := by omega
    have hY : Y.Nonempty := card_pos.mp (by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hy; omega)
    obtain ⟨y,hy'⟩ := hY
    have hX : X.Nonempty := by
      by_contra h
      have := deg y hy'
      simp [not_nonempty_iff_eq_empty.mp h] at this
      omega
    obtain ⟨x, hxx, best⟩ := exists_max_image X (fun x => (Y.filter (R x)).card) hX
    let Z := Y.filter (R x)
    have hZ : n ≤ 2*k*k*Z.card := by
      have h : Y.card * n ≤ k * (n * Z.card) := calc
        _ = ∑ _y ∈ Y, n := by simp
        _ ≤ ∑ y ∈ Y, k * (X.filter fun x => R x y).card := sum_le_sum deg
        _ = k * ∑ a ∈ X, (Y.filter (R a)).card := by rw [← mul_sum, swap]
        _ ≤ k * ∑ _a ∈ X, Z.card := Nat.mul_le_mul_left _ (sum_le_sum best)
        _ ≤ _ := by simpa using Nat.mul_le_mul_left k (Nat.mul_le_mul_right Z.card hx)
      have e : Y.card ≤ k * Z.card := Nat.le_of_mul_le_mul_right (by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using h) hn0
      exact hy.trans ((Nat.mul_le_mul_left k e).trans (by nlinarith [Nat.zero_le (k*k*Z.card)]))
    have hdeg : ∀ b ∈ Z, n ≤ 2*k*k*((X.erase x).filter fun a => R a b).card := by
      intro b hb
      obtain ⟨hb', hr⟩ := mem_filter.mp hb
      have h := deg b hb'
      have eq : (X.filter fun a => R a b).card =
          ((X.erase x).filter fun a => R a b).card + 1 := by
        rw [filter_erase, card_erase_add_one (mem_filter.mpr ⟨hxx,hr⟩)]
      rw [eq, mul_add, mul_one] at h
      refine le_trans (b := 2*k*((X.erase x).filter fun a => R a b).card) (by rw [mul_assoc]; omega) ?_
      exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hk)
    obtain ⟨A,ha,D,hd,ca,cd,edges⟩ := ih n ((le_max_left ..).trans hn) R (X.erase x) Z
      ((card_le_card (erase_subset ..)).trans hx) hZ hdeg
    refine ⟨insert x A, insert_subset hxx (ha.trans (erase_subset ..)), D,
      hd.trans (filter_subset ..), ?_, cd, ?_⟩
    · rw [card_insert_of_notMem (fun h => notMem_erase _ _ (ha h)), ca]
    · intro a h b hb
      rcases mem_insert.mp h with rfl | h
      · exact (mem_filter.mp (hd hb)).2
      · exact edges a h b hb

end DenseRectangle

open Finset EuclideanGeometry
open scoped Classical

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R1_H2_R2_H2_R1.H1 := by
  intro s m hs
  let k := (2*s)^4
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨N, step⟩ := DenseRectangle.select (α := ℝ²) m m (2*k) (by positivity)
  refine ⟨max 1 N, ?_⟩
  intro n hn X Y hx hy R many
  have hn0 : 0 < n := (le_max_left ..).trans hn
  let d := fun y => (X.filter fun x => R x y).card
  let c := fun p : ℝ² × ℝ² => (Y.filter fun y => R p.1 y ∧ R p.2 y).card
  have bound : (∑ p ∈ X ×ˢ X, c p ^ 2) ≤ n^2 * ∑ y ∈ Y, d y := by
    rw [sum_product]
    calc
      _ ≤ ∑ x ∈ X, ∑ _z ∈ X, n * (Y.filter (R x)).card := by
        refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
        rw [sq]
        exact Nat.mul_le_mul ((card_filter_le ..).trans hy)
          (card_le_card (by intro y h; obtain ⟨hy₁, hy₂, _⟩ := mem_filter.mp h; exact mem_filter.mpr ⟨hy₁, hy₂⟩))
      _ = X.card * (n * ∑ x ∈ X, (Y.filter (R x)).card) := by
        simp only [sum_const, smul_eq_mul, ← mul_sum]
      _ ≤ n * (n * ∑ x ∈ X, (Y.filter (R x)).card) := Nat.mul_le_mul_right _ hx
      _ = _ := by rw [DenseRectangle.swap, sq, mul_assoc]
  have edges : n^2 ≤ k * ∑ y ∈ Y, d y := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < n^2 by positivity)
    calc
      _ = n^4 := by ring
      _ ≤ k * (∑ p ∈ X ×ˢ X, c p ^ 2) := many
      _ ≤ _ := (Nat.mul_le_mul_left k bound).trans (by ring_nf; exact le_rfl)
  let Z := Y.filter fun y => n ≤ 2*k*d y
  have hz : n ≤ 2*k*Z.card := by
    have e : 2*k*(∑ y ∈ Y, d y) ≤ Y.card * n + Z.card * (2*k*n) := by
      rw [mul_sum]
      calc
        _ ≤ ∑ y ∈ Y, (n + if n ≤ 2*k*d y then 2*k*n else 0) := by
          refine sum_le_sum fun y _ => ?_
          split
          · exact le_add_left (Nat.mul_le_mul_left _ ((card_filter_le ..).trans hx))
          · omega
        _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [Z]
    have e' := e.trans (Nat.add_le_add_right (Nat.mul_le_mul_right n hy) _)
    apply Nat.le_of_mul_le_mul_right _ hn0
    nlinarith only [edges, e']
  obtain ⟨A, ha, D, hd, rest⟩ := step n ((le_max_right ..).trans hn) R X Z hx hz
    (fun _ h => (mem_filter.mp h).2)
  exact ⟨A, ha, D, hd.trans (filter_subset ..), rest⟩
