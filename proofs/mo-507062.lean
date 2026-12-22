import OMAStatements.S_mo_507062
import Mathlib

namespace OMA.P507062
open OMA.S_mo_507062

def Am : Fin 3 → P := ![((-1 : ℝ), 0), (0, -1), (1, 1)]
def bm : Fin 3 → ℝ := ![-1, -1, 3]

lemma mem_poly (b : Fin 3 → ℝ) (p : P) :
    p ∈ poly Am b ↔ -p.1 ≤ b 0 ∧ -p.2 ≤ b 1 ∧ p.1 + p.2 ≤ b 2 := by
  simp only [poly, Set.mem_setOf_eq, Fin.forall_fin_succ, Am, dot]
  simp

lemma decom_self (Y : Set P) : decom Y Y := by
  unfold decom
  ext p
  constructor
  · intro hp
    exact ⟨p, hp, 0, fun x hx => by simpa using hx, by simp⟩
  · rintro ⟨x, hx, s, hs, rfl⟩
    have := hs x hx
    rwa [add_comm] at this

end OMA.P507062

open OMA.P507062 OMA.S_mo_507062 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507062.main) := by
  intro hmain
  have hint : ∃ p, ∀ i, dot (Am i) p < bm i := by
    refine ⟨(6/5, 6/5), ?_⟩
    intro i; fin_cases i <;> simp [Am, bm, dot] <;> norm_num
  have hirr : ∀ i, ∃ p, bm i < dot (Am i) p ∧ ∀ j, j ≠ i → dot (Am j) p ≤ bm j := by
    intro i
    fin_cases i
    · refine ⟨(9/10, 21/20), ?_, ?_⟩
      · simp [Am, bm, dot]; norm_num
      · intro j hj; fin_cases j <;> simp [Am, bm, dot] at hj ⊢ <;> norm_num
    · refine ⟨(21/20, 9/10), ?_, ?_⟩
      · simp [Am, bm, dot]; norm_num
      · intro j hj; fin_cases j <;> simp [Am, bm, dot] at hj ⊢ <;> norm_num
    · refine ⟨(8/5, 8/5), ?_, ?_⟩
      · simp [Am, bm, dot]; norm_num
      · intro j hj; fin_cases j <;> simp [Am, bm, dot] at hj ⊢ <;> norm_num
  have hbd : ∃ R : ℝ, ∀ p ∈ poly Am bm, |p.1| ≤ R ∧ |p.2| ≤ R := by
    refine ⟨2, fun p hp => ?_⟩
    rw [mem_poly] at hp
    simp only [bm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at hp
    obtain ⟨h0, h1, h2⟩ := hp
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨ε, hε, hdec⟩ := hmain 3 Am bm (poly Am bm) hint hirr hbd (decom_self _)
  set δ := min ε 1 with hδ
  have hδpos : 0 < δ := lt_min hε one_pos
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  let s : Fin 3 → ℝ := ![δ / 2, δ / 2, δ / 8]
  have hs : ∀ i, 0 < s i ∧ s i < ε := by
    intro i
    fin_cases i <;> simp [s] <;> constructor <;> linarith
  have hD := hdec s hs
  -- the point (1 + δ/2, 1 + δ/2) lies in the perturbed polygon
  have hp0 : ((1 + δ / 2, 1 + δ / 2) : P) ∈ poly Am (fun i => bm i * (1 + s i)) := by
    rw [mem_poly]
    simp [bm, s]
    linarith
  unfold decom at hD
  rw [hD] at hp0
  obtain ⟨x, hx, t, ht, -⟩ := hp0
  have v1 := ht ((1, 1) : P) (by rw [mem_poly]; simp [bm]; norm_num)
  have v2 := ht ((2, 1) : P) (by rw [mem_poly]; simp [bm]; norm_num)
  rw [mem_poly] at v1 v2
  simp [bm, s] at v1 v2
  obtain ⟨a1, a2, -⟩ := v1
  obtain ⟨-, -, a3⟩ := v2
  linarith
