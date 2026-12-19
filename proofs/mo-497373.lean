import OMAStatements.S_mo_497373
import Mathlib
open OMA.S_mo_497373 Finset MvPolynomial
private theorem orb {n} (b : Coords n) (t : Fin n → ℂˣ) (c : ℕ → ℂˣ) (S : Idx n) (i j : Fin n) (hi : i ∉ S) (hj : j ∉ S) : agrees (pair b (orbit b t c) S i j) ((t i : ℂ),(t j : ℂ)) := by
  simp [agrees, pair, orbit, prod_insert, hi, hj, card_insert_of_notMem]; ring

theorem OMA.solution : type_of% @OMA.S_mo_497373.main := by
  intro n hn b hb i j hij
  refine ⟨?_, fun t c S hi hj => orb b t c S i j hi hj⟩
  intro x hx
  obtain ⟨hc, σ, hσ⟩ := hx
  constructor
  · let k := min (σ i).val (σ j).val + 1
    let A := univ.filter (fun a => (σ a).val < k)
    have hd : (σ i).val ≠ (σ j).val := fun h => hij.ne (σ.injective (Fin.ext h))
    by_cases h : (σ i).val < (σ j).val
    · have hi : i ∈ A := by simp [A,k,min_eq_left h.le]
      have hj : j ∉ A := by simp [A,k,min_eq_left h.le]; omega
      refine ⟨A.erase i, notMem_erase _ _, fun hj' => hj (mem_of_mem_erase hj'), ?_⟩
      intro e
      have he := congrArg Prod.fst e
      simpa [pair, insert_erase hi, hσ k, A, hb] using he
    · have hj : j ∈ A := by simp [A,k,min_eq_right (by omega : (σ j).val ≤ (σ i).val)]
      have hi : i ∉ A := by simp [A,k,min_eq_right (by omega : (σ j).val ≤ (σ i).val)]; omega
      refine ⟨A.erase j, fun hi' => hi (mem_of_mem_erase hi'), notMem_erase _ _, ?_⟩
      intro e
      have he := congrArg Prod.snd e
      simpa [pair, insert_erase hj, hσ k, A, hb] using he
  · intro S T hi hj hi' hj'
    let f (S : Idx n) (i j : Fin n) : MvPolynomial (Idx n) ℂ := X (insert i S) * C (b (insert j S))
    have he := hc (f S i j * f T j i - f S j i * f T i j) (by
      intro t c
      simp [f, orbit, hi,hj,hi',hj', card_insert_of_notMem]; ring)
    simpa [agrees, pair, f, sub_eq_zero] using he
