import OMAReductions.R_Erdos23_erdos_23_R1_H1_R1_H1_R1

/-! A cut of a graph mapping to a five-cycle, using the smallest adjacent fiber sum. -/

-- Step Erdos23.erdos_23.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos23.erdos_23.R1.H1.R1.H1.R1
-- Credit: @DTitovAI

open Finset SimpleGraph
open scoped BigOperators

private theorem uncut_cycle_edge :
    ∀ j a b : Fin 5, (a + 1 = b ∨ b + 1 = a) →
      ((a = j + 2 ∨ a = j + 4) ↔ (b = j + 2 ∨ b = j + 4)) →
      (a = j ∧ b = j + 1) ∨ (b = j ∧ a = j + 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos23_erdos_23_R1_H1_R1_H1_R1.H2 := by
  classical
  intro V instV n horder G f hf
  let fiber (i : Fin 5) : Finset V := univ.filter (fun x => f x = i)
  let size (i : Fin 5) : ℕ := (fiber i).card
  have htotal : (∑ i : Fin 5, size i) = 5 * n := by
    have h :=
      card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) (fun _ _ => mem_univ _)
    simpa only [size, fiber, card_univ, horder] using h.symm
  have hshift : (∑ i : Fin 5, size (i + 1)) = ∑ i : Fin 5, size i :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin 5)) _ _ (fun _ => rfl)
  obtain ⟨j, hj⟩ : ∃ j : Fin 5, size j + size (j + 1) ≤ 2 * n := by
    by_contra! h
    have hstrict : (∑ _i : Fin 5, 2 * n) < ∑ i : Fin 5, (size i + size (i + 1)) :=
      sum_lt_sum_of_nonempty univ_nonempty (fun i _ => h i)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_add_distrib, hshift, htotal] at hstrict
    omega
  have hproduct : size j * size (j + 1) ≤ n ^ 2 := by
    have hsq := Nat.pow_le_pow_left hj 2
    have hfour : 4 * (size j * size (j + 1)) ≤ (size j + size (j + 1)) ^ 2 := by
      zify
      nlinarith [sq_nonneg ((size j : ℤ) - (size (j + 1) : ℤ))]
    nlinarith only [hfour, hsq]
  let S : Finset V := univ.filter (fun x => f x = j + 2 ∨ f x = j + 4)
  let pairs := fiber j ×ˢ fiber (j + 1)
  let edgeOf (xy : V × V) := s(xy.1, xy.2)
  let uncut := G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))
  have hsubset : uncut ⊆ pairs.image edgeOf := by
    intro e
    refine e.inductionOn ?_
    intro x y he
    obtain ⟨heG, hside⟩ := mem_filter.mp he
    have hadj : G.Adj x y := G.mem_edgeSet.mp (mem_edgeFinset.mp heG)
    have hs : ((f x = j + 2 ∨ f x = j + 4) ↔ (f y = j + 2 ∨ f y = j + 4)) := by
      simpa [S] using hside x (Sym2.mem_mk_left x y) y (Sym2.mem_mk_right x y)
    rcases uncut_cycle_edge j (f x) (f y) (hf x y hadj) hs with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact mem_image.mpr ⟨(x, y), by simp [pairs, fiber, hx, hy], rfl⟩
    · exact mem_image.mpr ⟨(y, x), by simp [pairs, fiber, hx, hy], Sym2.eq_swap⟩
  refine ⟨S, ?_⟩
  calc
    uncut.card ≤ (pairs.image edgeOf).card := card_le_card hsubset
    _ ≤ pairs.card := card_image_le
    _ = size j * size (j + 1) := card_product _ _
    _ ≤ n ^ 2 := hproduct
