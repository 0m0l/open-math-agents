import OMAStatements.S_mse_5085273_maximin_row_sums
import Mathlib

namespace OMA.MSE5085273MAXIMINROWSUMS

open OMA.S_mse_5085273_maximin_row_sums

open OMA.S_mse_5085273_maximin_row_sums

theorem exists_le_w {N : ℕ} (a : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) (E : Finset (Fin N))
    (hE : E.card = k + 1) : ∃ j ∈ E, ∑ i ∈ E, a i j ≤ w a k := by
  obtain ⟨j0, hj0⟩ : E.Nonempty := Finset.card_pos.mp (by omega)
  have hne : Nonempty (↥E) := ⟨⟨j0, hj0⟩⟩
  have h1 : (⨅ j : ↥E, ∑ i ∈ E, a i j) ≤ w a k := by
    unfold w
    exact le_ciSup (f := fun E' : {E : Finset (Fin N) // E.card = k + 1} =>
      ⨅ j : ↥E'.1, ∑ i ∈ E'.1, a i j) (Set.finite_range _).bddAbove ⟨E, hE⟩
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun j : ↥E => ∑ i ∈ E, a i j)
  refine ⟨j.1, j.2, ?_⟩
  calc ∑ i ∈ E, a i j.1 = ⨅ j : ↥E, ∑ i ∈ E, a i j := hj
    _ ≤ w a k := h1

theorem w_top_le {N : ℕ} (a : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (j0 : Fin (N + 1)) :
    w a N ≤ ∑ i, a i j0 := by
  unfold w
  have hne : Nonempty {E : Finset (Fin (N + 1)) // E.card = N + 1} :=
    ⟨⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin]⟩⟩
  refine ciSup_le ?_
  rintro ⟨E, hE⟩
  have hEu : E = Finset.univ := Finset.eq_univ_of_card E (by rw [hE, Fintype.card_fin])
  subst hEu
  exact ciInf_le (f := fun j : ↥(Finset.univ : Finset (Fin (N + 1))) =>
    ∑ i ∈ (Finset.univ : Finset (Fin (N + 1))), a i j) (Set.finite_range _).bddBelow
    ⟨j0, Finset.mem_univ j0⟩

theorem S_insert {N : ℕ} (a : Matrix (Fin N) (Fin N) ℝ) (hs : a.IsSymm) (h0 : ∀ i, a i i = 0)
    (T : Finset (Fin N)) (x : Fin N) (hx : x ∉ T) :
    ∑ i ∈ insert x T, ∑ l ∈ insert x T, a i l
      = (∑ i ∈ T, ∑ l ∈ T, a i l) + 2 * ∑ i ∈ T, a i x := by
  have h1 : ∀ i ∈ T, ∑ l ∈ insert x T, a i l = a i x + ∑ l ∈ T, a i l :=
    fun i _ => Finset.sum_insert hx
  have h2 : ∑ l ∈ T, a x l = ∑ i ∈ T, a i x :=
    Finset.sum_congr rfl (fun l _ => hs.apply l x)
  have h3 : ∑ l ∈ insert x T, a x l = a x x + ∑ l ∈ T, a x l := Finset.sum_insert hx
  rw [Finset.sum_insert hx, h3, h0 x, zero_add, Finset.sum_congr rfl h1,
    Finset.sum_add_distrib, h2]
  ring

theorem main' : 
    ∀ m n : ℕ, 0 < m → 0 < n →
      ∀ a : Matrix (Fin (m + n + 1)) (Fin (m + n + 1)) ℝ, a.IsSymm → (∀ i, a i i = 0) →
        w a (m + n) ≤ w a m + w a n
    := by
  intro m n _ _ a hs h0
  by_contra hcon
  have hlt : w a m + w a n < w a (m + n) := not_le.mp hcon
  have hne : (Finset.powersetCard (m + 1)
      (Finset.univ : Finset (Fin (m + n + 1)))).Nonempty := by
    rw [Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨E, hEmem, hEmax⟩ := Finset.exists_max_image _
    (fun E : Finset (Fin (m + n + 1)) => ∑ i ∈ E, ∑ l ∈ E, a i l) hne
  have hEc : E.card = m + 1 := (Finset.mem_powersetCard.mp hEmem).2
  obtain ⟨j, hjE, hj⟩ := exists_le_w a m E hEc
  have hjc : j ∉ Eᶜ := fun h => (Finset.mem_compl.mp h) hjE
  have hFc : (insert j Eᶜ).card = n + 1 := by
    have h1 := Finset.card_insert_of_notMem hjc
    have h2 := Finset.card_compl E
    rw [Fintype.card_fin] at h2
    omega
  obtain ⟨k, hkF, hk⟩ := exists_le_w a n (insert j Eᶜ) hFc
  have hdk : ∑ i ∈ insert j Eᶜ, a i k = a j k + ∑ i ∈ Eᶜ, a i k := Finset.sum_insert hjc
  have hsplit : ∀ x : Fin (m + n + 1), ∑ i, a i x = ∑ i ∈ E, a i x + ∑ i ∈ Eᶜ, a i x :=
    fun x => (Finset.sum_add_sum_compl E (fun i => a i x)).symm
  have htop := w_top_le (N := m + n) a
  rcases Finset.mem_insert.mp hkF with hkj | hkc
  · rw [hkj] at hk hdk
    rw [h0 j, zero_add] at hdk
    have h1 := hsplit j
    have h2 := htop j
    linarith
  · have hkE : k ∉ E := Finset.mem_compl.mp hkc
    have hEj : insert j (E.erase j) = E := Finset.insert_erase hjE
    have hjn : j ∉ E.erase j := Finset.notMem_erase j E
    have hkn : k ∉ E.erase j := fun h => hkE (Finset.mem_of_mem_erase h)
    have hS1 := S_insert a hs h0 (E.erase j) j hjn
    have hS2 := S_insert a hs h0 (E.erase j) k hkn
    rw [hEj] at hS1
    have hdj : ∑ i ∈ E, a i j = ∑ i ∈ E.erase j, a i j := by
      have h : ∑ i ∈ insert j (E.erase j), a i j = a j j + ∑ i ∈ E.erase j, a i j :=
        Finset.sum_insert hjn
      rw [hEj, h0 j, zero_add] at h
      exact h
    have hdk2 : ∑ i ∈ E, a i k = a j k + ∑ i ∈ E.erase j, a i k := by
      have h : ∑ i ∈ insert j (E.erase j), a i k = a j k + ∑ i ∈ E.erase j, a i k :=
        Finset.sum_insert hjn
      rw [hEj] at h
      exact h
    have hcard : (insert k (E.erase j)).card = m + 1 := by
      have h1 := Finset.card_insert_of_notMem hkn
      have h2 := Finset.card_erase_of_mem hjE
      omega
    have hmax : ∑ i ∈ insert k (E.erase j), ∑ l ∈ insert k (E.erase j), a i l
        ≤ ∑ i ∈ E, ∑ l ∈ E, a i l :=
      hEmax (insert k (E.erase j))
        (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩)
    have h1 := hsplit k
    have h2 := htop k
    linarith

end OMA.MSE5085273MAXIMINROWSUMS

theorem OMA.solution : type_of% @OMA.S_mse_5085273_maximin_row_sums.main := by
  exact OMA.MSE5085273MAXIMINROWSUMS.main'
