import OMAStatements.S_mo_287565
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_287565.main := by
  intro n hn G _ _ M x hD
  classical
  set S : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).offDiag with hS
  set T : Finset G := (Finset.univ : Finset G).erase 0 with hT
  have hmaps : ∀ p ∈ S, (fun p : Fin n × Fin n => x p.2 - x p.1) p ∈ T := by
    intro p hp
    simp only [hS, Finset.mem_offDiag] at hp
    simp only [hT, Finset.mem_erase, Finset.mem_univ, and_true]
    intro h
    exact hp.2.2 (x.injective (sub_eq_zero.mp h)).symm
  have hScard : S.card = n * (n - 1) := by
    rw [hS, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    rw [Nat.mul_sub_one]
  have hTcard : T.card = Fintype.card G - 1 := by
    rw [hT, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hcardG : n ≤ Fintype.card G := by
    simpa using Fintype.card_le_of_embedding x
  have hTpos : 0 < T.card := by rw [hTcard]; omega
  have hTne : T.Nonempty := Finset.card_pos.mp hTpos
  obtain ⟨t, htT, hle⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hTne
    (b := ((S.card : ℚ) / T.card)) (by
      rw [nsmul_eq_mul]
      have : (T.card : ℚ) ≠ 0 := by exact_mod_cast hTpos.ne'
      rw [mul_div_cancel₀ _ this])
  set P := S.filter (fun p : Fin n × Fin n => x p.2 - x p.1 = t) with hP
  have hPmem : ∀ p ∈ P, p.1 ≠ p.2 ∧ x p.2 = x p.1 + t := by
    intro p hp
    simp only [hP, hS, Finset.mem_filter, Finset.mem_offDiag] at hp
    exact ⟨hp.1.2.2, by rw [← hp.2]; abel⟩
  have ht0 : t ≠ 0 := by simpa [hT] using htT
  refine ⟨t, P, ht0, fun p hp => (hPmem p hp).2, ⟨?_, ?_, fun p hp => (hPmem p hp).1, ?_⟩, ?_⟩
  · intro p hp q hq h
    have h1 := (hPmem p hp).2
    have h2 := (hPmem q hq).2
    have : p.2 = q.2 := x.injective (by rw [h1, h2, h])
    exact Prod.ext h this
  · intro p hp q hq h
    have h1 := (hPmem p hp).2
    have h2 := (hPmem q hq).2
    have : p.1 = q.1 := x.injective (by
      have : x p.1 + t = x q.1 + t := by rw [← h1, ← h2, h]
      exact add_right_cancel this)
    exact Prod.ext this h
  · intro p hp q hq
    apply hD
    rw [(hPmem p hp).2, (hPmem q hq).2]; abel
  · have hTq : (0 : ℚ) < T.card := by exact_mod_cast hTpos
    rw [div_le_iff₀ hTq] at hle
    rw [← hScard, ← hTcard, mul_comm]
    exact_mod_cast hle
