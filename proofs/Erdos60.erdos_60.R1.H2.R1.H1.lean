import OMAReductions.R_Erdos60_erdos_60_R1_H2_R1

/-!
# Proof of Erdos60.erdos_60.R1.H2.R1.H1

Double counting over ordered pairs of distinct vertices `(a, b)` with `c` common neighbours:
paths of length two give `P = Σ c`, the pairs with `c ≥ 1` give `U`, and the ordered
four-cycles `(a, x, b, y)` with `x ≠ y` common neighbours inject into `T`, so `Σ c (c - 1) ≤ T`.
Pointwise `2 c ≤ 2 [c ≥ 1] + c (c - 1)` finishes.
-/

namespace OMA.E60H2R1H1

open Finset SimpleGraph

theorem pt {α : Type*} (s : Finset α) :
    2 * s.card ≤ 2 * (if s.Nonempty then 1 else 0) + (s.card * s.card - s.card) := by
  rcases s.eq_empty_or_nonempty with h | h
  · subst h; simp
  · rw [if_pos h]
    have h0 : 0 < s.card := card_pos.mpr h
    generalize s.card = c at h0 ⊢
    rcases Nat.lt_or_ge c 2 with h2 | h2
    · interval_cases c; simp
    · have h1 : c ≤ c * c := Nat.le_mul_self c
      have h3 : 4 * c ≤ c * c + 4 := by nlinarith
      generalize c * c = m at h1 h3 ⊢
      omega

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

theorem P_eq : ∑ y, (G.degree y * G.degree y - G.degree y)
    = ∑ p ∈ (univ : Finset (Fin n)).offDiag,
      (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card := by
  have h1 : ∀ y, G.degree y * G.degree y - G.degree y = ∑ p ∈ (univ : Finset (Fin n)).offDiag,
      if y ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 := by
    intro y
    rw [Finset.sum_boole, ← G.card_neighborFinset_eq_degree, ← Finset.offDiag_card]
    simp only [Nat.cast_id]
    congr 1
    ext p
    simp only [mem_offDiag, mem_neighborFinset, mem_filter, mem_inter, mem_univ, true_and]
    tauto
  have h2 : ∀ p : Fin n × Fin n, (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card
      = ∑ y, if y ∈ G.neighborFinset p.1 ∩ G.neighborFinset p.2 then 1 else 0 := by
    intro p
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
  simp_rw [h1, h2]
  exact Finset.sum_comm

theorem T_ge : ∑ p ∈ (univ : Finset (Fin n)).offDiag,
      ((G.neighborFinset p.1 ∩ G.neighborFinset p.2).card *
        (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card -
        (G.neighborFinset p.1 ∩ G.neighborFinset p.2).card) ≤
    (Finset.univ.filter fun t : Fin n × Fin n × Fin n × Fin n =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
      G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
      G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1).card := by
  simp_rw [← Finset.offDiag_card]
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn
    (fun q => (q.1.1, q.2.1, q.1.2, q.2.2)) ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ hq
    simp only [mem_coe, mem_sigma, mem_offDiag, mem_inter, mem_neighborFinset, mem_univ,
      true_and] at hq
    obtain ⟨hab, ⟨hax, hbx⟩, ⟨hay, hby⟩, hxy⟩ := hq
    simp only [mem_coe, mem_filter, mem_univ, true_and]
    exact ⟨G.ne_of_adj hax, hab, G.ne_of_adj hay, (G.ne_of_adj hbx).symm, hxy,
      G.ne_of_adj hby, hax, hbx.symm, hby, hay.symm⟩
  · rintro ⟨⟨a, b⟩, ⟨x, y⟩⟩ _ ⟨⟨a', b'⟩, ⟨x', y'⟩⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl

theorem main_ineq : 2 * (∑ y, (G.degree y * G.degree y - G.degree y)) ≤
    2 * ((univ : Finset (Fin n)).offDiag.filter fun p =>
      (G.neighborFinset p.1 ∩ G.neighborFinset p.2).Nonempty).card +
    (Finset.univ.filter fun t : Fin n × Fin n × Fin n × Fin n =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
      t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
      G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
      G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1).card := by
  rw [P_eq, Finset.card_filter, Finset.mul_sum, Finset.mul_sum]
  refine le_trans ?_ (Nat.add_le_add_left (T_ge G) _)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => pt _

end OMA.E60H2R1H1

theorem OMA.solution : OMA.R_Erdos60_erdos_60_R1_H2_R1.H1 := by
  intro n G _
  exact OMA.E60H2R1H1.main_ineq G
