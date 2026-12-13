import OMAStatements.S_mo_160801
import Mathlib

namespace OMA.P_mo_160801

open Finset

theorem fiber_le {V : Type} [DecidableEq V] (S : Finset (V × V)) (b : Sym2 V) :
    #{a ∈ S | s(a.1, a.2) = b} ≤ 2 := by
  induction b using Sym2.ind with
  | h x y =>
    have hsub : {a ∈ S | s(a.1, a.2) = s(x, y)} ⊆ {(x, y), (y, x)} := by
      intro a ha
      obtain ⟨u, v⟩ := a
      have := (mem_filter.1 ha).2
      rcases Sym2.eq_iff.1 this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · simp
    exact (card_le_card hsub).trans (card_insert_le _ _)

end OMA.P_mo_160801

open OMA.S_mo_160801 OMA.P_mo_160801 Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160801.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 3 le_rfl (1 / 8) (by norm_num)
  set n := N + 8 with hn
  have hspec := hN (Fin n) (⊤ : SimpleGraph (Fin n)) (by simp [hn])
  have hgirth : OddGirthAtLeast (⊤ : SimpleGraph (Fin n)) 3 := by
    intro v w hodd
    by_contra hlt
    push Not at hlt
    have hpos : w.length ≠ 0 := by
      intro h0; rw [h0] at hodd; exact (Nat.not_odd_zero hodd)
    have h1 : w.length = 1 ∨ w.length = 2 := by omega
    rcases h1 with h1 | h1
    · cases w with
      | nil => simp at h1
      | cons hadj p =>
        cases p with
        | nil => exact (SimpleGraph.irrefl _ hadj).elim
        | cons _ _ => simp at h1
    · rw [h1] at hodd; exact (Nat.not_odd_iff_even.2 even_two) hodd
  have hdeg : ∀ v : Fin n, Fintype.card (Fin n) ≤ 100 * 3 * (⊤ : SimpleGraph (Fin n)).degree v := by
    intro v
    have := SimpleGraph.complete_graph_degree (V := Fin n) v
    rw [this, Fintype.card_fin]
    omega
  rcases hspec hgirth hdeg with ⟨R, hR, c, hc⟩ | ⟨F, hF, c, hc⟩
  · -- at least three vertices outside R
    have hcardR : R.card ≤ n / 8 + 1 := by
      have : (R.card : ℝ) ≤ (n : ℝ) / 8 := by
        simpa [Fintype.card_fin, div_eq_inv_mul] using hR
      have h8 : (8 * R.card : ℝ) ≤ n := by linarith
      have : 8 * R.card ≤ n := by exact_mod_cast h8
      omega
    have hout : 3 ≤ (univ \ R).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq hout
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 hT3
    have hx : x ∉ R := (mem_sdiff.1 (hT (by simp))).2
    have hy : y ∉ R := (mem_sdiff.1 (hT (by simp))).2
    have hz : z ∉ R := (mem_sdiff.1 (hT (by simp))).2
    have h1 := hc x y hx hy (by simpa using hxy)
    have h2 := hc x z hx hz (by simpa using hxz)
    have h3 := hc y z hy hz (by simpa using hyz)
    revert h1 h2 h3
    cases c x <;> cases c y <;> cases c z <;> simp
  · set A : Finset (Fin n) := univ.filter (fun v => c v = true)
    set B : Finset (Fin n) := univ.filter (fun v => c v = false)
    have hAB : A.card + B.card = n := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun v => c v = true)
      simp only [Bool.not_eq_true] at this
      rw [card_univ, Fintype.card_fin] at this
      exact this
    have hdisj : Disjoint A.offDiag B.offDiag := by
      rw [disjoint_left]
      intro p hpA hpB
      have h1 := (mem_filter.1 (mem_offDiag.1 hpA).1).2
      have h2 := (mem_filter.1 (mem_offDiag.1 hpB).1).2
      rw [h1] at h2; exact Bool.noConfusion h2
    have hmaps : ∀ p ∈ A.offDiag ∪ B.offDiag, (fun q : Fin n × Fin n => s(q.1, q.2)) p ∈ F := by
      intro p hp
      obtain ⟨u, v⟩ := p
      by_contra hnot
      rcases mem_union.1 hp with hp | hp
      · obtain ⟨hu, hv, huv⟩ := mem_offDiag.1 hp
        have := hc u v (by simpa using huv) hnot
        rw [(mem_filter.1 hu).2, (mem_filter.1 hv).2] at this
        exact this rfl
      · obtain ⟨hu, hv, huv⟩ := mem_offDiag.1 hp
        have := hc u v (by simpa using huv) hnot
        rw [(mem_filter.1 hu).2, (mem_filter.1 hv).2] at this
        exact this rfl
    have hle := card_le_mul_card_image_of_maps_to hmaps 2 (fun b _ => fiber_le _ b)
    rw [card_union_of_disjoint hdisj, offDiag_card, offDiag_card] at hle
    have hF' : (8 * F.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (F.card : ℝ) ≤ 1 / 8 * (n : ℝ) ^ 2 := by simpa [Fintype.card_fin] using hF
      linarith
    have hF'' : 8 * F.card ≤ n ^ 2 := by exact_mod_cast hF'
    have ha : A.card ≤ A.card * A.card := Nat.le_mul_self _
    have hb : B.card ≤ B.card * B.card := Nat.le_mul_self _
    have key : A.card * A.card + B.card * B.card ≤ 2 * F.card + n := by omega
    have hn8 : 8 ≤ n := by omega
    nlinarith [sq_nonneg ((A.card : ℤ) - B.card)]
