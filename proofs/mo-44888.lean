import OMAStatements.S_mo_44888
import Mathlib

/-!
A prime divides a row iff it is p x for a point x missed by that row. A family of rows has gcd
different from 1 iff some point is missed by all of them. The fallback rows miss no common
point. A cover T gives rows inl T with gcd 1; conversely a family S of at most k rows with gcd 1
misses some layer j₀, and its set rows must then cover every point (x, j₀).
-/

theorem OMA.solution : type_of% @OMA.S_mo_44888.main := by
  intro U I _ _ _ sets k p hp a
  have hD : ∀ q : ℕ, q.Prime → ∀ i : OMA.S_mo_44888.Rows I k, q ∣ a i →
      ∃ x, OMA.S_mo_44888.covers sets i x = false ∧ p x = q := by
    intro q hq i hqi
    have hqi' : q ∣ OMA.S_mo_44888.row sets p i := hqi
    unfold OMA.S_mo_44888.row at hqi'
    obtain ⟨x, hx, hdx⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hqi'
    exact ⟨x, (Finset.mem_filter.mp hx).2, ((Nat.prime_dvd_prime_iff_eq hq (hp x)).mp hdx).symm⟩
  have hD' : ∀ (i : OMA.S_mo_44888.Rows I k) (x : U × Fin (k + 1)),
      OMA.S_mo_44888.covers sets i x = false → p x ∣ a i := by
    intro i x hx
    show p x ∣ OMA.S_mo_44888.row sets p i
    unfold OMA.S_mo_44888.row
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  have hcard : (OMA.S_mo_44888.fallback I k).card = k + 1 := by
    simp [OMA.S_mo_44888.fallback]
  have hfb : (OMA.S_mo_44888.fallback I k).gcd a = 1 := by
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hall : ∀ j : Fin (k + 1), q ∣ a (Sum.inr j) := fun j =>
      hqd.trans (Finset.gcd_dvd (Finset.mem_map_of_mem _ (Finset.mem_univ j)))
    obtain ⟨x, -, hx⟩ := hD q hq _ (hall 0)
    obtain ⟨x', hx'c, hx'⟩ := hD q hq _ (hall x.2)
    have hxx : x' = x := p.injective (hx'.trans hx.symm)
    subst hxx
    simp [OMA.S_mo_44888.covers] at hx'c
  refine ⟨hcard, hfb, ⟨?_, ?_⟩⟩
  · rintro ⟨S, hSk, hS1⟩
    have hj : ∃ j₀ : Fin (k + 1), (Sum.inr j₀ : OMA.S_mo_44888.Rows I k) ∉ S := by
      by_contra hcon
      have hsub : OMA.S_mo_44888.fallback I k ⊆ S := by
        intro r hr
        obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hr
        exact by_contra fun h => hcon ⟨j, h⟩
      have hle := Finset.card_le_card hsub
      rw [hcard] at hle
      omega
    obtain ⟨j₀, hj₀⟩ := hj
    refine ⟨S.preimage Sum.inl Sum.inl_injective.injOn, ?_, ?_⟩
    · exact (Finset.card_le_card_of_injOn Sum.inl (fun i hi => Finset.mem_preimage.mp hi)
        Sum.inl_injective.injOn).trans hSk
    · intro x
      by_contra hcon
      have hq : p (x, j₀) ∣ S.gcd a := by
        apply Finset.dvd_gcd
        intro r hr
        apply hD'
        cases r with
        | inl i =>
          simp only [OMA.S_mo_44888.covers, decide_eq_false_iff_not]
          intro hxi
          exact hcon ⟨i, Finset.mem_preimage.mpr hr, hxi⟩
        | inr j =>
          simp only [OMA.S_mo_44888.covers, decide_eq_false_iff_not]
          rintro rfl
          exact hj₀ hr
      rw [hS1] at hq
      exact (hp _).one_lt.ne' (Nat.dvd_one.mp hq)
  · rintro ⟨T, hTk, hcov⟩
    refine ⟨T.map Function.Embedding.inl, by rw [Finset.card_map]; exact hTk, ?_⟩
    by_contra hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
    have hall : ∀ i ∈ T, q ∣ a (Sum.inl i) := fun i hi =>
      hqd.trans (Finset.gcd_dvd (Finset.mem_map_of_mem _ hi))
    obtain ⟨x₀⟩ := (inferInstance : Nonempty U)
    obtain ⟨i₀, hi₀, -⟩ := hcov x₀
    obtain ⟨x, -, hx⟩ := hD q hq _ (hall i₀ hi₀)
    obtain ⟨i, hi, hxi⟩ := hcov x.1
    obtain ⟨x', hx'c, hx'⟩ := hD q hq _ (hall i hi)
    have hxx : x' = x := p.injective (hx'.trans hx.symm)
    subst hxx
    simp [OMA.S_mo_44888.covers, hxi] at hx'c
