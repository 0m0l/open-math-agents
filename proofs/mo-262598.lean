import OMAStatements.S_mo_262598
import Mathlib

-- Problem: mo-262598
-- Upstream: https://mathoverflow.net/questions/262598
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_262598

lemma uniqueCount {r s n : ℕ} (hr : r.Prime) (hs : s.Prime)
    (h : ¬ r ∣ s - 1) (hd : n ∣ r * s) (hn : ¬ r ∣ n)
    (hm : n ≡ 1 [MOD r]) : n = 1 := by
  have hc := (hr.coprime_iff_not_dvd.mpr hn).symm
  rcases hs.eq_one_or_self_of_dvd n (hc.dvd_of_dvd_mul_left hd) with he | he
  · exact he
  · subst n
    exact (h ((Nat.modEq_iff_dvd' hs.one_le).mp hm.symm)).elim

lemma cyclic {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (h : ¬ p ∣ q - 1) (G : Type) [Group G] (hg : Nat.card G = p * q) :
    IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hg]; exact mul_ne_zero hp.ne_zero hq.ne_zero)
  have : IsZGroup G := IsZGroup.of_squarefree (by
    rw [hg, Nat.squarefree_mul ((Nat.coprime_primes hp hq).mpr hlt.ne)]
    exact ⟨hp.squarefree, hq.squarefree⟩)
  have : Group.IsNilpotent G := by
    apply Group.isNilpotent_of_product_of_sylow_group
    apply Sylow.directProductOfNormal
    intro r hr P
    have hd := (Sylow.card_dvd_index P).trans P.index_dvd_card
    rw [hg] at hd
    have hn : ¬ r ∣ Nat.card (Sylow r G) := not_dvd_card_sylow r G
    have hm : Nat.card (Sylow r G) ≡ 1 [MOD r] := card_sylow_modEq_one r G
    have he : Nat.card (Sylow r G) = 1 := by
      by_cases er : r = p
      · subst r
        exact uniqueCount hp hq h hd hn hm
      by_cases es : r = q
      · subst r
        rw [mul_comm p q] at hd
        exact uniqueCount hq hp (by
          intro d
          have := Nat.le_of_dvd (show 0 < p - 1 by have := hp.one_lt; omega) d
          omega) hd hn hm
      have nd : ¬ r ∣ Nat.card G := by
        rw [hg, hr.out.dvd_mul]
        exact fun d => d.elim (fun a => er ((Nat.prime_dvd_prime_iff_eq hr.out hp).mp a))
          (fun a => es ((Nat.prime_dvd_prime_iff_eq hr.out hq).mp a))
      have hb : ∀ Q : Sylow r G, (Q : Subgroup G) = ⊥ := by
        intro Q
        have hc : Nat.card Q = 1 := by
          rw [Q.card_eq_multiplicity, Nat.factorization_eq_zero_of_not_dvd nd, pow_zero]
        have := (Nat.card_eq_one_iff_unique.mp hc).1
        exact Subgroup.eq_bot_of_subsingleton _
      exact Nat.card_eq_one_iff_exists.mpr ⟨P, fun Q => Sylow.ext
        (show (Q : Subgroup G) = (P : Subgroup G) from (hb Q).trans (hb P).symm)⟩
    have := (Nat.card_eq_one_iff_unique.mp he).1
    exact P.normal_of_subsingleton
  infer_instance

end OMA.Aux_mo_262598

theorem OMA.solution : type_of% @OMA.S_mo_262598.main := by
  have general : ∀ (p q : ℕ), p.Prime → q.Prime → p < q → ¬ (p ∣ q - 1) →
      ∀ (G H : Type) [Group G] [Group H],
        Nat.card G = p * q → Nat.card H = p * q → Nonempty (G ≃* H) := by
    intro p q hp hq hlt h G H _ _ hg hh
    have := OMA.Aux_mo_262598.cyclic hp hq hlt h G hg
    have := OMA.Aux_mo_262598.cyclic hp hq hlt h H hh
    exact ⟨mulEquivOfCyclicCardEq (hg.trans hh.symm)⟩
  exact ⟨fun p q hp hq hlt h =>
    ⟨OMA.Aux_mo_262598.cyclic hp hq hlt h, general p q hp hq hlt h⟩,
    by decide, general 3 5 (by decide) (by decide) (by decide) (by decide)⟩
