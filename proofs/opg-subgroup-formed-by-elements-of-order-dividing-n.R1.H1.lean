import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1

theorem OMA.solution :
    OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1.H1 := by
  classical
  intro G _ _ n L K normal p a hp hn hd roots
  letI : K.Normal := normal
  letI : Fact p.Prime := ⟨hp⟩
  have hdiv : p ^ a ∣ Nat.card (L ⧸ K) := Nat.dvd_of_mul_dvd_mul_right (Nat.card_pos : 0 < Nat.card K)
    (by rw [← hn, ← K.card_eq_card_quotient_mul_card_subgroup]; exact hd)
  obtain ⟨Q, hQ⟩ := Sylow.exists_subgroup_card_pow_prime p hdiv
  let P := Q.comap (QuotientGroup.mk' K)
  have hP : Nat.card P = n := (Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet K (Q : Set (L ⧸ K)))).trans
    (by rw [Nat.card_prod]; erw [hQ]; rw [mul_comm, ← hn])
  let H := P.map L.subtype
  have hH : Nat.card H = n := (L.card_subtype P).trans hP
  have hsub : (H : Set G) ⊆ {x : G | x ^ n = 1} := by
    intro x hx
    change x ^ n = 1
    rw [← hH]
    exact orderOf_dvd_iff_pow_eq_one.mp (H.orderOf_dvd_natCard hx)
  have heq : (H : Set G) = {x : G | x ^ n = 1} :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [roots]; exact hH.ge)
  exact ⟨H, fun x => Set.ext_iff.1 heq x⟩
