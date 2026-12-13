import OMAStatements.S_mo_381883
import Mathlib

-- Problem: mo-381883
-- Upstream: https://mathoverflow.net/questions/381883
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_381883
open Cardinal OMA.S_mo_381883

lemma infΩ : ℵ₀ ≤ alephOmega := aleph0_le_aleph _

lemma below (n : ℕ) : aleph.{0} n < alephOmega :=
  aleph_lt_aleph.mpr (Ordinal.natCast_lt_omega0 n)

lemma supΩ : (⨆ n : ℕ, aleph.{0} n) = alephOmega := by
  unfold alephOmega
  rw [← Ordinal.iSup_natCast, isNormal_aleph.map_iSup Ordinal.bddAbove_of_small]

lemma cofinal {c : Cardinal.{0}} (h : c < alephOmega) : ∃ n : ℕ, c < aleph.{0} n := by
  rw [← supΩ] at h
  exact (lt_ciSup_iff Cardinal.bddAbove_of_small).mp h

lemma powers : 2 ^ alephOmega = prod (fun n : ℕ => 2 ^ aleph.{0} n) := by
  have hs : sum (fun n : ℕ => aleph.{0} n) = alephOmega := by
    rw [sum_eq_iSup_of_mk_le_iSup, supΩ]
    · simp
    · rw [supΩ, mk_nat]
      exact infΩ
  rw [← power_sum, hs]

lemma restrictProd (a : ℕ → Cardinal.{0}) (ha : ∀ i, a i ≠ 0)
    (j : ℕ → ℕ) (hj : Function.Injective j) :
    prod (fun i => a (j i)) ≤ prod a := by
  classical
  let T := fun i => (a i).out
  apply mk_le_of_surjective (f := fun g : (∀ i, T i) => fun n => g (j n))
  intro f
  have aux (m : ℕ) : ∃ y : T m, ∀ n (e : j n = m), e ▸ f n = y := by
    by_cases h : ∃ n, j n = m
    · obtain ⟨k, rfl⟩ := h
      refine ⟨f k, fun n e => ?_⟩
      obtain rfl := hj e
      rfl
    · exact ⟨Classical.choice (nonempty_out (ha m)), fun n e => (h ⟨n,e⟩).elim⟩
  choose g hg using aux
  exact ⟨g, funext fun n => (hg (j n) n rfl).symm⟩

lemma reduction (h : IsStrongLimit alephOmega) :
    2 ^ alephOmega = alephOmega ^ ℵ₀ ∧
    alephOmega ^ ℵ₀ = prod (fun n : ℕ => aleph.{0} n) := by
  have hu : alephOmega ^ ℵ₀ ≤ 2 ^ alephOmega := by
    apply (power_le_power_right (cantor alephOmega).le).trans
    rw [← power_mul, mul_eq_left infΩ infΩ aleph0_ne_zero]
  have hm : prod (fun n : ℕ => aleph.{0} n) ≤ alephOmega ^ ℵ₀ := by
    simpa only [prod_const', mk_nat] using
      prod_le_prod _ (fun _ : ℕ => alephOmega) (fun n => (below n).le)
  have hl : 2 ^ alephOmega ≤ prod (fun n : ℕ => aleph.{0} n) := by
    choose k hk using fun n => cofinal (h.isStrongPrelimit (below n))
    let j := fun n => Nat.pair n (k n)
    rw [powers]
    refine le_trans ?_ (restrictProd (fun n => aleph.{0} n)
      (fun n => (aleph0_pos.trans_le (aleph0_le_aleph _)).ne') j
      (fun _ _ e => (Nat.pair_eq_pair.mp e).1))
    exact prod_le_prod _ _ fun n => (hk n).le.trans
      (aleph_le_aleph.mpr (Nat.cast_le.mpr (Nat.right_le_pair _ _)))
  exact ⟨le_antisymm (hl.trans hm) hu, le_antisymm (hu.trans hl) hm⟩

lemma smallPower (h : IsStrongLimit alephOmega) {c : Cardinal.{1}}
    (hc : c < lift.{1} alephOmega) : c ^ ℵ₀ ≤ lift.{1} alephOmega := by
  obtain ⟨b, hb, rfl⟩ := lt_lift_iff.mp hc
  rw [← lift_aleph0.{1,0}, ← lift_power, lift_le]
  obtain ⟨n, hn⟩ := cofinal hb
  have hi := aleph0_le_aleph.{0} n
  apply (power_le_power_right (hn.le.trans (cantor _).le)).trans
  rw [← power_mul, mul_eq_left hi hi aleph0_ne_zero]
  exact (h.isStrongPrelimit (below n)).le

end OMA.Aux_mo_381883

open Cardinal OMA.S_mo_381883 OMA.Aux_mo_381883

theorem OMA.solution : type_of% @OMA.S_mo_381883.main := by
  refine ⟨⟨?_, ?_⟩, ⟨lt_cof_ord_power infΩ (by norm_num), ?_⟩,
    ⟨powers, reduction⟩, ?_, ?_⟩
  · rw [alephOmega, ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0,
      Ordinal.cof_omega0]
  · constructor
    · exact fun h n => h.isStrongPrelimit (below n)
    · intro h
      refine ⟨(aleph0_pos.trans_le infΩ).ne', ?_⟩
      intro c hc
      obtain ⟨n, hn⟩ := cofinal hc
      exact (power_le_power_left (by norm_num) hn.le).trans_lt (h n)
  · rw [← succ_aleph]
    exact Order.succ_le_of_lt (cantor alephOmega)
  · intro h C hs hc
    let X := Set.Iio alephOmega.ord
    let F : (Σ s : C, ℕ → s.val) → (ℕ → X) := fun p n => (p.2 n).val
    have sur : Function.Surjective F := by
      intro f
      obtain ⟨s, hmem, hsub⟩ := hc f
      exact ⟨⟨⟨s, hmem⟩, fun n => ⟨f n, hsub ⟨n, rfl⟩⟩⟩, rfl⟩
    have bound := mk_le_of_surjective sur
    change #(ℕ → Set.Iio alephOmega.ord) ≤ _ at bound
    rw [mk_arrow, mk_Iio_ordinal, card_ord, mk_nat, lift_aleph0, lift_id'.{0,1}, mk_sigma] at bound
    rw [(reduction h).1, lift_power, lift_aleph0]
    apply bound.trans
    apply (sum_le_sum _ (fun _ : C => lift.{1} alephOmega) ?_).trans
    · rw [sum_const']
      exact mul_le_of_le ((aleph0_le_lift.mpr infΩ).trans (le_max_right _ _))
        (le_max_left _ _) (le_max_right _ _)
    · intro s
      rw [mk_arrow, mk_nat, lift_aleph0, lift_id'.{0,1}]
      exact smallPower h (hs s.val s.property)
  · intro P inst κ hk hp ha
    have hb : #{A : Set P // IsForcingAntichain A} ≤ 2 ^ alephOmega := by
      apply (mk_subtype_le_of_subset (fun {A} hA => (ha A hA).trans hk)).trans
      apply (mk_bounded_set_le P alephOmega).trans
      apply (power_le_power_right (max_le hp (infΩ.trans (cantor _).le))).trans
      rw [← power_mul, mul_eq_self infΩ]
    unfold NiceName
    rw [mk_arrow, mk_Iio_ordinal, card_ord, lift_id'.{0,1}]
    apply (power_le_power_right (lift_le.mpr hb)).trans
    rw [← lift_power, ← power_mul, mul_eq_self infΩ]
