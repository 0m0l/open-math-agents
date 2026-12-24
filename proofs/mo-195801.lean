import OMAStatements.S_mo_195801

namespace OMA.S_mo_195801.Proof

open scoped WithZero

variable {K : Type*} [Field K] (v : Valuation K ℤᵐ⁰)

private lemma le_center (A : Subring K) : A ≤ centerLocalRing v A := by
  intro a ha
  exact ⟨a, ha, 1, A.one_mem, map_one v, (div_one a).symm⟩

private lemma center_le {A : Subring K} (h : A ≤ v.valuationSubring.toSubring) :
    centerLocalRing v A ≤ v.valuationSubring.toSubring := by
  rintro x ⟨a, ha, b, _, hb, rfl⟩
  change v (a / b) ≤ 1
  rw [map_div₀, hb, div_one]
  exact h ha

private lemma center_le_center {A D : Subring K} (h : A ≤ centerLocalRing v D) :
    centerLocalRing v A ≤ centerLocalRing v D := by
  rintro x ⟨a, ha, b, hb, hvb, rfl⟩
  obtain ⟨c, hc, d, hd, hvd, rfl⟩ := h ha
  obtain ⟨e, he, f, hf, hvf, rfl⟩ := h hb
  rw [map_div₀, hvf, div_one] at hvb
  refine ⟨c * f, D.mul_mem hc hf, d * e, D.mul_mem hd he, by rw [map_mul, hvd, hvb, mul_one], ?_⟩
  rw [div_eq_mul_inv (c / d), inv_div, div_mul_div_comm]

private lemma exists_max_val (P : K → Prop) (hP : ∀ a, P a → v a ≤ 1)
    (hex : ∃ a, P a ∧ a ≠ 0) :
    ∃ t, P t ∧ t ≠ 0 ∧ ∀ a, P a → v a ≤ v t := by
  let Q : ℤ → Prop := fun n => ∃ a, P a ∧ a ≠ 0 ∧ WithZero.log (v a) = n
  have hb : ∃ b : ℤ, ∀ n, Q n → n ≤ b := by
    refine ⟨WithZero.log (1 : ℤᵐ⁰), ?_⟩
    rintro n ⟨a, ha, ha0, rfl⟩
    exact (WithZero.log_le_log ((Valuation.ne_zero_iff v).mpr ha0) one_ne_zero).mpr (hP a ha)
  obtain ⟨a, ha, ha0⟩ := hex
  have hq : ∃ n, Q n := ⟨_, a, ha, ha0, rfl⟩
  obtain ⟨_, ⟨t, ht, ht0, rfl⟩, hmax⟩ := Int.exists_greatest_of_bdd hb hq
  refine ⟨t, ht, ht0, ?_⟩
  intro b h
  by_cases h0 : b = 0
  · simp [h0]
  exact (WithZero.log_le_log ((Valuation.ne_zero_iff v).mpr h0)
    ((Valuation.ne_zero_iff v).mpr ht0)).mp (hmax _ ⟨b, h, h0, rfl⟩)

private lemma reach_finset (C : Subring K) (hC : C ≤ v.valuationSubring.toSubring)
    (S : Finset K) (hS : ∀ x ∈ S, v x ≤ 1)
    (hden : ∃ b ∈ C, b ≠ 0 ∧ ∀ x ∈ S, b * x ∈ C) :
    ∃ D : Subring K, D ≤ v.valuationSubring.toSubring ∧ C ≤ D ∧
      Relation.ReflTransGen (BlowupStep v) (centerLocalRing v C) (centerLocalRing v D) ∧
      ∀ x ∈ S, x ∈ centerLocalRing v D := by
  let P : K → Prop := fun b => ∃ D : Subring K, D ≤ v.valuationSubring.toSubring ∧ C ≤ D ∧
    Relation.ReflTransGen (BlowupStep v) (centerLocalRing v C) (centerLocalRing v D) ∧
    b ∈ D ∧ ∀ x ∈ S, b * x ∈ D
  have hP : ∀ b, P b → v b ≤ 1 := by
    rintro b ⟨D, hD, _, _, hb, _⟩
    exact hD hb
  have hex : ∃ b, P b ∧ b ≠ 0 := by
    obtain ⟨b, hb, hb0, hs⟩ := hden
    exact ⟨b, ⟨C, hC, le_rfl, .refl, hb, hs⟩, hb0⟩
  obtain ⟨b, ⟨D, hD, hCD, hpath, hb, hmul⟩, hb0, hmax⟩ := exists_max_val v P hP hex
  have hvb : v b = 1 := by
    by_contra hne
    have hlt : v b < 1 := lt_of_le_of_ne (hD hb) hne
    let A := centerLocalRing v D
    have hDA : D ≤ A := le_center v D
    have hA : A ≤ v.valuationSubring.toSubring := center_le v hD
    obtain ⟨t, ⟨ht, hvt⟩, ht0, htmax⟩ :=
      exists_max_val v (fun a => a ∈ A ∧ v a < 1) (fun _ h => h.2.le)
        ⟨b, ⟨hDA hb, hlt⟩, hb0⟩
    have htpos : 0 < v t := WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr ht0)
    let E := blowupChart v A t
    have hAE : A ≤ E := fun _ ha => Subring.subset_closure (Or.inl ha)
    have hE : E ≤ v.valuationSubring.toSubring := by
      apply Subring.closure_le.mpr
      rintro z (hz | ⟨a, ha, hva, rfl⟩)
      · exact hA hz
      · change v (a / t) ≤ 1
        rw [map_div₀, div_le_one₀ htpos]
        exact htmax a ⟨ha, hva⟩
    have hstep : BlowupStep v A (centerLocalRing v E) :=
      ⟨t, ht, ht0, hvt, fun a ha hva => htmax a ⟨ha, hva⟩, rfl⟩
    have hnew : P (b / t) := by
      refine ⟨E, hE, hCD.trans (hDA.trans hAE), hpath.tail hstep,
        Subring.subset_closure (Or.inr ⟨b, hDA hb, hlt, rfl⟩), ?_⟩
      intro x hx
      refine Subring.subset_closure (Or.inr ⟨b * x, hDA (hmul x hx), ?_, div_mul_eq_mul_div b t x⟩)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hS x hx)) hlt
    have hbpos : 0 < v b := WithZero.pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff v).mpr hb0)
    apply (hmax _ hnew).not_gt
    rw [map_div₀]
    exact (lt_div_iff₀ htpos).mpr (mul_lt_of_lt_one_right hbpos hvt)
  refine ⟨D, hD, hCD, hpath, ?_⟩
  intro x hx
  exact ⟨b * x, hmul x hx, b, hb, hvb, (mul_div_cancel_left₀ x hb0).symm⟩

private lemma dimension (hv : Function.Surjective v) :
    ringKrullDim v.valuationSubring.toSubring = 1 := by
  have htop : MonoidWithZeroHom.valueGroup (.ofClass v) = ⊤ := by
    apply top_unique
    intro x _
    exact MonoidWithZeroHom.mem_valueGroup _ (hv (x : ℤᵐ⁰))
  haveI : Nontrivial (MonoidWithZeroHom.valueGroup (.ofClass v)) := by
    rw [htop]
    infer_instance
  exact IsDiscreteValuationRing.ringKrullDim_eq_one v.valuationSubring

end OMA.S_mo_195801.Proof

open OMA.S_mo_195801 OMA.S_mo_195801.Proof

theorem OMA.solution : type_of% @OMA.S_mo_195801.main := by
  intro k K _ _ _ C B _ hB _ _ v hv hcenter hdivisor
  refine ⟨?_, by rw [hdivisor]; exact dimension v hv⟩
  obtain ⟨S, hS⟩ := hB
  have hval : ∀ x ∈ S, v x ≤ 1 := by
    intro x hx
    have hxB : x ∈ B := hS ▸ Algebra.subset_adjoin (show x ∈ (S : Set K) from hx)
    have h := le_center v B.toSubring hxB
    rw [hdivisor] at h
    exact h
  have hden : ∃ b ∈ C.toSubring, b ≠ 0 ∧ ∀ x ∈ S, b * x ∈ C.toSubring := by
    obtain ⟨⟨b, hb⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors C) S
    refine ⟨b, b.2, fun he => mem_nonZeroDivisors_iff_ne_zero.mp hb (Subtype.ext he), ?_⟩
    intro x hx
    obtain ⟨a, ha⟩ := h x hx
    change (a : K) = (b : K) * x at ha
    rw [← ha]
    exact a.2
  obtain ⟨D, hD, hCD, hpath, hSD⟩ := reach_finset v C.toSubring hcenter S hval hden
  have hBD : B.toSubring ≤ centerLocalRing v D := by
    intro x hx
    change x ∈ B at hx
    rw [← hS] at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact hSD x hx
    | algebraMap r => exact le_center v D (hCD (C.algebraMap_mem r))
    | add _ _ _ _ h₁ h₂ => exact (centerLocalRing v D).add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact (centerLocalRing v D).mul_mem h₁ h₂
  have heq : centerLocalRing v B.toSubring = centerLocalRing v D := by
    apply le_antisymm (center_le_center v hBD)
    rw [hdivisor]
    exact center_le v hD
  rwa [heq]
