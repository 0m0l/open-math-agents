import OMAStatements.S_mo_195801

namespace OMA.P_mo_195801

open OMA.S_mo_195801
open scoped WithZero

variable {K : Type*} [Field K] {v : Valuation K ℤᵐ⁰}

lemma le_centerLocalRing (A : Subring K) : A ≤ centerLocalRing v A := by
  intro x hx
  exact ⟨x, hx, 1, A.one_mem, map_one v, by simp⟩

lemma centerLocalRing_le_valuation {A : Subring K}
    (hA : A ≤ v.valuationSubring.toSubring) :
    centerLocalRing v A ≤ v.valuationSubring.toSubring := by
  intro x hx
  change ∃ a ∈ A, ∃ b ∈ A, v b = 1 ∧ x = a / b at hx
  obtain ⟨a, ha, b, _, hb, rfl⟩ := hx
  change v (a / b) ≤ 1
  rw [v.map_div, hb, div_one]
  exact hA ha

lemma inv_mem_centerLocalRing {A : Subring K} {x : K}
    (hx : x ∈ centerLocalRing v A) (hvx : v x = 1) :
    x⁻¹ ∈ centerLocalRing v A := by
  change ∃ a ∈ A, ∃ b ∈ A, v b = 1 ∧ x = a / b at hx
  obtain ⟨a, ha, b, hb, hvb, rfl⟩ := hx
  rw [v.map_div, hvb, div_one] at hvx
  exact ⟨b, hb, a, ha, hvx, inv_div a b⟩

lemma centerLocalRing_le {A D : Subring K} (hAD : A ≤ D)
    (hD : ∀ x ∈ D, v x = 1 → x⁻¹ ∈ D) : centerLocalRing v A ≤ D := by
  intro x hx
  change ∃ a ∈ A, ∃ b ∈ A, v b = 1 ∧ x = a / b at hx
  obtain ⟨a, ha, b, hb, hvb, rfl⟩ := hx
  rw [div_eq_mul_inv]
  exact D.mul_mem (hAD ha) (hD b (hAD hb) hvb)

structure Centered (v : Valuation K ℤᵐ⁰) (A : Subring K) : Prop where
  le_valuation : A ≤ v.valuationSubring.toSubring
  inv_mem : ∀ x ∈ A, v x = 1 → x⁻¹ ∈ A

lemma centered_centerLocalRing {A : Subring K}
    (hA : A ≤ v.valuationSubring.toSubring) : Centered v (centerLocalRing v A) :=
  ⟨centerLocalRing_le_valuation hA, fun _ hx hvx => inv_mem_centerLocalRing hx hvx⟩

lemma le_blowupChart (A : Subring K) (t : K) : A ≤ blowupChart v A t :=
  fun _ ha => Subring.subset_closure (Or.inl ha)

lemma chart_div_mem {A : Subring K} {a t : K} (ha : a ∈ A) (hva : v a < 1) :
    a / t ∈ blowupChart v A t :=
  Subring.subset_closure (Or.inr ⟨a, ha, hva, rfl⟩)

lemma blowupStep_le {A D : Subring K} (h : BlowupStep v A D) : A ≤ D := by
  obtain ⟨t, _, _, _, _, rfl⟩ := h
  exact (le_blowupChart A t).trans (le_centerLocalRing (blowupChart v A t))

lemma centered_step {A D : Subring K} (hA : Centered v A) (h : BlowupStep v A D) :
    Centered v D := by
  obtain ⟨t, _, ht0, _, htmax, rfl⟩ := h
  apply centered_centerLocalRing
  apply Subring.closure_le.mpr
  rintro z (hz | ⟨a, ha, hva, rfl⟩)
  · exact hA.le_valuation hz
  · change v (a / t) ≤ 1
    rw [v.map_div]
    exact (div_le_one₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr ht0))).mpr (htmax a ha hva)

lemma exists_chartDenominator {A : Subring K} {b : K}
    (hb : b ∈ A) (hb0 : b ≠ 0) (hvb : v b < 1) :
    ∃ t ∈ A, t ≠ 0 ∧ v t < 1 ∧ ∀ a ∈ A, v a < 1 → v a ≤ v t := by
  let P : ℤ → Prop := fun n => ∃ a ∈ A, a ≠ 0 ∧ v a < 1 ∧ WithZero.log (v a) = n
  have hbdd : ∃ m : ℤ, ∀ n : ℤ, P n → n ≤ m := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, _, ha0, hva, rfl⟩
    exact (WithZero.log_le_iff_le_exp (v.ne_zero_iff.mpr ha0)).mpr (by simpa using hva.le)
  obtain ⟨m, ⟨t, ht, ht0, hvt, rfl⟩, hmax⟩ :=
    Int.exists_greatest_of_bdd hbdd ⟨_, b, hb, hb0, hvb, rfl⟩
  refine ⟨t, ht, ht0, hvt, fun a ha hva => ?_⟩
  by_cases ha0 : a = 0
  · simp [ha0]
  exact (WithZero.log_le_log (v.ne_zero_iff.mpr ha0) (v.ne_zero_iff.mpr ht0)).mp
    (hmax _ ⟨a, ha, ha0, hva, rfl⟩)

noncomputable def denominatorOrder (v : Valuation K ℤᵐ⁰) (b : K) : ℕ :=
  (-WithZero.log (v b)).toNat

lemma order_decreases {b c : K} (hb0 : b ≠ 0) (hbc : v b < v c) (hvc : v c ≤ 1) :
    denominatorOrder v c < denominatorOrder v b := by
  have hnc : v c ≠ 0 := (lt_of_le_of_lt zero_le hbc).ne'
  have hlog := (WithZero.log_lt_log (v.ne_zero_iff.mpr hb0) hnc).mpr hbc
  have hlogc : WithZero.log (v c) ≤ 0 :=
    (WithZero.log_le_iff_le_exp hnc).mpr (by simpa using hvc)
  unfold denominatorOrder
  omega

open Relation in
lemma capture_fraction (A : Subring K) (hA : Centered v A) {a b : K}
    (ha : a ∈ A) (hb : b ∈ A) (hb0 : b ≠ 0) (hx : v (a / b) ≤ 1) :
    ∃ D, ReflTransGen (BlowupStep v) A D ∧ A ≤ D ∧ Centered v D ∧ a / b ∈ D := by
  suffices reach : ∀ n : ℕ, ∀ (A : Subring K), Centered v A →
      ∀ a b : K, a ∈ A → b ∈ A → b ≠ 0 → v (a / b) ≤ 1 →
      denominatorOrder v b = n →
      ∃ D, ReflTransGen (BlowupStep v) A D ∧ A ≤ D ∧ Centered v D ∧ a / b ∈ D from
    reach _ A hA a b ha hb hb0 hx rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A hA a b ha hb hb0 hx hn
    by_cases hvb : v b = 1
    · exact ⟨A, .refl, le_rfl, hA,
        by rw [div_eq_mul_inv]; exact A.mul_mem ha (hA.inv_mem b hb hvb)⟩
    have vb_lt : v b < 1 := lt_of_le_of_ne (hA.le_valuation hb) hvb
    have va_lt : v a < 1 :=
      ((div_le_one₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hb0))).mp (by simpa only [v.map_div] using hx)).trans_lt vb_lt
    obtain ⟨t, ht, ht0, hvt, htmax⟩ := exists_chartDenominator hb hb0 vb_lt
    let D := centerLocalRing v (blowupChart v A t)
    have hstep : BlowupStep v A D := ⟨t, ht, ht0, hvt, htmax, rfl⟩
    have hD := centered_step hA hstep
    have ha' : a / t ∈ D := le_centerLocalRing _ (chart_div_mem ha va_lt)
    have hb' : b / t ∈ D := le_centerLocalRing _ (chart_div_mem hb vb_lt)
    have hb_lt : v b < v (b / t) := by
      rw [v.map_div, lt_div_iff₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr ht0))]
      simpa using mul_lt_mul_of_pos_left hvt (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hb0))
    have horder : denominatorOrder v (b / t) < n :=
      hn ▸ order_decreases hb0 hb_lt (hD.le_valuation hb')
    have hratio : (a / t) / (b / t) = a / b := div_div_div_cancel_right₀ ht0 a b
    obtain ⟨L, hpath, hDL, hL, hmem⟩ :=
      ih _ horder D hD (a / t) (b / t) ha' hb' (div_ne_zero hb0 ht0) (hratio ▸ hx) rfl
    exact ⟨L, (ReflTransGen.single hstep).trans hpath, (blowupStep_le hstep).trans hDL,
      hL, hratio ▸ hmem⟩

open Relation in
lemma capture_finset (s : Finset K) (A C : Subring K) (hA : Centered v A)
    (hCA : C ≤ A)
    (hfrac : ∀ x : K, ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ x = a / b)
    (hs : ∀ x ∈ s, v x ≤ 1) :
    ∃ D, ReflTransGen (BlowupStep v) A D ∧ A ≤ D ∧ Centered v D ∧ ∀ x ∈ s, x ∈ D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨A, .refl, le_rfl, hA, by simp⟩
  | @insert x s hxs ih =>
    obtain ⟨L, hpath, hAL, hL, hmem⟩ := ih (fun z hz => hs z (Finset.mem_insert_of_mem hz))
    have hx := hs x (Finset.mem_insert_self _ _)
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
    obtain ⟨D, hpath', hLD, hD, hmem'⟩ :=
      capture_fraction L hL (hAL (hCA ha)) (hAL (hCA hb)) hb0 hx
    refine ⟨D, hpath.trans hpath', hAL.trans hLD, hD, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hmem'
    · exact hLD (hmem z hz)

end OMA.P_mo_195801

open OMA.S_mo_195801 OMA.P_mo_195801 in
theorem OMA.solution : type_of% @OMA.S_mo_195801.main := by
  classical
  intro k K _ _ _ C B hC hB _ _ v hv hcenter hdivisor
  have hBv : B.toSubring ≤ v.valuationSubring.toSubring :=
    hdivisor ▸ le_centerLocalRing B.toSubring
  obtain ⟨s, hs⟩ := hB
  have hgen : (↑s : Set K) ⊆ B := hs ▸ Algebra.subset_adjoin
  have hfrac : ∀ x : K, ∃ a ∈ C.toSubring, ∃ b ∈ C.toSubring, b ≠ 0 ∧ x = a / b := by
    intro x
    obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective C x
    exact ⟨a, a.property, b, b.property,
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb, h.symm⟩
  obtain ⟨D, hpath, hstart, hD, hmem⟩ := capture_finset s (centerLocalRing v C.toSubring)
    C.toSubring (centered_centerLocalRing hcenter) (le_centerLocalRing C.toSubring) hfrac
    (fun x hx => hBv (hgen hx))
  let Dalg : Subalgebra k K :=
    { D.toSubsemiring with
      algebraMap_mem' := fun r => hstart (le_centerLocalRing C.toSubring (C.algebraMap_mem r)) }
  have hBD : B ≤ Dalg := by
    rw [← hs]
    exact Algebra.adjoin_le (fun x hx => hmem x hx)
  have hsame : D = centerLocalRing v B.toSubring := le_antisymm
    (hdivisor.symm ▸ hD.le_valuation) (centerLocalRing_le hBD hD.inv_mem)
  refine ⟨hsame ▸ hpath, ?_⟩
  obtain ⟨t, ht⟩ := hv (WithZero.exp (-1 : ℤ))
  have ht_lt : v t < 1 := calc
    v t = WithZero.exp (-1 : ℤ) := ht
    _ < WithZero.exp (0 : ℤ) := WithZero.exp_lt_exp.mpr (by norm_num)
    _ = 1 := WithZero.exp_zero
  letI : v.IsNontrivial := ⟨⟨t, by rw [ht]; exact WithZero.exp_ne_zero, ht_lt.ne⟩⟩
  rw [hdivisor]
  exact IsDiscreteValuationRing.ringKrullDim_eq_one v.valuationSubring
