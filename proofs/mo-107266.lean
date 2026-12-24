import OMAStatements.S_mo_107266
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_107266

theorem prefix_eq (a : ℕ → Fin 2) (n : ℕ) :
    ((binaryPrefix a n : ℚ) : ℝ) = ∑ i ∈ Finset.range n, Real.ofDigitsTerm a i := by
  unfold binaryPrefix Real.ofDigitsTerm
  push_cast
  rfl

theorem lt_iff_exists (a : ℕ → Fin 2) (q : ℚ) :
    (∃ n, q < binaryPrefix a n) ↔ (q : ℝ) < Real.ofDigits a := by
  constructor
  · rintro ⟨n, hn⟩
    have h1 : ((q : ℚ) : ℝ) < ((binaryPrefix a n : ℚ) : ℝ) := by exact_mod_cast hn
    rw [prefix_eq] at h1
    refine lt_of_lt_of_le h1 ?_
    exact Summable.sum_le_tsum _ (fun i _ => Real.ofDigitsTerm_nonneg) Real.summable_ofDigitsTerm
  · intro h
    have ht := (Real.summable_ofDigitsTerm (digits := a)).hasSum.tendsto_sum_nat
    obtain ⟨n, hn⟩ := (ht.eventually (lt_mem_nhds h)).exists
    refine ⟨n, ?_⟩
    have : ((q : ℚ) : ℝ) < ((binaryPrefix a n : ℚ) : ℝ) := by rw [prefix_eq]; exact hn
    exact_mod_cast this

theorem rel_iff (a b : ℕ → Fin 2) :
    binarySetoid a b ↔ Real.ofDigits a = Real.ofDigits b := by
  change (∀ q : ℚ, (∃ n, q < binaryPrefix a n) ↔ (∃ n, q < binaryPrefix b n)) ↔ _
  simp only [lt_iff_exists]
  constructor
  · intro h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hl
      exact absurd ((h q).2 hq2) (not_lt.mpr hq1.le)
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hl
      exact absurd ((h q).1 hq2) (not_lt.mpr hq1.le)
  · intro h q; rw [h]

noncomputable def valI : BinaryInterval → unitInterval :=
  Quotient.lift (fun a => (⟨Real.ofDigits a, Real.ofDigits_nonneg a, Real.ofDigits_le_one a⟩ :
    unitInterval)) (fun a b h => Subtype.ext ((rel_iff a b).1 h))

theorem valI_cont : Continuous valI :=
  Continuous.quotient_lift (Continuous.subtype_mk Real.continuous_ofDigits _) _

theorem valI_bij : Function.Bijective valI := by
  constructor
  · intro x y hxy
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    apply Quotient.sound
    exact (rel_iff _ _).2 (congrArg Subtype.val hxy)
  · intro y
    obtain ⟨a, -, ha⟩ := Real.ofDigits_SurjOn (b := 2) (by norm_num) y.2
    exact ⟨Quotient.mk _ a, Subtype.ext ha⟩

noncomputable def valE : BinaryInterval ≃ₜ unitInterval :=
  valI_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective valI valI_bij)

theorem valE_left : valE leftEndpoint = 0 := by
  apply Subtype.ext
  change Real.ofDigits (fun _ : ℕ => (0 : Fin 2)) = 0
  simp [Real.ofDigits, Real.ofDigitsTerm]

theorem valE_right : valE rightEndpoint = 1 := by
  apply Subtype.ext
  change Real.ofDigits (fun _ : ℕ => (1 : Fin 2)) = 1
  exact Real.ofDigits_const_last_eq_one 1

theorem aux107266 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X, Y)) :
      f.Homotopic g ↔
        ∃ h : C(BinaryInterval × X, Y),
          (∀ x, h (leftEndpoint, x) = f x) ∧
          (∀ x, h (rightEndpoint, x) = g x) := by
  constructor
  · rintro ⟨F⟩
    refine ⟨F.toContinuousMap.comp ((ContinuousMap.mk valE valE.continuous).prodMap
      (ContinuousMap.id X)), fun x => ?_, fun x => ?_⟩
    · change F (valE leftEndpoint, x) = f x
      rw [valE_left]; exact F.apply_zero x
    · change F (valE rightEndpoint, x) = g x
      rw [valE_right]; exact F.apply_one x
  · rintro ⟨h, h0, h1⟩
    refine ⟨{ toContinuousMap := h.comp ((ContinuousMap.mk valE.symm valE.symm.continuous).prodMap
      (ContinuousMap.id X)), map_zero_left := fun x => ?_, map_one_left := fun x => ?_ }⟩
    · change h (valE.symm 0, x) = f x
      rw [← valE_left, Homeomorph.symm_apply_apply]; exact h0 x
    · change h (valE.symm 1, x) = g x
      rw [← valE_right, Homeomorph.symm_apply_apply]; exact h1 x

theorem OMA.solution : type_of% @OMA.S_mo_107266.main := by
  intro X Y _ _ f g
  exact aux107266 f g
