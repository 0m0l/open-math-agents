import OMAStatements.S_mo_286718

open OMA.S_mo_286718 MeasureTheory

private lemma pair_error (a b : ℝ) : |a| + |b| = max |a+b| |a-b| := by
  refine le_antisymm ?_ (max_le (abs_add_le a b) ?_)
  · rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · simpa [abs_of_nonneg ha, abs_of_nonneg hb] using
        (le_abs_self (a+b)).trans (le_max_left |a+b| |a-b|)
    · simpa [abs_of_nonneg ha, abs_of_nonpos hb, sub_eq_add_neg] using
        (le_abs_self (a-b)).trans (le_max_right |a+b| |a-b|)
    · rw [abs_of_nonpos ha, abs_of_nonneg hb]
      rw [show -a+b = -(a-b) by ring]
      exact (neg_le_abs (a-b)).trans (le_max_right _ _)
    · rw [abs_of_nonpos ha, abs_of_nonpos hb]
      rw [show -a + -b = -(a+b) by ring]
      exact (neg_le_abs (a+b)).trans (le_max_left _ _)
  · simpa [sub_eq_add_neg] using abs_add_le a (-b)

private lemma dev_add {X : Type*} [MeasurableSpace X] {m : ℕ} {μ : Measure X}
    (x : Fin m → X) {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    deviation μ x (f+g) = deviation μ x f + deviation μ x g := by
  simp only [deviation, Pi.add_apply, integral_add hf hg, Finset.sum_add_distrib, add_div]
  ring

private lemma dev_sub {X : Type*} [MeasurableSpace X] {m : ℕ} {μ : Measure X}
    (x : Fin m → X) {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    deviation μ x (f-g) = deviation μ x f - deviation μ x g := by
  simp only [deviation, Pi.sub_apply, integral_sub hf hg, Finset.sum_sub_distrib, sub_div]
  ring

private lemma count_or {X : Type*} {m : ℕ} (H : Set (X → Bool)) (x : Fin m → X) :
    (traces (orClosure H) x).card ≤ (traces H x).card^2 := by
  classical
  rw [pow_two]
  refine (Finset.card_le_card ?_).trans (Finset.card_image₂_le (· ∪ ·) (traces H x) (traces H x))
  intro t ht
  obtain ⟨_, ⟨f,hf,g,hg,rfl⟩, rfl⟩ : ∃ h ∈ orClosure H, trace x h = t := by simpa [traces] using ht
  have member (h) (hh : h ∈ H) : trace x h ∈ traces H x := by
    simp only [traces, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨h,hh,rfl⟩
  exact Finset.mem_image₂.mpr ⟨trace x f, member f hf, trace x g, member g hg, by ext i; simp [trace]⟩

theorem OMA.solution : type_of% @OMA.S_mo_286718.main := by
  constructor
  · intro X _ μ _ m x H ε hm hscalar hor h hh k hk
    let f₁ (y : X) := (normalized (h y) (k y)).1
    let f₂ (y : X) := (normalized (h y) (k y)).2
    have integrable (f : Bool × Bool → ℝ) (bound : ∀ p, |f p| ≤ 1) :
        Integrable (fun y => f (h y,k y)) μ :=
      Integrable.of_bound ((measurable_of_countable f).comp
        ((hm h hh).prodMk (hm k hk))).aestronglyMeasurable 1
        (ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using bound (h y,k y))
    have hf := integrable (fun p => (normalized p.1 p.2).1)
      (by rintro ⟨a,b⟩; cases a <;> cases b <;> norm_num [normalized,bit])
    have hg := integrable (fun p => (normalized p.1 p.2).2)
      (by rintro ⟨a,b⟩; cases a <;> cases b <;> norm_num [normalized,bit])
    have hi := integrable (fun p => bit p.1) (by rintro ⟨a,b⟩; cases a <;> norm_num [bit])
    have hj := integrable (fun p => bit p.2) (by rintro ⟨a,b⟩; cases b <;> norm_num [bit])
    have forms (a b : Bool) :
        (normalized a b).1 + (normalized a b).2 = bit (a || b) ∧
        (normalized a b).1 - (normalized a b).2 = bit a - bit b := by
      cases a <;> cases b <;> norm_num [normalized,bit]
    have plus : f₁+f₂ = fun y => bit (h y || k y) := funext fun y => (forms _ _).1
    have minus : f₁-f₂ = (fun y => bit (h y)) - (fun y => bit (k y)) :=
      funext fun y => (forms _ _).2
    change |deviation μ x f₁| + |deviation μ x f₂| < ε
    rw [pair_error, max_lt_iff]
    constructor
    · rw [← dev_add x hf hg, plus]
      exact hor _ ⟨h,hh,k,hk,rfl⟩
    · rw [← dev_sub x hf hg, minus, dev_sub x hi hj]
      have := abs_add_le (deviation μ x fun y => bit (h y)) (-(deviation μ x fun y => bit (k y)))
      rw [← sub_eq_add_neg, abs_neg] at this
      exact this.trans_lt (by linarith [hscalar h hh,hscalar k hk])
  · intro X m H x d hd
    have hs := (Finset.card_le_card_shatterer (traces H x)).trans Finset.card_shatterer_le_sum_vcDim
    rw [Fintype.card_fin] at hs
    exact (count_or H x).trans (Nat.pow_le_pow_left
      (hs.trans (Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hd))) _)
