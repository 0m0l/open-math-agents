import OMAStatements.S_mo_137513

open OMA.S_mo_137513
open Set BigOperators

namespace OMA.P_mo_137513
variable {X : Type} {R : Setoid X}

lemma kstar (f : Arrow R → ℂ) (x y : X) :
    kernel (involution f) x y = star (kernel f y x) := by
  classical
  by_cases h : R.r x y
  · simp [kernel, h, R.symm h, involution]
  · have h' : ¬ R.r y x := fun hr => h (R.symm hr)
    simp [kernel, h, h']

lemma unique_rep (f : Arrow R → ℂ)
    (hf : ∀ y, (Function.support (fun x => kernel f x y)).Finite) :
    ∃! A, Represents f A := by
  classical
  let col (y : X) := Finsupp.ofSupportFinite (fun x => kernel f x y) (hf y)
  let A := Finsupp.linearCombination ℂ col
  have hA : Represents f A := by
    intro x y
    simp [A, col, Finsupp.linearCombination_single, Finsupp.ofSupportFinite_coe]
  refine ⟨A, hA, fun B hB => ?_⟩
  apply Finsupp.lhom_ext
  intro y c
  have e : Finsupp.single y c = c • Finsupp.single y (1 : ℂ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, map_smul]
  congr 1
  ext x
  exact (hB x y).trans (hA x y).symm

lemma rep_apply {f : Arrow R → ℂ} {A : Module.End ℂ (X →₀ ℂ)}
    (hA : Represents f A) (v : X →₀ ℂ) (x : X) :
    A v x = ∑ y ∈ v.support, kernel f x y * v y := by
  classical
  let col (y : X) := A (Finsupp.single y 1)
  have h : A = Finsupp.linearCombination ℂ col := by
    apply Finsupp.lhom_ext
    intro y c
    have e : Finsupp.single y c = c • Finsupp.single y (1 : ℂ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, Finsupp.linearCombination_single, one_smul]
  rw [h, Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum]
  simp only [Finsupp.smul_apply, smul_eq_mul, col, hA]
  apply Finset.sum_congr rfl
  intro y hy
  rw [hA x y]
  ring

lemma bounded_rep (f : Arrow R → ℂ) (N : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hb : ∀ x y, ‖kernel f x y‖ ≤ M)
    (hr : ∀ (x : X) (s : Finset X), (s.filter fun y => kernel f x y ≠ 0).card ≤ N)
    (hc : ∀ (y : X) (s : Finset X), (s.filter fun x => kernel f x y ≠ 0).card ≤ N)
    {A : Module.End ℂ (X →₀ ℂ)} (hA : Represents f A) (v : X →₀ ℂ) :
    energy (A v) ≤ ((N : ℝ) * M)^2 * energy v := by
  classical
  let a := (A v).support
  let b := v.support
  have row (x : X) : ‖A v x‖^2 ≤ (N : ℝ) * M^2 *
      ∑ y ∈ b.filter (fun y => kernel f x y ≠ 0), ‖v y‖^2 := by
    let s := b.filter (fun y => kernel f x y ≠ 0)
    have he : A v x = ∑ y ∈ s, kernel f x y * v y := by
      rw [rep_apply hA, show s = b.filter _ from rfl, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro y hy
      by_cases h : kernel f x y = 0 <;> simp [h]
    have hn : ‖A v x‖ ≤ ∑ y ∈ s, ‖kernel f x y‖ * ‖v y‖ := by
      rw [he]
      simpa only [norm_mul] using norm_sum_le s (fun y => kernel f x y * v y)
    calc
      _ ≤ (∑ y ∈ s, ‖kernel f x y‖ * ‖v y‖)^2 := by gcongr
      _ ≤ (∑ y ∈ s, ‖kernel f x y‖^2) * ∑ y ∈ s, ‖v y‖^2 :=
        Finset.sum_mul_sq_le_sq_mul_sq s _ _
      _ ≤ (N : ℝ) * M^2 * ∑ y ∈ s, ‖v y‖^2 := by
        gcongr
        calc
          _ ≤ ∑ _y ∈ s, M^2 := Finset.sum_le_sum (fun y _ => by gcongr; exact hb x y)
          _ = (s.card : ℝ) * M^2 := by simp
          _ ≤ _ := by gcongr; exact_mod_cast hr x b
  have count (y : X) : (∑ x ∈ a, if kernel f x y ≠ 0 then ‖v y‖^2 else 0)
      ≤ (N : ℝ) * ‖v y‖^2 := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul]
    gcongr
    exact_mod_cast hc y a
  change (∑ x ∈ a, ‖A v x‖^2) ≤ _ * ∑ y ∈ b, ‖v y‖^2
  calc
    _ ≤ ∑ x ∈ a, (N : ℝ) * M^2 *
        ∑ y ∈ b.filter (fun y => kernel f x y ≠ 0), ‖v y‖^2 :=
      Finset.sum_le_sum fun x _ => row x
    _ = (N : ℝ) * M^2 * ∑ y ∈ b, ∑ x ∈ a,
        if kernel f x y ≠ 0 then ‖v y‖^2 else 0 := by
      simp_rw [Finset.sum_filter, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ (N : ℝ) * M^2 * ∑ y ∈ b, (N : ℝ) * ‖v y‖^2 := by
      gcongr with y hy
      exact count y
    _ = _ := by rw [← Finset.mul_sum]; ring

lemma compact_rep [TopologicalSpace (Arrow R)]
    (h : ∀ a : Arrow R, ∃ U : Set (Arrow R), IsOpen U ∧ a ∈ U ∧
      InjOn (fun b => b.val.1) U ∧ InjOn (fun b => b.val.2) U)
    (f : Arrow R → ℂ) (hf : Continuous f) (hk : HasCompactSupport f) :
    (∃! A, Represents f A) ∧ (∃! B, Represents (involution f) B) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ A : Module.End ℂ (X →₀ ℂ), Represents f A →
      ∀ v, energy (A v) ≤ C ^ 2 * energy v) := by
  classical
  choose U ho hm hi hj using h
  obtain ⟨t, ht⟩ := hk.elim_finite_subcover U ho (fun a _ => mem_iUnion.2 ⟨a, hm a⟩)
  have cover (a : Arrow R) (ha : f a ≠ 0) : ∃ i ∈ t, a ∈ U i := by
    simpa only [mem_iUnion, exists_prop] using ht (subset_closure ha)
  have nonz (x y : X) (hn : kernel f x y ≠ 0) : ∃ p : R.r x y,
      ∃ i ∈ t, (⟨(x,y),p⟩ : Arrow R) ∈ U i := by
    by_cases p : R.r x y
    · exact ⟨p, cover _ (by simpa [kernel,p] using hn)⟩
    · exact False.elim (hn (by simp [kernel,p]))
  choose p i hit hui using nonz
  have rowinj (x : X) : Function.Injective (fun y : Function.support (kernel f x) =>
      (⟨i x y y.property, hit x y y.property⟩ : t)) := by
    intro y z e
    have eq : i x y y.property = i x z z.property := congrArg Subtype.val e
    have hz : (⟨(x,(z:X)),p x z z.property⟩ : Arrow R) ∈ U (i x y y.property) := by
      rw [eq]
      exact hui x z z.property
    apply Subtype.ext
    exact congrArg (fun a : Arrow R => a.val.2)
      (hi _ (hui x y y.property) hz rfl)
  have colinj (y : X) : Function.Injective (fun x : Function.support (fun x => kernel f x y) =>
      (⟨i x y x.property, hit x y x.property⟩ : t)) := by
    intro x z e
    have eq : i x y x.property = i z y z.property := congrArg Subtype.val e
    have hz : (⟨((z:X),y),p z y z.property⟩ : Arrow R) ∈ U (i x y x.property) := by
      rw [eq]
      exact hui z y z.property
    apply Subtype.ext
    exact congrArg (fun a : Arrow R => a.val.1)
      (hj _ (hui x y x.property) hz rfl)
  have rowfin (x : X) : (Function.support (kernel f x)).Finite :=
    by
      letI := Finite.of_injective _ (rowinj x)
      exact Set.toFinite _
  have colfin (y : X) : (Function.support (fun x => kernel f x y)).Finite := by
    letI := Finite.of_injective _ (colinj y)
    exact Set.toFinite _
  refine ⟨unique_rep f colfin, unique_rep _ (fun y => ?_), ?_⟩
  · convert rowfin y using 1
    ext x
    simp [Function.mem_support, kstar]
  obtain ⟨m, hm⟩ := hk.exists_bound_of_continuous hf
  let M := max m 0
  have hM : 0 ≤ M := le_max_right _ _
  have hb (x y : X) : ‖kernel f x y‖ ≤ M := by
    by_cases q : R.r x y
    · rw [kernel, dif_pos q]
      exact (hm ⟨(x,y),q⟩).trans (le_max_left m 0)
    · simpa [kernel,q] using hM
  refine ⟨(t.card : ℝ) * M, mul_nonneg (Nat.cast_nonneg _) hM, fun A hA v =>
    bounded_rep f t.card M hM hb (fun x s => ?_) (fun y s => ?_) hA v⟩
  · apply Finset.card_le_card_of_injective (f := fun z =>
      ⟨i x z (Finset.mem_filter.mp z.property).2, hit x z (Finset.mem_filter.mp z.property).2⟩)
    intro y z e
    have ee := rowinj x (a₁ := ⟨(y:X), (Finset.mem_filter.mp y.property).2⟩)
      (a₂ := ⟨(z:X), (Finset.mem_filter.mp z.property).2⟩) e
    exact Subtype.ext (congrArg (fun a : Function.support (kernel f x) => a.val) ee)
  · apply Finset.card_le_card_of_injective (f := fun z =>
      ⟨i z y (Finset.mem_filter.mp z.property).2, hit z y (Finset.mem_filter.mp z.property).2⟩)
    intro x z e
    have ee := colinj y (a₁ := ⟨(x:X), (Finset.mem_filter.mp x.property).2⟩)
      (a₂ := ⟨(z:X), (Finset.mem_filter.mp z.property).2⟩) e
    exact Subtype.ext (congrArg (fun a : Function.support (fun x => kernel f x y) => a.val) ee)
end OMA.P_mo_137513

open OMA.P_mo_137513

theorem OMA.solution : type_of% @OMA.S_mo_137513.main := by
  classical
  intro X R T h
  refine ⟨compact_rep h, ?_, ?_, ?_⟩
  · intro f g A B hA hB x z
    change A (B (Finsupp.single z 1)) x = _
    rw [rep_apply hA]
    by_cases p : R.r x z
    · have e : kernel (convolution f g) x z =
          ∑' y, kernel f x y * kernel g y z := by
        rw [kernel, dif_pos p]
        rfl
      rw [e]
      rw [tsum_eq_sum (s := (B (Finsupp.single z 1)).support)]
      · apply Finset.sum_congr rfl
        intro y _
        rw [hB]
      · intro y hy
        rw [← hB y z, Finsupp.notMem_support_iff.mp hy, mul_zero]
    · have hz (y : X) : kernel f x y * B (Finsupp.single z 1) y = 0 := by
        rw [hB]
        by_cases q : R.r x y
        · have q' : ¬ R.r y z := fun r => p (R.trans q r)
          simp [kernel, q, q']
        · simp [kernel,q]
      rw [show kernel (convolution f g) x z = 0 from by simp [kernel,p]]
      exact Finset.sum_eq_zero fun y _ => hz y
  · intro f A B hA hB v w
    simp only [pairing, Finsupp.sum, rep_apply hA, Finset.mul_sum]
    calc
      _ = ∑ y ∈ w.support, (∑ x ∈ v.support, star (v x) * kernel f x y) * w y := by
        simp_rw [← mul_assoc, Finset.sum_mul]
        rw [Finset.sum_comm]
      _ = _ := by
        have e (y : X) : (∑ x ∈ v.support, star (v x) * kernel f x y) = star (B v y) := by
          rw [rep_apply hB, star_sum]
          apply Finset.sum_congr rfl
          intro x _
          simp [kstar, mul_comm]
        simp_rw [e]
        rw [← Finset.sum_subset (s₁ := (B v).support ∩ w.support) (s₂ := w.support)]
        · rw [← Finset.sum_subset (s₁ := (B v).support ∩ w.support) (s₂ := (B v).support)]
          · exact Finset.inter_subset_left
          · intro x hx hn
            have hx' : x ∉ w.support := fun hw => hn (Finset.mem_inter.mpr ⟨hx,hw⟩)
            simp [Finsupp.notMem_support_iff.mp hx']
        · exact Finset.inter_subset_right
        · intro x hx hn
          have hx' : x ∉ (B v).support := fun hw => hn (Finset.mem_inter.mpr ⟨hw,hx⟩)
          simp [Finsupp.notMem_support_iff.mp hx']
  · intro f g A hf hg
    funext a
    have e := (hf a.val.1 a.val.2).symm.trans (hg a.val.1 a.val.2)
    simpa [kernel,a.property] using e
