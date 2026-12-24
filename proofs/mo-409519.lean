import OMAStatements.S_mo_409519

-- Problem: mo-409519
-- Credit: @apullin

open OMA.S_mo_409519
noncomputable section
open scoped Classical
namespace Sextic

lemma project_zero (w : Cochain) (h : ∀ n : ℤ, -3 < n → n < 0 → w.2 n = 0) :
    w ∈ LinearMap.ker project := by
  rw [LinearMap.mem_ker]
  ext x i j
  change w.2 ((i.val : ℤ) - 2) j x = 0
  rw [h _ (by omega) (by omega)]
  rfl

lemma filter_regular {w : Cochain} (hw : w ∈ regular) (p : ℤ → Prop) [DecidablePred p] :
    (w.1.filter p, w.2.filter p) ∈ regular := by
  intro n i
  simp only [Finsupp.filter_apply]
  split
  · exact hw n i
  · exact ⟨functions.zero_mem, functions.zero_mem⟩

lemma boundary_eq : boundaries = regular ⊓ LinearMap.ker project := by
  apply le_antisymm
  · apply sup_le
    · rintro w ⟨hw,h⟩
      exact ⟨hw, project_zero w fun n _ hn => (h n hn).2⟩
    · rintro w ⟨hw,h⟩
      exact ⟨hw, project_zero w fun n hn _ => (h n).2 hn⟩
  · rintro w ⟨hw,h⟩
    have hz := LinearMap.mem_ker.mp h
    -- Keep the nonnegative powers on the first patch. The two remaining
    -- forbidden exponents on the second patch are exactly the projected rows.
    let p := fun n : ℤ => 0 ≤ n
    refine Submodule.mem_sup.mpr ⟨_, ⟨filter_regular hw p, ?_⟩, _,
      ⟨filter_regular hw (fun n => ¬p n), ?_⟩, ?_⟩
    · intro n hn
      simp [Finsupp.filter_apply, p, hn.not_ge]
    · intro n
      simp only [Finsupp.filter_apply, p]
      constructor
      · intro hn
        simp [hn.le]
      · intro hn
        split
        · rename_i hneg
          let i : Fin 2 := ⟨(n+2).toNat, by omega⟩
          have hi : (i.val : ℤ) - 2 = n := by dsimp [i]; omega
          funext j x
          rw [← hi]
          exact congrArg (fun M : Base → Two => M x i j) hz
        · rfl
    · exact Prod.ext (Finsupp.filter_add_filter_not w.1 p) (Finsupp.filter_add_filter_not w.2 p)

def liftRows (M : Base → Two) : Cochain :=
  (0, Finsupp.single (-2) (fun j x => M x 0 j) +
      Finsupp.single (-1) (fun j x => M x 1 j))

lemma project_lift (M : Base → Two) : project (liftRows M) = M := by
  ext x i j
  fin_cases i <;> norm_num [project, liftRows, Finsupp.single_apply]

lemma mem_lift (M : Base → Two) (h : ∀ i j, (fun x => M x i j) ∈ functions) :
    liftRows M ∈ regular := by
  intro n j
  refine ⟨functions.zero_mem, ?_⟩
  simp only [liftRows, Finsupp.add_apply, Finsupp.single_apply, Pi.add_apply]
  apply functions.add_mem <;> split
  · exact h 0 j
  · exact functions.zero_mem
  · exact h 1 j
  · exact functions.zero_mem

lemma matrix_image (M : Base → Two) :
    (∃ w ∈ cocycles, project w = M) ↔
    (∀ i j, (fun x => M x i j) ∈ functions) ∧
    (∀ (x y : Base) (A : Two) (σ : Perm), changeFrame x y A σ → M y * A = A * M x) := by
  constructor
  · rintro ⟨w, ⟨hr, hd⟩, rfl⟩
    exact ⟨fun i j => (hr ((i.val : ℤ) - 2) j).2, hd⟩
  · rintro ⟨hr, hd⟩
    refine ⟨liftRows M, ⟨mem_lift M hr, ?_⟩, project_lift M⟩
    intro x y A σ h
    rw [project_lift]
    exact hd x y A σ h

lemma diff_mem (i j : Fin 6) : (fun x : Base => x.val i - x.val j) ∈ functions := by
  apply functions.sub_mem
  · exact Algebra.subset_adjoin (Set.mem_union_left _ ⟨i, rfl⟩)
  · exact Algebra.subset_adjoin (Set.mem_union_left _ ⟨j, rfl⟩)

lemma inv_mem (i j : Fin 6) : (fun x : Base => (x.val i - x.val j)⁻¹) ∈ functions :=
  Algebra.subset_adjoin (Set.mem_union_right _ ⟨(i,j), rfl⟩)

lemma reg_inv : invariant ∈ functions := by
  have ht (σ : Perm) : (fun x => term x σ) ∈ functions := by
    simp only [term, div_eq_mul_inv, mul_inv]
    exact functions.pow_mem (functions.mul_mem
      (functions.mul_mem (diff_mem _ _) (diff_mem _ _))
      (functions.mul_mem (inv_mem _ _) (inv_mem _ _))) _
  convert functions.sum_mem (t := Finset.univ) (fun σ _ => ht σ) using 1
  ext x
  simp [invariant, Finset.sum_apply]

def realTerm (b : Fin 6 → ℝ) (σ : Perm) : ℝ :=
  ((b (σ 0) - b (σ 1)) * (b (σ 2) - b (σ 3)) /
    ((b (σ 0) - b (σ 2)) * (b (σ 1) - b (σ 3)))) ^ 2

-- On real branch configurations every summand is nonnegative.
lemma real_bound (b : Fin 6 → ℝ) (hb : Function.Injective b) :
    ∃ x : Base, realTerm b 1 ≤ (invariant x).re := by
  let x : Base := ⟨Complex.ofReal ∘ b, Complex.ofReal_injective.comp hb⟩
  have he : invariant x = ((∑ σ : Perm, realTerm b σ : ℝ) : ℂ) := by
    rw [invariant, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro σ _
    simp [term, x, realTerm]
  refine ⟨x, ?_⟩
  rw [he, Complex.ofReal_re]
  exact Finset.single_le_sum (f := realTerm b) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

lemma infinite_values : (Set.range invariant).Infinite := by
  intro hf
  obtain ⟨B, hB⟩ := (hf.image Complex.re).bddAbove
  let t := max B 1 + 1
  have ht : 1 < t := by dsimp [t]; linarith [le_max_right B (1 : ℝ)]
  have htB : B < t := by dsimp [t]; linarith [le_max_left B (1 : ℝ)]
  -- The identity permutation contributes t to the fourth power.
  let b : Fin 6 → ℝ := ![0, t, 1, t+1, t+2, t+3]
  have hb : Function.Injective b := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [b] at * <;> linarith
  obtain ⟨x,hx⟩ := real_bound b hb
  have he : realTerm b 1 = (t*t)^2 := by
    simp [realTerm, b]
  rw [he] at hx
  have h1 : t < t*t := by nlinarith
  have h2 : t*t < (t*t)^2 := by nlinarith
  exact (htB.trans (h1.trans (h2.trans_le hx))).not_ge (hB ⟨_, ⟨x, rfl⟩, rfl⟩)

lemma transformed_diff {x y : Base} {A : Two} {σ : Perm} (h : changeFrame x y A σ)
    (i j : Fin 6) :
    y.val (σ i) - y.val (σ j) =
      A.det * (x.val i - x.val j) / (denominator A (x.val i) * denominator A (x.val j)) := by
  rw [eq_div_iff (mul_ne_zero (h.2 i).1 (h.2 j).1), sub_mul, ← mul_assoc, (h.2 i).2,
    mul_comm (denominator A (x.val i)), ← mul_assoc, (h.2 j).2]
  unfold denominator
  rw [Matrix.det_fin_two]
  ring

lemma term_frame {x y : Base} {A : Two} {σ : Perm} (h : changeFrame x y A σ)
    (τ : Perm) : term y (σ * τ) = term x τ := by
  have hd (i : Fin 6) := (h.2 i).1
  have hA := h.1
  have h02 := sub_ne_zero.mpr (x.property.ne (τ.injective.ne (show (0 : Fin 6) ≠ 2 by decide)))
  have h13 := sub_ne_zero.mpr (x.property.ne (τ.injective.ne (show (1 : Fin 6) ≠ 3 by decide)))
  simp only [term, Equiv.Perm.mul_apply, transformed_diff h]
  congr 1
  field_simp [hd, hA, h02, h13] <;> ring

lemma frame_inv (x y : Base) (A : Two) (σ : Perm) (h : changeFrame x y A σ) :
    invariant x = invariant y := by
  unfold invariant
  rw [← Equiv.sum_comp (Equiv.mulLeft σ) (term y)]
  exact Finset.sum_congr rfl fun τ _ => (term_frame h τ).symm

lemma classes (n : ℕ) : ∃ w ∈ cocycles, project w = fun x => invariant x ^ n • (1 : Two) := by
  apply (matrix_image _).mpr
  constructor
  · intro i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact functions.mul_mem (functions.pow_mem reg_inv n)
      (functions.algebraMap_mem ((1 : Two) i j))
  · intro x y A σ h
    rw [frame_inv x y A σ h, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

open Polynomial in
lemma independent (c : ℕ → Cochain)
    (hc : ∀ n, project (c n) = fun x => invariant x ^ n • (1 : Two)) :
    LinearIndependent ℂ (fun n => boundaries.mkQ (c n)) := by
  rw [linearIndependent_iff']
  intro s a ha i hi
  have hb : (∑ n ∈ s, a n • c n) ∈ boundaries := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sum]
    simpa only [map_smul] using ha
  rw [boundary_eq] at hb
  have hp := LinearMap.mem_ker.mp hb.2
  -- Reading the first diagonal entry converts the relation into a
  -- polynomial vanishing at every value of the invariant.
  let p : Polynomial ℂ := ∑ n ∈ s, C (a n) * X ^ n
  have hz : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply infinite_values.mono
    rintro _ ⟨x, rfl⟩
    have he := congrArg (fun M : Base → Two => M x 0 0) hp
    simpa [IsRoot, p, eval_finsetSum, map_sum, hc, Finset.sum_apply, Matrix.sum_apply] using he
  have hcoeff := congrArg (fun q : Polynomial ℂ => q.coeff i) hz
  simpa [p, finset_sum_coeff, coeff_C_mul_X_pow, hi] using hcoeff

lemma large_H1 (c : ℕ → Cochain) (hc : ∀ n, c n ∈ cocycles)
    (hl : LinearIndependent ℂ (fun n => boundaries.mkQ (c n))) :
    Nontrivial ↥H1 ∧ ¬Module.Finite ℂ ↥H1 := by
  let v : ℕ → ↥H1 := fun n => ⟨boundaries.mkQ (c n), ⟨c n, hc n, rfl⟩⟩
  have hv : LinearIndependent ℂ v := LinearIndependent.of_comp H1.subtype hl
  refine ⟨⟨v 0, 0, hv.ne_zero 0⟩, ?_⟩
  intro hf
  haveI := hv.finite
  exact not_finite ℕ

end Sextic

open Sextic

theorem OMA.solution : type_of% @OMA.S_mo_409519.main := by
  choose c hc hp using classes
  have hl := independent c hp
  exact ⟨boundary_eq, matrix_image, reg_inv, infinite_values, frame_inv,
    ⟨c, fun n => ⟨hc n, congrFun (hp n)⟩, hl⟩, large_H1 c hc hl⟩

end
