import OMAStatements.S_mo_342742
import Mathlib

namespace OMA.S_mo_342742

/-!
The failed independence step is the assumption that the elementary values
and all their exponentials together must be algebraically independent.
Here the independent pair A, B already generates the relevant field.
The product of their exponentials recovers exp(root), a member of that
same field.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-490751.lean#L169-L173 (via LTS Wiki)
theorem log_two_ne : Complex.log 2 ≠ 0 := by
  intro h0
  have := Complex.exp_log (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [h0, Complex.exp_zero] at this
  norm_num at this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-119210.lean#L8-L9 (via LTS Wiki)
private theorem log_two_positive : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

theorem log_two_elem : Elementary (Complex.log 2) := by
  intro K _ hl
  exact hl _ (by simp) two_ne_zero

theorem root_props : Elementary root ∧ root ^ 2 - root = Complex.log 2 ∧
    (∃ r : ℝ, root = (r : ℂ)) := by
  have hr : (0 : ℝ) < 1 + 4 * Real.log 2 := by linarith [log_two_positive]
  have hc : ((Real.log 2 : ℝ) : ℂ) = Complex.log 2 := by
    simp
  have hn : (1 : ℂ) + 4 * Complex.log 2 ≠ 0 := by
    rw [← hc]
    exact_mod_cast hr.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro K he hl
    have htwo : (2 : ℂ) ∈ K := by simp
    have hfour : (4 : ℂ) ∈ K := by simp
    have hm := K.add_mem K.one_mem (K.mul_mem hfour (log_two_elem K he hl))
    exact K.div_mem (K.add_mem K.one_mem (he _ (K.div_mem (hl _ hm hn) htwo))) htwo
  · let w := Complex.log (1 + 4 * Complex.log 2) / 2
    have hw : Complex.exp w ^ 2 = 1 + 4 * Complex.log 2 := by
      rw [sq, ← Complex.exp_add, show w + w = Complex.log (1 + 4 * Complex.log 2) by
        unfold w; ring, Complex.exp_log hn]
    change ((1 + Complex.exp w) / 2) ^ 2 - (1 + Complex.exp w) / 2 = Complex.log 2
    linear_combination hw / 4
  · refine ⟨(1 + Real.exp (Real.log (1 + 4 * Real.log 2) / 2)) / 2, ?_⟩
    unfold root
    rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_exp, Complex.ofReal_div,
      Complex.ofReal_log hr.le]
    push_cast
    rw [hc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/oeis-a073365.lean#L7-L40 (via LTS Wiki)
open scoped IntermediateField.algebraAdjoinAdjoin in
theorem indep_of_adjoin {n : ℕ} (x : Fin n → ℂ)
    (h : (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (Set.range x))) :
    AlgebraicIndependent ℚ x := by
  let S : Set ℂ := Set.range x
  let A : Subalgebra ℚ ℂ := Algebra.adjoin ℚ S
  let E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ S
  have htr : Algebra.trdeg ℚ A = Algebra.trdeg ℚ E := by
    have hadd : Algebra.trdeg ℚ (↥A) + Algebra.trdeg (↥A) (↥E) = Algebra.trdeg ℚ (↥E) :=
      trdeg_add_eq ℚ (↥A)
    have h0 : Algebra.trdeg (↥A) (↥E) = 0 := trdeg_eq_zero
    rw [h0, add_zero] at hadd
    exact hadd
  let xA : Fin n → A := fun i => ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have htop : Algebra.adjoin ℚ (Set.range xA) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    have himg : (Subalgebra.val A) '' Set.range xA = S := by
      ext z
      simp [S, xA]
    have hy' : y ∈ Algebra.adjoin ℚ ((Subalgebra.val A) '' Set.range xA) := by
      rw [himg]
      exact hy
    rw [Algebra.adjoin_image] at hy'
    rcases Subalgebra.mem_map.mp hy' with ⟨z, hz, rfl⟩
    exact hz
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range xA)) A := by
    rw [htop]
    refine ⟨fun ⟨y, hy⟩ => ?_⟩
    exact ⟨Polynomial.X - Polynomial.C ⟨⟨y, hy⟩, trivial⟩,
      Polynomial.X_sub_C_ne_zero _, by simp⟩
  have hle' : Cardinal.mk (Fin n) ≤ Algebra.trdeg ℚ A := by
    simpa [htr] using h
  have htb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ xA hle'
  exact htb.1.map' (f := Subalgebra.val A) Subtype.val_injective


/-- The exponential of log two already belongs to the base field. -/
theorem log_two_trans (h : SC) : Transcendental ℚ (Complex.log 2) := by
  let x : Fin 1 → ℂ := fun _ => Complex.log 2
  have hx : LinearIndependent ℚ x := linearIndependent_unique_iff.mpr log_two_ne
  have hd := h 1 x hx
  have he : IntermediateField.adjoin ℚ (Set.range x ∪ Set.range (Complex.exp ∘ x)) =
      IntermediateField.adjoin ℚ (Set.range x) := by
    apply le_antisymm
    · apply IntermediateField.adjoin_le_iff.mpr
      refine Set.union_subset (IntermediateField.subset_adjoin _ _) ?_
      rintro z ⟨i, rfl⟩
      change Complex.exp (Complex.log 2) ∈ IntermediateField.adjoin ℚ (Set.range x)
      rw [Complex.exp_log two_ne_zero]
      simp
    · exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_left
  have ht := congrArg (fun E : IntermediateField ℚ ℂ => Algebra.trdeg ℚ E) he
  exact (indep_of_adjoin x (hd.trans_eq ht)).transcendental 0

/-- If the root were a rational multiple of log two, its quadratic equation
would express log two itself as a rational number. -/
theorem pair_linear (h : SC) : LinearIndependent ℚ ![root, Complex.log 2] := by
  refine linearIndependent_fin2.mpr ⟨log_two_ne, ?_⟩
  intro a ha
  change a • Complex.log 2 = root at ha
  rw [Algebra.smul_def] at ha
  have hr := root_props.2.1
  rw [← ha] at hr
  have hn : algebraMap ℚ ℂ a ≠ 0 := by
    intro he
    rw [he, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hr
    exact log_two_ne hr.symm
  have he : Complex.log 2 = algebraMap ℚ ℂ ((a + 1) / a ^ 2) := by
    rw [map_div₀, map_add, map_one, map_pow, eq_div_iff (pow_ne_zero _ hn)]
    apply mul_right_cancel₀ log_two_ne
    linear_combination hr
  apply log_two_trans h
  rw [he]
  exact isAlgebraic_algebraMap _


open MvPolynomial in
/-- Regard P as monic linear in the first variable, over the polynomial ring
in the remaining three variables. This works over every field extension. -/
theorem irred_P (K : Type) [Field K] : Irreducible (P K) := by
  apply (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv K 3)).mp
  change Irreducible (MvPolynomial.finSuccEquiv K 3
    (X 0 - X (0 : Fin 3).succ - 2 * X (1 : Fin 3).succ * X (2 : Fin 3).succ))
  simp only [map_sub, map_mul, map_ofNat, finSuccEquiv_X_zero, finSuccEquiv_X_succ]
  have h := Polynomial.irreducible_X_sub_C (X 0 + 2 * X 1 * X 2 : MvPolynomial (Fin 3) K)
  simp only [map_add, map_mul, map_ofNat, sub_add_eq_sub_sub] at h
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/Arxiv.2208.14736.zariski_cancellation_problem.variants.false_pos_card.lean#L7393-L7425 (via LTS Wiki)
open MvPolynomial in
theorem irred_Q (K : Type) [Field K] : Irreducible (Q K) := by
  apply (MulEquiv.irreducible_iff (renameEquiv K (Equiv.swap (1 : Fin 2) 0))).mp
  apply (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv K 1)).mp
  simpa only [Q, map_sub, map_ofNat, renameEquiv_apply, rename_X,
    Equiv.swap_apply_left, finSuccEquiv_X_zero] using
    (Polynomial.irreducible_X_sub_C (2 : MvPolynomial (Fin 1) K))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/reductions/mse-1264972.R1.H1.R1.lean#L44-L57 (via LTS Wiki)
open IntermediateField in
private lemma trdeg_simple_le_one (F : Type) [Field F] [Algebra F ℂ] (u : ℂ) :
    Algebra.trdeg F (adjoin F {u}) ≤ 1 := by
  let E := adjoin F ({u} : Set ℂ)
  let uE : E := ⟨u, subset_adjoin F _ (Set.mem_singleton u)⟩
  have hTop : adjoin F ({uE} : Set E) = ⊤ := by
    apply lift_injective E
    rw [lift_adjoin_simple, lift_top]
  have hAlg : Algebra.IsAlgebraic (adjoin F ({uE} : Set E)) E := by
    rw [hTop]
    infer_instance
  have : Algebra.IsAlgebraic (Algebra.adjoin F ({uE} : Set E)) E :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp hAlg
  simpa only [Cardinal.mk_singleton] using
    Algebra.IsAlgebraic.trdeg_le_cardinalMk F ({uE} : Set E)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/reductions/Transcendental.pi_pow_exp_transcendental.R1.H2.R2.lean#L91-L95 (via LTS Wiki)
private theorem closure_trdeg (K : IntermediateField ℚ ℂ) :
    Algebra.trdeg ℚ ((algebraicClosure K ℂ).restrictScalars ℚ) = Algebra.trdeg ℚ K := by
  have ht := trdeg_add_eq ℚ K (A := algebraicClosure K ℂ)
  rw [trdeg_eq_zero (R := K) (A := algebraicClosure K ℂ), add_zero] at ht
  exact ht.symm

/-- Elements algebraic over one generator cannot contain an independent pair. -/
theorem rank_one (z : ℂ) (n : ℕ) (x : Fin n → ℂ)
    (hx : AlgebraicIndependent ℚ x)
    (halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ ({z} : Set ℂ)) (x i)) :
    n ≤ 1 := by
  let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  let F := (algebraicClosure K ℂ).restrictScalars ℚ
  let y : Fin n → F := fun i => ⟨x i, mem_algebraicClosure_iff.mpr (halg i)⟩
  have hy : AlgebraicIndependent ℚ y := AlgebraicIndependent.of_comp F.val hx
  have h : (n : Cardinal) ≤ 1 := by
    calc
      _ = Cardinal.mk (Fin n) := by simp
      _ ≤ Algebra.trdeg ℚ F := hy.cardinalMk_le_trdeg
      _ = Algebra.trdeg ℚ K := closure_trdeg K
      _ ≤ 1 := trdeg_simple_le_one ℚ z
  exact_mod_cast h


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cf132ca7359511e05abdd684e74c885cb2feacce/proofs/mo-513419.lean#L10-L24 (via LTS Wiki)
private theorem pair_trans {A : Type*} [CommRing A] [Algebra ℚ A]
    {g j : A} (hg : Transcendental ℚ g) :
    AlgebraicIndependent ℚ ![g, j] ↔ Transcendental (Algebra.adjoin ℚ {g}) j := by
  have himg : (![g, j] : Fin 2 → A) '' ({1} : Set (Fin 2))ᶜ = {g} := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      fin_cases i <;> simp_all
    · rintro rfl
      exact ⟨0, by decide, rfl⟩
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image (1 : Fin 2), himg]
  let : Subsingleton {i : Fin 2 // i ≠ 1} :=
    ⟨fun a b => Subtype.ext (by have ha := a.property; have hb := b.property; omega)⟩
  rw [algebraicIndependent_singleton_iff (⟨0, by decide⟩ : {i : Fin 2 // i ≠ 1})]
  exact and_iff_right hg

theorem eliminate (z x y : ℂ) (hx : Transcendental ℚ x)
    (halg : IsAlgebraic (IntermediateField.adjoin ℚ ({z} : Set ℂ)) x)
    (hdep : ¬ AlgebraicIndependent ℚ ![x, y]) :
    IsAlgebraic (IntermediateField.adjoin ℚ ({z} : Set ℂ)) y := by
  let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  let L := algebraicClosure K ℂ
  have hy : IsAlgebraic (Algebra.adjoin ℚ ({x} : Set ℂ)) y := by
    by_contra h
    exact hdep ((pair_trans hx).mpr h)
  have hle : Algebra.adjoin ℚ ({x} : Set ℂ) ≤ L.toSubalgebra.restrictScalars ℚ := by
    apply Algebra.adjoin_le
    rintro _ rfl
    exact mem_algebraicClosure_iff.mpr halg
  have hL : IsAlgebraic L y := hy.tower_top_of_subalgebra_le hle
  exact hL.restrictScalars K

theorem root_exp : Complex.exp (root ^ 2) = 2 * Complex.exp root := by
  have he := root_props.2.1
  rw [sub_eq_iff_eq_add.mp he, Complex.exp_add, Complex.exp_log two_ne_zero]

theorem evaluation (w : ℂ) :
    MvPolynomial.eval (ordinary w) (P ℂ) = Complex.exp (w ^ 2) - 2 * Complex.exp w := by
  have hadd : A w + B w = w := by unfold A B; ring
  have hsub : A w - B w = Complex.exp (w^2) := by unfold A B; ring
  simp [P, ordinary, mul_assoc, ← Complex.exp_add, hadd, hsub]

theorem mixed_eq : mixed root = ordinary root := by
  obtain ⟨r,hr⟩ := root_props.2.2
  let w := (r - Real.exp (r^2)) / 2
  have hw : B root = (w : ℂ) := by simp [B, w, hr, Complex.ofReal_exp]
  have hlog : Complex.log (Complex.exp (B root)) = B root := by
    rw [hw, ← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos w).le, Real.log_exp]
  simp only [mixed, ordinary, hlog]

/-- The two elementary values generate precisely the field in Schanuel's
inequality for root and log two. -/
theorem field_eq :
    IntermediateField.adjoin ℚ
      (Set.range ![root, Complex.log 2] ∪ Set.range (Complex.exp ∘ ![root, Complex.log 2])) =
      IntermediateField.adjoin ℚ (Set.range ![A root, B root]) := by
  let K := IntermediateField.adjoin ℚ
    (Set.range ![root, Complex.log 2] ∪ Set.range (Complex.exp ∘ ![root, Complex.log 2]))
  let L := IntermediateField.adjoin ℚ (Set.range ![A root, B root])
  apply le_antisymm
  · have ha : A root ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨0, rfl⟩
    have hb : B root ∈ L := IntermediateField.subset_adjoin ℚ _ ⟨1, rfl⟩
    have hz : root ∈ L := by
      convert L.add_mem ha hb using 1
      unfold A B
      ring
    have he : Complex.exp root ∈ L := by
      convert L.div_mem (L.sub_mem ha hb) (show (2 : ℂ) ∈ L by simp) using 1
      unfold A B
      rw [root_exp]
      ring
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · fin_cases i
      · exact hz
      · change Complex.log 2 ∈ L
        rw [← root_props.2.1]
        exact L.sub_mem (L.pow_mem hz 2) hz
    · fin_cases i
      · exact he
      · change Complex.exp (Complex.log 2) ∈ L
        rw [Complex.exp_log two_ne_zero]
        simp
  · have hz : root ∈ K :=
      IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨0, rfl⟩)
    have he : Complex.exp root ∈ K :=
      IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨0, rfl⟩)
    have htwo : (2 : ℂ) ∈ K := by simp
    have hsq : Complex.exp (root^2) ∈ K := root_exp.symm ▸ K.mul_mem htwo he
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x ⟨i,rfl⟩
    fin_cases i
    · exact K.div_mem (K.add_mem hz hsq) htwo
    · exact K.div_mem (K.sub_mem hz hsq) htwo

end OMA.S_mo_342742

open OMA.S_mo_342742 in
theorem OMA.solution : type_of% @OMA.S_mo_342742.main := by
  have hz : MvPolynomial.eval (ordinary root) (P ℂ) = 0 := by
    rw [evaluation, root_exp, sub_self]
  refine ⟨⟨irred_P ℂ, irred_Q ℂ⟩, ⟨root_props.1, hz, ?_, mixed_eq, ?_⟩,
    ⟨log_two_elem,log_two_ne,?_⟩, ?_, rank_one, eliminate⟩
  · rw [evaluation]
    norm_num
  · rw [mixed_eq, hz]
  · simp [Q, Complex.exp_log two_ne_zero]
  · intro h
    have hd := h 2 _ (pair_linear h)
    have ht := congrArg (fun F : IntermediateField ℚ ℂ => Algebra.trdeg ℚ F) field_eq
    have hi := indep_of_adjoin ![A root, B root] (hd.trans_eq ht)
    exact ⟨⟨hi.ne_zero 0, hi.ne_zero 1, hi⟩, log_two_trans h⟩

