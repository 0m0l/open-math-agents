import OMAStatements.S_mo_358735
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic

open OMA.S_mo_358735
open scoped Pointwise

namespace OMA.P_mo_358735

lemma reg_mod {R : Type} [CommRing R] (I : Ideal R) (a : R) :
    IsSMulRegular (R ⧸ I) a ↔ ∀ p : R, a * p ∈ I → p ∈ I := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  constructor
  · intro h p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply h
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  · intro h p hp
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective p
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h q (Ideal.Quotient.eq_zero_iff_mem.mp hp))

lemma reg_iff {R : Type} [CommRing R] (a b : R) :
    IsRegSeq2 R a b ↔ RingTheory.Sequence.IsWeaklyRegular R [a,b] := by
  rw [IsRegSeq2, RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  unfold QuotSMulTop
  rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top]

lemma reg_var {σ : Type} (s : Set σ) (i : σ) (hi : i ∉ s) :
    IsSMulRegular (MvPolynomial σ ℚ ⧸ Ideal.span ((MvPolynomial.X (R := ℚ)) '' s)) (MvPolynomial.X (R := ℚ) i) := by
  classical
  rw [reg_mod]
  intro p h
  rw [MvPolynomial.mem_ideal_span_X_image] at h ⊢
  intro m hm
  have hm' : Finsupp.single i 1 + m ∈ (MvPolynomial.X i * p).support := by
    simpa [MvPolynomial.mem_support_iff] using hm
  obtain ⟨j,hj,hj'⟩ := h _ hm'
  have hji : i ≠ j := fun e => hi (e ▸ hj)
  refine ⟨j,hj,?_⟩
  simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hji)] using hj'

lemma twist {R : Type} [CommRing R] (I : Ideal R) (x y : R) (hx : x ∈ I)
    (hy : IsSMulRegular (R ⧸ I) y) : IsSMulRegular (R ⧸ I) (y * (1-x)) := by
  rw [reg_mod] at hy ⊢
  intro p hp
  apply hy
  have h := I.mul_mem_left (y*p) hx
  convert I.add_mem hp h using 1 <;> ring

lemma span_twist {R : Type} [CommRing R] (x y : R) :
    Ideal.span ({x,y*(1-x)} : Set R) = Ideal.span ({x,y} : Set R) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · exact Ideal.mem_span_pair.mpr ⟨0,1-x,by ring⟩
  · apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact Ideal.subset_span (by simp)
    · exact Ideal.mem_span_pair.mpr ⟨z,1,by ring⟩

end OMA.P_mo_358735

open OMA.P_mo_358735 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_358735.main := by
  classical
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro R _ f
    have h (y : R) : Ideal.Quotient.mk (Ideal.span ({f} : Set R)) y = 0 ↔ ∃ x, f * x = y := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
      simp only [mul_comm]
    exact ⟨fun h => h.1, fun hf => ⟨hf,h⟩⟩
  · intro R _ a b
    refine ⟨fun c => by simp [koszulD1,koszulD2]; ring, ?_, ?_⟩
    · intro y
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_pair]
      constructor
      · rintro ⟨x,z,h⟩
        exact ⟨(x,z), by simpa [koszulD1,mul_comm] using h⟩
      · rintro ⟨⟨x,z⟩,h⟩
        exact ⟨x,z,by simpa [koszulD1,mul_comm] using h⟩
    · rintro ⟨ha,hb⟩
      refine ⟨fun x y h => ha (congrArg Prod.snd h), ?_⟩
      rintro ⟨x,y⟩ h
      change a*x+b*y=0 at h
      have hy : b*y ∈ Ideal.span ({a} : Set R) := by
        apply Ideal.mem_span_singleton'.mpr
        exact ⟨-x, by linear_combination -h⟩
      obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp ((reg_mod _ _).mp hb _ hy)
      refine ⟨c,Prod.ext ?_ ?_⟩
      · apply ha
        change a * (-b*c) = a*x
        linear_combination -h - b*hc
      · simpa [koszulD2,mul_comm] using hc
  · intro R _ S a b h
    exact (reg_iff _ _).mpr ((reg_iff _ _).mp h |>.of_isLocalization (Localization S) S)
  · dsimp
    refine ⟨?_,(-X 1,X 0),by simp [koszulD1]; ring,?_⟩
    · intro c d h
      exact mul_left_cancel₀ (pow_ne_zero _ (X_ne_zero _)) (congrArg Prod.snd h)
    · intro c hc
      have h : (X 0 : MvPolynomial (Fin 2) ℚ)^2*c = X 0 := congrArg Prod.snd hc
      have e : X 0*c = 1 := mul_left_cancel₀ (X_ne_zero (R := ℚ) (0 : Fin 2)) (by linear_combination h)
      have := congrArg (eval (fun _ : Fin 2 => (0 : ℚ))) e
      simpa using this
  · dsimp
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · intro a b hab
      exact mul_left_cancel₀ (X_ne_zero _) hab
    · apply twist _ _ _ (Ideal.mem_span_singleton_self _)
      have hh := reg_var ({0} : Set (Fin 3)) 1 (by decide)
      rw [Set.image_singleton] at hh
      exact hh
    · rw [span_twist]
      apply twist _ _ _ (Ideal.subset_span (by simp))
      have hh := reg_var ({0,1} : Set (Fin 3)) 2 (by decide)
      rw [Set.image_pair] at hh
      exact hh
    · intro h
      have hr := (reg_mod _ _).mp h.2.1 (X 1) (by
        exact Ideal.mem_span_singleton'.mpr ⟨X 2,by ring⟩)
      obtain ⟨c,hc⟩ := Ideal.mem_span_singleton'.mp hr
      have := congrArg (eval (fun _ : Fin 3 => (1 : ℚ))) hc
      simpa using this
