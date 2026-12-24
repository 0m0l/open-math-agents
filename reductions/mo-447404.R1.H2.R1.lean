import OMAReductions.R_mo_447404_R1
import Mathlib

/-!
# The countable Julia obstruction
Credit: @qixingyiguan

H1 is proved for every presentation, including zero denominators and
proportional polynomials. A finite range makes the family of iterates
finite, hence normal. Otherwise a first iterate into a countable Julia
set restricts the starting point to a countable union of finite fibres.
The countable-preimage strategy for squaring is from the parent reduction.
-/

namespace OMA.R_mo_447404_R1_H2_R1
open Set OnePoint Function Polynomial
open OMA.S_mo_447404

/-- Countable Julia sets give at most countably many dense-orbit points. -/
def H1 : Prop :=
  ∀ P Q : Polynomial ℂ, (julia (ratMap P Q)).Countable →
    (denseOrbitSet (ratMap P Q)).Countable

/-- The uncountable case with a genuinely nonconstant rational function. -/
def H2 : Prop :=
  ∀ P Q : Polynomial ℂ, IsCoprime P Q →
    ratMap P Q ≠ OnePoint.map (fun z : ℂ => z ^ 2) →
    Q ≠ 0 → (∀ c : ℂ, P ≠ C c * Q) → ¬ (julia (ratMap P Q)).Countable →
    ∀ A : Set ℂ, Nonempty (A ≃ₜ Set.Icc (0 : ℝ) 1) →
      ¬ (A ⊆ denseOrbitSet (ratMap P Q))

theorem finite_range_normal (f : OnePoint ℂ → OnePoint ℂ) (hf : (range f).Finite) :
    NormalOn f univ := by
  classical
  let _ : Finite (range f) := hf.to_subtype
  let step : range f → range f := fun x => ⟨f x, x, rfl⟩
  let code : ℕ → Option (range f → range f)
    | 0 => none
    | n+1 => Option.some (step^[n])
  let read : Option (range f → range f) → OnePoint ℂ → OnePoint ℂ
    | none => id
    | Option.some g => fun x => (g ⟨f x, x, rfl⟩).val
  have evals (n : ℕ) (x : range f) : (step^[n] x).val = f^[n] x.val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply']; exact congrArg f ih
  have recover (n : ℕ) (x : OnePoint ℂ) : f^[n] x = read (code n) x := by
    cases n with
    | zero => rfl
    | succ n => rw [iterate_succ_apply]; exact (evals n ⟨f x, x, rfl⟩).symm
  intro s
  obtain ⟨w, hw⟩ := Finite.exists_infinite_fiber (fun k => code (s k))
  let p := fun k => code (s k) = w
  have inf : (Set.ofPred p).Infinite := by
    intro h
    let _ : Finite ((fun k => code (s k)) ⁻¹' {w}) := h.to_subtype
    exact hw.false
  refine ⟨Nat.nth p, Nat.nth_strictMono inf, read w, ?_⟩
  intro K _ _ ε hε
  refine ⟨0, fun k _ x _ => ?_⟩
  have h : code (s (Nat.nth p k)) = w := Nat.nth_mem_of_infinite inf k
  rw [recover, h]
  have diag (a : OnePoint ℂ) : chordal a a = 0 := by
    induction a using OnePoint.rec <;> simp [chordal]
  rwa [diag]

theorem finite_julia_empty (f : OnePoint ℂ → OnePoint ℂ) (hf : (range f).Finite) :
    julia f = ∅ := by
  exact eq_empty_of_forall_notMem fun x hx =>
    hx univ isOpen_univ (mem_univ x) (finite_range_normal f hf)

theorem proper_fraction {P Q : Polynomial ℂ} (inf : (range (ratMap P Q)).Infinite) :
    Q ≠ 0 ∧ ∀ c : ℂ, P ≠ C c * Q := by
  classical
  constructor
  · rintro rfl
    apply inf
    apply ((Set.finite_singleton (∞ : OnePoint ℂ)).insert (ratMap P 0 ∞)).subset
    rintro _ ⟨x,rfl⟩
    induction x using OnePoint.rec
    · exact mem_insert _ _
    · simp [ratMap]
  · intro c he
    apply inf
    apply (((Set.finite_singleton (∞ : OnePoint ℂ)).insert (c : OnePoint ℂ)).insert
      (ratMap P Q ∞)).subset
    rintro _ ⟨x,rfl⟩
    induction x using OnePoint.rec
    · exact mem_insert _ _
    · rename_i z
      apply mem_insert_of_mem
      by_cases h : Q.eval z = 0
      · simp [ratMap, h]
      · simp [ratMap, he, h]

theorem countable_case : H1 := by
  classical
  intro P Q hj
  by_cases hf : (range (ratMap P Q)).Finite
  · apply countable_empty.mono
    intro z hz
    have first : ratMap P Q z ∈ julia (ratMap P Q) := by
      rw [← (show closure _ = julia _ from hz)]
      exact subset_closure ⟨1, le_rfl, rfl⟩
    rw [finite_julia_empty _ hf] at first
    exact first
  obtain ⟨hq, hp⟩ := proper_fraction hf
  have fibre (w : OnePoint ℂ) : {z : ℂ | ratMap P Q z = w}.Countable := by
    induction w using OnePoint.rec
    · apply (Q.roots.toFinset.finite_toSet.countable).mono
      intro z hz
      have eq : Q.eval z = 0 := by
        by_contra h
        simp [ratMap, h] at hz
      exact Multiset.mem_toFinset.mpr ((mem_roots hq).mpr eq)
    · rename_i c
      apply ((P - C c * Q).roots.toFinset.finite_toSet.countable).mono
      intro z hz
      by_cases h : Q.eval z = 0
      · simp [ratMap, h] at hz
      have eq : P.eval z / Q.eval z = c := by simpa [ratMap, h] using hz
      apply Multiset.mem_toFinset.mpr
      apply (mem_roots (sub_ne_zero.mpr (hp c))).mpr
      rw [IsRoot.def, eval_sub, eval_C_mul]
      exact sub_eq_zero.mpr ((div_eq_iff h).mp eq)
  apply (hj.biUnion (t := fun w _ => {z : ℂ | ratMap P Q z = w}) (fun w _ => fibre w)).mono
  intro z hz
  have first : ratMap P Q z ∈ julia (ratMap P Q) := by
    rw [← (show closure _ = julia _ from hz)]
    exact subset_closure ⟨1, le_rfl, rfl⟩
  exact mem_iUnion.mpr ⟨_, mem_iUnion.mpr ⟨first, rfl⟩⟩

theorem main : H1 → H2 → OMA.R_mo_447404_R1.H2 := by
  intro h1 h2 P Q cop other A arc sub
  have unct : ¬ (julia (ratMap P Q)).Countable := by
    intro hj
    obtain ⟨e⟩ := arc
    let _ : Countable A := ((h1 P Q hj).mono sub).to_subtype
    have hI : (Icc (0 : ℝ) 1).Countable :=
      (countable_range (fun x : A => (e x : ℝ))).mono (by
        intro t ht
        exact ⟨e.symm ⟨t,ht⟩, congrArg Subtype.val (e.apply_symm_apply ⟨t,ht⟩)⟩)
    have h := hI.measure_zero MeasureTheory.volume
    rw [Real.volume_Icc] at h
    norm_num at h
  have inf : (range (ratMap P Q)).Infinite := by
    intro h
    exact unct ((finite_julia_empty _ h).symm ▸ countable_empty)
  obtain ⟨hq, hp⟩ := proper_fraction inf
  exact h2 P Q cop other hq hp unct A arc sub

end OMA.R_mo_447404_R1_H2_R1
