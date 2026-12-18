import OMAStatements.S_mo_376465

open OMA.S_mo_376465
open scoped Pointwise

namespace OMA.P_mo_376465

variable {R K A : Type*} [CommRing R] [IsDomain R] [Field K] [Ring A]
  [Algebra R K] [Algebra K A] [Algebra R A] [IsScalarTower R K A]
  [IsFractionRing R K] [IsNoetherianRing R]

def leftStab (L : Submodule R A) : Subalgebra R A where
  carrier := {a | ∀ x ∈ L, a * x ∈ L}
  mul_mem' := by intro a b ha hb x hx; rw [mul_assoc]; exact ha _ (hb _ hx)
  add_mem' := by intro a b ha hb x hx; rw [add_mul]; exact L.add_mem (ha _ hx) (hb _ hx)
  zero_mem' := by intro x hx; simp
  one_mem' := by intro x hx; simpa using hx
  algebraMap_mem' := by intro r x hx; rw [← Algebra.smul_def]; exact L.smul_mem r hx

def prodL (O D : Subalgebra R A) : Submodule R A := O.toSubmodule * D.toSubmodule

lemma left_le (O D : Subalgebra R A) : O.toSubmodule ≤ prodL O D := by
  intro x hx
  simpa only [prodL, mul_one] using Submodule.mul_mem_mul (M := O.toSubmodule) (N := D.toSubmodule) hx (D.one_mem : (1 : A) ∈ D.toSubmodule)

lemma right_le (O D : Subalgebra R A) : D.toSubmodule ≤ prodL O D := by
  intro x hx
  simpa only [prodL, one_mul] using Submodule.mul_mem_mul (M := O.toSubmodule) (N := D.toSubmodule) (O.one_mem : (1 : A) ∈ O.toSubmodule) hx

lemma prod_stable (O D : Subalgebra R A) : RightStable D (prodL O D) := by
  intro x hx a ha
  change x ∈ O.toSubmodule * D.toSubmodule at hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro p hp q hq; rw [mul_assoc]; exact Submodule.mul_mem_mul hp (D.mul_mem hq ha)
  · intro p q hp hq; rw [add_mul]; exact Submodule.add_mem _ hp hq

lemma prod_full (O D : Subalgebra R A) (hO : IsOrder K O) (hD : IsOrder K D) :
    FullLattice K (prodL O D) := by
  refine ⟨hO.1.mul hD.1, top_le_iff.mp ?_⟩
  rw [← hO.2]
  exact Submodule.span_mono (left_le O D)

lemma stab_eq (O D : Subalgebra R A) (hO : IsMaximalOrder K O) (hD : IsOrder K D) :
    leftStab (prodL O D) = O := by
  have hle : O ≤ leftStab (prodL O D) := by
    intro a ha x hx
    change x ∈ O.toSubmodule * D.toSubmodule at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro p hp q hq; rw [← mul_assoc]; exact Submodule.mul_mem_mul (O.mul_mem ha hp) hq
    · intro p q hp hq; rw [mul_add]; exact Submodule.add_mem _ hp hq
  have hsub : (leftStab (prodL O D)).toSubmodule ≤ prodL O D := by
    intro a ha
    have h := ha 1 (left_le O D O.one_mem)
    simpa using h
  apply hO.2 _ ⟨(prod_full O D hO.1 hD).1.of_le hsub, top_le_iff.mp ?_⟩ hle
  rw [← hO.1.2]
  exact Submodule.span_mono hle

lemma form (D : Subalgebra R A) (hD : IsOrder K D) (L M : Submodule R A)
    (hDL : D.toSubmodule ≤ L) (hL : RightStable D L)
    (e : L ≃ₗ[R] M)
    (he : ∀ (x : L) (a : D),
      (e ⟨(x : A) * (a : A), hL x x.property a a.property⟩ : A) =
        (e x : A) * (a : A)) :
    ∀ x : L, (e x : A) = (e ⟨1, hDL D.one_mem⟩ : A) * x := by
  intro x
  obtain ⟨t, ht⟩ := multiple_mem_span_of_mem_localization_span
    (nonZeroDivisors R) K (D.toSubmodule : Set A) (x : A) (by rw [hD.2]; trivial)
  rw [Submodule.span_eq] at ht
  have ht0 : (t : R) ≠ 0 := nonZeroDivisors.ne_zero t.property
  have htK : algebraMap R K (t : R) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 ht0
  have h := he ⟨1, hDL D.one_mem⟩ ⟨(t : R) • (x : A), ht⟩
  have heq : (⟨(1 : A) * ((t : R) • (x : A)), hL _ (hDL D.one_mem) _ ht⟩ : L) =
      (t : R) • x := by ext; simp
  change (e ⟨1 * ((t : R) • (x : A)), _⟩ : A) = _ at h
  rw [heq, map_smul] at h
  change (t : R) • (e x : A) = _ at h
  rw [mul_smul_comm] at h
  apply smul_right_injective A htK
  simpa only [algebraMap_smul] using h

lemma equiv_of_common (D O P : Subalgebra R A) (hD : IsOrder K D)
    (hO : IsMaximalOrder K O) (hP : IsMaximalOrder K P) (M : Submodule R A)
    (he : RightEquivalent D (prodL O D) M (prod_stable O D))
    (hf : RightEquivalent D (prodL P D) M (prod_stable P D)) : Conjugate O P := by
  obtain ⟨e, he⟩ := he
  obtain ⟨f, hf⟩ := hf
  let g := e.trans f.symm
  have hg : ∀ (x : prodL O D) (a : D),
      (g ⟨(x : A) * (a : A), prod_stable O D x x.property a a.property⟩ : A) =
        (g x : A) * (a : A) := by
    intro x a
    have h := hf (g x) a
    have hh := he x a
    have h₂ : f (g x) = e x := by simp [g]
    rw [h₂, ← hh] at h
    have h₃ : f (g ⟨(x : A) * (a : A), prod_stable O D x x.property a a.property⟩) =
        f ⟨(g x : A) * (a : A), prod_stable P D _ (g x).property a a.property⟩ :=
      Subtype.ext (by simpa [g] using h.symm)
    exact congrArg Subtype.val (f.injective h₃)
  have hgs : ∀ (x : prodL P D) (a : D),
      (g.symm ⟨(x : A) * (a : A), prod_stable P D x x.property a a.property⟩ : A) =
        (g.symm x : A) * (a : A) := by
    intro x a
    have h := hg (g.symm x) a
    have hh : g ⟨(g.symm x : A) * (a : A), prod_stable O D _ (g.symm x).property a a.property⟩ =
        ⟨(x : A) * (a : A), prod_stable P D x x.property a a.property⟩ := Subtype.ext (by simpa using h)
    rw [← hh, LinearEquiv.symm_apply_apply]
  let u : A := g ⟨1, right_le O D D.one_mem⟩
  let v : A := g.symm ⟨1, right_le P D D.one_mem⟩
  have hu : ∀ x : prodL O D, (g x : A) = u * x := form D hD _ _ (right_le O D) _ g hg
  have hv : ∀ x : prodL P D, (g.symm x : A) = v * x := form D hD _ _ (right_le P D) _ g.symm hgs
  have huv : u * v = 1 := by simpa [v] using (hu (g.symm ⟨1, right_le P D D.one_mem⟩)).symm
  have hvu : v * u = 1 := by simpa [u] using (hv (g ⟨1, right_le O D D.one_mem⟩)).symm
  refine ⟨⟨u, v, huv, hvu⟩, fun x => ?_⟩
  rw [← stab_eq O D hO hD, ← stab_eq P D hP hD]
  change (∀ z ∈ prodL O D, x * z ∈ prodL O D) ↔
    (∀ z ∈ prodL P D, u * x * v * z ∈ prodL P D)
  constructor
  · intro h z hz
    have hmem := (g ⟨x * (g.symm ⟨z,hz⟩ : A), h _ (g.symm ⟨z,hz⟩).property⟩).property
    rw [hu] at hmem
    change u * (x * (g.symm ⟨z,hz⟩ : A)) ∈ prodL P D at hmem
    simpa only [hv, mul_assoc] using hmem
  · intro h z hz
    have hmem := (g.symm ⟨u * x * v * (g ⟨z,hz⟩ : A), h _ (g ⟨z,hz⟩).property⟩).property
    rw [hv] at hmem
    change v * (u * x * v * (g ⟨z,hz⟩ : A)) ∈ prodL O D at hmem
    rw [hu] at hmem
    simp only [← mul_assoc] at hmem
    rw [hvu, one_mul, mul_assoc x v u, hvu, mul_one] at hmem
    exact hmem

end OMA.P_mo_376465

open OMA.P_mo_376465

theorem OMA.solution : type_of% @OMA.S_mo_376465.main := by
  classical
  intro K _ _ A _ _ _ _ _ _ _ H
  by_cases hex : ∃ O : Subalgebra (NumberField.RingOfIntegers K) A, IsMaximalOrder K O
  · obtain ⟨D, hD⟩ := hex
    obtain ⟨S, _, hS⟩ := H D hD.1
    let T := S.filter fun M => ∃ O : Subalgebra (NumberField.RingOfIntegers K) A,
      IsMaximalOrder K O ∧ RightEquivalent D (prodL O D) M (prod_stable O D)
    have hT : ∀ M : T, ∃ O : Subalgebra (NumberField.RingOfIntegers K) A,
      IsMaximalOrder K O ∧ RightEquivalent D (prodL O D) M (prod_stable O D) :=
      fun M => (Finset.mem_filter.mp M.property).2
    choose P hP hP' using hT
    refine ⟨T.attach.image P, ?_, ?_⟩
    · intro P' h
      obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp h
      exact hP M
    · intro O hO
      obtain ⟨M, hM, he⟩ := hS _ (prod_full O D hO.1 hD.1) (prod_stable O D)
      let m : T := ⟨M, Finset.mem_filter.mpr ⟨hM, O, hO, he⟩⟩
      exact ⟨P m, Finset.mem_image.mpr ⟨m, Finset.mem_attach _ _, rfl⟩,
        equiv_of_common D O (P m) hD.1 hO (hP m) M he (hP' m)⟩
  · exact ⟨∅, by simp, fun O hO => (hex ⟨O,hO⟩).elim⟩
