import OMAStatements.S_mo_323921
import Mathlib

-- Problem: mo-323921
-- Upstream: https://mathoverflow.net/questions/323921
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_323921
open OMA.S_mo_323921 Module

lemma sg (n : ℕ) : inSemigroup n ↔ (n = 0 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ 10 ≤ n) := by
  constructor
  · rintro ⟨a,b,c,d,rfl⟩
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> by_cases hd : d = 0 <;> omega
  · intro h
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : 15 ≤ n
      · obtain ⟨a,b,c,d,he⟩ := ih (n-5) (by omega) (by omega)
        exact ⟨a+1,b,c,d,by omega⟩
      have : n = 0 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨0,0,0,0,rfl⟩
      · exact ⟨1,0,0,0,rfl⟩
      · exact ⟨0,1,0,0,rfl⟩
      · exact ⟨0,0,1,0,rfl⟩
      · exact ⟨0,0,0,1,rfl⟩
      · exact ⟨2,0,0,0,rfl⟩
      · exact ⟨1,1,0,0,rfl⟩
      · exact ⟨0,2,0,0,rfl⟩
      · exact ⟨1,0,0,1,rfl⟩
      · exact ⟨0,0,2,0,rfl⟩

lemma si (z : ℤ) : inSemigroupInt z ↔ z = 0 ∨ (5 ≤ z ∧ z ≤ 8) ∨ 10 ≤ z := by
  simp only [inSemigroupInt, sg]
  constructor
  · rintro ⟨n,h,g⟩
    omega
  · intro h
    exact ⟨z.toNat,by omega,by omega⟩

lemma hom (d : ℤ) (v : Fin 5 → ℚ) : v ∈ HomSub d ↔
    (∀ i, ¬ inSemigroupInt (genWeight i + d) → v i = 0) ∧
    v 1 = v 0 + v 2 ∧ v 4 = v 1 + v 3 := by
  change (_ ∧ syzMat.mulVec v = 0) ↔ _
  apply and_congr_right
  intro _
  simp [funext_iff, Fin.forall_fin_succ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, syzMat]
  constructor
  · rintro ⟨a,b,c⟩
    constructor <;> linarith
  · rintro ⟨a,b⟩
    refine ⟨?_,?_,?_⟩ <;> linarith

lemma jac (c : Fin 4 → ℚ) : jacMat.mulVecLin c =
    ![-c 0 + 2*c 1 - c 2, -c 0 + c 1 + c 2 - c 3, -c 1 + 2*c 2 - c 3,
      3*c 0 - c 2 - c 3, 2*c 0 + c 1 - 2*c 3] := by
  change jacMat.mulVec c = _
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, jacMat] <;> ring

lemma der (d : ℤ) (c : Fin 4 → ℚ) : c ∈ DerSub d ↔
    ∀ j, ¬ inSemigroupInt (varWeight j + d) → c j = 0 := Iff.rfl

lemma incl (d : ℤ) : JacSub d ≤ HomSub d := by
  rintro _ ⟨c,hc,rfl⟩
  rw [hom,jac]
  change c ∈ DerSub d at hc
  simp [der, Fin.forall_fin_succ, varWeight, si] at hc
  rcases hc with ⟨a,b,e,f⟩
  refine ⟨?_, by simp; ring, by simp; ring⟩
  intro i hi
  fin_cases i <;> simp [genWeight,si] at hi ⊢
  · rw [a (by omega) (by omega) (by omega), b (by omega) (by omega) (by omega), e (by omega) (by omega) (by omega)]
    norm_num
  · rw [a (by omega) (by omega) (by omega), b (by omega) (by omega) (by omega), e (by omega) (by omega) (by omega), f (by omega) (by omega) (by omega)]
    norm_num
  · rw [b (by omega) (by omega) (by omega), e (by omega) (by omega) (by omega), f (by omega) (by omega) (by omega)]
    norm_num
  · rw [a (by omega) (by omega) (by omega), e (by omega) (by omega) (by omega), f (by omega) (by omega) (by omega)]
    norm_num
  · rw [a (by omega) (by omega) (by omega), b (by omega) (by omega) (by omega), f (by omega) (by omega) (by omega)]
    norm_num

lemma dim {n : ℕ} (S : Submodule ℚ (Fin 5 → ℚ)) (p : Fin n → Fin 5)
    (inj : ∀ v ∈ S, (∀ i, v (p i) = 0) → v = 0)
    (sur : ∀ x : Fin n → ℚ, ∃ v ∈ S, ∀ i, v (p i) = x i) :
    finrank ℚ S = n := by
  let f : S →ₗ[ℚ] (Fin n → ℚ) :=
    { toFun := fun v i => v.val (p i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro v w h
      apply sub_eq_zero.mp
      apply Subtype.ext
      apply inj _ (v-w).property
      intro i
      exact sub_eq_zero.mpr (congrFun h i)
    · intro x
      obtain ⟨v,hv,h⟩ := sur x
      exact ⟨⟨v,hv⟩,funext h⟩
  simpa using (LinearEquiv.ofBijective f hf).finrank_eq

lemma rankEq (d : ℤ) : finrank ℚ (T1Space d) + finrank ℚ (JacSub d) =
    finrank ℚ (HomSub d) := by
  rw [← (Submodule.comapSubtypeEquivOfLe (incl d)).finrank_eq]
  exact Submodule.finrank_quotient_add_finrank _

lemma low (d : ℤ) (hd : d < -10) : finrank ℚ (T1Space d) = 0 := by
  have hz : HomSub d = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    obtain ⟨h,a,b⟩ := (hom d v).mp hv
    simp [Fin.forall_fin_succ, genWeight, si] at h
    obtain ⟨h0,h1,h2,h3,h4⟩ := h
    change v = 0
    by_cases g : d = -11
    · specialize h0 (by omega) (by omega) (by omega)
      specialize h1 (by omega) (by omega) (by omega)
      specialize h2 (by omega) (by omega) (by omega)
      specialize h3 (by omega) (by omega) (by omega)
      ext i
      fin_cases i <;> simp <;> linarith
    have hh : d = -12 ∨ d = -13 ∨ d = -14 ∨ d = -15 ∨ d = -16 ∨ d < -16 := by omega
    rcases hh with rfl|rfl|rfl|rfl|rfl|hh
    · specialize h1 (by omega) (by omega) (by omega)
      specialize h2 (by omega) (by omega) (by omega)
      specialize h3 (by omega) (by omega) (by omega)
      specialize h4 (by omega) (by omega) (by omega)
      ext i
      fin_cases i <;> simp <;> linarith
    · specialize h0 (by omega) (by omega) (by omega)
      specialize h2 (by omega) (by omega) (by omega)
      specialize h3 (by omega) (by omega) (by omega)
      specialize h4 (by omega) (by omega) (by omega)
      ext i
      fin_cases i <;> simp <;> linarith
    · specialize h0 (by omega) (by omega) (by omega)
      specialize h1 (by omega) (by omega) (by omega)
      specialize h3 (by omega) (by omega) (by omega)
      specialize h4 (by omega) (by omega) (by omega)
      ext i
      fin_cases i <;> simp <;> linarith
    · specialize h0 (by omega) (by omega) (by omega)
      specialize h1 (by omega) (by omega) (by omega)
      specialize h2 (by omega) (by omega) (by omega)
      specialize h4 (by omega) (by omega) (by omega)
      ext i
      fin_cases i <;> simp <;> linarith
    · specialize h0 (by omega) (by omega) (by omega)
      specialize h1 (by omega) (by omega) (by omega)
      specialize h2 (by omega) (by omega) (by omega)
      specialize h3 (by omega) (by omega) (by omega)
      ext i
      fin_cases i <;> simp <;> linarith
    · specialize h0 (by omega) (by omega) (by omega)
      specialize h1 (by omega) (by omega) (by omega)
      specialize h2 (by omega) (by omega) (by omega)
      specialize h3 (by omega) (by omega) (by omega)
      specialize h4 (by omega) (by omega) (by omega)
      ext i
      fin_cases i <;> simp <;> linarith
  have h := rankEq d
  have hdim : finrank ℚ (HomSub d) = 0 := by simp [hz]
  rw [hdim] at h
  simp at h
  exact h.1

lemma degree0 : finrank ℚ (T1Space (-10)) = 1 := by
  have hh : finrank ℚ (HomSub (-10)) = 1 := by
    apply dim _ ![3]
    · intro v hv h
      simp [hom, Fin.forall_fin_succ, genWeight, si] at hv
      simp at h
      ext i
      fin_cases i <;> simp <;> linarith
    · intro x
      refine ⟨![0, 0, 0, x 0, x 0], ?_, ?_⟩
      · simp [hom, Fin.forall_fin_succ, genWeight, si]
      · simp [Fin.forall_fin_succ]
  have hj : finrank ℚ (JacSub (-10)) = 0 := by
    have hz : DerSub (-10) = ⊥ := by
      apply eq_bot_iff.mpr
      intro c hc
      simp [der, Fin.forall_fin_succ, varWeight, si] at hc
      change c = 0
      ext i
      fin_cases i <;> simp <;> linarith
    unfold JacSub
    rw [hz, Submodule.map_bot]
    simp
  have he := rankEq (-10)
  omega

lemma degree1 : finrank ℚ (T1Space (-9)) = 1 := by
  have hh : finrank ℚ (HomSub (-9)) = 1 := by
    apply dim _ ![3]
    · intro v hv h
      simp [hom, Fin.forall_fin_succ, genWeight, si] at hv
      simp at h
      ext i
      fin_cases i <;> simp <;> linarith
    · intro x
      refine ⟨![0, 0, 0, x 0, x 0], ?_, ?_⟩
      · simp [hom, Fin.forall_fin_succ, genWeight, si]
      · simp [Fin.forall_fin_succ]
  have hj : finrank ℚ (JacSub (-9)) = 0 := by
    have hz : DerSub (-9) = ⊥ := by
      apply eq_bot_iff.mpr
      intro c hc
      simp [der, Fin.forall_fin_succ, varWeight, si] at hc
      change c = 0
      ext i
      fin_cases i <;> simp <;> linarith
    unfold JacSub
    rw [hz, Submodule.map_bot]
    simp
  have he := rankEq (-9)
  omega

lemma degree2 : finrank ℚ (T1Space (-8)) = 1 := by
  have hh : finrank ℚ (HomSub (-8)) = 2 := by
    apply dim _ ![2, 3]
    · intro v hv h
      simp [hom, Fin.forall_fin_succ, genWeight, si] at hv
      simp [Fin.forall_fin_succ] at h
      ext i
      fin_cases i <;> simp <;> linarith
    · intro x
      refine ⟨![0, x 0, x 0, x 1, x 0 + x 1], ?_, ?_⟩
      · simp [hom, Fin.forall_fin_succ, genWeight, si]
      · simp [Fin.forall_fin_succ]
  have hj : finrank ℚ (JacSub (-8)) = 1 := by
    apply dim _ ![1]
    · rintro _ ⟨c,hc,rfl⟩ h
      change c ∈ DerSub (-8) at hc
      simp [der, Fin.forall_fin_succ, varWeight, si] at hc
      rw [jac] at h
      simp at h
      rw [jac]
      ext i
      fin_cases i <;> simp <;> linarith
    · intro x
      let c : Fin 4 → ℚ := ![0, 0, 0, (-1) * x 0]
      refine ⟨jacMat.mulVecLin c, ⟨c, ?_, rfl⟩, ?_⟩
      · change c ∈ DerSub (-8)
        simp [der, Fin.forall_fin_succ, varWeight, si, c]
      · rw [jac]
        simp [c, Fin.forall_fin_succ]
  have he := rankEq (-8)
  omega

lemma degree3 : finrank ℚ (T1Space (-7)) = 1 := by
  have hh : finrank ℚ (HomSub (-7)) = 2 := by
    apply dim _ ![0, 2]
    · intro v hv h
      simp [hom, Fin.forall_fin_succ, genWeight, si] at hv
      simp [Fin.forall_fin_succ] at h
      ext i
      fin_cases i <;> simp <;> linarith
    · intro x
      refine ⟨![x 0, x 0 + x 1, x 1, -(x 0 + x 1), 0], ?_, ?_⟩
      · simp [hom, Fin.forall_fin_succ, genWeight, si]
      · simp [Fin.forall_fin_succ]
  have hj : finrank ℚ (JacSub (-7)) = 1 := by
    apply dim _ ![0]
    · rintro _ ⟨c,hc,rfl⟩ h
      change c ∈ DerSub (-7) at hc
      simp [der, Fin.forall_fin_succ, varWeight, si] at hc
      rw [jac] at h
      simp at h
      rw [jac]
      ext i
      fin_cases i <;> simp <;> linarith
    · intro x
      let c : Fin 4 → ℚ := ![0, 0, (-1) * x 0, 0]
      refine ⟨jacMat.mulVecLin c, ⟨c, ?_, rfl⟩, ?_⟩
      · change c ∈ DerSub (-7)
        simp [der, Fin.forall_fin_succ, varWeight, si, c]
      · rw [jac]
        simp [c, Fin.forall_fin_succ]
  have he := rankEq (-7)
  omega

lemma degree4 : finrank ℚ (T1Space (-6)) = 1 := by
  have hh : finrank ℚ (HomSub (-6)) = 2 := by
    apply dim _ ![0, 2]
    · intro v hv h
      simp [hom, Fin.forall_fin_succ, genWeight, si] at hv
      simp [Fin.forall_fin_succ] at h
      ext i
      fin_cases i <;> simp <;> linarith
    · intro x
      refine ⟨![x 0, x 0 + x 1, x 1, 0, x 0 + x 1], ?_, ?_⟩
      · simp [hom, Fin.forall_fin_succ, genWeight, si]
      · simp [Fin.forall_fin_succ]
  have hj : finrank ℚ (JacSub (-6)) = 1 := by
    apply dim _ ![0]
    · rintro _ ⟨c,hc,rfl⟩ h
      change c ∈ DerSub (-6) at hc
      simp [der, Fin.forall_fin_succ, varWeight, si] at hc
      rw [jac] at h
      simp at h
      rw [jac]
      ext i
      fin_cases i <;> simp <;> linarith
    · intro x
      let c : Fin 4 → ℚ := ![0, (1/2) * x 0, 0, 0]
      refine ⟨jacMat.mulVecLin c, ⟨c, ?_, rfl⟩, ?_⟩
      · change c ∈ DerSub (-6)
        simp [der, Fin.forall_fin_succ, varWeight, si, c]
      · rw [jac]
        simp [c, Fin.forall_fin_succ]
  have he := rankEq (-6)
  omega

lemma degree5 : finrank ℚ (T1Space (-5)) = 1 := by
  have hh : finrank ℚ (HomSub (-5)) = 2 := by
    apply dim _ ![0, 3]
    · intro v hv h
      simp [hom, Fin.forall_fin_succ, genWeight, si] at hv
      simp [Fin.forall_fin_succ] at h
      ext i
      fin_cases i <;> simp <;> linarith
    · intro x
      refine ⟨![x 0, x 0, 0, x 1, x 0 + x 1], ?_, ?_⟩
      · simp [hom, Fin.forall_fin_succ, genWeight, si]
      · simp [Fin.forall_fin_succ]
  have hj : finrank ℚ (JacSub (-5)) = 1 := by
    apply dim _ ![0]
    · rintro _ ⟨c,hc,rfl⟩ h
      change c ∈ DerSub (-5) at hc
      simp [der, Fin.forall_fin_succ, varWeight, si] at hc
      rw [jac] at h
      simp at h
      rw [jac]
      ext i
      fin_cases i <;> simp <;> linarith
    · intro x
      let c : Fin 4 → ℚ := ![(-1) * x 0, 0, 0, 0]
      refine ⟨jacMat.mulVecLin c, ⟨c, ?_, rfl⟩, ?_⟩
      · change c ∈ DerSub (-5)
        simp [der, Fin.forall_fin_succ, varWeight, si, c]
      · rw [jac]
        simp [c, Fin.forall_fin_succ]
  have he := rankEq (-5)
  omega

lemma degree6 : finrank ℚ (T1Space (-4)) = 2 := by
  have hh : finrank ℚ (HomSub (-4)) = 2 := by
    apply dim _ ![0, 3]
    · intro v hv h
      simp [hom, Fin.forall_fin_succ, genWeight, si] at hv
      simp [Fin.forall_fin_succ] at h
      ext i
      fin_cases i <;> simp <;> linarith
    · intro x
      refine ⟨![x 0, 0, -x 0, x 1, x 1], ?_, ?_⟩
      · simp [hom, Fin.forall_fin_succ, genWeight, si]
      · simp [Fin.forall_fin_succ]
  have hj : finrank ℚ (JacSub (-4)) = 0 := by
    have hz : DerSub (-4) = ⊥ := by
      apply eq_bot_iff.mpr
      intro c hc
      simp [der, Fin.forall_fin_succ, varWeight, si] at hc
      change c = 0
      ext i
      fin_cases i <;> simp <;> linarith
    unfold JacSub
    rw [hz, Submodule.map_bot]
    simp
  have he := rankEq (-4)
  omega

lemma degree7 : finrank ℚ (T1Space (-3)) = 1 := by
  have hh : finrank ℚ (HomSub (-3)) = 2 := by
    apply dim _ ![2, 3]
    · intro v hv h
      simp [hom, Fin.forall_fin_succ, genWeight, si] at hv
      simp [Fin.forall_fin_succ] at h
      ext i
      fin_cases i <;> simp <;> linarith
    · intro x
      refine ⟨![0, x 0, x 0, x 1, x 0 + x 1], ?_, ?_⟩
      · simp [hom, Fin.forall_fin_succ, genWeight, si]
      · simp [Fin.forall_fin_succ]
  have hj : finrank ℚ (JacSub (-3)) = 1 := by
    apply dim _ ![1]
    · rintro _ ⟨c,hc,rfl⟩ h
      change c ∈ DerSub (-3) at hc
      simp [der, Fin.forall_fin_succ, varWeight, si] at hc
      rw [jac] at h
      simp at h
      rw [jac]
      ext i
      fin_cases i <;> simp <;> linarith
    · intro x
      let c : Fin 4 → ℚ := ![0, 0, 0, (-1) * x 0]
      refine ⟨jacMat.mulVecLin c, ⟨c, ?_, rfl⟩, ?_⟩
      · change c ∈ DerSub (-3)
        simp [der, Fin.forall_fin_succ, varWeight, si, c]
      · rw [jac]
        simp [c, Fin.forall_fin_succ]
  have he := rankEq (-3)
  omega

lemma degree8 : finrank ℚ (T1Space (-2)) = 1 := by
  have hh : finrank ℚ (HomSub (-2)) = 3 := by
    apply dim _ ![0, 2, 3]
    · intro v hv h
      simp [hom, Fin.forall_fin_succ, genWeight, si] at hv
      simp [Fin.forall_fin_succ] at h
      ext i
      fin_cases i <;> simp <;> linarith
    · intro x
      refine ⟨![x 0, x 0 + x 1, x 1, x 2, x 0 + x 1 + x 2], ?_, ?_⟩
      · simp [hom, Fin.forall_fin_succ, genWeight, si]
      · simp [Fin.forall_fin_succ]
  have hj : finrank ℚ (JacSub (-2)) = 2 := by
    apply dim _ ![0, 1]
    · rintro _ ⟨c,hc,rfl⟩ h
      change c ∈ DerSub (-2) at hc
      simp [der, Fin.forall_fin_succ, varWeight, si] at hc
      rw [jac] at h
      simp [Fin.forall_fin_succ] at h
      rw [jac]
      ext i
      fin_cases i <;> simp <;> linarith
    · intro x
      let c : Fin 4 → ℚ := ![0, 0, (-1) * x 0, (-1) * x 0 + (-1) * x 1]
      refine ⟨jacMat.mulVecLin c, ⟨c, ?_, rfl⟩, ?_⟩
      · change c ∈ DerSub (-2)
        simp [der, Fin.forall_fin_succ, varWeight, si, c]
      · rw [jac]
        simp [c, Fin.forall_fin_succ]
  have he := rankEq (-2)
  omega

lemma high (d : ℤ) (hd : -1 ≤ d) : finrank ℚ (T1Space d) = 0 := by
  have sur : ∀ x : Fin 3 → ℚ, ∃ v ∈ JacSub d, ∀ i, v (![0,2,3] i) = x i := by
    intro x
    have hh : d = -1 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 0 ∨ 5 ≤ d := by omega
    rcases hh with h|h|h|h|h|h|h
    · let c : Fin 4 → ℚ := ![0, (3/5) * x 0 + (1/5) * x 1 + (-1/5) * x 2, (1/5) * x 0 + (2/5) * x 1 + (-2/5) * x 2, (-1/5) * x 0 + (-2/5) * x 1 + (-3/5) * x 2]
      refine ⟨jacMat.mulVecLin c, ⟨c, ?_, rfl⟩, ?_⟩
      · intro i hi
        fin_cases i <;> simp [varWeight, si] at hi <;> first | omega | rfl
      · rw [jac]
        simp [c, Fin.forall_fin_succ]; (repeat' first | apply And.intro | ring1)
    · let c : Fin 4 → ℚ := ![(1/8) * x 0 + (1/4) * x 1 + (3/8) * x 2, (3/4) * x 0 + (1/2) * x 1 + (1/4) * x 2, (3/8) * x 0 + (3/4) * x 1 + (1/8) * x 2, 0]
      refine ⟨jacMat.mulVecLin c, ⟨c, ?_, rfl⟩, ?_⟩
      · intro i hi
        fin_cases i <;> simp [varWeight, si] at hi <;> first | omega | rfl
      · rw [jac]
        simp [c, Fin.forall_fin_succ]; (repeat' first | apply And.intro | ring1)
    · let c : Fin 4 → ℚ := ![(-1/7) * x 0 + (-2/7) * x 1 + (2/7) * x 2, (3/7) * x 0 + (-1/7) * x 1 + (1/7) * x 2, 0, (-3/7) * x 0 + (-6/7) * x 1 + (-1/7) * x 2]
      refine ⟨jacMat.mulVecLin c, ⟨c, ?_, rfl⟩, ?_⟩
      · intro i hi
        fin_cases i <;> simp [varWeight, si] at hi <;> first | omega | rfl
      · rw [jac]
        simp [c, Fin.forall_fin_succ]; (repeat' first | apply And.intro | ring1)
    · let c : Fin 4 → ℚ := ![(-1/2) * x 0 + (-1/6) * x 1 + (1/6) * x 2, 0, (-1/2) * x 0 + (1/6) * x 1 + (-1/6) * x 2, (-1) * x 0 + (-2/3) * x 1 + (-1/3) * x 2]
      refine ⟨jacMat.mulVecLin c, ⟨c, ?_, rfl⟩, ?_⟩
      · intro i hi
        fin_cases i <;> simp [varWeight, si] at hi <;> first | omega | rfl
      · rw [jac]
        simp [c, Fin.forall_fin_succ]; (repeat' first | apply And.intro | ring1)
    · let c : Fin 4 → ℚ := ![0, (3/5) * x 0 + (1/5) * x 1 + (-1/5) * x 2, (1/5) * x 0 + (2/5) * x 1 + (-2/5) * x 2, (-1/5) * x 0 + (-2/5) * x 1 + (-3/5) * x 2]
      refine ⟨jacMat.mulVecLin c, ⟨c, ?_, rfl⟩, ?_⟩
      · intro i hi
        fin_cases i <;> simp [varWeight, si] at hi <;> first | omega | rfl
      · rw [jac]
        simp [c, Fin.forall_fin_succ]; (repeat' first | apply And.intro | ring1)
    · let c : Fin 4 → ℚ := ![0, (3/5) * x 0 + (1/5) * x 1 + (-1/5) * x 2, (1/5) * x 0 + (2/5) * x 1 + (-2/5) * x 2, (-1/5) * x 0 + (-2/5) * x 1 + (-3/5) * x 2]
      refine ⟨jacMat.mulVecLin c, ⟨c, ?_, rfl⟩, ?_⟩
      · intro i hi
        fin_cases i <;> simp [varWeight, si] at hi <;> omega
      · rw [jac]
        simp [c, Fin.forall_fin_succ]; (repeat' first | apply And.intro | ring1)
    · let c : Fin 4 → ℚ := ![0, (3/5) * x 0 + (1/5) * x 1 + (-1/5) * x 2, (1/5) * x 0 + (2/5) * x 1 + (-2/5) * x 2, (-1/5) * x 0 + (-2/5) * x 1 + (-3/5) * x 2]
      refine ⟨jacMat.mulVecLin c, ⟨c, ?_, rfl⟩, ?_⟩
      · intro i hi
        fin_cases i <;> simp [varWeight, si] at hi <;> omega
      · rw [jac]
        simp [c, Fin.forall_fin_succ]; (repeat' first | apply And.intro | ring1)
  have inj : ∀ v ∈ HomSub d, (∀ i, v (![0,2,3] i) = 0) → v = 0 := by
    intro v hv h
    obtain ⟨_,a,b⟩ := (hom d v).mp hv
    simp [Fin.forall_fin_succ] at h
    ext i
    fin_cases i <;> simp <;> linarith
  have hj := dim (JacSub d) ![0,2,3] (fun v hv => inj v (incl d hv)) sur
  have hh := dim (HomSub d) ![0,2,3] inj (by
    intro x
    obtain ⟨v,hv,h⟩ := sur x
    exact ⟨v,incl d hv,h⟩)
  have he := rankEq d
  omega

lemma total : (∑ k ∈ Finset.range 9, finrank ℚ (T1Space ((k : ℤ) - 10))) = 10 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  change 0 + finrank ℚ (T1Space (-10)) +
    finrank ℚ (T1Space (-9)) +
    finrank ℚ (T1Space (-8)) +
    finrank ℚ (T1Space (-7)) +
    finrank ℚ (T1Space (-6)) +
    finrank ℚ (T1Space (-5)) +
    finrank ℚ (T1Space (-4)) +
    finrank ℚ (T1Space (-3)) +
    finrank ℚ (T1Space (-2)) = 10
  rw [degree0, degree1, degree2, degree3, degree4, degree5, degree6, degree7, degree8]


end OMA.Aux_mo_323921

open OMA.S_mo_323921 OMA.Aux_mo_323921

theorem OMA.solution : type_of% @OMA.S_mo_323921.main := by
  refine ⟨⟨sg, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, incl, ?_, total⟩, ?_⟩
  · intro n hn
    rw [sg, sg]
    omega
  · refine ⟨{1,2,3,4,9}, by decide, ?_⟩
    intro n
    simp [sg]
    omega
  · apply Matrix.ext
    intro i j
    rw [Matrix.transpose_apply, Matrix.neg_apply]
    fin_cases i <;> fin_cases j <;> simp [beMatrix]
  · ext i : 1
    fin_cases i <;> simp [beMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, curveGens] <;> ring
  · apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    fin_cases i <;> fin_cases j <;> simp [syzMat, jacMat, Fin.sum_univ_succ] <;> norm_num
  · refine ⟨{0,2,3,4,5}, by decide, ?_⟩
    intro k
    simp [sg, Fin.forall_fin_succ]
    omega
  · intro d hd
    exact hd.elim (low d) (high d)
  · intro n p t l g hg ht hl he
    rw [total] at hl
    omega
