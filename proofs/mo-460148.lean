import OMAStatements.S_mo_460148

open OMA.S_mo_460148

namespace OMA.P_mo_460148
open Matrix
abbrev E (i j : Fin 2) : Mat := Matrix.single i j 1

lemma comm_mem (a b : Mat) : a*b-b*a ∈ Commutators Mat :=
  Submodule.subset_span ⟨a,b,rfl⟩

lemma one_units : E 0 0 + E 1 1 = (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [E, Matrix.single, Matrix.one_apply]

lemma scalar_decomp (x : Mat) :
    x - ((x 0 0 + x 1 1)/2) • (1 : Mat) ∈ Commutators Mat := by
  have h01 : E 0 1 ∈ Commutators Mat := by
    simpa [E] using comm_mem (E 0 0) (E 0 1)
  have h10 : E 1 0 ∈ Commutators Mat := by
    simpa [E] using comm_mem (E 1 1) (E 1 0)
  have hdiag : E 0 0 - E 1 1 ∈ Commutators Mat := by
    simpa [E] using comm_mem (E 0 1) (E 1 0)
  convert Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ (x 0 1) h01)
    (Submodule.smul_mem _ (x 1 0) h10)) (Submodule.smul_mem _ ((x 0 0 - x 1 1)/2) hdiag) using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [E, Matrix.single, Matrix.one_apply, Matrix.smul_apply] <;> ring

lemma trace_zero_of_mem (x : Mat) (hx : x ∈ Commutators Mat) : Matrix.trace x = 0 := by
  have h : Commutators Mat ≤ LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℚ ℚ) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,b,rfl⟩
    simp [Matrix.trace_mul_comm a b]
  exact h hx

def inner (a : Mat) : Der Mat :=
  ⟨LinearMap.mulLeft ℚ a - LinearMap.mulRight ℚ a, by
    intro x y
    change a*(x*y)-(x*y)*a = (a*x-x*a)*y + x*(a*y-y*a)
    noncomm_ring⟩

lemma inner_apply (a x : Mat) : (inner a).val x = a*x-x*a := rfl

def innerLin : Mat →ₗ[ℚ] Der Mat where
  toFun := inner
  map_add' a b := by
    apply Subtype.ext
    ext x : 1
    simp [inner_apply, add_mul, mul_add]
    abel
  map_smul' r a := by
    apply Subtype.ext
    ext x : 1
    simp [inner_apply, smul_sub]

lemma inner_bracket (a b : Mat) : inner (a*b-b*a) = bracket (inner a) (inner b) := by
  apply Subtype.ext
  ext x : 1
  change (a*b-b*a)*x-x*(a*b-b*a) =
    a*(b*x-x*b)-(b*x-x*b)*a - (b*(a*x-x*a)-(a*x-x*a)*b)
  noncomm_ring

lemma inner_one : inner (1 : Mat) = 0 := by
  apply Subtype.ext
  ext x : 1
  simp [inner_apply]

lemma inner_surj (d : Der Mat) : ∃ a : Mat, inner a = d := by
  let a := d.val (E 0 0)*E 0 0 + d.val (E 1 0)*E 0 1
  have hunit (i j : Fin 2) : d.val (E i j) = a*(E i j)-(E i j)*a := by
    let x := E i j
    have h0 := d.property x (E 0 0)
    have h1 := d.property x (E 1 0)
    change d.val (x*E 0 0) = d.val x * E 0 0 + x*d.val (E 0 0) at h0
    change d.val (x*E 1 0) = d.val x * E 1 0 + x*d.val (E 1 0) at h1
    have hsum : d.val (x*E 0 0)*E 0 0 + d.val (x*E 1 0)*E 0 1 = d.val x + x*a := by
      rw [h0,h1]
      calc
        _ = d.val x*(E 0 0*E 0 0 + E 1 0*E 0 1) + x*a := by dsimp [a]; noncomm_ring
        _ = _ := by
          rw [show E 0 0*E 0 0 = E 0 0 by simp [E],
              show E 1 0*E 0 1 = E 1 1 by simp [E], one_units, mul_one]
    have ha : a*x = d.val (x*E 0 0)*E 0 0 + d.val (x*E 1 0)*E 0 1 := by
      fin_cases i <;> fin_cases j <;> simp [a, x, add_mul, mul_assoc, E]
    change d.val x = a*x-x*a
    rw [ha, hsum, add_sub_cancel_right]
  refine ⟨a, Subtype.ext ?_⟩
  ext x : 1
  have hx : x = ∑ i : Fin 2, ∑ j : Fin 2, x i j • E i j := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single x]
    simp [E, Matrix.smul_single]
  rw [hx]
  simp only [map_sum, map_smul, inner_apply, ← hunit]

lemma qscalar_bij : Function.Bijective (LinearMap.toSpanSingleton ℚ (HH0 Mat)
    ((Commutators Mat).mkQ (1 : Mat))) := by
  constructor
  · apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro r hr
    change r • (Commutators Mat).mkQ (1 : Mat) = 0 at hr
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hr
    have h := trace_zero_of_mem _ hr
    simpa [Matrix.trace_smul, Matrix.trace_one] using h
  · intro z
    obtain ⟨x,rfl⟩ := (Commutators Mat).mkQ_surjective z
    refine ⟨(x 0 0 + x 1 1)/2, ?_⟩
    have h := scalar_decomp x
    have hq : (Commutators Mat).mkQ (x - ((x 0 0+x 1 1)/2) • (1 : Mat)) = 0 :=
      by rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [map_sub, map_smul, sub_eq_zero] at hq
    exact hq.symm

lemma d_zero (z : HH0 Mat) : karoubiD Mat z = 0 := by
  obtain ⟨r,rfl⟩ := qscalar_bij.2 z
  change karoubiD Mat (r • (Commutators Mat).mkQ (1 : Mat)) = 0
  rw [map_smul]
  simp [karoubiD, Submodule.mkQ_apply, universalD]

lemma f_zero (f : trivialH1 Mat) (d : Der Mat) : f.val d = 0 := by
  obtain ⟨a,rfl⟩ := inner_surj d
  let g := f.val.comp innerLin
  have h : Commutators Mat ≤ LinearMap.ker g := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a,b,rfl⟩
    change f.val (inner (a*b-b*a)) = 0
    rw [inner_bracket]
    exact f.property (inner a) (inner b)
  have hz := h (scalar_decomp a)
  change g (a - ((a 0 0+a 1 1)/2) • (1 : Mat)) = 0 at hz
  rw [map_sub, map_smul] at hz
  have h1 : g 1 = 0 := by change f.val (inner 1) = 0; rw [inner_one, map_zero]
  rw [h1, smul_zero, sub_zero] at hz
  exact hz

end OMA.P_mo_460148

open OMA.P_mo_460148

theorem OMA.solution : type_of% @OMA.S_mo_460148.main := by
  refine ⟨?_, ?_, ?_⟩
  · let e := LinearEquiv.ofBijective _ qscalar_bij
    have h : KaroubiH0 Mat = ⊤ := by
      ext z
      simp [LinearMap.mem_ker, d_zero]
    exact ⟨(LinearEquiv.ofEq _ _ h).trans ((Submodule.topEquiv).trans e.symm)⟩
  · intro d x
    obtain ⟨a,rfl⟩ := inner_surj d
    exact comm_mem a x
  · intro V _ _
    refine ⟨fun e => ?_⟩
    have hz : e.symm (0,1) = 0 := by
      apply Subtype.ext
      ext d
      exact f_zero _ _
    have he := congrArg e hz
    simp at he
