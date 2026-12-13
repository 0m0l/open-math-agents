import OMAStatements.S_mo_460148
import Mathlib

namespace OMA.Aux460148
open OMA.S_mo_460148

noncomputable section

section Aux
open Matrix

def E (i j : Fin 2) : Mat := Matrix.single i j (1:ℚ)

lemma E_mul (i j k l : Fin 2) : E i j * E k l = if j = k then E i l else 0 := by
  unfold E
  by_cases h : j = k
  · subst h; simp
  · simp [h, Matrix.single_mul_single_of_ne]

lemma inner_der (d : Module.End ℚ Mat) (hd : ∀ x y : Mat, d (x * y) = d x * y + x * d y) :
    ∃ a : Mat, ∀ x, d x = a * x - x * a := by
  have h : ∀ i j k l, d (E i j * E k l) = d (E i j) * E k l + E i j * d (E k l) :=
    fun _ _ _ _ => hd _ _
  have hE : ∀ i j, d (E i j) = (d (E 0 0) * E 0 0 + d (E 1 0) * E 0 1) * E i j
      - E i j * (d (E 0 0) * E 0 0 + d (E 1 0) * E 0 1) := by
    have h' : ∀ i j k l p q, d (E i j * E k l) p q = (d (E i j) * E k l + E i j * d (E k l)) p q :=
      fun i j k l p q => by rw [h]
    have P : ∀ i j k l p q, d (E i j * E k l) p q = (d (E i j) * E k l + E i j * d (E k l)) p q := h'
    simp only [Fin.forall_fin_two, E_mul, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two] at P
    simp only [E, Matrix.single_apply] at P
    simp at P
    casesm* _ ∧ _
    intro i j
    ext p q
    fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, E, Matrix.single_apply] <;> linarith
  generalize d (E 0 0) * E 0 0 + d (E 1 0) * E 0 1 = a at hE
  refine ⟨a, fun x => ?_⟩
  have hx : x = x 0 0 • E 0 0 + x 0 1 • E 0 1 + x 1 0 • E 1 0 + x 1 1 • E 1 1 := by
    ext p q
    fin_cases p <;> fin_cases q <;> simp [E, Matrix.single_apply]
  rw [hx]
  simp only [map_add, map_smul, hE, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
  abel
end Aux

section Aux2
open Matrix

lemma comm_mem (x y : Mat) : x * y - y * x ∈ Commutators Mat :=
  Submodule.subset_span ⟨x, y, rfl⟩

lemma comm_le_ker : Commutators Mat ≤ LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℚ ℚ) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, y, rfl⟩
  show Matrix.trace (x * y - y * x) = 0
  rw [Matrix.trace_sub, Matrix.trace_mul_comm x y, sub_self]

lemma trace0_comm (x : Mat) (hx : Matrix.trace x = 0) : x ∈ Commutators Mat := by
  have h : x = x 0 1 • (E 0 0 * E 0 1 - E 0 1 * E 0 0) + x 1 0 • (E 1 0 * E 0 0 - E 0 0 * E 1 0)
      + x 0 0 • (E 0 1 * E 1 0 - E 1 0 * E 0 1) := by
    rw [Matrix.trace_fin_two] at hx
    have h11 : x 1 1 = - x 0 0 := by linarith
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [E, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply, h11]
  rw [h]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (comm_mem _ _))
    (Submodule.smul_mem _ _ (comm_mem _ _))) (Submodule.smul_mem _ _ (comm_mem _ _))

lemma comm_eq : Commutators Mat = LinearMap.ker (Matrix.traceLinearMap (Fin 2) ℚ ℚ) :=
  le_antisymm comm_le_ker (fun x hx => trace0_comm x (by simpa using hx))

lemma decomp (x : Mat) : ∃ z ∈ Commutators Mat, x = (Matrix.trace x / 2) • (1 : Mat) + z := by
  refine ⟨x - (Matrix.trace x / 2) • (1 : Mat), trace0_comm _ ?_, by abel⟩
  simp [Matrix.trace_sub, Matrix.trace_smul]

lemma karoubiD_zero (q : HH0 Mat) : karoubiD Mat q = 0 := by
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    obtain ⟨z, hz, hx⟩ := decomp x
    have h1 : karoubiD Mat (Submodule.Quotient.mk (1 : Mat)) = 0 := by
      simp [karoubiD, universalD]
    have h2 : (Submodule.Quotient.mk z : HH0 Mat) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hz
    rw [hx, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, h2, add_zero, map_smul, h1,
      smul_zero]

lemma part1 : Nonempty (KaroubiH0 Mat ≃ₗ[ℚ] ℚ) := by
  have htop : LinearMap.ker (karoubiD Mat) = ⊤ := LinearMap.ker_eq_top.mpr (LinearMap.ext karoubiD_zero)
  have hs : Function.Surjective (Matrix.traceLinearMap (Fin 2) ℚ ℚ) := fun r =>
    ⟨Matrix.of ![![r, 0], ![0, 0]], by simp [Matrix.trace_fin_two]⟩
  exact ⟨(LinearEquiv.ofTop _ htop).trans
    ((Submodule.quotEquivOfEq _ _ comm_eq).trans (LinearMap.quotKerEquivOfSurjective _ hs))⟩

lemma part2 : ActsTrivially Mat := by
  intro d x
  obtain ⟨a, ha⟩ := inner_der d.val d.property
  rw [ha]
  exact comm_mem a x

def adEnd (b : Mat) : Module.End ℚ Mat := LinearMap.mulLeft ℚ b - LinearMap.mulRight ℚ b

lemma adEnd_mem (b : Mat) : adEnd b ∈ Der Mat := by
  intro x y
  simp [adEnd]
  noncomm_ring

def adD : Mat →ₗ[ℚ] Der Mat where
  toFun b := ⟨adEnd b, adEnd_mem b⟩
  map_add' b c := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    simp [adEnd, add_mul, mul_add]
    abel
  map_smul' r b := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    simp [adEnd, smul_sub]

lemma adD_one : adD (1 : Mat) = 0 := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  simp [adD, adEnd]

lemma adD_comm (x y : Mat) : adD (x * y - y * x) = bracket (adD x) (adD y) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro a
  simp [adD, adEnd, bracket]
  noncomm_ring

lemma H1_zero (f : Der Mat →ₗ[ℚ] HH0 Mat) (hf : f ∈ trivialH1 Mat) (d : Der Mat) : f d = 0 := by
  obtain ⟨a, ha⟩ := inner_der d.val d.property
  have hd : d = adD a := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    simp [adD, adEnd, ha x]
  obtain ⟨z, hz, hx⟩ := decomp a
  have hle : Commutators Mat ≤ LinearMap.ker (f.comp adD) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, y, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply]
    rw [adD_comm]
    exact hf (adD x) (adD y)
  have hz' : f (adD z) = 0 := hle hz
  have h3 : f d = f (adD ((Matrix.trace a / 2) • (1 : Mat) + z)) := by rw [← hx, hd]
  rw [h3, map_add, map_add, map_smul, adD_one, smul_zero, map_zero, zero_add]
  exact hz'

lemma part3 : ∀ (V : Type) [AddCommGroup V] [Module ℚ V],
      IsEmpty ((trivialH1 Mat) ≃ₗ[ℚ] (V × ℚ)) := by
  intro V _ _
  refine ⟨fun e => ?_⟩
  have hs : ∀ g : ↥(trivialH1 Mat), g = 0 := fun g =>
    Subtype.ext (LinearMap.ext fun d => H1_zero g.val g.property d)
  have h : e.symm ((0 : V), (1 : ℚ)) = e.symm 0 := by rw [hs (e.symm _), hs (e.symm 0)]
  have := e.symm.injective h
  simpa using congrArg Prod.snd this
end Aux2

end

end OMA.Aux460148

theorem OMA.solution : type_of% @OMA.S_mo_460148.main :=
  ⟨OMA.Aux460148.part1, OMA.Aux460148.part2, OMA.Aux460148.part3⟩
