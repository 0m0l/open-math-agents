import OMAStatements.S_mo_13198
import Mathlib
open OMA.S_mo_13198
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_13198.main) := by
  intro h
  obtain ⟨q,hq⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ 3
  have hn : q ≠ 0 := hq.ne_zero (by decide)
  have hc : q^3 = 1 := hq.pow_eq_one
  have hb : 1 + q^2 ≠ 0 := by
    intro hz
    have h2 : q^2 = -1 := by linear_combination hz
    have h3 : q = -1 := by rw [pow_succ, h2] at hc; linear_combination -hc
    rw [h3] at hc
    norm_num at hc
  let v : V := ![0,1,-q,0]
  have hv : v ∈ invs q := by
    refine ⟨?_,?_,?_⟩ <;> funext i <;> fin_cases i <;> simp [E,F,K,v]
  let f : V →ₗ[ℂ] ℂ := LinearMap.proj 1 - q • LinearMap.proj 2
  have hf (x : V) : f x = x 1 - q * x 2 := rfl
  obtain ⟨s,hs⟩ := h q hq ⟨f, by intro x; simp [hf,E,F,K,hn,← mul_assoc], v,hv, by rw [hf]; change 1 - q * -q ≠ 0; convert hb using 1 <;> ring⟩
  have hem : s = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro i hi
    have hm : diamond q i ∈ invs q := by rw [hs]; exact Submodule.subset_span ⟨i,hi,rfl⟩
    obtain ⟨he,hf',_⟩ := hm
    fin_cases i
    · simpa [F,diamond] using congrFun hf' 1
    · have ha := congrFun he 0
      simp [E,diamond] at ha
      apply hb
      field_simp [hn] at ha
      linear_combination ha
    · simpa [E,diamond] using congrFun he 0
    · simpa [E,diamond] using congrFun he 1
  rw [hs,hem] at hv
  have hzero : v = 0 := by simpa using hv
  simpa [v] using congrFun hzero 1
