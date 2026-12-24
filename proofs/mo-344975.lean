import OMAStatements.S_mo_344975
import Mathlib
open OMA.S_mo_344975 Matrix Filter Topology
private def D : M := !![1,0;0,-1]
private def L (z : ℂ) : X := ⟨(D, ![1,z]), by constructor <;> norm_num [D, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, funext_iff, Fin.forall_fin_two]⟩
private def R (z : ℂ) : X := ⟨(D, ![z,1]), by constructor <;> norm_num [D, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, funext_iff, Fin.forall_fin_two]⟩
private theorem reltrans {p q r : X} (h : relates p q) (k : relates q r) : relates p r := by
  obtain ⟨a,ha,ha',hav⟩ := h
  obtain ⟨b,hb,hb',hbv⟩ := k
  refine ⟨b*a, by simp [ha,hb], ?_, ?_⟩
  · rw [mul_assoc, ha', ← mul_assoc, hb', mul_assoc]
  · rw [← mulVec_mulVec,hav,hbv]
private theorem relsymm {p q : X} (h : relates p q) : relates q p := by
  obtain ⟨a,ha,ha',hav⟩ := h
  have u : IsUnit a.det := ha ▸ isUnit_one
  refine ⟨a⁻¹, by simp [ha], ?_, ?_⟩
  · calc
      a⁻¹ * q.val.1 = a⁻¹ * (q.val.1 * a) * a⁻¹ := by simp [mul_assoc, Matrix.mul_nonsing_inv _ u]
      _ = _ := by rw [← ha', ← mul_assoc, Matrix.nonsing_inv_mul _ u, one_mul]
  · rw [← hav, mulVec_mulVec, Matrix.nonsing_inv_mul _ u, one_mulVec]
private theorem eqvrel {p q : X} (h : Relation.EqvGen relates p q) : relates p q := by
  induction h with
  | rel _ _ h => exact h
  | refl _ => exact ⟨1, by simp, by simp, by simp⟩
  | symm _ _ _ ih => exact relsymm ih
  | trans _ _ _ _ _ ih ik => exact reltrans ih ik

theorem OMA.solution : type_of% @OMA.S_mo_344975.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply IsOpen.inter
    · apply isOpen_ne_fun (f := fun p : M × V => p.1.trace ^ 2) (g := fun p => 4 * p.1.det) <;> simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.det_fin_two] <;> fun_prop
    · exact isOpen_ne_fun continuous_snd (continuous_const (y := (0 : V)))
  · rintro ⟨⟨A,v⟩,hs,hv⟩ g hg hc he
    simp only at *
    have h := congrFun he
    have h0 := h 0
    have h1 := h 1
    have c := congrFun (congrFun hc 0) 1
    have d := congrFun (congrFun hc 1) 0
    have e := congrFun (congrFun hc 0) 0
    simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] at h0 h1 c d e hg
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two] at hs
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> by_contra hn <;> apply hv <;> ext k <;> fin_cases k <;> simp only [Pi.zero_apply] <;> grind +ring
  · intro g p _ hu
    let C (v : V) : M := !![v 0,0;v 1,0]
    have hc (v : V) : C (g.mulVec v) = g * C v := by ext i j; fin_cases i <;> fin_cases j <;> simp [C, mul_apply, mulVec, dotProduct, Fin.sum_univ_two]
    have en (a : M × V) : (energy a : ℂ) = (a.1ᴴ * a.1).trace + ((C a.2)ᴴ * C a.2).trace := by
      simp [energy, C, trace, mul_apply, Fin.sum_univ_two, Complex.normSq_eq_conj_mul_self]; ring
    apply Complex.ofReal_inj.mp
    rw [en,en]
    simp only [hc, conjTranspose_mul, conjTranspose_conjTranspose, Prod.fst, Prod.snd]
    have cancel (a b : M) : a * gᴴ * (g * b) = a * b := by simp [← mul_assoc, mul_assoc a gᴴ g, hu]
    simp only [← mul_assoc, hu, mul_one, one_mul]
    rw [trace_mul_cycle]
    simp [← mul_assoc, hu]
    simp only [mul_assoc _ gᴴ g, hu, mul_one]
  · intro ht
    let f := Quot.mk relates
    have cf : Continuous f := continuous_quot_mk
    have cl : Continuous L := by apply Continuous.subtype_mk; apply Continuous.prodMk continuous_const; apply continuous_pi; intro i; fin_cases i <;> simp [L] <;> fun_prop
    have cr : Continuous R := by apply Continuous.subtype_mk; apply Continuous.prodMk continuous_const; apply continuous_pi; intro i; fin_cases i <;> simp [R] <;> fun_prop
    have eq : ∀ᶠ z : ℂ in 𝓝[≠] 0, f (L z) = f (R z) := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hn : z ≠ 0 := hz
      apply Quot.sound
      refine ⟨!![z,0;0,z⁻¹], ?_, ?_, ?_⟩
      · simp [Matrix.det_fin_two, hn]
      · ext i j; fin_cases i <;> fin_cases j <;> simp [L,R,D,Matrix.mul_apply,Fin.sum_univ_two]
      · ext i; fin_cases i <;> simp [L,R,Matrix.mulVec,dotProduct,Fin.sum_univ_two,hn]
    have hl := (cf.comp cl).continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have hr := (cf.comp cr).continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    have hq := tendsto_nhds_unique (hl.congr' eq) hr
    have hh := Quot.eqvGen_exact hq
    have hrel : relates (L 0) (R 0) := eqvrel hh
    obtain ⟨g,_,hc,hv⟩ := hrel
    have a := congrFun (congrFun hc 1) 0
    have b := congrFun hv 1
    simp [L,R,D,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at a b
    norm_num at a b
    rw [b] at a
    norm_num at a
