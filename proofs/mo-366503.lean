import OMAStatements.S_mo_366503

open OMA.S_mo_366503
open MvPolynomial

namespace OMA.P_mo_366503

abbrev A := MvPolynomial (Fin 4) ℂ
abbrev B := MvPolynomial (Fin 2) ℂ

noncomputable def g : Fin 4 → B :=
  ![X 0 * (X 0 - X 1), X 0 * (X 0 - 2 * X 1),
    (X 0 - X 1) * (X 0 - 2 * X 1), X 1 ^ 2]

lemma hg (i : Fin 4) : (g i).IsHomogeneous 2 := by
  have ht : (X 0 : B).IsHomogeneous 1 := isHomogeneous_X _ _
  have hs : (X 1 : B).IsHomogeneous 1 := isHomogeneous_X _ _
  have h2 : (2 * X 1 : B).IsHomogeneous 1 := by simpa only [two_mul] using hs.add hs
  fin_cases i
  · exact ht.mul (ht.sub hs)
  · exact ht.mul (ht.sub h2)
  · exact (ht.sub hs).mul (ht.sub h2)
  · exact isHomogeneous_X_pow _ _

lemma commute (p : A) (d : ℕ) :
    aeval g (homogeneousComponent d p) = homogeneousComponent (2*d) (aeval g p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c =>
    have h : (monomial m c : A).IsHomogeneous m.degree := isHomogeneous_monomial _ rfl
    have h' := h.aeval g hg
    rw [homogeneousComponent_of_mem h, homogeneousComponent_of_mem h']
    by_cases he : d = m.degree
    · simp [he]
    · have hne : 2*d ≠ 2*m.degree := by omega
      simp [he, hne]
  | add p q hp hq => simp only [map_add, hp, hq]

noncomputable def P : Ideal A := RingHom.ker (aeval g).toRingHom

noncomputable def pt : Fin 4 → ℂ := ![0, 0, 0, 1]

noncomputable def ts (i : Fin 4) : Fin 2 → ℂ :=
  ![(if i.val = 0 then 2 else if i.val = 1 then 1 else 0), (if i.val = 3 then 0 else 1)]

lemma agree (i j : Fin 4) (h : j ≠ i) :
    eval (ts i) (g j) = pt j := by
  fin_cases i <;> fin_cases j <;> norm_num [g, ts, pt, Matrix.cons_val_two, Matrix.cons_val_three] at *

lemma vanishes (f : A) (hf : f ∈ P) (i : Fin 4) (hi : i ∉ f.vars) :
    eval pt f = 0 := by
  have hz : aeval g f = 0 := RingHom.mem_ker.mp hf
  have hv : eval (ts i) (aeval g f) = 0 := by rw [hz, map_zero]
  rw [← aeval_eq_eval, comp_aeval_apply] at hv
  rw [aeval_eq_eval] at hv
  rw [← hv]
  apply eval₂Hom_congr' rfl _ rfl
  intro j hj _
  exact (agree i j (by intro he; subst j; exact hi hj)).symm

noncomputable def q : A := (X 0 - X 1)^2 - (2 * X 0 - X 1) * X 3

lemma q_mem : q ∈ P := by
  change aeval g q = 0
  simp only [q, map_sub, map_add, map_pow, map_mul, map_ofNat, aeval_X]
  simp [g, Matrix.cons_val_two, Matrix.cons_val_three]
  ring

lemma q_ne : q ≠ 0 := by
  intro h
  have e := congrArg (eval (![0,1,0,0] : Fin 4 → ℂ)) h
  norm_num [q, Matrix.cons_val_three] at e

lemma q_supported : q ∈ supported ℂ (({0,1,3} : Finset (Fin 4)) : Set (Fin 4)) := by
  let S := supported ℂ (({0,1,3} : Finset (Fin 4)) : Set (Fin 4))
  have h0 : X 0 ∈ S := X_mem_supported.mpr (by simp)
  have h1 : X 1 ∈ S := X_mem_supported.mpr (by simp)
  have h3 : X 3 ∈ S := X_mem_supported.mpr (by simp)
  have h2 : (2 : A) ∈ S := by simpa only [one_add_one_eq_two] using S.add_mem S.one_mem S.one_mem
  exact S.sub_mem (S.pow_mem (S.sub_mem h0 h1) 2)
    (S.mul_mem (S.sub_mem (S.mul_mem h2 h0) h1) h3)

lemma circuit_proper {C : Finset (Fin 4)} (h : IsCircuit P C) :
    ∃ i : Fin 4, i ∉ C := by
  by_contra! hn
  have he : C = Finset.univ := Finset.eq_univ_of_forall hn
  subst C
  have hs : ({0,1,3} : Finset (Fin 4)) ⊂ Finset.univ := by decide
  exact q_ne (h.2 _ hs q ⟨q_mem, q_supported⟩)

lemma circ_le : circuitIdeal P ≤ RingHom.ker (eval pt) := by
  apply Ideal.span_le.mpr
  intro f hf
  obtain ⟨C, hc, hm, _, _⟩ := hf
  obtain ⟨i, hi⟩ := circuit_proper hc
  exact RingHom.mem_ker.mpr (vanishes f hm.1 i
    (fun h => hi (mem_supported.mp hm.2 h)))

noncomputable def r : A := X 0 - 2 * X 1 + X 2 - 2 * X 3

lemma r_mem : r ∈ P := by
  change aeval g r = 0
  simp only [r, map_sub, map_add, map_pow, map_mul, map_ofNat, aeval_X]
  simp [g, Matrix.cons_val_two, Matrix.cons_val_three]
  ring

lemma r_not : r ∉ RingHom.ker (eval pt) := by
  intro h
  have hh := RingHom.mem_ker.mp h
  norm_num [r, pt, Matrix.cons_val_two, Matrix.cons_val_three] at hh

end OMA.P_mo_366503

open OMA.P_mo_366503

theorem OMA.solution : type_of% @OMA.S_mo_366503.main := by
  refine ⟨P, RingHom.ker_isPrime _, ?_, ?_⟩
  · intro f hf d
    change aeval g f = 0 at hf
    change aeval g (homogeneousComponent d f) = 0
    rw [commute, hf, map_zero]
  · intro h
    have hl := (RingHom.ker_isPrime (eval pt)).radical_le_iff.mpr circ_le
    rw [h] at hl
    exact r_not (hl r_mem)
