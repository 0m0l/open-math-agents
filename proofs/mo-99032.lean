import OMAStatements.S_mo_99032
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

open OMA.S_mo_99032
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_99032.main := by
  intro R _ _ n hn
  classical
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (α := R)
  letI : I.IsMaximal := hI
  let K := R ⧸ I
  letI : Field K := Ideal.Quotient.field I
  letI : Algebra R K := inferInstanceAs (Algebra R (R ⧸ I))
  let rk : FiniteProjective R → ℤ := fun P => Module.finrank K (K ⊗[R] P)
  let v : Presentation R →+* ℤ := MvPolynomial.eval rk
  have hv : Ideal.span (Set.ofPred (Relation (R := R))) ≤ RingHom.ker v := by
    apply Ideal.span_le.mpr
    intro a ha
    change Relation a at ha
    change a ∈ RingHom.ker v
    rw [RingHom.mem_ker]
    cases ha with
    | iso P Q e =>
      have h := (e.baseChange R K _ _).finrank_eq
      simp only [v, map_sub, MvPolynomial.eval_X, sub_eq_zero, rk]
      exact_mod_cast h
    | add P Q S e =>
      have h := ((e.baseChange R K _ _).trans (TensorProduct.prodRight R K K P Q)).finrank_eq
      rw [Module.finrank_prod] at h
      simp only [v, map_sub, map_add, MvPolynomial.eval_X, sub_eq_zero, rk]
      exact_mod_cast h
    | mul P Q S e =>
      have h := ((e.baseChange R K _ _).trans (TensorProduct.AlgebraTensorModule.distribBaseChange R K P Q)).finrank_eq
      rw [Module.finrank_tensorProduct (R := K) (S := K)] at h
      simp only [v, map_sub, map_mul, MvPolynomial.eval_X, sub_eq_zero, rk]
      exact_mod_cast h
    | one =>
      have h := (TensorProduct.AlgebraTensorModule.rid R K K).finrank_eq
      rw [Module.finrank_self] at h
      simp only [v, map_sub, map_one, MvPolynomial.eval_X, sub_eq_zero, rk]
      exact_mod_cast h
  let rankMap : KZero R →+* ℤ :=
    Ideal.Quotient.lift _ v (fun a ha => RingHom.mem_ker.mp (hv ha))
  constructor
  intro g
  let p := Polynomial.cyclotomic n ℤ
  let f := rankMap.comp g
  have h := congrArg f (AdjoinRoot.eval₂_root p)
  rw [Polynomial.hom_eval₂, map_zero] at h
  have hf : f.comp (AdjoinRoot.of p) = RingHom.id ℤ := Subsingleton.elim _ _
  rw [hf, Polynomial.eval₂_id] at h
  exact (ne_of_gt (Polynomial.cyclotomic_pos hn (f (AdjoinRoot.root p)))) h
