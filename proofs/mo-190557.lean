import OMAStatements.S_mo_190557
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal

open OMA.S_mo_190557 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_190557.main := by
  classical
  intro h
  let R := LaurentSeries ℤ
  let I : Ideal R := Ideal.span {2}
  let Q := R ⧸ I
  have hI : I ≠ ⊤ := by
    intro he
    have hm : (1 : R) ∈ I := by rw [he]; trivial
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hm
    have hc := congrArg (fun s : R => s.coeff (0 : ℤ)) ha
    rw [show (2 : R) = 1 + 1 by norm_num, mul_add, mul_one,
      HahnSeries.coeff_add, HahnSeries.coeff_one, if_pos rfl] at hc
    omega
  letI : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hI
  let q := Ideal.Quotient.mk I
  let p : R[X] := X ^ 2 - C x
  let g : Q[X] := X ^ 2 - C (q x)
  let B := AdjoinRoot g
  have hg : g.Monic := monic_X_pow_sub_C _ (by decide)
  have hgn : g.natDegree = 2 := natDegree_X_pow_sub_C
  letI : Nontrivial B := ⟨⟨1, 0, by
    change AdjoinRoot.mk g 1 ≠ 0
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt hg one_ne_zero
    rw [natDegree_one, hgn]
    decide⟩⟩
  let k : R →+* B := (AdjoinRoot.of g).comp q
  letI : Algebra R B := k.toAlgebra
  have hq : q (2 : R) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hb : (2 : B) = 0 := by
    rw [← map_ofNat k]
    change AdjoinRoot.of g (q 2) = 0
    rw [hq, map_zero]
  let b : B := AdjoinRoot.root g
  have hbroot : b ^ 2 = k x := by
    have hh := AdjoinRoot.eval₂_root g
    change (X ^ 2 - C (q x)).eval₂ (AdjoinRoot.of g) b = 0 at hh
    change b ^ 2 = AdjoinRoot.of g (q x)
    simpa only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] using hh
  let D := DualNumber B
  let z : D := TrivSqZeroExt.inl b
  let e : D := DualNumber.eps
  have hz : z ^ 2 = algebraMap R D x := by
    change (TrivSqZeroExt.inlHom B B b) ^ 2 =
      TrivSqZeroExt.inlHom B B (k x)
    rw [← map_pow, hbroot]
  have h2 : (2 : D) = 0 := by
    rw [← map_ofNat (TrivSqZeroExt.inlHom B B), hb, map_zero]
  have he : e ^ 2 = 0 := DualNumber.eps_pow_two
  have hz' : (z + e) ^ 2 = algebraMap R D x := by
    rw [add_sq, h2, zero_mul, zero_mul, add_zero, he, add_zero, hz]
  have hp₁ : p.eval₂ (Algebra.ofId R D) z = 0 := by
    change p.eval₂ (algebraMap R D) z = 0
    simpa only [p, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] using hz
  have hp₂ : p.eval₂ (Algebra.ofId R D) (z + e) = 0 := by
    change p.eval₂ (algebraMap R D) (z + e) = 0
    simpa only [p, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] using hz'
  let f₁ := AdjoinRoot.liftAlgHom p (Algebra.ofId R D) z hp₁
  let f₂ := AdjoinRoot.liftAlgHom p (Algebra.ofId R D) (z + e) hp₂
  let π := TrivSqZeroExt.fstHom R B B
  have hn : IsNilpotent (RingHom.ker (π : D →+* B)) := by
    refine ⟨2, ?_⟩
    exact TrivSqZeroExt.kerIdeal_sq B B
  have hc : π.comp f₁ = π.comp f₂ := by
    apply AdjoinRoot.algHom_ext
    simp [f₁, f₂, π, z, e, TrivSqZeroExt.fst_add]
    change b = b + 0
    rw [add_zero]
  letI : Algebra.Etale R (AdjoinRoot p) := h
  have hf := Algebra.FormallyUnramified.lift_unique' π hn f₁ f₂ hc
  have hr := AlgHom.congr_fun hf (AdjoinRoot.root p)
  have hr' : z = z + e := by simpa [f₁, f₂] using hr
  have hs := congrArg TrivSqZeroExt.snd hr'
  change (0 : B) = 0 + 1 at hs
  rw [zero_add] at hs
  exact zero_ne_one hs
