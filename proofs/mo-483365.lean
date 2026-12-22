import OMAStatements.S_mo_483365
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic

open OMA.S_mo_483365
open CliffordAlgebra

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483365.main) := by
  classical
  intro h
  let V := Fin 3 → ℝ
  let q : QuadraticForm ℝ V := QuadraticMap.proj 0 0
  let e (i : Fin 3) : V := Pi.single i 1
  let d (i : Fin 3) : Module.Dual ℝ V := LinearMap.proj i
  have hd (i j : Fin 3) : d i (e j) = if j = i then 1 else 0 := by
    change e j i = _
    simp [e, Pi.single_apply, eq_comm]
  have hq (v : V) : q v = v 0 * v 0 := rfl
  let F : CliffordAlgebra q →ₐ[ℝ] ℝ :=
    CliffordAlgebra.lift q ⟨d 0, fun v => by change v 0 * v 0 = q v; exact (hq v).symm⟩
  have hF (v : V) : F (ι q v) = v 0 := by
    simp only [F, lift_ι_apply]
    rfl
  have he (i j : Fin 3) : e j i = if j = i then 1 else 0 := hd i j
  let b := ((Pi.basisFun ℝ (Fin 3)).ExteriorAlgebra.map
    (CliffordAlgebra.equivExterior q).symm).reindex (Fintype.equivFin (Finset (Fin 3)))
  obtain ⟨ps, hp⟩ := h ℝ V q _ 2 b (by decide)
  let A : CliffordAlgebra q := 1 + ι q (e 1) * ι q (e 2)
  let B : CliffordAlgebra q := ι q (e 0) * ι q (e 2)
  let x (t : ℝ) := A + t • B
  have hx (t : ℝ) (ht : t ≠ 0) : ∃ l : List V, l.length = 2 ∧
      vectorProduct q l = x t := by
    let v := e 0 + t⁻¹ • e 1
    refine ⟨[v, v + t • e 2], rfl, ?_⟩
    have hv : q v = 1 := by
      rw [hq]
      change (e 0 0 + t⁻¹ * e 1 0) * (e 0 0 + t⁻¹ * e 1 0) = 1
      norm_num [he, Fin.ext_iff]
    have htv : t • ι q v = t • ι q (e 0) + ι q (e 1) := by
      simp [v, smul_add, smul_smul, ht]
    simp only [vectorProduct, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, map_add, map_smul, mul_add, ι_sq_scalar, hv, map_one, mul_smul_comm]
    rw [← smul_mul_assoc, htv, add_mul, smul_mul_assoc]
    simp only [x, A, B]
    abel
  have hz : ∀ p ∈ ps, MvPolynomial.eval (fun i => b.repr A i) p = 0 := by
    intro p hmem
    have hc : Continuous (fun t : ℝ => MvPolynomial.eval (fun i => b.repr (x t) i) p) := by
      apply (MvPolynomial.continuous_eval p).comp
      apply continuous_pi
      intro i
      simp only [x, map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      fun_prop
    have hclosed : IsClosed {t : ℝ | MvPolynomial.eval (fun i => b.repr (x t) i) p = 0} :=
      isClosed_eq hc continuous_const
    have hs : ({0}ᶜ : Set ℝ) ⊆ {t : ℝ | MvPolynomial.eval (fun i => b.repr (x t) i) p = 0} :=
      fun t ht => (hp (x t)).2 (hx t (by simpa using ht)) p hmem
    have hh := hclosed.closure_subset_iff.mpr hs
    rw [(dense_compl_singleton (0 : ℝ)).closure_eq] at hh
    have hh0 := hh (Set.mem_univ (0 : ℝ))
    simpa [x] using hh0
  obtain ⟨l, hl, hprod⟩ := (hp A).1 hz
  obtain ⟨v, w, rfl⟩ := List.length_eq_two.mp hl
  have hw : ι q v * ι q w = A := by simpa [vectorProduct] using hprod
  have hvw : v 0 * w 0 = 1 := by
    have hf := congrArg F hw
    simpa [A, hF, he] using hf
  let D (i : Fin 3) : CliffordAlgebra q →ₗ[ℝ] CliffordAlgebra q :=
    contractLeft (d i)
  have hD (i j : Fin 3) (a b : V) :
      F (D i (D j (ι q a * ι q b))) = a j * b i - b j * a i := by
    simp only [D, contractLeft_ι_mul, contractLeft_ι, map_sub, map_smul,
      contractLeft_algebraMap, mul_zero, sub_zero]
    simp only [Algebra.smul_def, map_mul, AlgHom.commutes, d, LinearMap.proj_apply]
    change a j * b i - a i * b j = a j * b i - b j * a i
    ring
  have hA (i j : Fin 3) :
      F (D i (D j A)) = e 1 j * e 2 i - e 2 j * e 1 i := by
    simp only [A, map_add, D, contractLeft_one, map_zero, zero_add]
    exact hD i j _ _
  have hh (i j : Fin 3) : v j * w i - w j * v i =
      e 1 j * e 2 i - e 2 j * e 1 i := by
    rw [← hD i j v w, hw, hA]
  have h01 := hh 1 0
  have h02 := hh 2 0
  have h12 := hh 2 1
  norm_num [he, Fin.ext_iff] at h01 h02 h12
  have hv0 : v 0 ≠ 0 := by intro hz; simp [hz] at hvw
  have hc : v 0 * (v 1 * w 2 - w 1 * v 2) = 0 := by
    linear_combination v 1 * h02 - v 2 * h01
  rw [h12, mul_one] at hc
  exact hv0 hc
