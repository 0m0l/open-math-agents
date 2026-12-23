import OMAReductions.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1_H2_R1_H2_R1

open Polynomial

/-! The evaluations at the three integral points 0, 1, -1 are nonzero integers.
The proof of this lower bound does not require reciprocity. -/

private lemma norm_prod_linear (s : Multiset ℂ) (w : ℂ) :
    ‖(s.map (fun z => w - z)).prod‖ = (s.map (fun z => ‖w-z‖)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

private lemma linear_bound {f : ℤ[X]} (mon : f.Monic) (irr : Irreducible f)
    (deg : 2 ≤ f.natDegree) (a : ℤ) :
    1 ≤ ((f.map (algebraMap ℤ ℂ)).roots.map (fun z => ‖(a : ℂ) - z‖)).prod := by
  have hn : f.eval a ≠ 0 := by
    intro he
    have div : X - C a ∣ f := dvd_iff_isRoot.mpr he
    have d := natDegree_le_of_dvd ((irreducible_X_sub_C a).dvd_symm irr div)
      (X_sub_C_ne_zero a)
    rw [natDegree_X_sub_C] at d
    omega
  let φ := algebraMap ℤ ℂ
  have eq := (IsAlgClosed.splits (f.map φ)).eval_eq_prod_roots_of_monic
    (mon.map φ) (φ a)
  rw [eval_map_apply] at eq
  have eq' := congrArg (fun z : ℂ => ‖z‖) eq
  change ‖φ (f.eval a)‖ = ‖((f.map φ).roots.map (fun z => φ a - z)).prod‖ at eq'
  rw [norm_prod_linear] at eq'
  simp only [φ, algebraMap_int_eq, Int.coe_castRingHom, Complex.norm_intCast] at eq'
  rw [algebraMap_int_eq, ← eq']
  exact_mod_cast Int.one_le_abs hn

theorem OMA.solution : OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f mon irr deg k
  let s := (f.map (algebraMap ℤ ℂ)).roots
  have zero : 1 ≤ (s.map (fun z => ‖z‖)).prod := by
    simpa [s] using linear_bound mon irr deg 0
  have one : 1 ≤ (s.map (fun z => ‖1 - z‖)).prod := by
    simpa [s] using linear_bound mon irr deg 1
  have neg : 1 ≤ (s.map (fun z => ‖-1 - z‖)).prod := by
    simpa [s] using linear_bound mon irr deg (-1)
  have factor : (fun z : ℂ => ‖z ^ 2 - 1‖) =
      fun z => ‖1 - z‖ * ‖-1 - z‖ := by
    funext z
    rw [← norm_mul, show (1 - z) * (-1 - z) = z ^ 2 - 1 by ring]
  rw [Multiset.prod_map_mul, factor, Multiset.prod_map_mul,
      Multiset.prod_map_pow, Multiset.prod_map_pow]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le one neg)
    (one_le_pow₀ (one_le_pow₀ zero))
