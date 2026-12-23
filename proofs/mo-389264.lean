import OMAStatements.S_mo_389264

open OMA.S_mo_389264
open Filter Matrix
open scoped Topology

namespace OMA.P_mo_389264

noncomputable def s (a : ℝ) := Real.sqrt (1 + a^2)

lemma spos (a : ℝ) : 0 < s a := by
  unfold s
  exact Real.sqrt_pos.2 (by positivity)

lemma ssq (a : ℝ) : s a ^ 2 = 1 + a^2 := by
  unfold s
  exact Real.sq_sqrt (by positivity)

lemma sd (a : ℝ) :
    HasDerivAt (fun t => s (a+t)) (a / s a) 0 := by
  have hd := ((hasDerivAt_id (x := (0:ℝ))).const_add a).pow 2
  have hd' := hd.const_add 1
  have hs := hd'.sqrt (by change 1 + (a+0)^2 ≠ 0; positivity)
  convert hs using 1
  · rfl
  · simp [s]
    ring

lemma gd (a : ℝ) :
    HasDerivAt (fun t => (a+t) / s (a+t)) (1 / s a ^ 3) 0 := by
  have hd := ((hasDerivAt_id (x := (0:ℝ))).const_add a).div
    (sd a) (by simpa using (spos a).ne')
  change HasDerivAt (fun t : ℝ => (a+t) / s (a+t))
    ((1 * s (a+0) - (a+0) * (a / s a)) / s (a+0)^2) 0 at hd
  simp only [add_zero, one_mul] at hd
  have he : (s a - a * (a / s a)) / s a ^ 2 = 1 / s a ^ 3 := by
    field_simp [(spos a).ne']
    nlinarith [ssq a]
  rw [he] at hd
  exact hd

noncomputable def f (x : Vec 1) : ℝ := s (x 0)

def h (_ : Vec 1) : Vec 0 := 0

noncomputable def g (x : Vec 1) (_ : Vec 0) : Vec 1 := fun _ => x 0 / s (x 0)

noncomputable def H (x : Vec 1) (_ : Vec 0) : Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ => 1 / s (x 0)^3

def J (_ : Vec 1) : Matrix (Fin 0) (Fin 1) ℝ := 0

lemma derivs : derivatives f h 1 g H J := by
  refine ⟨?_, ?_, ?_⟩
  · intro x p i
    fin_cases i
    simpa [lagrangian, f, g, shift] using sd (x 0)
  · intro x p i j
    fin_cases i
    fin_cases j
    simpa [g, H, shift] using gd (x 0)
  · intro x j
    exact Fin.elim0 j

lemma hp (x : Vec 1) (p : Vec 0) : (H x p).PosDef := by
  have he : H x p = Matrix.diagonal (fun _ : Fin 1 => 1 / s (x 0)^3) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [H]
  rw [he]
  exact Matrix.PosDef.diagonal (fun _ => by have := spos (x 0); positivity)

end OMA.P_mo_389264

open OMA.P_mo_389264

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_389264.main) := by
  intro hm
  have cf : ContDiff ℝ 2 f := by
    unfold f s
    apply ContDiff.sqrt
    · fun_prop
    · intro x
      positivity
  have ch : ContDiff ℝ 2 h := by unfold h; fun_prop
  obtain ⟨α, ha, hn⟩ :=
    hm 1 0 f h 1 (by norm_num) cf ch g H J derivs
      (fun x p => ⟨hp x p, by
        have he : J x * H x p * (J x).transpose = (1 : Matrix (Fin 0) (Fin 0) ℝ) :=
          Subsingleton.elim _ _
        rw [he]
        exact Matrix.PosDef.one⟩)
      ⟨0, 0, rfl, by ext i; simp [g], by
        intro y _
        unfold f s
        apply Real.sqrt_le_sqrt
        simp
        positivity⟩
  obtain ⟨x, p, hx, hp₀, hu, u, v, hh, hg, hmin, ht, ht'⟩ :=
    hn (fun _ => Real.sqrt (2 / α)) 0
  have hz : u 0 = 0 := by
    have he := congrFun hg 0
    simpa [g, (spos (u 0)).ne'] using he
  have hr (k : ℕ) :
      x (k+1) 0 = (1 - α * (1 + (x k 0)^2)) * x k 0 := by
    have he := congrFun (hu k).1 0
    simp [H, g, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.smul_apply] at he
    have hs := spos (x k 0)
    field_simp [hs.ne'] at he
    nlinarith [ssq (x k 0), congrArg (fun q : ℝ => α * q * x k 0) (ssq (x k 0))]
  have hb (k : ℕ) : 2 / α ≤ (x k 0)^2 := by
    induction k with
    | zero =>
      rw [hx]
      exact le_of_eq (Real.sq_sqrt (by positivity)).symm
    | succ k ih =>
      rw [hr]
      have he := (div_le_iff₀ ha).mp ih
      have hc : 1 ≤ (1 - α * (1 + (x k 0)^2))^2 := by
        have hneg : 1 - α * (1 + (x k 0)^2) ≤ -1 := by nlinarith
        nlinarith [sq_nonneg ((1 - α * (1 + (x k 0)^2)) + 1)]
      rw [mul_pow]
      exact ih.trans (le_mul_of_one_le_left (sq_nonneg _) hc)
  have ht0 := (tendsto_pi_nhds.mp ht) (0 : Fin 1)
  have ht1 : Tendsto (fun k => (x k 0)^2) atTop (𝓝 (0:ℝ)) := by
    simpa [hz] using ht0.pow 2
  have := ge_of_tendsto' ht1 hb
  have : 0 < 2 / α := by positivity
  linarith
