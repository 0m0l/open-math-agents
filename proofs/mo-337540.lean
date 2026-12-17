import OMAStatements.S_mo_337540

/-!
The domain `z > -t * x` in coordinates `(t, x, y, z)` is the epigraph of a smooth
function. Dropping `t` gives a dense open set that omits the half-plane
`x = 0, z ≤ 0`. A local Lipschitz graph at a boundary point leaves a nonempty
open region below the graph, which cannot occur for a dense set.
-/

open Set OMA.S_mo_337540

namespace OMA.Mo337540

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def horizontal {m : ℕ} (u : E (m + 1)) : E m :=
  WithLp.toLp 2 fun i : Fin m => u i.castSucc

private def coord {m : ℕ} (i : Fin m) : E m →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin m => ℝ) i

private theorem horizontal_zero (m : ℕ) : horizontal (0 : E (m + 1)) = 0 := rfl

private theorem continuous_horizontal (m : ℕ) :
    Continuous (horizontal : E (m + 1) → E m) :=
  (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun i => (coord i.castSucc).continuous

private theorem not_lipschitz_of_dense_missing_zero {m : ℕ} {Y : Set (E (m + 1))}
    (hd : Dense Y) (h0 : 0 ∉ Y) : ¬ IsLipschitzDomain Y := by
  intro hY
  have hfront : (0 : E (m + 1)) ∈ frontier Y := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨hd 0, subset_closure h0⟩
  obtain ⟨r, hr, F, K, hF, Q, hchart⟩ := hY.2.2 0 hfront
  change Y ∩ Metric.ball 0 r =
    {v | F (horizontal (Q v)) < Q v (Fin.last m)} ∩ Metric.ball 0 r at hchart
  have hF0 : 0 ≤ F 0 := by
    by_contra! h
    apply h0
    have hm : (0 : E (m + 1)) ∈
        {v | F (horizontal (Q v)) < Q v (Fin.last m)} ∩ Metric.ball 0 r :=
      ⟨by
        change F (horizontal (Q 0)) < Q 0 (Fin.last m)
        rwa [map_zero, horizontal_zero, PiLp.zero_apply], Metric.mem_ball_self hr⟩
    exact (hchart.symm ▸ hm).1
  let U : Set (E (m + 1)) :=
    {v | Q v (Fin.last m) < F (horizontal (Q v))} ∩ Metric.ball 0 r
  have hU : IsOpen U := by
    apply IsOpen.inter _ Metric.isOpen_ball
    apply isOpen_lt
    · exact (coord (Fin.last m)).continuous.comp Q.continuous
    · exact hF.continuous.comp ((continuous_horizontal m).comp Q.continuous)
  let w : E (m + 1) := PiLp.single 2 (Fin.last m) (-(r / 2))
  have hw : horizontal w = 0 := by
    ext i
    change (PiLp.single 2 (Fin.last m) (-(r / 2)) : E (m + 1)).ofLp i.castSucc = 0
    rw [PiLp.single_apply, if_neg (Fin.castSucc_ne_last i)]
  have hwlast : w (Fin.last m) = -(r / 2) := by
    change (PiLp.single 2 (Fin.last m) (-(r / 2)) : E (m + 1)).ofLp (Fin.last m) = -(r / 2)
    simp
  have hU_ne : U.Nonempty := by
    refine ⟨Q.symm w, ?_, ?_⟩
    · change Q (Q.symm w) (Fin.last m) < F (horizontal (Q (Q.symm w)))
      rw [Q.apply_symm_apply, hw, hwlast]
      linarith
    · rw [Metric.mem_ball, dist_eq_norm, sub_zero, Q.symm.norm_map]
      change ‖(PiLp.single 2 (Fin.last m) (-(r / 2)) : E (m + 1))‖ < r
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
  obtain ⟨v, hvU, hvY⟩ := hd.inter_open_nonempty U hU hU_ne
  have hv : v ∈ Y ∩ Metric.ball 0 r := ⟨hvY, hvU.2⟩
  have hbelow : Q v (Fin.last m) < F (horizontal (Q v)) := hvU.1
  have habove : F (horizontal (Q v)) < Q v (Fin.last m) := (hchart ▸ hv).1
  exact hbelow.asymm habove

private def graph (u : E 3) : ℝ := -(u 0 * u 1)

private def domain : Set (E 4) := {u | graph (horizontal u) < u (Fin.last 3)}

private theorem graph_smooth : ContDiff ℝ 1 graph := by
  unfold graph
  exact (((coord (0 : Fin 3)).contDiff).mul ((coord (1 : Fin 3)).contDiff)).neg

private theorem domain_connected : IsConnected domain := by
  let A : Set (E 3 × ℝ) := univ ×ˢ Ioi 0
  let f (p : E 3 × ℝ) : E 4 :=
    WithLp.toLp 2 (Fin.snoc (WithLp.ofLp p.1) (p.2 + graph p.1))
  have hA : IsConnected A := isConnected_univ.prod isConnected_Ioi
  have hf : Continuous f := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact continuous_snd.add (graph_smooth.continuous.comp continuous_fst)
    · simp only [Fin.snoc_castSucc]
      exact (coord j).continuous.comp continuous_fst
  have hf_base (p : E 3 × ℝ) : horizontal (f p) = p.1 := by
    ext i
    exact Fin.snoc_castSucc (α := fun _ => ℝ) (p.2 + graph p.1) (WithLp.ofLp p.1) i
  have hf_last (p : E 3 × ℝ) : f p (Fin.last 3) = p.2 + graph p.1 :=
    Fin.snoc_last (α := fun _ => ℝ) (p.2 + graph p.1) (WithLp.ofLp p.1)
  have heq : f '' A = domain := by
    ext u
    constructor
    · rintro ⟨p, hp, rfl⟩
      change graph (horizontal (f p)) < f p (Fin.last 3)
      rw [hf_base, hf_last]
      have hp0 : 0 < p.2 := hp.2
      linarith
    · intro hu
      change graph (horizontal u) < u (Fin.last 3) at hu
      let p : E 3 × ℝ := (horizontal u, u (Fin.last 3) - graph (horizontal u))
      refine ⟨p, ⟨mem_univ _, sub_pos.mpr hu⟩, ?_⟩
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change f p (Fin.last 3) = u (Fin.last 3)
        rw [hf_last]
        exact sub_add_cancel _ _
      · change (horizontal (f p)) j = (horizontal u) j
        rw [hf_base]
  rw [← heq]
  exact hA.image f hf.continuousOn

private theorem domain_lipschitz : IsLipschitzDomain domain := by
  refine ⟨?_, domain_connected, ?_⟩
  · exact isOpen_lt (graph_smooth.continuous.comp (continuous_horizontal 3))
      (coord (Fin.last 3)).continuous
  · intro u _
    obtain ⟨K, s, hs, hLip⟩ := (graph_smooth.contDiffAt (x := horizontal u)).exists_lipschitzOnWith
    obtain ⟨F, hF, hEq⟩ := hLip.extend_real
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      ((continuous_horizontal 3).continuousAt.preimage_mem_nhds hs)
    refine ⟨r, hr, F, K, hF, LinearIsometryEquiv.refl ℝ (E 4), ?_⟩
    ext v
    change (graph (horizontal v) < v (Fin.last 3) ∧ v ∈ Metric.ball u r) ↔
      (F (horizontal v) < v (Fin.last 3) ∧ v ∈ Metric.ball u r)
    by_cases hv : v ∈ Metric.ball u r
    · simp only [hv, and_true, hEq (hball hv)]
    · simp only [hv, and_false]

private def W : Matrix (Fin 4) (Fin 3) ℝ := fun i j => if i = j.succ then 1 else 0

private theorem W_orthonormal : W.transpose * W = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, W, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.one_apply, Fin.succ_inj]

private def project (u : E 4) : E 3 := WithLp.toLp 2 (W.transpose.mulVec (WithLp.ofLp u))

private theorem project_apply (u : E 4) (i : Fin 3) : project u i = u i.succ := by
  change W.transpose.mulVec (WithLp.ofLp u) i = u i.succ
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, W, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem zero_not_projected : 0 ∉ project '' domain := by
  rintro ⟨u, hu, he⟩
  have hx : u 1 = 0 := by
    change u (Fin.succ (0 : Fin 3)) = 0
    rw [← project_apply, he]
    rfl
  have hz : u (Fin.last 3) = 0 := by
    rw [← Fin.succ_last 2, ← project_apply, he]
    rfl
  change -(u 0 * u 1) < u (Fin.last 3) at hu
  rw [hx, hz] at hu
  norm_num at hu

private theorem dense_projected : Dense (project '' domain) := by
  let c : E 3 →L[ℝ] ℝ := coord 0
  have hc : Function.Surjective c := by
    intro a
    refine ⟨PiLp.single 2 (0 : Fin 3) a, ?_⟩
    change (PiLp.single 2 (0 : Fin 3) a : E 3).ofLp 0 = a
    simp
  refine ((dense_compl_singleton (0 : ℝ)).preimage (c.isOpenMap hc)).mono ?_
  intro v hv
  have hx : v 0 ≠ 0 := hv
  let t : ℝ := (1 - v (Fin.last 2)) / v 0
  let u : E 4 := WithLp.toLp 2 (Fin.cons t (WithLp.ofLp v))
  refine ⟨u, ?_, ?_⟩
  · change -(t * v 0) < v (Fin.last 2)
    rw [div_mul_cancel₀ _ hx]
    linarith
  · ext i
    change project u i = v i
    rw [project_apply]
    exact Fin.cons_succ (α := fun _ => ℝ) t (WithLp.ofLp v) i

end OMA.Mo337540

open OMA.Mo337540 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_337540.main) := by
  intro h
  exact not_lipschitz_of_dense_missing_zero dense_projected zero_not_projected
    (h 3 2 (by decide) (by decide) domain domain_lipschitz W W_orthonormal)
