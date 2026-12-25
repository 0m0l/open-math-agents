import OMAStatements.S_mo_382879

open OMA.S_mo_382879 Set Matrix
open scoped BigOperators

namespace OMA.P_mo_382879

variable {n : ℕ} {U : Set (Coord n)} {g : Coord n → Matrix (Fin n) (Fin n) ℝ}

lemma norm_scale (x v : Coord n) (r : ℝ) :
    sqNorm g (x, r • v) = r * r * sqNorm g (x, v) := by
  simp [sqNorm, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_assoc]

lemma norm_zero (x : Coord n) : sqNorm g (x, 0) = 0 := by simp [sqNorm]

lemma unit_ne {p : Coord n × Coord n} (hp : p ∈ unitSphereBundle U g) : p.2 ≠ 0 := by
  intro h
  have he : sqNorm g (p.1, p.2) = 1 := hp.2
  simp [h, norm_zero] at he

lemma down_diff (q : (Coord n × Coord n) × ℝ) :
    DifferentiableAt ℝ (@blowDown n) q := by
  unfold blowDown
  fun_prop

lemma down_field (q : (Coord n × Coord n) × ℝ) :
    q.2 • fderiv ℝ blowDown q (blownUpField g q) = geodesicField g (blowDown q) := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).fst.prodMk
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).smul (hasFDerivAt_fst (𝕜 := ℝ) (p := q)).snd)
  change HasFDerivAt (@blowDown n) _ q at h
  rw [h.fderiv]
  apply Prod.ext
  · rfl
  · funext i
    change (q.2 • (q.2 • (geodesicField g q.1).2 + (0 : ℝ) • q.1.2)) i =
      (geodesicField g (blowDown q)).2 i
    simp only [zero_smul, add_zero, Pi.smul_apply, smul_eq_mul, geodesicField, blowDown]
    simp only [mul_neg, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring

lemma diff_coord_sum (L : Coord n →L[ℝ] ℝ) (v : Coord n) :
    L v = ∑ k, L (Pi.single k 1) * v k := by
  classical
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_one (v k), ← smul_eq_mul, Pi.single_smul, map_smul, smul_eq_mul]
  ring

set_option maxHeartbeats 1000000 in
lemma energy {p : Coord n × Coord n} (hd : ∀ i j,
    DifferentiableAt ℝ (fun x => g x i j) p.1) (hp : (g p.1).PosDef) :
    DifferentiableAt ℝ (sqNorm g) p ∧ fderiv ℝ (sqNorm g) p (geodesicField g p) = 0 := by
  classical
  let v := p.2
  let A := (geodesicField g p).2
  let G := g p.1
  let D := metricDeriv g p.1
  let C : Coord n := fun i => ∑ j, ∑ k, (D j i k + D k i j - D i j k) * v j * v k
  have ha : A = (- (1 / 2) : ℝ) • (G⁻¹ *ᵥ C) := by
    funext i
    simp only [A, geodesicField, christoffel, G, C, D, v, mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul, neg_mul]
    simp only [← Finset.sum_neg_distrib]
    conv_lhs =>
      arg 2
      intro j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hga : G *ᵥ A = (- (1 / 2) : ℝ) • C := by
    rw [ha, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp hp.isUnit),
      one_mulVec]
  have hG (i j : Fin n) : G j i = G i j := by simpa using hp.isHermitian.apply i j
  have hswap : (∑ i, ∑ j, A i * (G i j * v j)) = ∑ i, ∑ j, v i * (G i j * A j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hG i j]
    ring
  let T := ∑ i, ∑ j, ∑ k, v i * (D k i j * v k * v j)
  have T₁ : (∑ i, ∑ j, ∑ k, v i * (D j i k * v j * v k)) = T := by
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  have T₂ : (∑ i, ∑ j, ∑ k, v i * (D i j k * v j * v k)) = T := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hC : (∑ i, v i * C i) = T := by
    simp only [C, sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.mul_sum, mul_add, mul_sub]
    have h₁ : (∑ i, ∑ j, ∑ k, v i * (D j i k * v j * v k)) = T := T₁
    have h₂ : (∑ i, ∑ j, ∑ k, v i * (D k i j * v j * v k)) = T := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [h₁, h₂, T₂]
    ring
  have hv (i : Fin n) := (hasFDerivAt_apply (𝕜 := ℝ) i p.2).comp p (hasFDerivAt_snd (𝕜 := ℝ) (p := p))
  have hg (i j : Fin n) := (hd i j).hasFDerivAt.comp p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hv i).mul (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (hg i j).mul (hv j))
  change HasFDerivAt (sqNorm g) _ p at h
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  change (∑ i, (v i * (∑ j, (G i j * A j + v j * fderiv ℝ (fun x => g x i j) p.1 v)) +
    (∑ j, G i j * v j) * A i)) = 0
  have hD (i j : Fin n) : fderiv ℝ (fun x => g x i j) p.1 v = ∑ k, D k i j * v k :=
    diff_coord_sum _ _
  simp only [hD, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  change (∑ i, ∑ j, v i * (G i j * A j)) +
    (∑ i, ∑ j, ∑ k, v i * (v j * (D k i j * v k))) +
    (∑ i, ∑ j, G i j * v j * A i) = 0
  have hleft : (∑ i, ∑ j, G i j * v j * A i) = ∑ i, ∑ j, v i * (G i j * A j) := by
    rw [← hswap]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hmid : (∑ i, ∑ j, ∑ k, v i * (v j * (D k i j * v k))) = T := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hright : (∑ i, ∑ j, v i * (G i j * A j)) = -(1 / 2) * T := by
    simp_rw [← Finset.mul_sum]
    change (∑ i, v i * (G *ᵥ A) i) = _
    rw [hga, ← hC, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hleft, hmid, hright]
  ring

lemma const_interval {a b : ℝ} {f : ℝ → ℝ}
    (h : ∀ t ∈ Ioo a b, HasDerivAt f 0 t) {s t : ℝ}
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) : f s = f t := by
  apply (convex_Ioo a b).is_const_of_fderivWithin_eq_zero
    (fun z hz => (h z hz).differentiableAt.differentiableWithinAt) _ hs ht
  intro z hz
  rw [(h z hz).hasFDerivAt.hasFDerivWithinAt.fderivWithin (isOpen_Ioo.uniqueDiffWithinAt hz)]
  simp

end OMA.P_mo_382879

open OMA.P_mo_382879

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_382879.main := by
  intro n U g hU hdiff hpos
  have en (p : Coord n × Coord n) (hx : p.1 ∈ U) := energy
    (fun i j => ((hdiff i j).differentiableOn (by simp) p.1 hx).differentiableAt (hU.mem_nhds hx))
    (hpos p.1 hx)
  have hzero (x v : Coord n) : geodesicField g (x, v) = 0 ↔ v = 0 := by
    constructor
    · exact fun h => congrArg Prod.fst h
    · rintro rfl
      refine Prod.ext ?_ ?_
      · rfl
      funext i
      simp [geodesicField]
  let polar : Coord n × Coord n → (Coord n × Coord n) × ℝ := fun p =>
    ((p.1, (Real.sqrt (sqNorm g p))⁻¹ • p.2), Real.sqrt (sqNorm g p))
  have hpola (p : Coord n × Coord n) (h : 0 < sqNorm g p) :
      sqNorm g (polar p).1 = 1 := by
    change sqNorm g (p.1, (Real.sqrt (sqNorm g p))⁻¹ • p.2) = 1
    rw [norm_scale]
    field_simp [ne_of_gt (Real.sqrt_pos.2 h)]
    nlinarith [Real.sq_sqrt h.le]
  have hdown (p : Coord n × Coord n) (h : 0 < sqNorm g p) : blowDown (polar p) = p := by
    change (p.1, Real.sqrt (sqNorm g p) • ((Real.sqrt (sqNorm g p))⁻¹ • p.2)) = p
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.2 h)), one_smul]
  refine ⟨fun x _ v => hzero x v, ⟨?_, ?_, ?_⟩, ?_, ?_, fun q _ => down_field q, ?_, ?_, ?_⟩
  · intro q hq
    refine ⟨hq.1.1, ?_⟩
    change q.2 • q.1.2 ≠ 0
    intro hz
    apply unit_ne hq.1
    have hh := congrArg (fun v : Coord n => q.2⁻¹ • v) hz
    simpa [smul_smul, inv_mul_cancel₀ (ne_of_gt (show 0 < q.2 from hq.2))] using hh
  · have hleft (q : (Coord n × Coord n) × ℝ) (hq : q ∈ unitSphereBundle U g ×ˢ Ioi 0) :
        polar (blowDown q) = q := by
      have hs : sqNorm g (blowDown q) = q.2 ^ 2 := by
        change sqNorm g (q.1.1, q.2 • q.1.2) = _
        rw [norm_scale, show sqNorm g (q.1.1, q.1.2) = 1 from hq.1.2]
        ring
      simp only [polar, hs, Real.sqrt_sq (show 0 ≤ q.2 from le_of_lt hq.2)]
      change ((q.1.1, q.2⁻¹ • (q.2 • q.1.2)), q.2) = q
      rw [smul_smul, inv_mul_cancel₀ (ne_of_gt (show 0 < q.2 from hq.2)), one_smul]
    intro q hq q' hq' he
    rw [← hleft q hq, ← hleft q' hq', he]
  · intro p hp
    have h : 0 < sqNorm g p := (hpos p.1 hp.1).dotProduct_mulVec_pos hp.2
    exact ⟨polar p, ⟨⟨hp.1, hpola p h⟩, Real.sqrt_pos.2 h⟩, hdown p h⟩
  · intro q hq
    refine ⟨hq.1.1, ?_⟩
    change q.2 • q.1.2 = 0
    rw [show q.2 = 0 from hq.2, zero_smul]
  · intro hn p hp
    let i : Fin n := ⟨0, hn⟩
    let v : Coord n := Pi.single i 1
    have hv : v ≠ 0 := by
      intro h
      have hh := congrFun h i
      simp [v] at hh
    have h : 0 < sqNorm g (p.1, v) := (hpos p.1 hp.1).dotProduct_mulVec_pos hv
    refine ⟨((polar (p.1, v)).1, 0), ⟨⟨hp.1, hpola (p.1, v) h⟩, rfl⟩, ?_⟩
    exact Prod.ext rfl (by simpa [blowDown, polar] using (show p.2 = 0 from hp.2).symm)
  · exact fun q hq => ⟨(en q.1 hq.1.1).2, rfl⟩
  · intro q hq h
    apply unit_ne hq.1
    exact (hzero q.1.1 q.1.2).1 (congrArg Prod.fst h)
  · intro a b γ hγ t₀ ht₀ h₀
    have hd t (ht : t ∈ Ioo a b) := (hγ t ht).2
    have hd₁ t (ht : t ∈ Ioo a b) :
        HasDerivAt (fun t => (γ t).1) (geodesicField g (γ t).1) t := by
      simpa [blownUpField] using (hd t ht).hasFDerivAt.fst.hasDerivAt
    have hd₂ t (ht : t ∈ Ioo a b) : HasDerivAt (fun t => (γ t).2) 0 t := by
      simpa [blownUpField] using (hd t ht).hasFDerivAt.snd.hasDerivAt
    have hr t (ht : t ∈ Ioo a b) : (γ t).2 = (γ t₀).2 :=
      const_interval hd₂ ht ht₀
    have he t (ht : t ∈ Ioo a b) : sqNorm g (γ t).1 = 1 := by
      rw [← show sqNorm g (γ t₀).1 = 1 from h₀.1.2]
      apply const_interval _ ht ht₀
      intro z hz
      have hh := ((en (γ z).1 (hγ z hz).1).1.hasFDerivAt).comp_hasDerivAt z (hd₁ z hz)
      rw [(en (γ z).1 (hγ z hz).1).2] at hh
      exact hh
    refine ⟨fun t ht => ⟨⟨⟨(hγ t ht).1, he t ht⟩, ?_⟩, hr t ht, hd₁ t ht⟩, ?_⟩
    · change 0 ≤ (γ t).2
      rw [hr t ht]
      exact h₀.2
    · intro s hs
      have hlin : HasDerivAt (fun s => (γ t₀).2 * s) (γ t₀).2 s := by
        simpa using (hasDerivAt_id s).const_mul (γ t₀).2
      have hh := ((down_diff (γ _)).hasFDerivAt.comp_hasDerivAt _ (hd _ hs)).scomp s hlin
      let q := γ ((γ t₀).2 * s)
      have heq : (γ t₀).2 • fderiv ℝ blowDown q (blownUpField g q) =
          geodesicField g (blowDown q) := by
        calc
          _ = q.2 • fderiv ℝ blowDown q (blownUpField g q) :=
            congrArg (fun r : ℝ => r • fderiv ℝ blowDown q (blownUpField g q)) (hr _ hs).symm
          _ = _ := down_field q
      rw [heq] at hh
      exact hh
