import OMAStatements.S_mo_299503

namespace AtomicRange
open OMA.S_mo_299503 InnerProductSpace ContinuousLinearMap
open scoped CStarAlgebra ComplexOrder InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def mass (a : Op H) (x : H) : ℝ := (inner ℂ x (a x)).re

private lemma mass_one (x : H) : mass 1 x = ‖x‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) x

private lemma mass_proj {q : Op H} (hq : IsStarProjection q) (x : H) :
    mass q x = ‖q x‖^2 := by
  have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hq.isSelfAdjoint
  have hd : q (q x) = q x := DFunLike.congr_fun hq.isIdempotentElem.eq x
  change (inner ℂ x (q x)).re = _
  have hh : inner ℂ (q x) (q x) = inner ℂ x (q (q x)) := hs x (q x)
  rw [hd] at hh
  rw [← hh]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

private lemma mass_sub (a b : Op H) (x : H) : mass (a-b) x = mass a x - mass b x := by
  simp [mass]

private lemma mass_rank (u x : H) : mass (rankOne ℂ u u) x = ‖inner ℂ u x‖^2 := by
  rw [mass, inner_right_rankOne_apply]
  have hh : inner ℂ x u = (starRingEnd ℂ) (inner ℂ u x) := (inner_conj_symm x u).symm
  rw [hh, Complex.conj_mul', ← Complex.ofReal_pow]
  rfl

private lemma atom_of_gap {M : VonNeumannAlgebra H} {e : Op H}
    (em : e ∈ M) (ep : IsStarProjection e) (en : e ≠ 0) (u : H) {δ : ℝ} (hδ : 0 < δ)
    (gap : ∀ q ∈ M, IsStarProjection q → q ≠ 0 → e*q = q → δ ≤ mass q u) :
    ∃ q, Minimal M q ∧ e*q = q := by
  let S : Set ℝ := {a | ∃ q ∈ M, IsStarProjection q ∧ q ≠ 0 ∧ e*q=q ∧ mass q u = a}
  have hn : S.Nonempty := ⟨_, e, em, ep, en, ep.isIdempotentElem.eq, rfl⟩
  have hb : δ ∈ lowerBounds S := by
    rintro _ ⟨q,hq,hp,hne,he,rfl⟩
    exact gap q hq hp hne he
  have hl := le_csInf hn hb
  obtain ⟨_,⟨q,hq,hp,hne,he,rfl⟩,hq'⟩ :=
    exists_lt_of_csInf_lt hn (show sInf S < sInf S + δ by linarith)
  refine ⟨q, ⟨hq,hp,hne,?_⟩, he⟩
  intro r rm rp hr
  by_cases rz : r = 0
  · exact Or.inl rz
  right
  by_contra hne'
  have her : e*r=r := by rw [← hr, ← mul_assoc, he, hr]
  have hdiff := gap (q-r) (sub_mem hq rm) (rp.sub_of_mul_eq_right hp hr)
    (sub_ne_zero.mpr (Ne.symm hne')) (by rw [mul_sub, he, her])
  have hm : mass r u ∈ S := ⟨r,rm,rp,rz,her,rfl⟩
  have hh := csInf_le (show BddBelow S from ⟨δ,hb⟩) hm
  rw [mass_sub] at hdiff
  linarith

private lemma apply_nonzero {q : Op H} (hq : q ≠ 0) : ∃ v, q v ≠ 0 := by
  by_contra! h
  exact hq (ContinuousLinearMap.ext h)

private lemma invariant_kernel {M : VonNeumannAlgebra H} {a y : Op H}
    (ha : a ∈ M) (hy : y ∈ M.commutant) {x : H} (hx : a x = 0) :
    a (y x) = 0 := by
  have h := DFunLike.congr_fun ((M.mem_commutant_iff.mp hy) a ha) x
  change a (y x) = y (a x) at h
  rw [h, hx, map_zero]

private lemma scalar_cut {M : VonNeumannAlgebra H} {p A : Op H} (hm : p ∈ M)
    (hp : IsStarProjection p) (hA : A ∈ M) (hpos : 0 ≤ A) {w : H}
    (hw : p w = w) {δ : ℝ} (hδ : δ * ‖w‖^2 < mass A w) :
    ∃ e ∈ M, IsStarProjection e ∧ e ≠ 0 ∧ p*e=e ∧
      ∀ x, e x = x → δ * ‖x‖^2 ≤ mass A x := by
  classical
  let C : Op H := p * A * p - (δ : ℂ) • p
  have hCm : C ∈ M := sub_mem (mul_mem (mul_mem hm hA) hm)
    (M.toStarSubalgebra.smul_mem hm _)
  have hC : IsSelfAdjoint C := by
    change star (p*A*p - (δ : ℂ) • p) = p*A*p - (δ : ℂ) • p
    simp [hp.isSelfAdjoint.star_eq, (IsSelfAdjoint.of_nonneg hpos).star_eq, mul_assoc]
  have hpc : Commute C p := by
    change (p*A*p - (δ : ℂ) • p) * p = p * (p*A*p - (δ : ℂ) • p)
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc p (p*A) p,
      ← mul_assoc p p A, hp.isIdempotentElem.eq, mul_assoc (p*A), hp.isIdempotentElem.eq]
  have hneg : C⁻ ∈ M := by
    rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro a ha
    exact ((show Commute C a from VonNeumannAlgebra.mem_commutant_iff.mp ha C hCm).cfcₙ_real
      (·⁻ : ℝ → ℝ)).symm.eq
  have hquad (x : H) (hx : p x = x) : mass C x = mass A x - δ * ‖x‖^2 := by
    rw [mass_sub]
    have hs := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hp.isSelfAdjoint
    change (inner ℂ x (p (A (p x)))).re - (inner ℂ x ((δ : ℂ) • p x)).re = _
    have hh : inner ℂ (p x) (A (p x)) = inner ℂ x (p (A (p x))) := hs x _
    rw [← hh, hx, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [mass, ← Complex.ofReal_pow]
  have hpieces (x : H) : mass C⁺ x - mass C⁻ x = mass C x := by
    rw [← mass_sub, CFC.posPart_sub_negPart C hC]
  have hmpos (x : H) : 0 ≤ mass C⁺ x :=
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (CFC.posPart_nonneg C)).re_inner_nonneg_right x
  have hmneg (x : H) : 0 ≤ mass C⁻ x :=
    ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (CFC.negPart_nonneg C)).re_inner_nonneg_right x
  let V : Submodule ℂ H := (1-p).ker ⊓ (C⁻).ker
  have hclosed : IsClosed (V : Set H) :=
    (1-p).isClosed_ker.inter (C⁻).isClosed_ker
  letI : CompleteSpace V := hclosed.completeSpace_coe
  let e : Op H := V.starProjection
  have ep : IsStarProjection e := isStarProjection_starProjection
  have hr : e.range = V := Submodule.range_starProjection V
  have em : e ∈ M := by
    apply (VonNeumannAlgebra.IsStarProjection.mem_iff ep M).mpr
    rw [hr]
    intro y hy x hx
    exact ⟨invariant_kernel (sub_mem (one_mem M) hm) hy hx.1, invariant_kernel hneg hy hx.2⟩
  have hv (x : H) : e x ∈ V := hr ▸ (show e x ∈ e.range from ⟨x,rfl⟩)
  have fix {x : H} (hx : x ∈ V) : p x = x := by
    have hh : x - p x = 0 := hx.1
    exact (sub_eq_zero.mp hh).symm
  have hmem : C⁺ w ∈ V := by
    constructor
    · change C⁺ w - p (C⁺ w) = 0
      have hh := DFunLike.congr_fun (hpc.cfcₙ_real (·⁺ : ℝ → ℝ)).eq w
      change C⁺ (p w) = p (C⁺ w) at hh
      rw [hw] at hh
      exact sub_eq_zero.mpr hh
    · exact DFunLike.congr_fun (CFC.negPart_mul_posPart C) w
  have hnon : C⁺ w ≠ 0 := by
    intro he
    have h₁ : mass C⁺ w = 0 := by simp [mass, he]
    linarith [hpieces w, hmneg w, hquad w hw]
  refine ⟨e,em,ep,?_,ContinuousLinearMap.ext (fun x => fix (hv x)),?_⟩
  · intro he
    obtain ⟨v,hv'⟩ := (hr.symm ▸ hmem : C⁺ w ∈ e.range)
    exact hnon (by simpa [he] using hv'.symm)
  · intro x hx
    have hv' : x ∈ V := hx ▸ hv x
    have hz : C⁻ x = 0 := hv'.2
    have h₁ : mass C⁻ x = 0 := by simp [mass, hz]
    linarith [hpieces x, hmpos x, hquad x (fix hv')]


private lemma atomic (M : VonNeumannAlgebra H) (L : Op H →CP Op H)
    (hid : ∀ a, L (L a) = L a) (hr : Set.range L = (M : Set (Op H)))
    {ι : Type*} (K : ι → Op H) (hk : ∀ (a : Op H) (x y : H),
      HasSum (fun i => inner ℂ (K i x) (a (K i y))) (inner ℂ x (L a y)))
    (p : Op H) (pm : p ∈ M) (pp : IsStarProjection p) (pn : p ≠ 0) :
    ∃ q, Minimal M q ∧ p*q=q := by
  classical
  have fixed (q : Op H) (qm : q ∈ M) : L q = q := by
    obtain ⟨a,rfl⟩ := (hr.symm ▸ qm : q ∈ Set.range L)
    exact hid a
  have sums (a : Op H) (x : H) : HasSum (fun i => mass a (K i x)) (mass (L a) x) :=
    Complex.hasSum_re (hk a x x)
  have normsum (x : H) : HasSum (fun i => ‖K i x‖^2) (‖x‖^2) := by
    simpa only [fixed 1 (one_mem M), mass_one] using sums 1 x
  have rsum (u x : H) :
      HasSum (fun i => ‖inner ℂ u (K i x)‖^2) (mass (L (rankOne ℂ u u)) x) := by
    simpa only [mass_rank] using sums (rankOne ℂ u u) x
  have preserves {q : Op H} (qm : q ∈ M) (qp : IsStarProjection q) {x : H}
      (hx : q x = x) (i : ι) : q (K i x) = K i x := by
    have hs := sums (1-q) x
    rw [fixed _ (sub_mem (one_mem M) qm)] at hs
    simp only [mass_proj qp.one_sub] at hs
    have hz : (1-q) x = 0 := sub_eq_zero.mpr hx.symm
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hs
    have h := le_hasSum hs i (fun j _ => sq_nonneg _)
    have he := norm_eq_zero.mp (show ‖(1-q) (K i x)‖ = 0 by nlinarith)
    exact (sub_eq_zero.mp (show K i x - q (K i x) = 0 from he)).symm
  have upper (u : H) {q : Op H} (qm : q ∈ M) (qp : IsStarProjection q) {x : H}
      (hx : q x=x) : mass (L (rankOne ℂ u u)) x ≤ mass q u * ‖x‖^2 := by
    rw [mass_proj qp]
    apply hasSum_le _ (rsum u x) ((normsum x).mul_left (‖q u‖^2))
    intro i
    have hh : inner ℂ (q u) (K i x) = inner ℂ u (q (K i x)) :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp qp.isSelfAdjoint) u _
    rw [preserves qm qp hx] at hh
    rw [← hh, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _
  obtain ⟨v,hv⟩ := apply_nonzero pn
  let w := p v
  have wn : w ≠ 0 := hv
  have hw : 0 < ‖w‖^2 := sq_pos_of_pos (norm_pos_iff.mpr wn)
  have pw : p w = w := DFunLike.congr_fun pp.isIdempotentElem.eq v
  obtain ⟨i,hi⟩ : ∃ i, K i w ≠ 0 := by
    by_contra! hn
    have h := normsum w
    simp [hn] at h
    exact (ne_of_gt hw) (h.unique hasSum_zero)
  let u := K i w
  let A := L (rankOne ℂ u u)
  have Am : A ∈ M := by
    change A ∈ (M : Set (Op H))
    rw [← hr]
    exact ⟨_,rfl⟩
  have Apos : 0 ≤ A := map_nonneg L ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr
    (InnerProductSpace.isPositive_rankOne_self _))
  have hAw : 0 < mass A w := by
    apply lt_of_lt_of_le _ (le_hasSum (rsum u w) i fun _ _ => sq_nonneg _)
    change 0 < ‖inner ℂ u u‖^2
    exact sq_pos_of_pos (norm_pos_iff.mpr (inner_self_ne_zero.mpr hi))
  let δ := mass A w / (2 * ‖w‖^2)
  have dpos : 0 < δ := div_pos hAw (by positivity)
  have dlt : δ * ‖w‖^2 < mass A w := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨e,em,ep,en,pe,cut⟩ := scalar_cut pm pp Am Apos pw dlt
  obtain ⟨q,hq,eq'⟩ := atom_of_gap em ep en u dpos (by
    intro q qm qp qn eq'
    obtain ⟨z,hz⟩ := apply_nonzero qn
    have qx : q (q z) = q z := DFunLike.congr_fun qp.isIdempotentElem.eq z
    have ex : e (q z) = q z := DFunLike.congr_fun eq' z
    exact (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr hz))).mp
      ((cut _ ex).trans (upper u qm qp qx)))
  exact ⟨q,hq,by rw [← eq', ← mul_assoc, pe]⟩

end AtomicRange

open OMA.S_mo_299503 in
theorem OMA.solution : type_of% @OMA.S_mo_299503.main := by
  intro H _ _ _ _ M L _ hid hr
  rintro ⟨ι,K,hk⟩
  have h := AtomicRange.atomic M L hid hr K hk
  refine ⟨fun _ => ?_, h⟩
  obtain ⟨q,hq,_⟩ := h 1 (one_mem M) (IsStarProjection.one _) one_ne_zero
  exact ⟨q,hq⟩
