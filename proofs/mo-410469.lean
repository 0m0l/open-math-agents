import OMAStatements.S_mo_410469

open OMA.S_mo_410469 Matrix Polynomial
namespace OMA.SliceProof

noncomputable def qp {R : Type} [CommRing R] (d : R) : R[X] := X^2 + C d
lemma qm {R : Type} [CommRing R] (d : R) : (qp d).Monic := monic_X_pow_add_C _ (by decide)
lemma qe {R : Type} [CommRing R] (d : R) (hd : IsUnit d) (h2 : IsUnit (2 : R)) :
    Algebra.Etale R (AdjoinRoot (qp d)) := by
  let r : R := ↑(hd.unit⁻¹)
  let s : R := ↑(h2.unit⁻¹)
  have hr : d * r = 1 := by rw [← hd.unit_spec]; exact Units.mul_inv _
  have hs : 2 * s = 1 := by rw [← h2.unit_spec]; exact Units.mul_inv _
  let P : StandardEtalePair R := ⟨qp d, qm d, 1, -C (s*r)*X, C r, 0, by
    simp only [qp, derivative_add, derivative_C, add_zero, derivative_X_pow, Nat.cast_ofNat,
      show 2 - 1 = 1 by decide, pow_one, pow_zero]
    calc
      C (2 : R) * X * (-C (s*r)*X) + (X^2 + C d) * C r =
          -(C (2*s) * C r * X^2) + C r * X^2 + C (d*r) := by simp only [map_mul]; ring
      _ = _ := by simp [hs, hr]⟩
  have h : IsUnit (AdjoinRoot.mk P.f P.g) := by change IsUnit (AdjoinRoot.mk (qp d) 1); simp
  let e : AdjoinRoot P.f ≃ₐ[AdjoinRoot P.f] Localization.Away (AdjoinRoot.mk P.f P.g) :=
    IsLocalization.atUnits _ (Submonoid.powers (AdjoinRoot.mk P.f P.g)) (by rintro _ ⟨n,rfl⟩; exact h.pow n)
  exact Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans (e.symm.restrictScalars R))
lemma splitq {R : Type} [CommRing R] [Nontrivial R] (d : R) (z : AdjoinRoot (qp d)) :
    ∃ u v : R, z = algebraMap R _ u + algebraMap R _ v * AdjoinRoot.root (qp d) := by
  have hdeg : (qp d).natDegree = 2 := natDegree_X_pow_add_C
  let B := AdjoinRoot.powerBasis' (qm d)
  have hB : B.dim = 2 := hdeg
  let Cb : Module.Basis (Fin 2) R (AdjoinRoot (qp d)) := B.basis.reindex (finCongr hB)
  have aux (i : Fin 2) : Cb i = AdjoinRoot.root (qp d)^i.val := by simp [Cb, B]
  refine ⟨Cb.repr z 0, Cb.repr z 1, ?_⟩
  conv_lhs => rw [← Cb.sum_repr z]
  rw [Fin.sum_univ_two]
  simp [aux, Algebra.smul_def]
lemma ev2 {R : Type} [CommRing R] [Algebra ℂ R] : IsUnit (2 : R) := by
  have h := (isUnit_iff_ne_zero.mpr (show (2:ℂ) ≠ 0 by norm_num)).map (algebraMap ℂ R)
  rwa [map_ofNat] at h

structure Cover {P Q : Type} (A : Subalgebra ℂ (P → ℂ)) (D : Subalgebra ℂ (Q → ℂ)) where
  pt : Q → P
  d : ↥A
  t : ↥D
  ti : ↥D
  t_inv : t * ti = 1
  pd : ∀ q, d.val (pt q) = -(t.val q)^2
  onto : ∀ p : P, ∀ x : ℂ, x ≠ 0 → d.val p = -x^2 → ∃ q, pt q = p ∧ t.val q = x
  pull : ↥A →+* ↥D
  pull_apply : ∀ f q, (pull f).val q = f.val (pt q)

namespace Cover
variable {P Q : Type} {A : Subalgebra ℂ (P → ℂ)} {D : Subalgebra ℂ (Q → ℂ)} (E : Cover A D)
lemma t_ne (q : Q) : E.t.val q ≠ 0 := by
  have h := congrArg (fun f : ↥D => f.val q) E.t_inv
  change E.t.val q * E.ti.val q = 1 at h
  intro H; rw [H, zero_mul] at h; exact zero_ne_one h
lemma pull_d : E.pull E.d = -E.t^2 := by
  apply Subtype.ext; funext q
  exact (E.pull_apply _ _).trans (E.pd q)
lemma t_unit : IsUnit E.t := ⟨⟨E.t, E.ti, E.t_inv, by rw [mul_comm]; exact E.t_inv⟩,rfl⟩
lemma pull_d_unit : IsUnit (E.pull E.d) := by rw [pull_d]; exact (E.t_unit.pow 2).neg
abbrev Loc := Localization.Away E.d
noncomputable def fp : E.Loc →+* ↥D := IsLocalization.Away.lift E.d E.pull_d_unit
lemma fp_base (w : ↥A) : E.fp (algebraMap ↥A E.Loc w) = E.pull w := IsLocalization.lift_eq _ _
lemma dp (q : Q) : E.d.val (E.pt q) ≠ 0 := by rw [E.pd]; exact neg_ne_zero.mpr (pow_ne_zero _ (E.t_ne q))
lemma fp_frac (z : E.Loc) : ∃ (u : ↥A) (n : ℕ), ∀ q : Q,
    (E.fp z).val q * (E.d.val (E.pt q))^n = u.val (E.pt q) := by
  obtain ⟨⟨u,⟨_, n, rfl⟩⟩, hu⟩ := IsLocalization.surj (Submonoid.powers E.d) z
  have h : z * algebraMap ↥A E.Loc (E.d^n) = algebraMap ↥A E.Loc u := hu
  have hh := congrArg E.fp h
  rw [map_mul, E.fp_base, E.fp_base, map_pow] at hh
  refine ⟨u,n,fun q => ?_⟩
  have he := congrArg (fun v : ↥D => v.val q) hh
  change (E.fp z).val q * ((E.pull E.d).val q)^n = (E.pull u).val q at he
  simpa only [E.pull_apply] using he
lemma fp_same (z : E.Loc) {q q' : Q} (h : E.pt q = E.pt q') : (E.fp z).val q = (E.fp z).val q' := by
  obtain ⟨u,n,hu⟩ := E.fp_frac z
  have hs := hu q
  rw [h, ← hu q'] at hs
  exact mul_right_cancel₀ (pow_ne_zero _ (E.dp q')) hs
lemma exists_pt (p : P) (hp : E.d.val p ≠ 0) : ∃ q, E.pt q = p := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (-E.d.val p) (by decide : 0 < 2)
  have ht' : t ≠ 0 := by intro H; simp [H, hp] at ht
  obtain ⟨q,hq,_⟩ := E.onto p t ht' (by rw [ht, neg_neg])
  exact ⟨q,hq⟩
lemma d_unit : IsUnit (algebraMap ↥A E.Loc E.d) := IsLocalization.Away.algebraMap_isUnit E.d
lemma fp_inj : Function.Injective E.fp := by
  apply (RingHom.injective_iff_ker_eq_bot E.fp).mpr
  apply le_antisymm _ bot_le
  intro z hz
  have hz' : E.fp z = 0 := hz
  obtain ⟨⟨u,⟨_, n, rfl⟩⟩, hu⟩ := IsLocalization.surj (Submonoid.powers E.d) z
  have hul : E.pull u = 0 := by
    have hl := congrArg E.fp hu
    change E.fp (z * algebraMap ↥A E.Loc (E.d^n)) = E.fp (algebraMap ↥A E.Loc u) at hl
    simpa only [map_mul, E.fp_base, hz', zero_mul] using hl.symm
  have hdu : E.d * u = 0 := by
    apply Subtype.ext; funext p
    change E.d.val p * u.val p = 0
    by_cases hp : E.d.val p = 0
    · rw [hp, zero_mul]
    · obtain ⟨q,hq⟩ := E.exists_pt p hp
      have hh : u.val p = 0 := by rw [← hq, ← E.pull_apply, hul]; rfl
      rw [hh, mul_zero]
  have ha : algebraMap ↥A E.Loc u = 0 := by
    apply E.d_unit.mul_right_inj.mp
    rw [← map_mul, hdu, map_zero, mul_zero]
  change z * algebraMap ↥A E.Loc (E.d^n) = algebraMap ↥A E.Loc u at hu
  rw [ha, map_pow] at hu
  exact Ideal.mem_bot.mpr ((E.d_unit.pow n).mul_left_inj.mp (hu.trans (zero_mul _).symm))
noncomputable def qmap : AdjoinRoot (qp (algebraMap ↥A E.Loc E.d)) →+* ↥D :=
  AdjoinRoot.lift E.fp E.t (by simp [qp, E.fp_base, E.pull_d])
lemma qmap_left (u : E.Loc) : E.qmap (algebraMap E.Loc _ u) = E.fp u := by simp [qmap, AdjoinRoot.algebraMap_eq]
lemma qmap_right : E.qmap (AdjoinRoot.root (qp (algebraMap ↥A E.Loc E.d))) = E.t := by simp [qmap]
def SpanOK : Prop := ∀ f : ↥D, ∃ u v : E.Loc, f = E.fp u + E.fp v * E.t
lemma qmap_bij [Nonempty Q] (H : E.SpanOK) : Function.Bijective E.qmap := by
  have : Nontrivial ↥D := Function.Injective.nontrivial (f := algebraMap ℂ ↥D) (FaithfulSMul.algebraMap_injective ℂ ↥D)
  have : Nontrivial E.Loc := E.fp.domain_nontrivial
  refine ⟨?_, ?_⟩
  · apply (RingHom.injective_iff_ker_eq_bot E.qmap).mpr
    apply le_antisymm _ bot_le
    intro z hz
    obtain ⟨u,v,rfl⟩ := splitq _ z
    change E.qmap _ = 0 at hz
    rw [map_add, map_mul, E.qmap_left, E.qmap_left, E.qmap_right] at hz
    have hs (q : Q) : (E.fp u).val q = 0 ∧ (E.fp v).val q = 0 := by
      obtain ⟨q',hpp,hqq⟩ := E.onto (E.pt q) (-E.t.val q) (neg_ne_zero.mpr (E.t_ne q)) (by rw [E.pd, neg_sq])
      have h1 := congrArg (fun x : ↥D => x.val q) hz
      have h2 := congrArg (fun x : ↥D => x.val q') hz
      change (E.fp u).val q + (E.fp v).val q * E.t.val q = 0 at h1
      change (E.fp u).val q' + (E.fp v).val q' * E.t.val q' = 0 at h2
      rw [E.fp_same u hpp, E.fp_same v hpp, hqq] at h2
      refine ⟨by linear_combination (h1+h2)/2, (mul_eq_zero.mp ?_).resolve_right (E.t_ne q)⟩
      linear_combination (h1-h2)/2
    have hu : u = 0 := E.fp_inj (by rw [map_zero]; apply Subtype.ext; funext q; exact (hs q).1)
    have hv : v = 0 := E.fp_inj (by rw [map_zero]; apply Subtype.ext; funext q; exact (hs q).2)
    simp [hu,hv]
  · intro f
    obtain ⟨u,v,rfl⟩ := H f
    exact ⟨algebraMap E.Loc _ u + algebraMap E.Loc _ v * AdjoinRoot.root _, by
      simp only [map_add, map_mul, E.qmap_left, E.qmap_right]⟩
noncomputable def qeEquiv [Nonempty Q] (H : E.SpanOK) :
    letI := E.fp.toAlgebra
    AdjoinRoot (qp (algebraMap ↥A E.Loc E.d)) ≃ₐ[E.Loc] ↥D := by
  letI : Algebra E.Loc ↥D := E.fp.toAlgebra
  exact AlgEquiv.ofBijective ⟨E.qmap,E.qmap_left⟩ (E.qmap_bij H)
lemma etale [Nonempty Q] (H : E.SpanOK) : E.fp.Etale := by
  let : Algebra E.Loc ↥D := E.fp.toAlgebra
  have : Algebra.Etale E.Loc (AdjoinRoot (qp (algebraMap ↥A E.Loc E.d))) := qe _ E.d_unit ev2
  exact Algebra.Etale.of_equiv (E.qeEquiv H)
lemma pull_eq : E.pull = E.fp.comp (algebraMap ↥A E.Loc) := RingHom.ext (fun w => (E.fp_base w).symm)
lemma pull_etale [Nonempty Q] (H : E.SpanOK) : E.pull.Etale := by
  rw [E.pull_eq]
  exact RingHom.Etale.stableUnderComposition _ _ ((RingHom.etale_algebraMap).mpr (Algebra.Etale.of_isLocalizationAway E.d)) (E.etale H)
lemma spec_range [Nonempty Q] (H : E.SpanOK) :
    Set.range (PrimeSpectrum.comap E.pull) = ↑(PrimeSpectrum.basicOpen E.d) := by
  let : Algebra E.Loc ↥D := E.fp.toAlgebra
  have : Nontrivial ↥D := Function.Injective.nontrivial (f := algebraMap ℂ ↥D) (FaithfulSMul.algebraMap_injective ℂ ↥D)
  have : Module.Free E.Loc ↥D := Module.Free.of_basis ((AdjoinRoot.powerBasis' (qm _)).basis.map (E.qeEquiv H).toLinearEquiv)
  have hs : Function.Surjective (PrimeSpectrum.comap E.fp) := PrimeSpectrum.comap_surjective_of_faithfullyFlat
  rw [E.pull_eq, PrimeSpectrum.comap_comp, Set.range_comp, hs.range_eq, Set.image_univ]
  exact PrimeSpectrum.localization_away_comap_range _ _

noncomputable def forms : Subalgebra ℂ (Q → ℂ) where
  carrier := {f | ∃ u v : E.Loc, ∀ q, f q = (E.fp u).val q + (E.fp v).val q * E.t.val q}
  zero_mem' := ⟨0,0,by simp⟩
  one_mem' := ⟨1,0,by simp⟩
  algebraMap_mem' c := ⟨algebraMap ↥A E.Loc (algebraMap ℂ ↥A c),0,by simp [E.fp_base, E.pull_apply]⟩
  add_mem' := by
    rintro f g ⟨u,v,h⟩ ⟨x,y,h'⟩
    refine ⟨u+x,v+y,fun q => ?_⟩
    simp only [Pi.add_apply, h, h', map_add, Subalgebra.coe_add]; ring
  mul_mem' := by
    rintro f g ⟨u,v,h⟩ ⟨x,y,h'⟩
    refine ⟨u*x - v*y*algebraMap ↥A E.Loc E.d,u*y+v*x,fun q => ?_⟩
    simp only [Pi.mul_apply,h,h',map_sub,map_mul,map_add, E.fp_base, E.pull_d,
      Subalgebra.coe_sub, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_neg, Subalgebra.coe_pow,
      Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.pow_apply]
    ring
lemma mem_fp (u : E.Loc) : (E.fp u).val ∈ E.forms := ⟨u,0,by simp⟩
lemma mem_t : E.t.val ∈ E.forms := ⟨0,1,by simp⟩
lemma mem_ti : E.ti.val ∈ E.forms := by
  let a : E.Loc := ↑(E.d_unit.unit⁻¹)
  have ha : algebraMap ↥A E.Loc E.d * a = 1 := by rw [← E.d_unit.unit_spec]; exact Units.mul_inv _
  have h := congrArg E.fp ha
  rw [map_mul,E.fp_base,E.pull_d,map_one] at h
  refine ⟨0,-a,fun q => ?_⟩
  have h' := congrArg (fun f : ↥D => f.val q) h
  have ht := congrArg (fun f : ↥D => f.val q) E.t_inv
  change -(E.t.val q)^2 * (E.fp a).val q = 1 at h'
  change E.t.val q * E.ti.val q = 1 at ht
  rw [map_zero, map_neg]
  change E.ti.val q = 0 + -(E.fp a).val q * E.t.val q
  apply mul_left_cancel₀ (E.t_ne q)
  rw [ht]
  linear_combination -h'
end Cover

variable {m : ℕ}
lemma cj_assoc (g h : GL₂) (B : MatrixTuple m) : conjugate g (conjugate h B) = conjugate (g*h) B := by
  ext i j k
  simp only [conjugate, _root_.mul_inv_rev, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_assoc]
lemma cj_one (B : MatrixTuple m) : conjugate 1 B = B := by funext i; simp [conjugate]
lemma cj_trace (g : GL₂) (B : MatrixTuple m) (i : Fin (m+1)) : trace (conjugate g B i) = trace (B i) := by
  unfold conjugate
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  simp
lemma cj_det (g : GL₂) (B : MatrixTuple m) (i : Fin (m+1)) : det (conjugate g B i) = det (B i) := by
  unfold conjugate
  rw [det_mul, det_mul, mul_comm (det (g : Mat₂)), mul_assoc, ← det_mul]
  simp
noncomputable def cc (g : GL₂) (B : Space m) : Space m :=
  ⟨conjugate g B.val, fun i => (cj_trace _ _ _).trans (B.property i)⟩
lemma diag_cj (g : GL₂) (hg : IsDiagonal g) (a : ℂ) :
    (g : Mat₂) * diagonalPair a * ((g⁻¹ : GL₂) : Mat₂) = diagonalPair a := by
  change (g : Mat₂) 0 1 = 0 ∧ (g : Mat₂) 1 0 = 0 at hg
  have h : (g : Mat₂) * diagonalPair a = diagonalPair a * (g : Mat₂) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [diagonalPair, mul_apply, Fin.sum_univ_two, hg.1, hg.2, mul_comm]
  rw [h, Matrix.mul_assoc]; simp
noncomputable def scl (g : GL₂) (hg : IsDiagonal g) (s : Slice m) : Slice m :=
  ⟨cc g s.val, by
    obtain ⟨t, ht, hs⟩ := s.property
    exact ⟨t, ht, by change (g : Mat₂) * s.val.val 0 * ((g⁻¹ : GL₂) : Mat₂) = _; rw [hs, diag_cj _ hg]⟩⟩
noncomputable def base (m : ℕ) (a : ℂ) (ha : a ≠ 0) : Slice m :=
  ⟨⟨specialTuple m a, fun i => by
      by_cases hi : i = 0 <;> simp [specialTuple, hi, diagonalPair, Matrix.trace, Fin.sum_univ_two]⟩,
    ⟨a, ha, by simp [specialTuple]⟩⟩
instance (m : ℕ) : Nonempty (SliceProduct m) := ⟨(1, base m 1 one_ne_zero)⟩
noncomputable def point (p : SliceProduct m) : Space m := cc p.1 p.2.val
noncomputable def evl (p : SliceProduct m) : ℂ := p.2.val.val 0 0 0
lemma sl (s : Slice m) : s.val.val 0 = diagonalPair (s.val.val 0 0 0) ∧ s.val.val 0 0 0 ≠ 0 := by
  obtain ⟨t, ht, h⟩ := s.property
  have h' : s.val.val 0 0 0 = t := by rw [h]; simp [diagonalPair]
  rw [h']; exact ⟨h, ht⟩
lemma det_point (p : SliceProduct m) : det ((point p).val 0) = -(evl p)^2 := by
  change det (conjugate p.1 p.2.val.val 0) = _
  rw [cj_det, (sl p.2).1]
  simp [evl, diagonalPair, pow_two]
lemma point_right {p q : SliceProduct m} (h : rightOrbit p q) : point p = point q := by
  obtain ⟨t, ht, h1, h2⟩ := h
  apply Subtype.ext
  change conjugate p.1 p.2.val.val = conjugate q.1 q.2.val.val
  rw [h1, h2, cj_assoc]; simp
lemma point_left (g : GL₂) (p : SliceProduct m) : (point (g*p.1,p.2)).val = conjugate g (point p).val :=
  (cj_assoc g p.1 _).symm
lemma evl_right {p q : SliceProduct m} (h : rightOrbit p q) : evl p = evl q := by
  obtain ⟨t, ht, h1, h2⟩ := h
  have hx : conjugate t q.2.val.val = p.2.val.val := by rw [h2,cj_assoc,mul_inv_cancel,cj_one]
  have hh := congrFun hx 0
  change (t : Mat₂) * q.2.val.val 0 * ((t⁻¹ : GL₂) : Mat₂) = _ at hh
  rw [(sl q.2).1, diag_cj _ ht] at hh
  have he := congrArg (fun A : Mat₂ => A 0 0) hh
  simpa [diagonalPair,evl] using he.symm

noncomputable def chart (A : Mat₂) (t : ℂ) (b : Bool) : Mat₂ :=
  if b then !![A 0 1, t - A 0 0; t - A 0 0, -A 1 0] else
    !![t + A 0 0, -A 0 1; A 1 0, t + A 0 0]
lemma trace_last (A : Mat₂) (hA : trace A = 0) : A 1 1 = - A 0 0 := by
  simp [trace, Fin.sum_univ_two] at hA
  exact eq_neg_of_add_eq_zero_right hA
lemma chbc (A : Mat₂) (t : ℂ) (hA : trace A = 0) (hd : det A = -(t^2)) :
    A 0 1 * A 1 0 = t^2 - A 0 0 ^ 2 := by
  rw [det_fin_two, trace_last _ hA] at hd
  linear_combination -hd
lemma chart_det (A : Mat₂) (t : ℂ) (b : Bool) (hA : trace A = 0) (hd : det A = -(t^2)) :
    det (chart A t b) = if b then -(2*t*(t-A 0 0)) else 2*t*(t+A 0 0) := by
  cases b <;> simp [chart, det_fin_two] <;>
    first | linear_combination chbc A t hA hd | linear_combination -(chbc A t hA hd)
lemma chart_mul (A : Mat₂) (t : ℂ) (b : Bool) (hA : trace A = 0) (hd : det A = -(t^2)) :
    A * chart A t b = chart A t b * diagonalPair t := by
  ext i j; fin_cases i <;> fin_cases j <;> cases b <;>
    simp [chart, diagonalPair, mul_apply, Fin.sum_univ_two, trace_last _ hA] <;>
    first | linear_combination chbc A t hA hd | linear_combination -(chbc A t hA hd) | ring
noncomputable def chartG (A : Mat₂) (t : ℂ) (b : Bool) (h : det (chart A t b) ≠ 0) : GL₂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero _ h
lemma chart_diag (B : Space m) (t : ℂ) (hd : det (B.val 0) = -(t^2))
    (b : Bool) (h : det (chart (B.val 0) t b) ≠ 0) :
    conjugate (chartG (B.val 0) t b h)⁻¹ B.val 0 = diagonalPair t := by
  let g := chartG (B.val 0) t b h
  change (↑(g⁻¹) : Mat₂) * B.val 0 * (↑g : Mat₂) = _
  rw [Matrix.mul_assoc]
  have hh : B.val 0 * (↑g : Mat₂) = (↑g : Mat₂) * diagonalPair t := chart_mul _ _ _ (B.property 0) hd
  rw [hh, ← Matrix.mul_assoc]; simp
noncomputable def sectionPt (B : Space m) (t : ℂ) (ht : t ≠ 0) (hd : det (B.val 0) = -(t^2))
    (b : Bool) (h : det (chart (B.val 0) t b) ≠ 0) : SliceProduct m :=
  (chartG (B.val 0) t b h, ⟨cc (chartG (B.val 0) t b h)⁻¹ B, ⟨t, ht, chart_diag B t hd b h⟩⟩)
lemma section_point (B : Space m) (t : ℂ) (ht : t ≠ 0) (hd : det (B.val 0) = -(t^2))
    (b : Bool) (h : det (chart (B.val 0) t b) ≠ 0) : point (sectionPt B t ht hd b h) = B := by
  apply Subtype.ext
  change conjugate (chartG _ _ _ h) (conjugate (chartG _ _ _ h)⁻¹ B.val) = _
  rw [cj_assoc, mul_inv_cancel, cj_one]
lemma section_evl (B : Space m) (t : ℂ) (ht : t ≠ 0) (hd : det (B.val 0) = -(t^2))
    (b : Bool) (h : det (chart (B.val 0) t b) ≠ 0) : evl (sectionPt B t ht hd b h) = t := by
  change conjugate (chartG _ _ _ h)⁻¹ B.val 0 0 0 = t
  simp [chart_diag B t hd b h, diagonalPair]
lemma chart_cover (B : Space m) (t : ℂ) (hd : det (B.val 0) = -(t^2)) :
    det (chart (B.val 0) t false) - det (chart (B.val 0) t true) = 4*t^2 := by
  rw [chart_det _ _ _ (B.property 0) hd, chart_det _ _ _ (B.property 0) hd]
  simp; ring
lemma joint_surj (B : Space m) (t : ℂ) (ht : t ≠ 0) (hd : det (B.val 0) = -(t^2)) :
    ∃ p : SliceProduct m, point p = B ∧ evl p = t := by
  have hh := chart_cover B t hd
  have hn : ∃ b, det (chart (B.val 0) t b) ≠ 0 := by
    by_contra! H
    rw [H, H, sub_self] at hh
    exact (mul_ne_zero (by norm_num) (pow_ne_zero _ ht)) hh.symm
  obtain ⟨b,h⟩ := hn
  exact ⟨_, section_point B t ht hd b h, section_evl B t ht hd b h⟩
lemma diag_of_comm (g : GL₂) (a : ℂ) (ha : a ≠ 0)
    (h : (g : Mat₂) * diagonalPair a = diagonalPair a * (g : Mat₂)) : IsDiagonal g := by
  have h₁ := congrArg (fun A : Mat₂ => A 0 1) h
  have h₂ := congrArg (fun A : Mat₂ => A 1 0) h
  simp [diagonalPair, mul_apply, Fin.sum_univ_two] at h₁ h₂
  refine ⟨(mul_eq_zero.mp ?_).resolve_right ha, (mul_eq_zero.mp ?_).resolve_right ha⟩
  · linear_combination -h₁/2
  · linear_combination h₂/2
lemma point_compat {p q : SliceProduct m} (hp : point p = point q) (he : evl p = evl q) : rightOrbit p q := by
  let t := p.1⁻¹ * q.1
  have hG : q.1 = p.1 * t := by simp [t, ← mul_assoc]
  have hh : q.2.val.val = conjugate t⁻¹ p.2.val.val := by
    have hh := congrArg (fun B : Space m => conjugate q.1⁻¹ B.val) hp.symm
    change conjugate q.1⁻¹ (conjugate q.1 q.2.val.val) =
      conjugate q.1⁻¹ (conjugate p.1 p.2.val.val) at hh
    rw [cj_assoc, cj_assoc, inv_mul_cancel, cj_one] at hh
    simpa [t, _root_.mul_inv_rev] using hh
  have hh' : conjugate t q.2.val.val = p.2.val.val := by rw [hh, cj_assoc, mul_inv_cancel, cj_one]
  have diag := congrFun hh' 0
  change (t : Mat₂) * q.2.val.val 0 * (↑t⁻¹ : Mat₂) = p.2.val.val 0 at diag
  rw [(sl q.2).1, (sl p.2).1, show q.2.val.val 0 0 0 = p.2.val.val 0 0 0 from he.symm] at diag
  have comm := congrArg (fun A : Mat₂ => A * (t : Mat₂)) diag
  simp only [Matrix.mul_assoc] at comm
  have hinv : ((t⁻¹ : GL₂) : Mat₂) * (t : Mat₂) = 1 := by simp
  rw [hinv, mul_one] at comm
  exact ⟨t, diag_of_comm t _ (sl p.2).2 comm, hG, hh⟩

variable {P : Type}
lemma in_det (L : Subalgebra ℂ (P → ℂ)) {M : P → Mat₂} (h : ∀ j k, (fun p => M p j k) ∈ L) :
    (fun p => det (M p)) ∈ L := by
  simp only [det_fin_two]
  exact L.toSubring.sub_mem (L.mul_mem (h _ _) (h _ _)) (L.mul_mem (h _ _) (h _ _))
lemma in_adj (L : Subalgebra ℂ (P → ℂ)) {M : P → Mat₂} (h : ∀ j k, (fun p => M p j k) ∈ L) :
    ∀ j k, (fun p => adjugate (M p) j k) ∈ L := by
  intro j k
  fin_cases j <;> fin_cases k <;> simp only [adjugate_fin_two, Matrix.of_apply] <;>
    first | exact h _ _ | exact L.toSubring.neg_mem (h _ _)
lemma in_mul (L : Subalgebra ℂ (P → ℂ)) {M N : P → Mat₂} (h : ∀ j k, (fun p => M p j k) ∈ L)
    (h' : ∀ j k, (fun p => N p j k) ∈ L) : ∀ j k, (fun p => (M p * N p) j k) ∈ L := by
  intro j k
  simp only [mul_apply, Fin.sum_univ_two]
  exact L.add_mem (L.mul_mem (h _ _) (h' _ _)) (L.mul_mem (h _ _) (h' _ _))
lemma gi (g : GL₂) : ((g⁻¹ : GL₂) : Mat₂) = (det (g : Mat₂))⁻¹ • adjugate (g : Mat₂) := by
  rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def]; simp [Ring.inverse_eq_inv]
lemma coord (i : Fin (m+1)) (j k : Fin 2) : (fun B : Space m => B.val i j k) ∈ ambientRing m :=
  Algebra.subset_adjoin ⟨(i,j,k),rfl⟩
lemma slcoord (i : Fin (m+1)) (j k : Fin 2) : (fun p : SliceProduct m => p.2.val.val i j k) ∈ sliceProductRing m :=
  Algebra.subset_adjoin (Or.inr ⟨_, Or.inl ⟨(i,j,k),rfl⟩, rfl⟩)
lemma pull_mem (f : Space m → ℂ) (hf : f ∈ ambientRing m) :
    (fun p : SliceProduct m => f (point p)) ∈ sliceProductRing m := by
  let R := sliceProductRing m
  have hg (j k : Fin 2) : (fun p : SliceProduct m => (p.1 : Mat₂) j k) ∈ R :=
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨(j,k),rfl⟩))
  have hd : (fun p : SliceProduct m => (det (p.1 : Mat₂))⁻¹) ∈ R :=
    Algebra.subset_adjoin (Or.inl (Or.inr rfl))
  have hgi (j k : Fin 2) : (fun p : SliceProduct m => ((p.1⁻¹ : GL₂) : Mat₂) j k) ∈ R := by
    simp only [gi, Matrix.smul_apply, smul_eq_mul]
    exact R.mul_mem hd (in_adj R hg _ _)
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i,j,k⟩,rfl⟩ := hx
    exact in_mul R (in_mul R hg (slcoord i)) hgi _ _
  | algebraMap c => exact R.algebraMap_mem c
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | mul x y _ _ hx hy => exact R.mul_mem hx hy
lemma chart_mem (L : Subalgebra ℂ (P → ℂ)) {B : P → Mat₂} (hB : ∀ j k, (fun p => B p j k) ∈ L)
    {t : P → ℂ} (ht : t ∈ L) (b : Bool) : ∀ j k, (fun p => chart (B p) (t p) b j k) ∈ L := by
  intro j k
  fin_cases j <;> fin_cases k <;> cases b <;> simp only [chart, Bool.false_eq_true, if_false, if_true, Matrix.of_apply] <;>
    first | exact hB _ _ | exact L.add_mem ht (hB _ _) | exact L.toSubring.sub_mem ht (hB _ _) | exact L.toSubring.neg_mem (hB _ _)

section
variable (L : Subalgebra ℂ (P → ℂ)) (d : ↥L)
abbrev Domain := {p : P // d.val p ≠ 0}
def Cleared (f : Domain L d → ℂ) : Prop :=
  ∃ n : ℕ, ∃ g : ↥L, ∀ p : Domain L d, g.val p.val = (d.val p.val)^n * f p
lemma clear_reg (g : ↥L) : Cleared L d (fun p => g.val p.val) := ⟨0, g, fun p => by simp⟩
lemma clear_frac (g : ↥L) : Cleared L d (fun p => (d.val p.val)⁻¹ * g.val p.val) := by
  refine ⟨1,g,fun p => ?_⟩
  rw [pow_one, ← mul_assoc, mul_inv_cancel₀ p.property, one_mul]
lemma clear_add {f g : Domain L d → ℂ} (hf : Cleared L d f) (hg : Cleared L d g) : Cleared L d (f+g) := by
  obtain ⟨n,u,hu⟩ := hf
  obtain ⟨k,v,hv⟩ := hg
  refine ⟨n+k,d^k*u+d^n*v,fun p => ?_⟩
  change d.val p.val ^ k * u.val p.val + d.val p.val ^ n * v.val p.val = _
  rw [hu, hv, pow_add, Pi.add_apply]; ring
lemma clear_mul {f g : Domain L d → ℂ} (hf : Cleared L d f) (hg : Cleared L d g) : Cleared L d (f*g) := by
  obtain ⟨n,u,hu⟩ := hf
  obtain ⟨k,v,hv⟩ := hg
  refine ⟨n+k,u*v,fun p => ?_⟩
  change u.val p.val * v.val p.val = _
  rw [hu, hv, pow_add, Pi.mul_apply]; ring
lemma glue (d' : ↥L) (hcop : IsCoprime d d') (f : P → ℂ)
    (h : Cleared L d (fun p => f p.val)) (h' : Cleared L d' (fun p => f p.val)) : f ∈ L := by
  have aux (x : ↥L) (h : Cleared L x (fun p => f p.val)) : ∃ n : ℕ, ∃ z : ↥L,
      ∀ p : P, z.val p = (x.val p)^n * f p := by
    obtain ⟨n,z,hz⟩ := h
    refine ⟨n+1,x*z,fun p => ?_⟩
    change x.val p * z.val p = _
    by_cases hp : x.val p = 0
    · simp [hp]
    · rw [hz ⟨p,hp⟩, pow_succ]; ring
  obtain ⟨n,u,hu⟩ := aux d h
  obtain ⟨k,v,hv⟩ := aux d' h'
  have hc : IsCoprime (d^n) (d'^k) := hcop.pow
  obtain ⟨x,y,hxy⟩ := hc
  suffices (x*u+y*v).val = f from this ▸ (x*u+y*v).property
  funext p
  change x.val p * u.val p + y.val p * v.val p = f p
  rw [hu,hv,← mul_assoc,← mul_assoc,← add_mul]
  have hp := congrArg (fun w : ↥L => w.val p) hxy
  change x.val p * d.val p ^ n + y.val p * d'.val p ^ k = 1 at hp
  rw [hp,one_mul]
lemma local_reg (M : P → Mat₂) (B : P → MatrixTuple m) (tinv : ↥L)
    (hM : ∀ j k, (fun p => M p j k) ∈ L) (hB : ∀ i j k, (fun p => B p i j k) ∈ L)
    (hd : ∀ p, d.val p = det (M p)) (s : Domain L d → SliceProduct m)
    (hg : ∀ p, ((s p).1 : Mat₂) = M p.val)
    (hs : ∀ p, (s p).2.val.val = conjugate (s p).1⁻¹ (B p.val))
    (ht : ∀ p, ((s p).2.val.val 0 0 0)⁻¹ = tinv.val p.val)
    (f : SliceProduct m → ℂ) (hf : f ∈ sliceProductRing m) : Cleared L d (f ∘ s) := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (hx|hx)|hx
    · obtain ⟨⟨j,k⟩,rfl⟩ := hx
      convert clear_reg L d ⟨_, hM j k⟩ using 1
      funext p; exact congrArg (fun A : Mat₂ => A j k) (hg p)
    · have h' : x = (fun p : SliceProduct m => (det (p.1 : Mat₂))⁻¹) := hx
      subst x
      convert clear_frac L d (1 : ↥L) using 1
      funext p; simp [hg, hd]
    · obtain ⟨y,hy,rfl⟩ := hx
      rcases hy with hy|hy
      · obtain ⟨⟨i,j,k⟩,rfl⟩ := hy
        let z : ↥L := ⟨fun p => (adjugate (M p) * B p i * M p) j k,
          in_mul L (in_mul L (in_adj L hM) (hB i)) hM j k⟩
        convert clear_frac L d z using 1
        funext p
        change (s p).2.val.val i j k = _
        rw [hs]
        simp only [conjugate, inv_inv, gi (s p).1, hg, hd, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
        rfl
      · have h' : y = (fun ss : Slice m => (ss.val.val 0 0 0)⁻¹) := hy
        subst y
        convert clear_reg L d tinv using 1
        funext p; exact ht p
  | algebraMap c => exact clear_reg L d (algebraMap ℂ ↥L c)
  | add x y _ _ hx hy => exact clear_add L d hx hy
  | mul x y _ _ hx hy => exact clear_mul L d hx hy
end

noncomputable def detA (m : ℕ) : ↥(ambientRing m) := ⟨fun B => det (B.val 0), in_det _ (coord 0)⟩
noncomputable def detG (m : ℕ) : ↥(ambientInvariants m) := ⟨(detA m).val, (detA m).property,
  fun B C ⟨g, hg⟩ => by change det (B.val 0) = det (C.val 0); rw [hg, cj_det]⟩
noncomputable def pullA (m : ℕ) : ↥(ambientRing m) →+* ↥(contractedRing m) where
  toFun f := ⟨fun p => f.val (point p), pull_mem f.val f.property, fun _ _ h => congrArg f.val (point_right h)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
noncomputable def eig (m : ℕ) : ↥(contractedRing m) := ⟨evl, slcoord 0 0 0, fun _ _ => evl_right⟩
noncomputable def eigi (m : ℕ) : ↥(contractedRing m) := ⟨fun p => (evl p)⁻¹,
  Algebra.subset_adjoin (Or.inr ⟨_, Or.inr rfl,rfl⟩), fun _ _ h => congrArg Inv.inv (evl_right h)⟩
noncomputable def XA (m : ℕ) : Cover (ambientRing m) (contractedRing m) :=
  ⟨point, detA m, eig m, eigi m, by
    apply Subtype.ext; funext p; exact mul_inv_cancel₀ (sl p.2).2,
    det_point, joint_surj, pullA m, fun _ _ => rfl⟩
noncomputable def pullG (m : ℕ) : ↥(ambientInvariants m) →+* ↥(contractedInvariants m) where
  toFun f := ⟨(pullA m (invariantInclusion m f)).val, (pullA m (invariantInclusion m f)).property,
    fun p q ⟨g,hg,hs⟩ => f.property.2 _ _ ⟨g,by
      have hq : q = (g*p.1,p.2) := Prod.ext hg hs
      rw [hq, point_left]⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
noncomputable def XG (m : ℕ) : Cover (ambientInvariants m) (contractedInvariants m) :=
  ⟨point, detG m, ⟨evl,(eig m).property,fun _ _ ⟨_,_,h⟩ => congrArg (fun s : Slice m => s.val.val 0 0 0) h.symm⟩,
    ⟨_,(eigi m).property, fun _ _ ⟨_,_,h⟩ => congrArg (fun s : Slice m => (s.val.val 0 0 0)⁻¹) h.symm⟩,
    by apply Subtype.ext; funext p; exact mul_inv_cancel₀ (sl p.2).2,
    det_point,joint_surj,pullG m,fun _ _ => rfl⟩

set_option maxHeartbeats 1000000 in
lemma spanA (m : ℕ) : (XA m).SpanOK := by
  let E := XA m
  let L := E.forms
  have hb (i : Fin (m+1)) (j k : Fin 2) : (fun p : SliceProduct m => (point p).val i j k) ∈ L := by
    have h := E.mem_fp (algebraMap ↥(ambientRing m) E.Loc ⟨_,coord i j k⟩)
    rwa [E.fp_base] at h
  let M (b : Bool) (p : SliceProduct m) := chart ((point p).val 0) (evl p) b
  have hM (b : Bool) : ∀ j k, (fun p => M b p j k) ∈ L := chart_mem L (hb 0) E.mem_t b
  let D (b : Bool) : ↥L := ⟨fun p => det (M b p), in_det L (hM b)⟩
  let Ti : ↥L := ⟨(eigi m).val, E.mem_ti⟩
  have hcop : IsCoprime (D false) (D true) := by
    let r : ↥L := algebraMap ℂ ↥L (4⁻¹ : ℂ) * Ti^2
    refine ⟨r,-r,?_⟩
    apply Subtype.ext; funext p
    change (4⁻¹ : ℂ) * (evl p)⁻¹ ^ 2 * det (M false p) +
      -((4⁻¹ : ℂ) * (evl p)⁻¹ ^ 2) * det (M true p) = 1
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, chart_cover (point p) (evl p) (det_point p)]
    have hn : evl p ≠ 0 := (sl p.2).2
    field_simp [hn]
  intro f
  have localH (b : Bool) : Cleared L (D b) (fun p => f.val p.val) := by
    let s (p : Domain L (D b)) := sectionPt (point p.val) (evl p.val) (sl p.val.2).2 (det_point p.val) b p.property
    have hh := local_reg L (D b) (M b) (fun p => (point p).val) Ti (hM b) hb (fun _ => rfl)
      s (fun _ => rfl) (fun _ => rfl) (fun p => congrArg Inv.inv (section_evl _ _ _ _ _ _)) f.val f.property.1
    convert hh using 1
    funext p
    exact f.property.2 _ _ (point_compat (section_point _ _ _ _ _ _).symm (section_evl _ _ _ _ _ _).symm)
  obtain ⟨u,v,h⟩ := glue L (D false) (D true) hcop f.val (localH false) (localH true)
  exact ⟨u,v,Subtype.ext (funext h)⟩

lemma coeff_desc (m : ℕ) (u : (XA m).Loc)
    (h : ∀ p q : SliceProduct m, ambientOrbit (point p) (point q) →
      ((XA m).fp u).val p = ((XA m).fp u).val q) :
    ∃ v : (XG m).Loc, ((XG m).fp v).val = ((XA m).fp u).val := by
  let E := XA m
  let F := XG m
  obtain ⟨w,n,hw⟩ := E.fp_frac u
  let w' : ↥(ambientInvariants m) := ⟨(E.d*w).val,(E.d*w).property,by
    intro B C hBC
    have hd : E.d.val B = E.d.val C := (detG m).property.2 _ _ hBC
    change E.d.val B * w.val B = E.d.val C * w.val C
    by_cases hB : E.d.val B = 0
    · simp [← hd,hB]
    · obtain ⟨p,hp⟩ := E.exists_pt B hB
      obtain ⟨q,hq⟩ := E.exists_pt C (hd ▸ hB)
      have hi := h p q (by change ambientOrbit (E.pt p) (E.pt q); rw [hp,hq]; exact hBC)
      have h1 := hw p
      have h2 := hw q
      rw [hp] at h1
      rw [hq] at h2
      rw [← h1, ← h2, hi, hd]⟩
  let v := IsLocalization.mk' F.Loc w' (⟨F.d^(n+1),⟨n+1,rfl⟩⟩ : Submonoid.powers F.d)
  refine ⟨v,funext fun q => ?_⟩
  have hh := IsLocalization.mk'_spec F.Loc w' (⟨F.d^(n+1),⟨n+1,rfl⟩⟩ : Submonoid.powers F.d)
  have hh' := congrArg F.fp hh
  change F.fp (v * algebraMap _ F.Loc (F.d^(n+1))) = F.fp (algebraMap _ F.Loc w') at hh'
  rw [map_mul, F.fp_base,F.fp_base,map_pow] at hh'
  have he := congrArg (fun x : ↥(contractedInvariants m) => x.val q) hh'
  change (F.fp v).val q * (E.d.val (E.pt q))^(n+1) = E.d.val (E.pt q) * w.val (E.pt q) at he
  change (F.fp v).val q = (E.fp u).val q
  apply mul_right_cancel₀ (pow_ne_zero (n+1) (E.dp q))
  rw [he, ← hw q, pow_succ]
  ring

set_option maxHeartbeats 1000000 in
lemma spanG (m : ℕ) : (XG m).SpanOK := by
  intro f
  let E := XA m
  let F := XG m
  obtain ⟨u,v,h⟩ := spanA m (⟨f.val,f.property.1⟩ : ↥(contractedRing m))
  have hf (p : SliceProduct m) : f.val p = (E.fp u).val p + (E.fp v).val p * evl p :=
    congrArg (fun x : ↥(contractedRing m) => x.val p) h
  have hs (p q : SliceProduct m) (ho : ambientOrbit (point p) (point q)) :
      (E.fp u).val p = (E.fp u).val q ∧ (E.fp v).val p = (E.fp v).val q := by
    obtain ⟨g,hg⟩ := ho
    let q₁ : SliceProduct m := (g*p.1,p.2)
    have hq₁ : E.pt q₁ = E.pt q := Subtype.ext ((point_left g p).trans hg.symm)
    obtain ⟨p',hp',he⟩ := E.onto (E.pt p) (-E.t.val p) (neg_ne_zero.mpr (E.t_ne p)) (by rw [E.pd,neg_sq])
    let q₂ : SliceProduct m := (g*p'.1,p'.2)
    have hq₂ : E.pt q₂ = E.pt q := by
      apply Subtype.ext
      change (point q₂).val = (point q).val
      rw [show (point q₂).val = conjugate g (point p').val from point_left g p', show point p' = point p from hp', ← hg]
    have h1 := f.property.2 p q₁ ⟨g,rfl,rfl⟩
    have h2 := f.property.2 p' q₂ ⟨g,rfl,rfl⟩
    rw [hf p, hf q₁, E.fp_same u hq₁, E.fp_same v hq₁] at h1
    rw [hf p', hf q₂, E.fp_same u hp', E.fp_same v hp', E.fp_same u hq₂, E.fp_same v hq₂] at h2
    change (E.fp u).val p + (E.fp v).val p * evl p = (E.fp u).val q + (E.fp v).val q * evl p at h1
    change (E.fp u).val p + (E.fp v).val p * evl p' = (E.fp u).val q + (E.fp v).val q * evl p' at h2
    rw [show evl p' = -evl p from he] at h2
    refine ⟨by linear_combination (h1+h2)/2, sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_right (show evl p ≠ 0 from E.t_ne p))⟩
    linear_combination (h1-h2)/2
  obtain ⟨u',hu⟩ := coeff_desc m u (fun p q h => (hs p q h).1)
  obtain ⟨v',hv⟩ := coeff_desc m v (fun p q h => (hs p q h).2)
  refine ⟨u',v',Subtype.ext ?_⟩
  funext p
  change f.val p = (F.fp u').val p + (F.fp v').val p * evl p
  rw [hu,hv,hf]

lemma invDiag (g : GL₂) (hg : IsDiagonal g) : IsDiagonal g⁻¹ := by
  change (g : Mat₂) 0 1 = 0 ∧ (g : Mat₂) 1 0 = 0 at hg
  change ((g⁻¹ : GL₂) : Mat₂) 0 1 = 0 ∧ ((g⁻¹ : GL₂) : Mat₂) 1 0 = 0
  rw [gi]; simp [adjugate_fin_two,hg.1,hg.2]
lemma slice_mem (f : SliceProduct m → ℂ) (hf : f ∈ sliceProductRing m) :
    (fun s : Slice m => f (1,s)) ∈ Algebra.adjoin ℂ (sliceCoordinates m) := by
  let R := Algebra.adjoin ℂ (sliceCoordinates m)
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (hx|hx)|hx
    · obtain ⟨⟨i,j⟩,rfl⟩ := hx
      by_cases h : i = j
      · convert R.one_mem using 1; funext p; simp [h]
      · convert R.zero_mem using 1; funext p; simp [h]
    · have hx' : x = fun p : SliceProduct m => (det (p.1 : Mat₂))⁻¹ := hx
      subst x
      convert R.one_mem using 1; funext p; simp
    · obtain ⟨f,hf,rfl⟩ := hx
      exact Algebra.subset_adjoin hf
  | algebraMap c => exact R.algebraMap_mem c
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | mul x y _ _ hx hy => exact R.mul_mem hx hy
lemma prod_mem (f : Slice m → ℂ) (hf : f ∈ Algebra.adjoin ℂ (sliceCoordinates m)) :
    (fun p : SliceProduct m => f p.2) ∈ sliceProductRing m := by
  let R := sliceProductRing m
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin (Or.inr ⟨x,hx,rfl⟩)
  | algebraMap c => exact R.algebraMap_mem c
  | add x y _ _ hx hy => exact R.add_mem hx hy
  | mul x y _ _ hx hy => exact R.mul_mem hx hy
noncomputable def restrictS (m : ℕ) : ↥(contractedInvariants m) →+* ↥(sliceInvariants m) where
  toFun f := ⟨fun s => f.val (1,s), slice_mem _ f.property.1.1, fun s s' ⟨g,hg,hh⟩ => by
    have hr : rightOrbit ((1,s) : SliceProduct m) (g⁻¹,s') := ⟨g⁻¹,invDiag g hg, by simp, by simpa using hh⟩
    have hl : leftOrbit ((g⁻¹,s') : SliceProduct m) (1,s') := ⟨g,by simp,rfl⟩
    exact (f.property.1.2 _ _ hr).trans (f.property.2 _ _ hl)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
noncomputable def extendS (m : ℕ) : ↥(sliceInvariants m) →+* ↥(contractedInvariants m) where
  toFun f := ⟨fun p => f.val p.2, ⟨prod_mem _ f.property.1, fun _ _ ⟨t,ht,_,h⟩ =>
     f.property.2 _ _ ⟨t⁻¹,invDiag t ht,h⟩⟩, fun _ _ ⟨_,_,hq⟩ => congrArg f.val hq.symm⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
noncomputable def eqS (m : ℕ) : ↥(contractedInvariants m) ≃+* ↥(sliceInvariants m) :=
  RingEquiv.ofRingHom (restrictS m) (extendS m) (by ext1; rfl) (by
    ext1 f; apply Subtype.ext; funext p
    exact f.property.2 (1,p.2) p ⟨p.1, by simp, rfl⟩)
end OMA.SliceProof

namespace OMA.SliceComplete
variable {R S : Type} [CommRing R] [CommRing S]
lemma factor_eval (I : Ideal R) {n k : ℕ} (hk : k ≤ n) (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hk (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I k x := by
  obtain ⟨u,rfl⟩ := AdicCompletion.mk_surjective I R x
  simp only [AdicCompletion.evalₐ_mk]
  exact AdicCompletion.Ideal.mk_eq_mk I hk u
noncomputable def completions (I : Ideal R) (J : Ideal S) (E : ∀ n : ℕ, R ⧸ I^n ≃+* S ⧸ J^n)
    (nat : ∀ n k (hk : k ≤ n) (x : R ⧸ I^n), Ideal.Quotient.factorPow J hk (E n x) = E k (Ideal.Quotient.factorPow I hk x)) :
    AdicCompletion I R ≃+* AdicCompletion J S := by
  let forward := AdicCompletion.liftRingHom J
    (fun n => (E n).toRingHom.comp (AdicCompletion.evalₐ I n).toRingHom) (by
      intro k n hk; ext1 x
      exact (nat n k hk _).trans (congrArg (E k) (factor_eval I hk x)))
  let reverse := AdicCompletion.liftRingHom I
    (fun n => (E n).symm.toRingHom.comp (AdicCompletion.evalₐ J n).toRingHom) (by
      intro k n hk; ext1 x
      change Ideal.Quotient.factorPow I hk ((E n).symm (AdicCompletion.evalₐ J n x)) = _
      apply (E k).injective
      rw [← nat n k hk, RingEquiv.apply_symm_apply]
      change _ = E k ((E k).symm (AdicCompletion.evalₐ J k x))
      rw [RingEquiv.apply_symm_apply, factor_eval])
  have hf (n) (x : AdicCompletion I R) : AdicCompletion.evalₐ J n (forward x) = E n (AdicCompletion.evalₐ I n x) :=
    AdicCompletion.evalₐ_liftRingHom J _ _ n x
  have hr (n) (x : AdicCompletion J S) : AdicCompletion.evalₐ I n (reverse x) = (E n).symm (AdicCompletion.evalₐ J n x) :=
    AdicCompletion.evalₐ_liftRingHom I _ _ n x
  refine RingEquiv.ofRingHom forward reverse ?_ ?_ <;> ext1 x <;> apply AdicCompletion.ext_evalₐ <;> intro n
  · change AdicCompletion.evalₐ J n (forward (reverse x)) = _
    rw [hf,hr,RingEquiv.apply_symm_apply]; rfl
  · change AdicCompletion.evalₐ I n (reverse (forward x)) = _
    rw [hr,hf,RingEquiv.symm_apply_apply]; rfl
noncomputable def powMap [Algebra R S] (I : Ideal R) (J : Ideal S) (h : Ideal.map (algebraMap R S) I ≤ J) (n : ℕ) :
    R ⧸ I^n →ₐ[R] S ⧸ J^n :=
  ⟨Ideal.quotientMap _ (algebraMap R S) (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono h n)), fun _ => rfl⟩
lemma fac_nil (I : Ideal R) (n : ℕ) (hn : 0 < n) :
    IsNilpotent (RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_self hn.ne') : R ⧸ I^n →+* R ⧸ I)) := by
  refine ⟨n, ?_⟩
  rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, Ideal.map_quotient_self, Ideal.zero_eq_bot]
set_option maxHeartbeats 1000000 in
lemma compIso [Algebra R S] [Algebra.FormallyEtale R S] (I : Ideal R) (J : Ideal S)
    (h : Ideal.map (algebraMap R S) I ≤ J) (e : (R ⧸ I) ≃+* (S ⧸ J))
    (he : ∀ x, e (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J (algebraMap R S x)) :
    Nonempty (AdicCompletion I R ≃+* AdicCompletion J S) := by
  let F (n : ℕ) := powMap I J h n
  let v : S →ₐ[R] R ⧸ I := ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk J), fun x => by
    change e.symm (Ideal.Quotient.mk J (algebraMap R S x)) = Ideal.Quotient.mk I x
    rw [← he, e.symm_apply_apply]⟩
  have fb (n : ℕ) : Function.Bijective (F n) := by
    by_cases hn : 0 < n
    · let t : R ⧸ I^n →ₐ[R] R ⧸ I := Ideal.Quotient.factorₐ R (Ideal.pow_le_self hn.ne')
      have ts : Function.Surjective t := by
        intro z; obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z; exact ⟨Ideal.Quotient.mk _ z, rfl⟩
      let l := Algebra.FormallySmooth.liftOfSurjective v t ts (fac_nil I n hn)
      have hl (x : S) : t (l x) = v x := Algebra.FormallySmooth.liftOfSurjective_apply ..
      have Hmap : Ideal.map l.toRingHom J ≤ Ideal.map (Ideal.Quotient.mk (I^n)) I := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        have hh := hl x
        have hx' : v x = 0 := by change e.symm (Ideal.Quotient.mk J x) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
        rw [hx'] at hh
        rwa [← Ideal.Quotient.factor_ker (Ideal.pow_le_self hn.ne')]
      have kill : J^n ≤ RingHom.ker l.toRingHom := by
        change J^n ≤ Ideal.comap l.toRingHom ⊥
        rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
        refine (Ideal.pow_right_mono Hmap n).trans ?_
        rw [← Ideal.map_pow, Ideal.map_quotient_self]
      let L := Ideal.Quotient.lift _ l.toRingHom kill
      have hLF : Function.LeftInverse L (F n) := by
        intro x; obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
        exact l.commutes x
      have HH : (F n).comp l = Ideal.Quotient.mkₐ R (J^n) := by
        apply Algebra.FormallyUnramified.ext' (Ideal.Quotient.factor (Ideal.pow_le_self hn.ne') : S ⧸ J^n →+* S ⧸ J) (fac_nil J n hn)
        intro x
        obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (l x)
        change Ideal.Quotient.factor _ ((F n) (l x)) = _
        rw [← hy]
        change Ideal.Quotient.mk J (algebraMap R S y) = Ideal.Quotient.mk J x
        rw [← he]
        have ht := (congrArg t hy).trans (hl x)
        change Ideal.Quotient.mk I y = e.symm (Ideal.Quotient.mk J x) at ht
        rw [ht, e.apply_symm_apply]
      have hFL : Function.RightInverse L (F n) := by
        intro x; obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
        exact AlgHom.congr_fun HH x
      exact ⟨hLF.injective,hFL.surjective⟩
    · have hn0 : n = 0 := by omega
      subst n
      have : Subsingleton (R ⧸ I^0) := by rw [pow_zero, Ideal.one_eq_top]; infer_instance
      have : Subsingleton (S ⧸ J^0) := by rw [pow_zero, Ideal.one_eq_top]; infer_instance
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0,Subsingleton.elim _ _⟩⟩
  let E (n : ℕ) : (R ⧸ I^n) ≃+* (S ⧸ J^n) := (AlgEquiv.ofBijective (F n) (fb n)).toRingEquiv
  refine ⟨completions I J E (fun n k hk x => ?_)⟩
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

instance (e : R →+* ℂ) : (RingHom.ker e).IsPrime := RingHom.ker_isPrime e
noncomputable def ev {P : Type} (A : Subalgebra ℂ (P → ℂ)) (p : P) : ↥A →+* ℂ :=
  (Pi.evalRingHom (fun _ : P => ℂ) p).comp A.val.toRingHom
noncomputable def evLoc (e : R →+* ℂ) : Localization.AtPrime (RingHom.ker e) →+* ℂ :=
  IsLocalization.lift (M := (RingHom.ker e).primeCompl) (g := e) (fun x => isUnit_iff_ne_zero.mpr x.property)
lemma evLoc_base (e : R →+* ℂ) (x : R) :
    evLoc e (algebraMap R (Localization.AtPrime (RingHom.ker e)) x) = e x := IsLocalization.lift_eq _ _
lemma evLoc_ker (e : R →+* ℂ) :
    RingHom.ker (evLoc e) = IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker e)) := by
  ext x
  obtain ⟨⟨y,s⟩,rfl⟩ := IsLocalization.mk'_surjective (RingHom.ker e).primeCompl x
  change IsLocalization.mk' (Localization.AtPrime (RingHom.ker e)) y s ∈ RingHom.ker (evLoc e) ↔
    IsLocalization.mk' (Localization.AtPrime (RingHom.ker e)) y s ∈ IsLocalRing.maximalIdeal _
  rw [IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime (RingHom.ker e)) (RingHom.ker e) y s]
  change (evLoc e) (IsLocalization.mk' _ y s) = 0 ↔ e y = 0
  rw [evLoc, IsLocalization.lift_mk'_spec, mul_zero, eq_comm]
set_option maxHeartbeats 1000000 in
lemma atIso (f : R →+* S) (hf : f.FormallyEtale)
    (e : S →+* ℂ) (he : Function.Surjective (e.comp f)) :
    Nonempty (completedLocalRing (Localization.AtPrime (RingHom.ker (e.comp f))) ≃+*
      completedLocalRing (Localization.AtPrime (RingHom.ker e))) := by
  let p := RingHom.ker (e.comp f)
  let q := RingHom.ker e
  let g := Localization.localRingHom p q f rfl
  let Rl := Localization.AtPrime p
  let Sl := Localization.AtPrime q
  let : Algebra Rl Sl := g.toAlgebra
  have comm : (algebraMap S Sl).comp f = g.comp (algebraMap R Rl) := by
    ext1 x; exact (Localization.localRingHom_to_map p q f rfl x).symm
  let : Algebra R Sl := ((algebraMap S Sl).comp f).toAlgebra
  have hformal : Algebra.FormallyEtale R Sl := by
    apply (RingHom.formallyEtale_algebraMap).mp
    exact hf.comp ((RingHom.formallyEtale_algebraMap).mpr (Algebra.FormallyEtale.of_isLocalization q.primeCompl))
  have : IsScalarTower R Rl Sl := IsScalarTower.of_algebraMap_eq' comm
  have : Algebra.FormallyEtale Rl Sl := Algebra.FormallyEtale.of_restrictScalars (R := R)
  let E₁ := (RingHom.quotientKerEquivOfSurjective (f := evLoc (e.comp f)) (fun c => by
    obtain ⟨r,hr⟩ := he c
    exact ⟨algebraMap R Rl r, (evLoc_base _ _).trans hr⟩))
  let E₂ := (RingHom.quotientKerEquivOfSurjective (f := evLoc e) (fun c => by
    obtain ⟨r,hr⟩ := he c
    exact ⟨algebraMap S Sl (f r), (evLoc_base _ _).trans hr⟩))
  let E₁' := (Ideal.quotEquivOfEq (evLoc_ker (e.comp f)).symm).trans E₁
  let E₂' := (Ideal.quotEquivOfEq (evLoc_ker e).symm).trans E₂
  have hh : evLoc (e.comp f) = (evLoc e).comp g := by
    apply IsLocalization.ringHom_ext p.primeCompl
    ext1 r
    change evLoc (e.comp f) (algebraMap R Rl r) = evLoc e (g (algebraMap R Rl r))
    have hh' : g (algebraMap R Rl r) = algebraMap S Sl (f r) := Localization.localRingHom_to_map p q f rfl r
    rw [evLoc_base, hh', evLoc_base]; rfl
  have hmap : Ideal.map (algebraMap Rl Sl) (IsLocalRing.maximalIdeal Rl) ≤ IsLocalRing.maximalIdeal Sl := by
    rw [Ideal.map_le_iff_le_comap, ← evLoc_ker (e.comp f), ← evLoc_ker e, hh]
    exact le_rfl
  refine compIso _ _ hmap (E₁'.trans E₂'.symm) (fun x => ?_)
  apply E₂'.injective
  change E₂' (E₂'.symm (E₁' (Ideal.Quotient.mk _ x))) = _
  rw [RingEquiv.apply_symm_apply]
  change evLoc (e.comp f) x = evLoc e (g x)
  exact congrArg (fun F : Rl →+* ℂ => F x) hh
lemma completed_iso {P Q : Type} (A : Subalgebra ℂ (P → ℂ)) (B : Subalgebra ℂ (Q → ℂ))
    (p : P) (q : Q) (f : ↥A →+* ↥B) (hf : f.Etale) (h : ∀ x, (f x).val q = x.val p) :
    Nonempty (completedAt A p ≃+* completedAt B q) := by
  have he : (ev B q).comp f = ev A p := RingHom.ext h
  have hs : Function.Surjective ((ev B q).comp f) := by
    rw [he]; intro c; exact ⟨algebraMap ℂ ↥A c,rfl⟩
  have H := atIso f hf.toAlgebra.formallyEtale (ev B q) hs
  rw [he] at H
  exact H
end OMA.SliceComplete

open OMA.SliceProof in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_410469.main := by
  intro m a ha
  let s := base m a ha
  refine ⟨s,rfl,fun t s ht => ⟨scl t ht s,rfl⟩,detG m,fun _ => rfl, (XA m).pull, (XG m).fp,
    fun p => ⟨point p,rfl,fun _ => rfl⟩,(XA m).pull_etale (spanA m), (XA m).spec_range (spanA m),
    fun f => congrArg Subtype.val ((XG m).fp_base f), (XG m).etale (spanG m), ?_⟩
  let f := (restrictS m).comp ((XG m).pull)
  have hs : (restrictS m).Etale := RingHom.Etale.of_bijective (eqS m).bijective
  have hf : f.Etale := RingHom.Etale.stableUnderComposition _ _ ((XG m).pull_etale (spanG m)) hs
  apply OMA.SliceComplete.completed_iso _ _ s.val s f hf
  intro w
  change w.val (point (1,s)) = w.val s.val
  exact congrArg w.val (Subtype.ext (cj_one s.val.val))
