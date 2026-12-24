import OMAStatements.S_mo_390396
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace OMA.S_mo_390396.Proof

private abbrev Mat (N : ℕ) := Matrix (Fin N) (Fin N) ℂ

private lemma conj_ker (G : Type*) [Group G] :
    (MulAut.conj (G := G)).ker = Subgroup.center G := by
  ext g
  change MulAut.conj g = 1 ↔ _
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h y
    have e := DFunLike.congr_fun h y
    exact eq_mul_inv_iff_mul_eq.mp e.symm
  · intro h
    ext y
    exact mul_inv_eq_iff_eq_mul.mpr (h y).symm

private noncomputable def quotientCenter (G : Type*) [Group G] :
    G ⧸ Subgroup.center G ≃* InnGroup G :=
  (QuotientGroup.quotientMulEquivOfEq (conj_ker G).symm).trans
    (QuotientGroup.quotientKerEquivRange MulAut.conj)

private lemma norm_one_iff (z : ℂ) : ‖z‖ = 1 ↔ z * star z = 1 := by
  change ‖z‖ = 1 ↔ z * (starRingEnd ℂ) z = 1
  rw [Complex.mul_conj']
  constructor
  · intro h
    simp [h]
  · intro h
    have e := congrArg Complex.re h
    have hsq : ‖z‖ ^ 2 = 1 := by exact_mod_cast e
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by decide : (2 : ℕ) ≠ 0)).mp hsq

private def scalar (N : ℕ) : Circle →* UGroup N where
  toFun z := ⟨(z : ℂ) • 1, by
    rw [Matrix.mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, mul_one,
      (norm_one_iff _).mp (Circle.norm_coe z), one_smul]⟩
  map_one' := Subtype.ext (by change (1 : ℂ) • (1 : Mat N) = 1; simp)
  map_mul' z w := Subtype.ext (by
    change ((z : ℂ) * (w : ℂ)) • (1 : Mat N) = ((z : ℂ) • 1) * ((w : ℂ) • 1)
    rw [smul_mul_smul_comm, mul_one])

private lemma scalar_apply (N : ℕ) (z : Circle) : (scalar N z : Mat N) = (z : ℂ) • 1 :=
  rfl

private lemma scalar_inj (N : ℕ) [NeZero N] : Function.Injective (scalar N) := by
  intro z w h
  apply Circle.ext
  simpa [scalar_apply] using congrArg (fun U : UGroup N => (U : Mat N) 0 0) h

private lemma scalar_center (N : ℕ) (z : Circle) :
    scalar N z ∈ Subgroup.center (UGroup N) := by
  rw [Subgroup.mem_center_iff]
  intro V
  apply Subtype.ext
  change (V : Mat N) * ((z : ℂ) • 1) = ((z : ℂ) • 1) * (V : Mat N)
  simp

private lemma exists_scalar (N : ℕ) [NeZero N] (U : UGroup N) {z : ℂ}
    (h : (U : Mat N) = z • 1) : ∃ w : Circle, scalar N w = U := by
  have hu := Matrix.mem_unitaryGroup_iff.mp U.2
  rw [h, star_smul, star_one, smul_mul_smul_comm, mul_one] at hu
  have hz : z * star z = 1 := by
    simpa using congrArg (fun M : Mat N => M 0 0) hu
  refine ⟨⟨z, mem_sphere_zero_iff_norm.mpr ((norm_one_iff _).mpr hz)⟩, Subtype.ext ?_⟩
  exact h.symm

private def diagTest (N : ℕ) (r : Fin N) : UGroup N :=
  ⟨Matrix.diagonal (fun j => if j = r then Complex.I else 1), by
    rw [Matrix.mem_unitaryGroup_iff]
    have hs : star (Matrix.diagonal (fun j : Fin N => if j = r then Complex.I else 1)) =
        Matrix.diagonal (fun j : Fin N => star (if j = r then Complex.I else 1)) := by
      ext i j
      simp only [Matrix.star_apply, Matrix.diagonal_apply]
      split_ifs with h₁ h₂ <;> simp_all
    rw [hs, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst j
      by_cases hi : i = r <;> simp [hi]
    · simp [h]⟩

private lemma diag_trace (N : ℕ) (r : Fin N) : Matrix.trace (diagTest N r : Mat N) ≠ 0 := by
  intro h
  have e := congrArg Complex.im h
  simp only [diagTest, Matrix.trace, Matrix.diag, Matrix.diagonal_apply, ↓reduceIte,
    Complex.im_sum, Complex.zero_im] at e
  have he : (fun x : Fin N => (if x = r then Complex.I else 1).im) =
      fun x => if x = r then (1 : ℝ) else 0 := by
    funext x
    split_ifs <;> simp
  rw [he] at e
  simp at e

private noncomputable def swapTest (N : ℕ) (r s : Fin N) : UGroup N :=
  ⟨((1 + Complex.I) / 2 : ℂ) • (1 + Complex.I • Matrix.swap ℂ r s), by
    rw [Matrix.mem_unitaryGroup_iff]
    let S : Mat N := Matrix.swap ℂ r s
    let a : ℂ := (1 + Complex.I) / 2
    change (a • (1 + Complex.I • S)) * star (a • (1 + Complex.I • S)) = 1
    have hs : star S = S := by
      change ((Equiv.swap r s).permMatrix ℂ).conjTranspose = _
      rw [Matrix.conjTranspose_permMatrix]
      rfl
    have hss : S * S = 1 := by
      change Matrix.swap ℂ r s * Matrix.swap ℂ r s = 1
      exact Matrix.swap_mul_self (R := ℂ) r s
    have ha : a * (starRingEnd ℂ) a = (2 : ℂ)⁻¹ := by
      apply Complex.ext <;> norm_num [a, Complex.mul_re, Complex.mul_im, Complex.div_re,
        Complex.div_im, Complex.normSq_apply]
    have hi : Complex.I * -Complex.I = 1 := by simp
    rw [star_smul, star_add, star_one, star_smul, hs, Complex.star_def, Complex.conj_I,
      smul_mul_smul_comm, ha]
    simp only [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one]
    rw [smul_mul_smul_comm, hi, one_smul, hss, neg_smul]
    module⟩

private lemma swap_trace (N : ℕ) [NeZero N] (r s : Fin N) :
    Matrix.trace (swapTest N r s : Mat N) ≠ 0 := by
  intro h
  change Matrix.trace (((1 + Complex.I) / 2 : ℂ) •
    (1 + Complex.I • Matrix.swap ℂ r s)) = 0 at h
  rw [Matrix.trace_smul, smul_eq_mul] at h
  have ha : ((1 + Complex.I) / 2 : ℂ) ≠ 0 := by
    apply div_ne_zero _ (by norm_num)
    intro e
    have he := congrArg Complex.re e
    norm_num at he
  have e := congrArg Complex.re ((mul_eq_zero.mp h).resolve_left ha)
  have he : (Matrix.trace (Matrix.swap ℂ r s)).im = 0 := by
    rw [Matrix.trace, Complex.im_sum]
    apply Finset.sum_eq_zero
    intro i _
    change (Matrix.swap ℂ r s i i).im = 0
    simp only [Matrix.swap, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    by_cases h' : (Equiv.swap r s) i = i <;> simp [h']
  have hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  apply hn
  simpa [Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, he] using e

private lemma test_comm_scalar (N : ℕ) [NeZero N] (U : UGroup N)
    (h : ∀ V : UGroup N, Matrix.trace (V : Mat N) ≠ 0 → U * V = V * U) :
    ∃ a : ℂ, (U : Mat N) = a • 1 := by
  have ho : ∀ r s : Fin N, r ≠ s → (U : Mat N) r s = 0 := by
    intro r s hrs
    have e := congrArg (fun W : UGroup N => (W : Mat N) r s)
      (h (diagTest N r) (diag_trace N r))
    change ((U : Mat N) * Matrix.diagonal (fun j => if j = r then Complex.I else 1)) r s =
      (Matrix.diagonal (fun j => if j = r then Complex.I else 1) * (U : Mat N)) r s at e
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, hrs.symm, if_false, if_true,
      mul_one] at e
    by_contra hn
    have ee : Complex.I = 1 := mul_right_cancel₀ hn (e.symm.trans (one_mul _).symm)
    have ei := congrArg Complex.im ee
    norm_num at ei
  have hd : ∀ r s : Fin N, (U : Mat N) r r = (U : Mat N) s s := by
    intro r s
    let S : Mat N := Matrix.swap ℂ r s
    let a : ℂ := (1 + Complex.I) / 2
    have e := congrArg (fun W : UGroup N => (W : Mat N)) (h (swapTest N r s) (swap_trace N r s))
    change (U : Mat N) * (a • (1 + Complex.I • S)) =
      (a • (1 + Complex.I • S)) * (U : Mat N) at e
    have ha : a ≠ 0 := by
      apply div_ne_zero _ (by norm_num)
      intro he
      have hh := congrArg Complex.re he
      norm_num at hh
    simp only [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, Matrix.mul_one,
      Matrix.one_mul] at e
    have e' := add_left_cancel ((smul_right_injective (Mat N) ha) e)
    have e'' := (smul_right_injective (Mat N) Complex.I_ne_zero) e'
    have hh := congrArg (fun M : Mat N => M r s) e''
    change ((U : Mat N) * Matrix.swap ℂ r s) r s =
      (Matrix.swap ℂ r s * (U : Mat N)) r s at hh
    simpa [Matrix.swap_mul_apply_right, Matrix.swap_mul_apply_left] using hh
  refine ⟨(U : Mat N) 0 0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    simpa using hd i 0
  · simp [hij, ho i j hij]

private noncomputable def circleU1 : Circle ≃* UGroup 1 :=
  MulEquiv.ofBijective (scalar 1) ⟨scalar_inj 1, fun U =>
    exists_scalar 1 U (z := (U : Mat 1) 0 0) (by
      ext i j
      rw [Fin.eq_zero i, Fin.eq_zero j]
      simp)⟩

private noncomputable def circleCenter (N : ℕ) [NeZero N] :
    Circle ≃* Subgroup.center (UGroup N) :=
  MulEquiv.ofBijective ((scalar N).codRestrict _ (scalar_center N)) ⟨
    fun _ _ h => scalar_inj N (congrArg Subtype.val h), by
      rintro ⟨U, hU⟩
      obtain ⟨a, ha⟩ := test_comm_scalar N U (fun V _ => (Subgroup.mem_center_iff.mp hU V).symm)
      obtain ⟨z, hz⟩ := exists_scalar N U ha
      exact ⟨z, Subtype.ext hz⟩⟩

private lemma zk_center (N k : ℕ) : zkSubgroup N k ≤ Subgroup.center (UGroup N) := by
  rintro U ⟨z, _, hU⟩
  rw [Subgroup.mem_center_iff]
  intro V
  apply Subtype.ext
  change (V : Mat N) * (U : Mat N) = (U : Mat N) * (V : Mat N)
  simp [hU]

private lemma mk_center (N k : ℕ) [NeZero N] (U : UGroup N) :
    (QuotientGroup.mk U : UModZk N k) ∈ Subgroup.center (UModZk N k) ↔
      U ∈ Subgroup.center (UGroup N) := by
  let q := QuotientGroup.mk' (zkSubgroup N k)
  constructor
  · intro h
    obtain ⟨a, ha⟩ := test_comm_scalar N U (fun V hV => by
      let X := U * V * U⁻¹
      have hc : q V * q U = q U * q V := Subgroup.mem_center_iff.mp h (q V)
      have hq : q X = q V := by
        simp only [X, map_mul, map_inv, ← hc, mul_inv_cancel_right]
      have hmem : X / V ∈ zkSubgroup N k := QuotientGroup.eq_iff_div_mem.mp hq
      obtain ⟨z, _, hz⟩ := hmem
      have hm := congrArg (fun M : Mat N => M * (V : Mat N)) hz
      change ((X / V * V : UGroup N) : Mat N) = (z • 1) * (V : Mat N) at hm
      rw [div_mul_cancel, Matrix.smul_mul, Matrix.one_mul] at hm
      have ht : Matrix.trace (X : Mat N) = Matrix.trace (V : Mat N) := by
        change Matrix.trace (((U : Mat N) * (V : Mat N)) * (↑(U⁻¹) : Mat N)) = _
        rw [Matrix.trace_mul_comm _ (↑(U⁻¹) : Mat N), ← Matrix.mul_assoc]
        change Matrix.trace ((↑(U⁻¹ * U) : Mat N) * (V : Mat N)) = _
        simp
      have e := congrArg Matrix.trace hm
      rw [ht, Matrix.trace_smul, smul_eq_mul] at e
      have hz1 : z = 1 := mul_right_cancel₀ hV (e.symm.trans (one_mul _).symm)
      rw [hz1, one_smul] at hm
      exact mul_inv_eq_iff_eq_mul.mp (show X = V from Subtype.ext hm))
    obtain ⟨z, rfl⟩ := exists_scalar N U ha
    exact scalar_center N z
  · intro h
    rw [Subgroup.mem_center_iff]
    intro V
    obtain ⟨W, rfl⟩ := QuotientGroup.mk'_surjective (zkSubgroup N k) V
    exact congrArg q (Subgroup.mem_center_iff.mp h W)

private noncomputable def circleQuotCenter (N k : ℕ) [NeZero N] :
    Circle →* Subgroup.center (UModZk N k) :=
  ((QuotientGroup.mk' (zkSubgroup N k)).comp (scalar N)).codRestrict _
    (fun z => (mk_center N k (scalar N z)).mpr (scalar_center N z))

private lemma circleQuotCenter_surj (N k : ℕ) [NeZero N] :
    Function.Surjective (circleQuotCenter N k) := by
  rintro ⟨q, hq⟩
  obtain ⟨U, rfl⟩ := QuotientGroup.mk'_surjective (zkSubgroup N k) q
  obtain ⟨z, hz⟩ := (circleCenter N).surjective ⟨U, (mk_center N k U).mp hq⟩
  have he : scalar N z = U := congrArg Subtype.val hz
  exact ⟨z, Subtype.ext (congrArg (QuotientGroup.mk' (zkSubgroup N k)) he)⟩

private lemma scalar_mem_zk (N k : ℕ) [NeZero N] (z : Circle) :
    scalar N z ∈ zkSubgroup N k ↔ z ^ k = 1 := by
  constructor
  · rintro ⟨w, hw, he⟩
    have e : (z : ℂ) = w := by
      simpa [scalar_apply] using congrArg (fun M : Mat N => M 0 0) he
    apply Circle.ext
    simpa [e] using hw
  · intro h
    exact ⟨z, by simpa using congrArg (fun w : Circle => (w : ℂ)) h, rfl⟩

private lemma circle_pow_surj (k : ℕ) (hk : k ≠ 0) :
    Function.Surjective (powMonoidHom (α := Circle) k) := by
  intro b
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (b : ℂ) (Nat.pos_of_ne_zero hk)
  have hn : ‖a‖ ^ k = 1 := by rw [← norm_pow, ha, Circle.norm_coe]
  have hna := (pow_eq_one_iff_of_nonneg (norm_nonneg a) hk).mp hn
  exact ⟨⟨a, mem_sphere_zero_iff_norm.mpr hna⟩, Circle.ext ha⟩

private noncomputable def quotCenterEquivCircle (N k : ℕ) [NeZero N] (hk : k ≠ 0) :
    Subgroup.center (UModZk N k) ≃* Circle := by
  let f := circleQuotCenter N k
  let p := powMonoidHom (α := Circle) k
  have hker : f.ker = p.ker := by
    ext z
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Subtype.ext_iff]
    change (QuotientGroup.mk (scalar N z) : UModZk N k) = 1 ↔ z ^ k = 1
    rw [QuotientGroup.eq_one_iff, scalar_mem_zk]
  exact (QuotientGroup.quotientKerEquivOfSurjective f (circleQuotCenter_surj N k)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective p (circle_pow_surj k hk)))

private noncomputable def quotInnEquiv (N k : ℕ) [NeZero N] :
    InnGroup (UModZk N k) ≃* InnGroup (UGroup N) := by
  let f := (QuotientGroup.mk' (Subgroup.center (UModZk N k))).comp
    (QuotientGroup.mk' (zkSubgroup N k))
  have hs : Function.Surjective f :=
    (QuotientGroup.mk'_surjective _).comp (QuotientGroup.mk'_surjective _)
  have hk : f.ker = Subgroup.center (UGroup N) := by
    ext U
    change QuotientGroup.mk (QuotientGroup.mk U : UModZk N k) = 1 ↔ _
    rw [QuotientGroup.eq_one_iff]
    exact mk_center N k U
  exact (quotientCenter (UModZk N k)).symm.trans
    ((QuotientGroup.quotientKerEquivOfSurjective f hs).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq hk).trans (quotientCenter (UGroup N))))

private def rootCircle (k : ℕ) [NeZero k] (w : rootsOfUnity k ℂ) : Circle :=
  ⟨(w.1 : ℂ), mem_sphere_zero_iff_norm.mpr
    (Complex.norm_eq_one_of_pow_eq_one ((mem_rootsOfUnity' k w.1).mp w.2) (NeZero.ne k))⟩

private lemma zk_card (N k : ℕ) [NeZero N] [NeZero k] :
    Nat.card (zkSubgroup N k) = k := by
  let f : rootsOfUnity k ℂ → zkSubgroup N k := fun w =>
    ⟨scalar N (rootCircle k w), ⟨(w.1 : ℂ), (mem_rootsOfUnity' k w.1).mp w.2, rfl⟩⟩
  have hi : Function.Injective f := by
    intro w v h
    apply Subtype.ext
    apply Units.ext
    exact congrArg (fun z : Circle => (z : ℂ)) (scalar_inj N (congrArg Subtype.val h))
  have hs : Function.Surjective f := by
    rintro ⟨U, z, hz, hU⟩
    have hn : z ≠ 0 := by
      intro e
      simp [e, zero_pow (NeZero.ne k)] at hz
    let w : ℂˣ := Units.mk0 z hn
    refine ⟨⟨w, (mem_rootsOfUnity' k w).mpr hz⟩, Subtype.ext (Subtype.ext ?_)⟩
    exact hU.symm
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)).symm.trans (Complex.card_rootsOfUnity k)

private lemma zk_det (N k : ℕ) (h : k ∣ N) (U : UGroup N) (hU : U ∈ zkSubgroup N k) :
    (U : Mat N).det = 1 := by
  obtain ⟨z, hz, hU⟩ := hU
  rw [hU, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  obtain ⟨m, hm⟩ := h
  rw [hm, pow_mul, hz, one_pow]

private lemma conj_scalar (N : ℕ) (z : Circle) : uConj N (scalar N z) = scalar N z⁻¹ := by
  apply Subtype.ext
  change (((z : ℂ) • (1 : Mat N)).map (starRingEnd ℂ)) = ((z⁻¹ : Circle) : ℂ) • 1
  rw [Circle.coe_inv_eq_conj]
  ext i j
  by_cases h : i = j <;> simp [h]

private lemma conj_invol (N : ℕ) (U : UGroup N) : uConj N (uConj N U) = U := by
  apply Subtype.ext
  ext i j
  simp [uConj]

private lemma quotConj_mk (N k : ℕ) (U : UGroup N) :
    uModZkConj N k (QuotientGroup.mk U) = QuotientGroup.mk (uConj N U) :=
  rfl

private def circleI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private lemma circleI_inv : circleI⁻¹ ≠ circleI := by
  intro h
  have e := congrArg (fun z : Circle => (z : ℂ)) h
  rw [Circle.coe_inv_eq_conj] at e
  have hI : (starRingEnd ℂ) Complex.I = Complex.I := e
  have him := congrArg Complex.im hI
  norm_num at him

private lemma outer_props {G : Type*} [Group G] (f : MulAut G)
    (hf : Function.Involutive f) (z : G) (hz : z ∈ Subgroup.center G) (hm : f z ≠ z) :
    f ≠ 1 ∧ f ^ 2 = 1 ∧ f ∉ InnGroup G ∧
      (QuotientGroup.mk f : OutGroup G) ≠ 1 ∧ (QuotientGroup.mk f : OutGroup G) ^ 2 = 1 := by
  have hout : f ∉ InnGroup G := by
    rintro ⟨g, rfl⟩
    apply hm
    change g * z * g⁻¹ = z
    rw [Subgroup.mem_center_iff.mp hz g, mul_inv_cancel_right]
  have hsq : f ^ 2 = 1 := by
    rw [sq]
    ext x
    exact hf x
  refine ⟨fun h => hm (DFunLike.congr_fun h z), hsq, hout, ?_, ?_⟩
  · rwa [ne_eq, QuotientGroup.eq_one_iff]
  · rw [← QuotientGroup.mk_pow, hsq, QuotientGroup.mk_one]

private lemma quotConj_moves (N k : ℕ) [NeZero N] (z : Circle) (hz : z ^ k = circleI) :
    uModZkConj N k (QuotientGroup.mk (scalar N z)) ≠ QuotientGroup.mk (scalar N z) := by
  rw [quotConj_mk, conj_scalar]
  intro e
  have hmem : scalar N (z⁻¹ / z) ∈ zkSubgroup N k := by
    rw [map_div]
    exact QuotientGroup.eq_iff_div_mem.mp e
  have h := (scalar_mem_zk N k _).mp hmem
  rw [div_pow, inv_pow, hz, div_eq_one] at h
  exact circleI_inv h

private lemma inn_one : InnGroup (UGroup 1) = ⊥ := by
  rw [eq_bot_iff]
  rintro f ⟨U, rfl⟩
  rw [Subgroup.mem_bot]
  obtain ⟨z, rfl⟩ := circleU1.surjective U
  change scalar 1 z ∈ (MulAut.conj (G := UGroup 1)).ker
  rw [conj_ker]
  exact scalar_center 1 z

end OMA.S_mo_390396.Proof

open OMA.S_mo_390396 OMA.S_mo_390396.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_390396.main := by
  refine ⟨?_, ?_, inn_one, ?_, ?_⟩
  · intro G _
    refine ⟨Subtype.coe_injective, ?_, ⟨quotientCenter G⟩,
      QuotientGroup.mk'_surjective (InnGroup G), QuotientGroup.ker_mk' (InnGroup G),
      (QuotientGroup.ker_mk' (InnGroup G)).symm⟩
    intro g
    change g ∈ (MulAut.conj (G := G)).ker ↔ _
    rw [conj_ker]
  · intro N hN
    have hN0 : NeZero N := ⟨by omega⟩
    exact ⟨⟨(circleCenter N).symm.trans circleU1⟩, ⟨(quotientCenter (UGroup N)).symm⟩⟩
  · intro N hN
    have hN0 : NeZero N := ⟨by omega⟩
    apply outer_props (uConj N) (conj_invol N) (scalar N circleI) (scalar_center N circleI)
    rw [conj_scalar]
    exact fun h => circleI_inv (scalar_inj N h)
  · intro N k hN hk
    have hN0 : NeZero N := ⟨by omega⟩
    have hk0 : NeZero k := ⟨by omega⟩
    obtain ⟨z, hz⟩ := circle_pow_surj k (NeZero.ne k) circleI
    refine ⟨zk_center N k, zk_card N k, zk_det N k,
      ⟨(quotCenterEquivCircle N k (NeZero.ne k)).trans circleU1⟩, ⟨quotInnEquiv N k⟩,
      outer_props (uModZkConj N k) ?_ (QuotientGroup.mk (scalar N z))
        ((mk_center N k _).mpr (scalar_center N z)) (quotConj_moves N k z hz)⟩
    intro q
    obtain ⟨U, rfl⟩ := QuotientGroup.mk'_surjective (zkSubgroup N k) q
    change uModZkConj N k (uModZkConj N k (QuotientGroup.mk U)) = QuotientGroup.mk U
    rw [quotConj_mk, quotConj_mk, conj_invol]
