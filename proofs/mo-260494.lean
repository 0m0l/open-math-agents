import OMAStatements.S_mo_260494

namespace OMA.S_mo_260494

open Matrix
open scoped Matrix Quaternion

/-- Left multiplication on the four quaternion coordinates. -/
private def qMat {F : Type*} [CommRing F] (q : ℍ[F]) : Mat 4 F :=
  !![q.re, -q.imI, -q.imJ, -q.imK;
     q.imI, q.re, -q.imK, q.imJ;
     q.imJ, q.imK, q.re, -q.imI;
     q.imK, -q.imJ, q.imI, q.re]

private lemma qMat_one {F : Type*} [CommRing F] : qMat (1 : ℍ[F]) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qMat]

private lemma qMat_mul {F : Type*} [CommRing F] (p q : ℍ[F]) :
    qMat (p * q) = qMat p * qMat q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qMat, Matrix.mul_apply, Fin.sum_univ_four, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

private lemma qMat_injective {F : Type*} [CommRing F] :
    Function.Injective (qMat (F := F)) := by
  intro p q h
  apply Quaternion.ext
  · exact congrFun (congrFun h 0) 0
  · exact congrFun (congrFun h 1) 0
  · exact congrFun (congrFun h 2) 0
  · exact congrFun (congrFun h 3) 0

/-- The two-dimensional matrix realization over the complex numbers. -/
private def q2 (q : ℍ[ℂ]) : Mat 2 ℂ :=
  !![q.re + Complex.I * q.imI, q.imJ + Complex.I * q.imK;
     -q.imJ + Complex.I * q.imK, q.re - Complex.I * q.imI]

private noncomputable def from2 (A : Mat 2 ℂ) : ℍ[ℂ] :=
  ⟨(A 0 0 + A 1 1) / 2, -Complex.I * (A 0 0 - A 1 1) / 2,
    (A 0 1 - A 1 0) / 2, -Complex.I * (A 0 1 + A 1 0) / 2⟩

private lemma q2_from2 (A : Mat 2 ℂ) : q2 (from2 A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q2, from2] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private lemma from2_q2 (q : ℍ[ℂ]) : from2 (q2 q) = q := by
  apply Quaternion.ext <;> simp [from2, q2] <;>
    ring_nf <;> simp [Complex.I_sq]

private lemma q2_one : q2 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q2]

private lemma q2_mul (p q : ℍ[ℂ]) : q2 (p * q) = q2 p * q2 q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [q2, Matrix.mul_apply, Fin.sum_univ_two, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

private lemma q2_det (q : ℍ[ℂ]) : (q2 q).det = Quaternion.normSq q := by
  simp [q2, Matrix.det_fin_two, Quaternion.normSq_def']
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma from2_one : from2 1 = 1 := by rw [← q2_one, from2_q2]

private lemma from2_mul (A B : Mat 2 ℂ) : from2 (A * B) = from2 A * from2 B := by
  rw [← q2_from2 A, ← q2_from2 B, ← q2_mul, from2_q2]
  rw [from2_q2, from2_q2]

private lemma from2_norm (s : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    Quaternion.normSq (from2 s.val) = 1 := by
  rw [← q2_det, q2_from2]
  exact s.property

private def qGL (q : ℍ[ℂ]) (h : Quaternion.normSq q = 1) : GLn 4 ℂ where
  val := qMat q
  inv := qMat (star q)
  val_inv := by rw [← qMat_mul, Quaternion.self_mul_star, h, Quaternion.coe_one, qMat_one]
  inv_val := by rw [← qMat_mul, Quaternion.star_mul_self, h, Quaternion.coe_one, qMat_one]

private noncomputable def embedSL : Matrix.SpecialLinearGroup (Fin 2) ℂ →* GLn 4 ℂ where
  toFun s := qGL (from2 s.val) (from2_norm s)
  map_one' := Units.ext (by change qMat (from2 1) = 1; rw [from2_one, qMat_one])
  map_mul' a b := Units.ext (by
    change qMat (from2 (a.val * b.val)) = qMat (from2 a.val) * qMat (from2 b.val)
    rw [from2_mul, qMat_mul])

private noncomputable def G₀ : Subgroup (GLn 4 ℂ) := embedSL.range

private lemma embedSL_injective : Function.Injective embedSL := by
  intro a b h
  apply Subtype.ext
  have e := congrArg (fun g : GLn 4 ℂ => (g : Mat 4 ℂ)) h
  change qMat (from2 a.val) = qMat (from2 b.val) at e
  have f := congrArg q2 (qMat_injective e)
  simpa only [q2_from2] using f

private lemma mem_G₀_iff (A : GLn 4 ℂ) :
    A ∈ G₀ ↔ ∃ q : ℍ[ℂ], Quaternion.normSq q = 1 ∧ (A : Mat 4 ℂ) = qMat q := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨from2 s.val, from2_norm s, rfl⟩
  · rintro ⟨q, hq, hA⟩
    refine ⟨⟨q2 q, (q2_det q).trans hq⟩, Units.ext ?_⟩
    change qMat (from2 (q2 q)) = (A : Mat 4 ℂ)
    rw [from2_q2, hA]

private lemma qGL_mem (q : ℍ[ℂ]) (hq : Quaternion.normSq q = 1) : qGL q hq ∈ G₀ :=
  (mem_G₀_iff _).2 ⟨q, hq, rfl⟩

private def firstColQ {F : Type*} [CommRing F] (A : Mat 4 F) : ℍ[F] :=
  ⟨A 0 0, A 1 0, A 2 0, A 3 0⟩

private lemma firstCol_qMat {F : Type*} [CommRing F] (q : ℍ[F]) :
    firstColQ (qMat q) = q := by
  apply Quaternion.ext <;> rfl

private lemma map_qMat {F K : Type*} [CommRing F] [CommRing K]
    (f : F →+* K) (q : ℍ[F]) :
    (qMat q).map f = qMat (⟨f q.re, f q.imI, f q.imJ, f q.imK⟩ : ℍ[K]) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qMat]

private noncomputable def variable4 (i j : Fin 4) : QPoly 4 := MvPolynomial.X (some (i, j))

private noncomputable def shapeEquation (ij : Fin 4 × Fin 4) : QPoly 4 :=
  variable4 ij.1 ij.2 - qMat (firstColQ (of fun i j => variable4 i j)) ij.1 ij.2

private noncomputable def normEquation : QPoly 4 :=
  (∑ i, variable4 i 0 ^ 2) - 1

private lemma shape_eval (A : GLn 4 ℂ) (ij : Fin 4 × Fin 4) :
    MvPolynomial.aeval (glCoords A) (shapeEquation ij) =
      (A : Mat 4 ℂ) ij.1 ij.2 - qMat (firstColQ (A : Mat 4 ℂ)) ij.1 ij.2 := by
  rw [shapeEquation, map_sub]
  congr 1
  · simp [variable4, glCoords]
  · let e : QPoly 4 →+* ℂ := (MvPolynomial.aeval (glCoords A)).toRingHom
    change ((qMat (firstColQ (of fun i j => variable4 i j))).map e) ij.1 ij.2 = _
    rw [map_qMat]
    simp [e, firstColQ, variable4, glCoords]

private lemma norm_eval (A : GLn 4 ℂ) :
    MvPolynomial.aeval (glCoords A) normEquation =
      Quaternion.normSq (firstColQ (A : Mat 4 ℂ)) - 1 := by
  rw [Quaternion.normSq_def']
  simp [normEquation, variable4, glCoords, firstColQ, Fin.sum_univ_four]

private lemma G₀_defined : DefinedOverQ G₀ := by
  refine ⟨insert normEquation (Set.range shapeEquation), fun A => ?_⟩
  rw [mem_G₀_iff]
  constructor
  · rintro ⟨q, hq, hA⟩ p (rfl | ⟨ij, rfl⟩)
    · rw [norm_eval, hA, firstCol_qMat, hq, sub_self]
    · rw [shape_eval, hA, firstCol_qMat, sub_self]
  · intro h
    refine ⟨firstColQ (A : Mat 4 ℂ), ?_, ?_⟩
    · exact sub_eq_zero.mp ((norm_eval A) ▸ h _ (Set.mem_insert _ _))
    · ext i j
      have hp := h _ (Set.mem_insert_of_mem normEquation (Set.mem_range_self (i, j)))
      rw [shape_eval] at hp
      exact sub_eq_zero.mp hp

private lemma G₀_rep : RationalRepresentation G₀.subtype := by
  intro i j
  exact ⟨variable4 i j, fun g => by simp [variable4, glCoords]⟩

private abbrev SL₂ := Matrix.SpecialLinearGroup (Fin 2) ℂ
private abbrev PSL₂ := Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ

/-- The simple projective quotient forces a solvable normal subgroup into the finite center. -/
private lemma finite_solvable_normal {H : Subgroup G₀}
    (hn : H.Normal) (hs : Group.IsSolvable H) : Finite H := by
  classical
  let eqv : SL₂ ≃* G₀ := MonoidHom.ofInjective embedSL_injective
  let N : Subgroup SL₂ := H.comap eqv.toMonoidHom
  let q : SL₂ →* PSL₂ := QuotientGroup.mk' (Subgroup.center SL₂)
  have hN : N.Normal := hn.comap eqv.toMonoidHom
  let nToH : N →* H := (eqv.toMonoidHom.comp N.subtype).codRestrict H (fun x => x.property)
  have : Group.IsSolvable H := hs
  have : Group.IsSolvable N :=
    Group.isSolvable_of_isSolvable_injective (f := nToH) (fun x y h =>
      Subtype.ext (eqv.injective (congrArg Subtype.val h)))
  have hfield : ∃ a : ℂ, a ≠ 0 ∧ a ^ 2 ≠ 1 := ⟨2, by norm_num, by norm_num⟩
  have : IsSimpleGroup PSL₂ := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple' hfield
  have : Group.IsPerfect PSL₂ := ⟨SL2Simple.PSL_commutator_eq_top hfield⟩
  have himage : N.map q = ⊥ := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (N.map q)
        (hN.map q (QuotientGroup.mk'_surjective _)) with h | h
    · exact h
    · have hf : Function.Surjective (q.comp N.subtype) := by
        intro z
        have hz : z ∈ N.map q := by rw [h]; trivial
        obtain ⟨x, hx, e⟩ := Subgroup.mem_map.mp hz
        exact ⟨⟨x, hx⟩, e⟩
      exact (Group.IsPerfect.not_isSolvable PSL₂
        (Group.isSolvable_of_surjective hf)).elim
  have hc : N ≤ Subgroup.center SL₂ := by
    intro x hx
    apply (QuotientGroup.eq_one_iff (N := Subgroup.center SL₂) x).mp
    have hx' : q x ∈ N.map q := Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
    change q x = 1
    exact Subgroup.mem_bot.mp (himage ▸ hx')
  have : Finite (Subgroup.center SL₂) :=
    Finite.of_injective (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (0 : Fin 2))
      (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (0 : Fin 2)).injective
  exact Finite.of_injective (fun x : H => (⟨eqv.symm x.val, hc
    (show eqv (eqv.symm x.val) ∈ H by simpa only [MulEquiv.apply_symm_apply] using x.property)⟩ : Subgroup.center SL₂))
    (fun x y h => Subtype.ext (eqv.symm.injective (congrArg Subtype.val h)))

private lemma G₀_connected :
    IsConnected (Set.range fun g : G₀ => ((g : GLn 4 ℂ) : Mat 4 ℂ)) := by
  let S : Set (Mat 4 ℂ) := Set.range fun g : G₀ => ((g : GLn 4 ℂ) : Mat 4 ℂ)
  have hmem : ∀ s : SL₂, qMat (from2 s.val) ∈ S :=
    fun s => ⟨⟨embedSL s, ⟨s, rfl⟩⟩, rfl⟩
  have h1 : (1 : Mat 4 ℂ) ∈ S := ⟨1, rfl⟩
  have hmul : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a * b, rfl⟩
  apply IsPathConnected.isConnected
  change IsPathConnected S
  refine ⟨1, h1, ?_⟩
  rintro A ⟨⟨g, hg⟩, rfl⟩
  obtain ⟨s, rfl⟩ := MonoidHom.mem_range.mp hg
  change JoinedIn S 1 (qMat (from2 s.val))
  refine Matrix.SL2.transvection_induction (fun s : SL₂ => JoinedIn S 1 (qMat (from2 s.val)))
    ?_ ?_ s
  · intro i j hij c
    let curve : ℂ → Mat 4 ℂ := fun z => qMat (from2 (1 + Matrix.single i j z))
    have htransform : Continuous (fun A : Mat 2 ℂ => qMat (from2 A)) := by
      apply continuous_matrix
      intro k l
      fin_cases k <;> fin_cases l <;> simp [qMat, from2] <;> fun_prop
    have hsingle : Continuous (fun z : ℂ => Matrix.single i j z) := by
      apply continuous_matrix
      intro a b
      by_cases hab : i = a ∧ j = b <;> simp [hab] <;> fun_prop
    have hcurve : Continuous curve := htransform.comp (continuous_const.add hsingle)
    have hp : IsPathConnected (Set.range curve) := isPathConnected_range hcurve
    have hzero : curve 0 = 1 := by simp [curve, from2_one, qMat_one]
    have hsub : Set.range curve ⊆ S := by
      rintro _ ⟨z, rfl⟩
      exact hmem (Matrix.SpecialLinearGroup.transvection hij z)
    have hpath := hp.joinedIn (curve 0) (Set.mem_range_self 0) (curve c) (Set.mem_range_self c)
    rw [hzero] at hpath
    exact hpath.mono hsub
  · intro a b ha hb
    rw [show (a * b : SL₂).val = a.val * b.val from rfl, from2_mul, qMat_mul]
    let A := qMat (from2 a.val)
    have h := hb.map (f := fun B : Mat 4 ℂ => A * B) (continuous_const.mul continuous_id)
    have hsub : (fun B : Mat 4 ℂ => A * B) '' S ⊆ S := by
      rintro _ ⟨B, hB, rfl⟩
      exact hmul _ (hmem a) _ hB
    exact ha.trans (by simpa using h.mono hsub)

private lemma G₀_semisimple : Semisimple G₀ :=
  ⟨G₀_connected, fun _ => finite_solvable_normal⟩

/-- Right multiplication by the first imaginary unit gives the alternating form. -/
private def symplMatrix {F : Type*} [Ring F] : Mat 4 F :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

private lemma sympl_skew : (symplMatrix (F := ℚ))ᵀ = -symplMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [symplMatrix]

private lemma sympl_unit : IsUnit (symplMatrix (F := ℚ)) := by
  refine ⟨⟨symplMatrix, -symplMatrix, ?_, ?_⟩, rfl⟩ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [symplMatrix, Matrix.mul_apply, Fin.sum_univ_four]

private lemma sympl_map : (symplMatrix (F := ℚ)).map (algebraMap ℚ ℂ) = symplMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [symplMatrix]

private lemma qMat_transpose {F : Type*} [CommRing F] (q : ℍ[F]) :
    (qMat q)ᵀ = qMat (star q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qMat]

private lemma sympl_commute (q : ℍ[ℂ]) :
    qMat q * symplMatrix = symplMatrix * qMat q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qMat, symplMatrix, Matrix.mul_apply, Fin.sum_univ_four]

private lemma qMat_orthogonal (q : ℍ[ℂ]) (hq : Quaternion.normSq q = 1) :
    (qMat q)ᵀ * qMat q = 1 := by
  rw [qMat_transpose, ← qMat_mul, Quaternion.star_mul_self, hq, Quaternion.coe_one, qMat_one]

private lemma G₀_symplectic : Symplectic G₀.subtype symplMatrix := by
  refine ⟨sympl_skew, sympl_unit, ?_⟩
  rintro ⟨A, hA⟩
  obtain ⟨q, hq, hqA⟩ := (mem_G₀_iff _).mp hA
  change (A : Mat 4 ℂ)ᵀ * _ * (A : Mat 4 ℂ) = _
  rw [sympl_map, hqA, mul_assoc, ← sympl_commute, ← mul_assoc, qMat_orthogonal q hq, one_mul]

private lemma stable_over_rat {m : ℕ} {L : Submodule ℚ (Fin m → ℚ)}
    {A : Mat m ℚ} (h : Stable L (A.map (Rat.castHom ℂ))) {x : Fin m → ℚ} (hx : x ∈ L) :
    A *ᵥ x ∈ L := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro φ hφ
  obtain ⟨f, rfl⟩ := (dotProductEquiv ℚ (Fin m)).surjective φ
  change f ⬝ᵥ (A *ᵥ x) = 0
  have hz := h x hx f ((L.mem_dualAnnihilator _).mp hφ)
  have hm : rationalVector (A *ᵥ x) = (A.map (Rat.castHom ℂ)) *ᵥ rationalVector x :=
    funext (RingHom.map_mulVec (Rat.castHom ℂ) A x)
  have he : Rat.castHom ℂ (f ⬝ᵥ (A *ᵥ x)) = 0 := by
    rw [RingHom.map_dotProduct]
    change rationalVector f ⬝ᵥ rationalVector (A *ᵥ x) = 0
    rwa [hm]
  exact (Rat.castHom ℂ).injective (by simpa only [map_zero] using he)

private def qVec {F : Type*} [CommRing F] (q : ℍ[F]) : Fin 4 → F :=
  ![q.re, q.imI, q.imJ, q.imK]

private def vectorQ {F : Type*} [CommRing F] (x : Fin 4 → F) : ℍ[F] :=
  ⟨x 0, x 1, x 2, x 3⟩

private lemma qVec_vectorQ {F : Type*} [CommRing F] (x : Fin 4 → F) : qVec (vectorQ x) = x := by
  funext i
  fin_cases i <;> rfl

private lemma qVec_mul {F : Type*} [CommRing F] (p q : ℍ[F]) :
    qVec (p * q) = qMat p *ᵥ qVec q := by
  rw [show qVec (p * q) = fun i => qMat (p * q) i 0 from by
    funext i; fin_cases i <;> rfl, qMat_mul]
  funext i
  rfl

private def qI {F : Type*} [CommRing F] : ℍ[F] := ⟨0, 1, 0, 0⟩
private def qJ {F : Type*} [CommRing F] : ℍ[F] := ⟨0, 0, 1, 0⟩
private def qK {F : Type*} [CommRing F] : ℍ[F] := ⟨0, 0, 0, 1⟩

private lemma rational_Im_stable (L : Submodule ℚ (Fin 4 → ℚ))
    (hL : ∀ g : G₀, Stable L (G₀.subtype g)) (x : Fin 4 → ℚ) (hx : x ∈ L) :
    qMat qI *ᵥ x ∈ L ∧ qMat qJ *ᵥ x ∈ L ∧ qMat qK *ᵥ x ∈ L := by
  have lift_mem (p : ℍ[ℚ]) (q : ℍ[ℂ]) (hq : Quaternion.normSq q = 1)
      (hmap : (qMat p).map (Rat.castHom ℂ) = qMat q) : qMat p *ᵥ x ∈ L := by
    apply stable_over_rat _ hx
    rw [hmap]
    exact hL ⟨qGL q hq, qGL_mem q hq⟩
  refine ⟨lift_mem qI qI ?_ ?_, lift_mem qJ qJ ?_ ?_, lift_mem qK qK ?_ ?_⟩
  all_goals first
    | rw [Quaternion.normSq_def']; norm_num [qI, qJ, qK]
    | rw [map_qMat]; simp [qI, qJ, qK]

private lemma qMat_expand (p : ℍ[ℚ]) (x : Fin 4 → ℚ) :
    qMat p *ᵥ x =
      p.re • x + p.imI • (qMat qI *ᵥ x) + p.imJ • (qMat qJ *ᵥ x) +
        p.imK • (qMat qK *ᵥ x) := by
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  fin_cases i <;>
    simp [qMat, qI, qJ, qK, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Over the rationals every nonzero quaternion has a right inverse. -/
private lemma G₀_irreducible : IrreducibleRepresentation G₀.subtype := by
  refine ⟨by decide, fun L hL => ?_⟩
  by_cases h : L = ⊥
  · exact Or.inl h
  · right
    obtain ⟨x, hx, hx0⟩ := L.ne_bot_iff.mp h
    obtain ⟨hi, hj, hk⟩ := rational_Im_stable L hL x hx
    apply top_unique
    intro y _
    have hq : vectorQ x ≠ 0 := by
      intro hz
      have hz0 : qVec (0 : ℍ[ℚ]) = 0 := by
        funext i
        fin_cases i <;> rfl
      exact hx0 (by simpa only [qVec_vectorQ, hz0] using congrArg qVec hz)
    let p := vectorQ y * (vectorQ x)⁻¹
    have he : p * vectorQ x = vectorQ y := by
      simp [p, mul_assoc, inv_mul_cancel₀ hq]
    have hy : qMat p *ᵥ x = y := by
      simpa only [qVec_mul, qVec_vectorQ] using congrArg qVec he
    rw [← hy, qMat_expand]
    exact L.add_mem
      (L.add_mem (L.add_mem (L.smul_mem _ hx) (L.smul_mem _ hi)) (L.smul_mem _ hj))
      (L.smul_mem _ hk)

private lemma diagonal_real_to_complex (d : Fin 4 → ℝ) :
    (Matrix.diagonal d).map Complex.ofReal =
      Matrix.diagonal (fun i => Complex.ofReal (d i)) := by
  ext i j
  by_cases h : i = j <;> simp [h]

private lemma real_orthogonal (R : Mat 4 ℝ) (hR : ∃ g : G₀,
    ((g : GLn 4 ℂ) : Mat 4 ℂ) = R.map Complex.ofReal) : Rᵀ * R = 1 := by
  obtain ⟨g, hg⟩ := hR
  obtain ⟨q, hq, hqg⟩ := (mem_G₀_iff _).mp g.property
  have e : R.map Complex.ofReal = qMat q := hg.symm.trans hqg
  have hr : (Rᵀ * R).map Complex.ofRealHom = (1 : Mat 4 ℝ).map Complex.ofRealHom := by
    rw [Matrix.map_mul]
    change (R.map Complex.ofReal)ᵀ * R.map Complex.ofReal = _
    rw [e, qMat_orthogonal q hq]
    simp
  ext i j
  apply Complex.ofReal_injective
  exact congrFun (congrFun hr i) j

private lemma orthogonal_eigenvalue (R : Mat 4 ℝ) (hR : Rᵀ * R = 1)
    (v : Fin 4 → ℝ) (hv : v ≠ 0) (a : ℝ) (ha : R *ᵥ v = a • v) : a ^ 2 = 1 := by
  have hd : (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = v ⬝ᵥ v := by
    calc
      (R *ᵥ v) ⬝ᵥ (R *ᵥ v) = (v ᵥ* Rᵀ) ⬝ᵥ (R *ᵥ v) := by
        rw [Matrix.vecMul_transpose]
      _ = v ⬝ᵥ v := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hR, Matrix.vecMul_one]
  simp only [ha, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← pow_two] at hd
  exact mul_right_cancel₀ (fun h => hv (dotProduct_self_eq_zero.mp h))
    (hd.trans (one_mul _).symm)

/-- The real group preserves a positive definite form, which forces every split weight to vanish. -/
private lemma G₀_no_split_torus (P : GLn 4 ℝ) (k : Fin 4 → ℤ) : ¬ SplitTorus G₀ P k := by
  intro h
  let t : ℂˣ := Units.mk0 2 (by norm_num)
  let d : Fin 4 → ℝ := fun i => (2 : ℝ) ^ k i
  let R : Mat 4 ℝ := (P : Mat 4 ℝ) * diagonal d * ((P⁻¹ : GLn 4 ℝ) : Mat 4 ℝ)
  have hmap : R.map Complex.ofReal = torusMatrix P k t := by
    change ((P : Mat 4 ℝ) * diagonal d * ((P⁻¹ : GLn 4 ℝ) : Mat 4 ℝ)).map
      Complex.ofRealHom = torusMatrix P k t
    rw [Matrix.map_mul, Matrix.map_mul]
    change _ * (Matrix.diagonal d).map Complex.ofReal * _ = _
    rw [diagonal_real_to_complex, torusMatrix]
    congr 3
    funext i
    simp [d, t]
  have hR : Rᵀ * R = 1 := real_orthogonal R (hmap.symm ▸ h.2 t)
  have hRP : R * (P : Mat 4 ℝ) = (P : Mat 4 ℝ) * diagonal d := by
    change (P : Mat 4 ℝ) * diagonal d * ((P⁻¹ : GLn 4 ℝ) : Mat 4 ℝ) *
      (P : Mat 4 ℝ) = _
    rw [mul_assoc ((P : Mat 4 ℝ) * diagonal d),
      ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one,
      mul_one]
  have hk : ∀ i, k i = 0 := by
    intro i
    let e : Fin 4 → ℝ := Pi.single i 1
    let v := (P : Mat 4 ℝ) *ᵥ e
    have hv : v ≠ 0 := by
      intro hz
      have h0 : e = 0 := Matrix.mulVec_injective_of_isUnit P.isUnit
        (by simpa only [Matrix.mulVec_zero] using hz)
      have hi := congrFun h0 i
      simp [e] at hi
    have hdiag : diagonal d *ᵥ e = d i • e := by
      funext j
      by_cases hij : j = i <;> simp [Matrix.mulVec_diagonal, e, hij]
    have heig : R *ᵥ v = d i • v := by
      change R *ᵥ ((P : Mat 4 ℝ) *ᵥ e) = d i • ((P : Mat 4 ℝ) *ᵥ e)
      rw [Matrix.mulVec_mulVec, hRP, ← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_smul]
    have hsq := orthogonal_eigenvalue R hR v hv (d i) heig
    have hp : 0 < d i := zpow_pos (by norm_num : (0 : ℝ) < 2) _
    have hdi : d i = 1 := (sq_eq_one_iff.mp hsq).resolve_right (by linarith)
    exact (zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num))
      (show d i = (2 : ℝ) ^ (0 : ℤ) by simpa using hdi)
  have he : torusMatrix P k (1 : ℂˣ) = torusMatrix P k t := by simp [torusMatrix, hk]
  have hbad := congrArg (fun u : ℂˣ => (u : ℂ)) (h.1 he)
  norm_num [t] at hbad

end OMA.S_mo_260494

open OMA.S_mo_260494 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260494.main) := by
  intro h
  obtain ⟨_, P, k, _, hT, _⟩ :=
    h 4 4 G₀ G₀_defined G₀_semisimple G₀.subtype G₀_rep G₀_irreducible symplMatrix G₀_symplectic
  exact G₀_no_split_torus P k hT
