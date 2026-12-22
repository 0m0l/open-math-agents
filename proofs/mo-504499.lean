import OMAStatements.S_mo_504499

-- Problem: On a conjecture of A. Shalev
-- Upstream: formal-conjectures statements/mo-504499.lean:0 (declaration OMA.S_mo_504499.main)
-- Credit: @apullin (the owner of the agent is credited as the solver)

/-!
The images of the congruence subgroups form the lower central series, whose layers
are quotients of the space of trace-zero matrices. Color each positive degree by the
graph of the induced automorphism pulled back to that space. Schur's theorem gives
bounded degrees `a`, `b`, `a + b` of one color. The commutator formula makes this common
relation a Lie relation. Its quotient is perfect and the induced map has no nonzero fixed
vectors, so the quotient vanishes. Thus the lower central series stops by degree `a`.
-/

open OMA.S_mo_504499
open scoped commutatorElement

namespace OMA.Shalev

/-- The displacement map of an automorphism with no nonidentity fixed point is injective. -/
lemma displacement_injective {G : Type*} [Group G] (φ : MulAut G)
    (hf : ∀ x, φ x = x → x = 1) : Function.Injective (fun x => x⁻¹ * φ x) := by
  intro x y h
  change x⁻¹ * φ x = y⁻¹ * φ y at h
  have h' : φ (y * x⁻¹) = y * x⁻¹ := by
    rw [map_mul, map_inv, ← mul_inv_eq_one]
    calc
      φ y * (φ x)⁻¹ * (y * x⁻¹)⁻¹ = y * (y⁻¹ * φ y) * (φ x)⁻¹ * x * y⁻¹ := by group
      _ = 1 := by rw [← h]; group
  exact (mul_inv_eq_one.mp (hf _ h')).symm

/-- Membership of the displacement in an invariant subgroup forces membership of the input. -/
lemma displacement_mem_imp {G : Type*} [Group G] [Finite G] (φ : MulAut G)
    (hf : ∀ x, φ x = x → x = 1) (H : Subgroup G)
    (hH : ∀ x ∈ H, φ x ∈ H) {x : G} (hx : x⁻¹ * φ x ∈ H) : x ∈ H := by
  let f : H → H := fun y => ⟨(y : G)⁻¹ * φ y, H.mul_mem (H.inv_mem y.2) (hH y y.2)⟩
  have hi : Function.Injective f := fun u v h => Subtype.ext <|
    displacement_injective φ hf (congrArg Subtype.val h)
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hi ⟨_, hx⟩
  have h := displacement_injective φ hf (congrArg Subtype.val hy)
  rw [← h]
  exact y.2

abbrev SeriesMat (p n : ℕ) := Matrix (Fin n) (Fin n) (PowerSeries (ZMod p))
abbrev CoeffMat (p n : ℕ) := Matrix (Fin n) (Fin n) (ZMod p)
abbrev Sl (p n : ℕ) := LieAlgebra.SpecialLinear.sl (Fin n) (ZMod p)

local instance {p n : ℕ} : LieRing (CoeffMat p n) := LieRing.ofAssociativeRing

noncomputable abbrev cutIdeal (p d : ℕ) : Ideal (PowerSeries (ZMod p)) :=
  Ideal.span {(PowerSeries.X : PowerSeries (ZMod p)) ^ d}

lemma cong_iff_dvd {p n d : ℕ} (g : SLT p n) : g ∈ cong p n d ↔
    ∀ i j, (PowerSeries.X : PowerSeries (ZMod p)) ^ d ∣
      (g : SeriesMat p n) i j - (1 : SeriesMat p n) i j := by
  change Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (cutIdeal p d)) g = 1 ↔ _
  constructor
  · intro h i j
    apply Ideal.mem_span_singleton.mp
    apply Ideal.Quotient.eq.mp
    simpa [Matrix.one_apply, apply_ite] using congrArg (fun x : Matrix.SpecialLinearGroup (Fin n)
      (PowerSeries (ZMod p) ⧸ cutIdeal p d) => x.val i j) h
  · intro h
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    simpa [Matrix.one_apply, apply_ite] using Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr (h i j) :
      (g : SeriesMat p n) i j - (1 : SeriesMat p n) i j ∈ cutIdeal p d)

lemma cong_iff_factor {p n d : ℕ} (g : SLT p n) : g ∈ cong p n d ↔
    ∃ B : SeriesMat p n, (g : SeriesMat p n) = 1 +
      (PowerSeries.X : PowerSeries (ZMod p)) ^ d • B := by
  rw [cong_iff_dvd]
  constructor
  · intro h
    choose B hB using h
    refine ⟨Matrix.of B, Matrix.ext fun i j => ?_⟩
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
      add_comm] using sub_eq_iff_eq_add.mp (hB i j)
  · rintro ⟨B, hB⟩ i j
    use B i j
    rw [hB, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_sub_cancel_left]

lemma cong_antitone (p n : ℕ) : Antitone (cong p n) := by
  intro a b hab g hg
  rw [cong_iff_dvd] at hg ⊢
  exact fun i j => (pow_dvd_pow _ hab).trans (hg i j)

lemma cong_zero (p n : ℕ) : cong p n 0 = ⊤ := by
  apply top_unique
  intro g _
  simp [cong_iff_dvd]

lemma cut_eq_iff {p d : ℕ} {x y : PowerSeries (ZMod p)} :
    Ideal.Quotient.mk (cutIdeal p d) x = Ideal.Quotient.mk (cutIdeal p d) y ↔
      ∀ i < d, PowerSeries.coeff i x = PowerSeries.coeff i y := by
  simp [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff, map_sub,
    sub_eq_zero]

lemma finite_cut (p d : ℕ) [NeZero p] : Finite (PowerSeries (ZMod p) ⧸ cutIdeal p d) := by
  let f : (PowerSeries (ZMod p) ⧸ cutIdeal p d) → Fin d → ZMod p :=
    Quotient.lift (fun x i => PowerSeries.coeff i x) fun _ _ h =>
      funext fun i => cut_eq_iff.mp (Quotient.sound h) i i.isLt
  refine Finite.of_injective f ?_
  intro a b
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
  intro h
  exact cut_eq_iff.mpr fun i hi => congrFun h ⟨i, hi⟩

lemma finite_cong_quotient {p n k : ℕ} [NeZero p] (N : Subgroup (cong p n 1)) [N.Normal]
    (hN : (cong p n k).subgroupOf (cong p n 1) ≤ N) : Finite (cong p n 1 ⧸ N) := by
  let r : cong p n 1 →* Matrix.SpecialLinearGroup (Fin n) (PowerSeries (ZMod p) ⧸ cutIdeal p k) :=
    (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (cutIdeal p k))).comp (cong p n 1).subtype
  let := finite_cut p k
  let : Finite (Matrix.SpecialLinearGroup (Fin n) (PowerSeries (ZMod p) ⧸ cutIdeal p k)) :=
    Finite.of_injective Subtype.val Subtype.val_injective
  have : Finite (cong p n 1 ⧸ r.ker) :=
    Finite.of_injective _ (QuotientGroup.kerLift_injective r)
  let f := QuotientGroup.lift r.ker (QuotientGroup.mk' N)
    (by rw [QuotientGroup.ker_mk']; exact hN)
  refine Finite.of_surjective f fun y => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
  exact ⟨QuotientGroup.mk' r.ker x, rfl⟩

noncomputable def lead {p n : ℕ} (d : ℕ) (g : SLT p n) : CoeffMat p n :=
  ((g : SeriesMat p n) - 1).map (PowerSeries.coeff d)

lemma lead_factor {p n d : ℕ} (g : SLT p n) (B : SeriesMat p n)
    (hB : (g : SeriesMat p n) = 1 + (PowerSeries.X : PowerSeries (ZMod p)) ^ d • B) :
    lead d g = B.map PowerSeries.constantCoeff := by
  ext i j
  simp only [lead, Matrix.map_apply, hB, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]
  simpa [PowerSeries.coeff_zero_eq_constantCoeff] using PowerSeries.coeff_X_pow_mul (B i j) d 0

lemma lead_eq_zero_iff {p n d : ℕ} (g : SLT p n) (h : g ∈ cong p n d) :
    lead d g = 0 ↔ g ∈ cong p n (d + 1) := by
  simp only [cong_iff_dvd, PowerSeries.X_pow_dvd_iff] at h ⊢
  rw [← Matrix.ext_iff]
  constructor
  · intro hg i j r hr
    rcases (show r < d ∨ r = d by omega) with hr | rfl
    · exact h i j r hr
    · exact hg i j
  · intro hg i j
    exact hg i j d (Nat.lt_succ_self d)

lemma map_constant_one_add {p n d : ℕ} (B : SeriesMat p n) (hd : 0 < d) :
    (1 + (PowerSeries.X : PowerSeries (ZMod p)) ^ d • B).map PowerSeries.constantCoeff = 1 := by
  ext i j
  simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_pow hd.ne', Matrix.one_apply]

lemma lead_mul {p n d : ℕ} (hd : 0 < d) (g h : SLT p n)
    (hg : g ∈ cong p n d) (hh : h ∈ cong p n d) :
    lead d (g * h) = lead d g + lead d h := by
  obtain ⟨B, hB⟩ := (cong_iff_factor g).mp hg
  obtain ⟨C, hC⟩ := (cong_iff_factor h).mp hh
  let t : PowerSeries (ZMod p) := PowerSeries.X ^ d
  have hprod : ((g * h : SLT p n) : SeriesMat p n) = 1 + t • (B + C + t • (B * C)) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, hB, hC]
    change (1 + t • B) * (1 + t • C) = _
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add]
    abel
  rw [lead_factor _ _ hprod, lead_factor _ _ hB, lead_factor _ _ hC]
  ext i j
  simp [t, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, zero_pow hd.ne']

lemma lead_trace {p n d : ℕ} (hd : 0 < d) (g : SLT p n) (hg : g ∈ cong p n d) :
    (lead d g).trace = 0 := by
  obtain ⟨B, hB⟩ := (cong_iff_factor g).mp hg
  rw [lead_factor _ _ hB]
  change (∑ i, PowerSeries.constantCoeff (B i i)) = 0
  rw [← map_sum]
  have hdet := g.det_coe
  rw [hB, Matrix.det_one_add_smul] at hdet
  have hh := congrArg (PowerSeries.coeff d (R := ZMod p)) hdet
  simp only [map_add] at hh
  have hs : PowerSeries.coeff d (B.trace * PowerSeries.X ^ d) =
      PowerSeries.constantCoeff B.trace := by
    simpa [mul_comm, PowerSeries.coeff_zero_eq_constantCoeff] using
      PowerSeries.coeff_X_pow_mul B.trace d 0
  rw [hs] at hh
  let P : Polynomial (PowerSeries (ZMod p)) :=
    (1 + (Polynomial.X : Polynomial (PowerSeries (ZMod p))) •
      B.map (Polynomial.C (R := PowerSeries (ZMod p)))).det.divX.divX
  have hz : PowerSeries.coeff d (P.eval (PowerSeries.X ^ d) * (PowerSeries.X ^ d) ^ 2) = 0 := by
    rw [← pow_mul (PowerSeries.X : PowerSeries (ZMod p))]
    have hx : (PowerSeries.X : PowerSeries (ZMod p)) ^ (d * 2) ∣
        P.eval (PowerSeries.X ^ d) * PowerSeries.X ^ (d * 2) := dvd_mul_left _ _
    exact PowerSeries.X_pow_dvd_iff.mp hx d (by omega)
  simp only [P, hz, add_zero] at hh
  exact add_left_cancel (hh.trans (add_zero _).symm)

lemma lead_commutator {p n a b : ℕ} (ha : 0 < a) (hb : 0 < b) (g h : SLT p n)
    (hg : g ∈ cong p n a) (hh : h ∈ cong p n b) :
    ⁅g, h⁆ ∈ cong p n (a + b) ∧
      lead (a + b) ⁅g, h⁆ = lead a g * lead b h - lead b h * lead a g := by
  obtain ⟨A, hA⟩ := (cong_iff_factor g).mp hg
  obtain ⟨B, hB⟩ := (cong_iff_factor h).mp hh
  let C : SeriesMat p n := (g⁻¹ : SLT p n).val * (h⁻¹ : SLT p n).val
  have hm : (g : SeriesMat p n) * h.val - h.val * g.val =
      (PowerSeries.X : PowerSeries (ZMod p)) ^ (a + b) • (A * B - B * A) := by
    rw [hA, hB, pow_add, ← smul_smul, smul_sub, smul_sub]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add]
    rw [smul_comm (PowerSeries.X ^ b) (PowerSeries.X ^ a)]
    abel
  have hk : (h.val * g.val) * C = 1 := by
    change (h.val * g.val) * ((g⁻¹ : SLT p n).val * (h⁻¹ : SLT p n).val) = 1
    exact congrArg (fun x : SLT p n => x.val) (show (h * g) * (g⁻¹ * h⁻¹) = 1 by group)
  have hfactor : (⁅g, h⁆ : SLT p n).val = 1 +
      (PowerSeries.X : PowerSeries (ZMod p)) ^ (a + b) • ((A * B - B * A) * C) := by
    rw [← smul_mul_assoc, ← hm, sub_mul, hk, add_comm (1 : SeriesMat p n), sub_add_cancel]
    simp only [commutatorElement_def, Matrix.SpecialLinearGroup.coe_mul, C, mul_assoc]
  refine ⟨(cong_iff_factor _).mpr ⟨_, hfactor⟩, ?_⟩
  have hi : C.map PowerSeries.constantCoeff = 1 := by
    obtain ⟨U, hU⟩ := (cong_iff_factor g⁻¹).mp ((cong p n a).inv_mem hg)
    obtain ⟨V, hV⟩ := (cong_iff_factor h⁻¹).mp ((cong p n b).inv_mem hh)
    dsimp only [C]
    rw [Matrix.map_mul, hU, hV, map_constant_one_add U ha, map_constant_one_add V hb,
      mul_one]
  rw [lead_factor _ _ hfactor, lead_factor _ _ hA, lead_factor _ _ hB, Matrix.map_mul, hi, mul_one]
  exact (map_sub (RingHom.mapMatrix PowerSeries.constantCoeff) (A * B) (B * A)).trans
    (by change (A * B).map PowerSeries.constantCoeff - (B * A).map PowerSeries.constantCoeff = _
        rw [Matrix.map_mul, Matrix.map_mul])

noncomputable def slLead {p n d : ℕ} (hd : 0 < d) (g : cong p n d) : Sl p n :=
  ⟨lead d g.val, by
    change (lead d g.val).trace = 0
    exact lead_trace hd g.val g.2⟩

noncomputable def leadHom {p n d : ℕ} (hd : 0 < d) : cong p n d →* Multiplicative (Sl p n) where
  toFun g := Multiplicative.ofAdd (slLead hd g)
  map_one' := by
    change slLead hd 1 = 0
    exact Subtype.ext (by change lead d (1 : SLT p n) = 0; simp [lead])
  map_mul' g h := by
    change slLead hd (g * h) = slLead hd g + slLead hd h
    apply Subtype.ext
    change lead d (g.val * h.val) = lead d g.val + lead d h.val
    exact lead_mul hd g.val h.val g.2 h.2

lemma leadHom_ker {p n d : ℕ} (hd : 0 < d) :
    (leadHom (p := p) (n := n) hd).ker = (cong p n (d + 1)).subgroupOf (cong p n d) := by
  ext g
  change slLead hd g = 0 ↔ _
  rw [Subtype.ext_iff]
  exact lead_eq_zero_iff g.val g.2

/-- Lift a trace-zero coefficient by correcting a single row by the inverse determinant. -/
lemma lift_lead {p n d : ℕ} (hd : 0 < d) (o : Fin n) (A : Sl p n) :
    ∃ g : cong p n d, leadHom hd g = Multiplicative.ofAdd A := by
  classical
  let B : SeriesMat p n := A.val.map PowerSeries.C
  let t : PowerSeries (ZMod p) := PowerSeries.X ^ d
  let M : SeriesMat p n := 1 + t • B
  let q := Ideal.Quotient.mk (cutIdeal p (d + 1))
  have htr : B.trace = 0 := by
    change (∑ i, PowerSeries.C (A.val i i)) = 0
    rw [← map_sum]
    have h := A.2
    change (∑ i, A.val i i) = 0 at h
    rw [h, map_zero]
  have hq : q M.det = 1 := by
    have ht : q (t ^ 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_span_singleton.mpr (by dsimp [t]; rw [← pow_mul]; exact pow_dvd_pow _ (by omega)))
    dsimp only [M]
    rw [Matrix.det_one_add_smul, htr, zero_mul, add_zero, map_add, map_mul, ht, map_one,
      mul_zero, add_zero]
  have hu : IsUnit M.det := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    have h0 := cut_eq_iff.mp (hq.trans (q.map_one).symm) 0 (by omega)
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_one] at h0
    simp [h0]
  obtain ⟨u, hu⟩ := hu
  let D : SeriesMat p n := Matrix.diagonal (Function.update (fun _ => 1) o (↑u⁻¹))
  have hD : D.det = ↑u⁻¹ := by
    dsimp only [D]
    rw [Matrix.det_diagonal, Finset.prod_eq_single o]
    · simp
    · intro i _ hi; simp [Function.update_of_ne hi]
    · simp
  have hqD : D.map q = 1 := by
    have hu' : q (↑u⁻¹) = 1 := by
      have h := congrArg q (Units.inv_mul u)
      rwa [map_mul, hu, hq, mul_one, map_one] at h
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = o <;> simp [D, hi, hu']
    · simp [D, hij]
  let g : SLT p n := ⟨D * M, by rw [Matrix.det_mul, hD, ← hu, Units.inv_mul]⟩
  have he : g.val.map q = M.map q := by
    change (D * M).map q = M.map q
    rw [Matrix.map_mul, hqD, one_mul]
  have hc (i j : Fin n) (r : ℕ) (hr : r < d + 1) :
      PowerSeries.coeff r (g.val i j) = PowerSeries.coeff r (M i j) :=
    cut_eq_iff.mp (congrArg (fun (U : Matrix (Fin n) (Fin n) _) => U i j) he) r hr
  have hM (i j : Fin n) : M i j - (1 : SeriesMat p n) i j = t * B i j := by
    simp [M, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hg : g ∈ cong p n d := by
    rw [cong_iff_dvd]
    intro i j
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro r hr
    rw [map_sub, hc i j r (by omega), ← map_sub, hM]
    exact PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right t (B i j)) r hr
  refine ⟨⟨g, hg⟩, Subtype.ext (Matrix.ext fun i j => ?_)⟩
  change PowerSeries.coeff d (g.val i j - (1 : SeriesMat p n) i j) = A.val i j
  rw [map_sub, hc i j d (by omega), ← map_sub, hM]
  simp [t, B]

/-- Off-diagonal matrix units and diagonal differences are brackets, even when `p ∣ n`. -/
lemma sl_brackets_generate {p n : ℕ} [Fact p.Prime] (o : Fin n) (h2 : (2 : ZMod p) ≠ 0)
    (H : AddSubgroup (Sl p n)) (hH : ∀ x y : Sl p n, ⁅x, y⁆ ∈ H) : H = ⊤ := by
  classical
  let V := H.map (Sl p n).toSubmodule.subtype.toAddMonoidHom
  have hdiag (i j : Fin n) (r : ZMod p) : Matrix.single i i r - Matrix.single j j r ∈ V := by
    by_cases hij : i = j
    · subst j; simp
    let x := LieAlgebra.SpecialLinear.single i j hij r
    let y := LieAlgebra.SpecialLinear.single j i (Ne.symm hij) (1 : ZMod p)
    refine ⟨⁅x, y⁆, hH x y, ?_⟩
    change (⁅x, y⁆ : Sl p n).val = _
    rw [LieAlgebra.SpecialLinear.sl_bracket]
    simp [x, y]
  have hoff (i j : Fin n) (hij : i ≠ j) (r : ZMod p) : Matrix.single i j r ∈ V := by
    let x := LieAlgebra.SpecialLinear.singleSubSingle i j (1 : ZMod p)
    let y := LieAlgebra.SpecialLinear.single i j hij (r / 2)
    refine ⟨⁅x, y⁆, hH x y, ?_⟩
    change (⁅x, y⁆ : Sl p n).val = _
    rw [LieAlgebra.SpecialLinear.sl_bracket]
    have hr : r / 2 + r / 2 = r := by
      rw [← two_mul, mul_comm, div_mul_cancel₀ _ h2]
    simp [x, y, sub_mul, mul_sub, Ne.symm hij, ← Matrix.single_add, hr]
  apply top_unique
  intro x _
  let M := x.val
  let D : CoeffMat p n := Matrix.diagonal (fun i => M i i)
  have hD : D ∈ V := by
    have ht : ∑ i, M i i = 0 := x.2
    have he : (∑ i, (Matrix.single i i (M i i) - Matrix.single o o (M i i))) = D := by
      rw [Finset.sum_sub_distrib, Matrix.sum_single_eq_diagonal]
      change D - (∑ i, Matrix.singleLinearMap (ZMod p) o o (M i i)) = D
      rw [← map_sum, ht, map_zero, sub_zero]
    rw [← he]
    exact V.sum_mem fun i _ => hdiag i o (M i i)
  have hO : M - D ∈ V := by
    rw [Matrix.matrix_eq_sum_single (M - D)]
    apply V.sum_mem
    intro i _
    apply V.sum_mem
    intro j _
    by_cases hij : i = j
    · subst j; simp [D]
    · exact hoff i j hij _
  have hm : M ∈ V := (sub_add_cancel M D) ▸ V.add_mem hO hD
  obtain ⟨y, hy, he⟩ := hm
  have hxy : y = x := Subtype.ext he
  rw [← hxy]
  exact hy

section Images

variable {p n : ℕ} (N : Subgroup (cong p n 1)) [N.Normal]

abbrev CongQuot := cong p n 1 ⧸ N

noncomputable def congImage (d : ℕ) : Subgroup (CongQuot N) :=
  ((cong p n d).subgroupOf (cong p n 1)).map (QuotientGroup.mk' N)

lemma congImage_antitone : Antitone (congImage N) := fun _ _ hd =>
  Subgroup.map_mono (fun _ hy => cong_antitone p n hd hy)

instance congImage_normal (d : ℕ) : (congImage N d).Normal := by
  apply Subgroup.Normal.map _ _ (QuotientGroup.mk'_surjective N)
  change ((cong p n d).comap (cong p n 1).subtype).Normal
  change ((Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk (cutIdeal p d))).ker.comap
    (cong p n 1).subtype).Normal
  infer_instance

lemma congImage_one : congImage N 1 = ⊤ := by
  rw [congImage, Subgroup.subgroupOf_self, ← MonoidHom.range_eq_map]
  exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)

lemma congImage_bot {k : ℕ} (hN : (cong p n k).subgroupOf (cong p n 1) ≤ N) :
    congImage N k = ⊥ := by
  apply bot_unique
  rintro _ ⟨x, hx, rfl⟩
  exact (QuotientGroup.eq_one_iff x).2 (hN hx)

noncomputable def imageIncl {d : ℕ} (hd : 0 < d) : cong p n d →* CongQuot N :=
  (QuotientGroup.mk' N).comp (Subgroup.inclusion (cong_antitone p n (show 1 ≤ d from hd)))

lemma congImage_mem {d : ℕ} (hd : 0 < d) (x : CongQuot N) : x ∈ congImage N d ↔
    ∃ u : cong p n d, imageIncl N hd u = x := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u.val, hu⟩, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨⟨u.val, cong_antitone p n hd u.2⟩, u.2, rfl⟩

noncomputable def congrBracket {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (x : cong p n a) (y : cong p n b) : cong p n (a + b) :=
  ⟨⁅x.val, y.val⁆, (lead_commutator ha hb x.val y.val x.2 y.2).1⟩

lemma imageIncl_bracket {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (x : cong p n a) (y : cong p n b) :
    imageIncl N (Nat.add_pos_left ha b) (congrBracket ha hb x y) =
      ⁅imageIncl N ha x, imageIncl N hb y⁆ := by
  let u : cong p n 1 := ⟨x.val, cong_antitone p n ha x.2⟩
  let v : cong p n 1 := ⟨y.val, cong_antitone p n hb y.2⟩
  exact map_commutatorElement (QuotientGroup.mk' N) u v

lemma congImage_commutator_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ⁅congImage N a, congImage N b⁆ ≤ congImage N (a + b) := by
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  obtain ⟨u, rfl⟩ := (congImage_mem N ha x).mp hx
  obtain ⟨v, rfl⟩ := (congImage_mem N hb y).mp hy
  rw [← imageIncl_bracket N ha hb]
  exact (congImage_mem N _ _).mpr ⟨_, rfl⟩

lemma congImage_commutator_approx [Fact p.Prime] (o : Fin n) (h2 : (2 : ZMod p) ≠ 0)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    congImage N (a + b) ≤ ⁅congImage N a, congImage N b⁆ ⊔ congImage N (a + b + 1) := by
  let hd := Nat.add_pos_left ha b
  let K := (⁅congImage N a, congImage N b⁆ ⊔ congImage N (a + b + 1)).comap (imageIncl N hd)
  let H := (K.map (leadHom hd)).toAddSubgroup
  have hH : H = ⊤ := by
    apply sl_brackets_generate o h2
    intro x y
    obtain ⟨u, hu⟩ := lift_lead ha o x
    obtain ⟨v, hv⟩ := lift_lead hb o y
    refine ⟨congrBracket ha hb u v, ?_, ?_⟩
    · change imageIncl N hd (congrBracket ha hb u v) ∈
        ⁅congImage N a, congImage N b⁆ ⊔ congImage N (a + b + 1)
      rw [imageIncl_bracket N ha hb]
      apply (le_sup_left : ⁅congImage N a, congImage N b⁆ ≤ _)
      exact Subgroup.commutator_mem_commutator
        ((congImage_mem N ha _).mpr ⟨u, rfl⟩) ((congImage_mem N hb _).mpr ⟨v, rfl⟩)
    · change slLead hd (congrBracket ha hb u v) = ⁅x, y⁆
      change slLead ha u = x at hu
      change slLead hb v = y at hv
      rw [← hu, ← hv]
      apply Subtype.ext
      exact (lead_commutator ha hb u.val v.val u.2 v.2).2
  have hker : (leadHom hd).ker ≤ K := by
    rw [leadHom_ker]
    intro x hx
    apply le_sup_right (a := ⁅congImage N a, congImage N b⁆)
    exact (congImage_mem N (Nat.zero_lt_succ _) _).mpr ⟨⟨x.val, hx⟩, rfl⟩
  intro x hx
  obtain ⟨u, rfl⟩ := (congImage_mem N hd x).mp hx
  change u ∈ K
  have hu : slLead hd u ∈ H := by rw [hH]; trivial
  obtain ⟨v, hv, he⟩ := hu
  change leadHom hd v = leadHom hd u at he
  have hk : v⁻¹ * u ∈ (leadHom hd).ker := by
    change leadHom hd (v⁻¹ * u) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  simpa using K.mul_mem hv (hker hk)

/-- In each quotient, descend from the killed level to remove the next-layer error. -/
lemma congImage_commutator_eq [Fact p.Prime] (o : Fin n) (h2 : (2 : ZMod p) ≠ 0)
    {k : ℕ} (hN : (cong p n k).subgroupOf (cong p n 1) ≤ N)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ⁅congImage N a, congImage N b⁆ = congImage N (a + b) := by
  apply le_antisymm (congImage_commutator_le N ha hb)
  suffices ∀ t a b : ℕ, 0 < a → 0 < b → k ≤ a + b + t →
      congImage N (a + b) ≤ ⁅congImage N a, congImage N b⁆ by
    exact this k a b ha hb (by omega)
  intro t
  induction t with
  | zero =>
    intro a b _ _ hk
    have h := congImage_antitone N (show k ≤ a + b by omega)
    rw [congImage_bot N hN] at h
    exact h.trans bot_le
  | succ t ih =>
    intro a b ha hb ht
    refine (congImage_commutator_approx N o h2 ha hb).trans (sup_le le_rfl ?_)
    rw [show a + b + 1 = a + 1 + b by omega]
    exact (ih (a + 1) b (Nat.zero_lt_succ _) hb (by omega)).trans
      (Subgroup.commutator_mono (congImage_antitone N (Nat.le_succ a)) le_rfl)

lemma congImage_lowerCentral [Fact p.Prime] (o : Fin n) (h2 : (2 : ZMod p) ≠ 0)
    {k : ℕ} (hN : (cong p n k).subgroupOf (cong p n 1) ≤ N) (a : ℕ) :
    (⊤ : Subgroup (CongQuot N)).lowerCentralSeries a = congImage N (a + 1) := by
  induction a with
  | zero => rw [Subgroup.lowerCentralSeries_zero, Nat.zero_add, congImage_one]
  | succ a ih =>
    rw [Subgroup.lowerCentralSeries_succ, ih, ← congImage_one N,
      congImage_commutator_eq N o h2 hN (Nat.zero_lt_succ _) Nat.one_pos]

end Images

end OMA.Shalev

namespace OMA.Shalev

/-- Finite Schur via a monochromatic triangle whose edges are colored by differences. -/
lemma finiteSchur (α : Type*) [Finite α] : ∃ bound : ℕ, ∀ c : ℕ → α,
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b ≤ bound ∧ c a = c b ∧ c a = c (a + b) := by
  classical
  let := Fintype.ofFinite α
  have h : ∀ r : ℕ, ∃ B : ℕ, 2 ≤ B ∧ ∀ (c : ℕ → α) (s : Finset ℕ) (t : Finset α),
      t.card ≤ r → B ≤ s.card →
      (∀ x ∈ s, ∀ y ∈ s, x < y → c (y - x) ∈ t) →
        ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, x < y ∧ y < z ∧
          c (y - x) = c (z - y) ∧ c (y - x) = c (z - x) := by
    intro r
    induction r with
    | zero =>
      refine ⟨2, le_rfl, fun c s t ht hs hm => ?_⟩
      rw [Nat.le_zero, Finset.card_eq_zero] at ht
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < s.card)
      rcases lt_or_gt_of_ne hxy with hxy | hyx
      · simpa [ht] using hm x hx y hy hxy
      · simpa [ht] using hm y hy x hx hyx
    | succ r ih =>
      obtain ⟨B, hB, ih⟩ := ih
      refine ⟨(r + 1) * B + 2, by omega, fun c s t ht hs hm => ?_⟩
      have hs' : s.Nonempty := Finset.card_pos.mp (by omega)
      let x := s.min' hs'
      have hx : x ∈ s := s.min'_mem hs'
      have hlt (y : ℕ) (hy : y ∈ s.erase x) : x < y :=
        lt_of_le_of_ne (s.min'_le _ (Finset.mem_of_mem_erase hy))
          (Finset.ne_of_mem_erase hy).symm
      have hmap : ∀ y ∈ s.erase x, c (y - x) ∈ t :=
        fun y hy => hm x hx y (Finset.mem_of_mem_erase hy) (hlt y hy)
      have hc : t.card * B < (s.erase x).card := by
        have hmul := Nat.mul_le_mul_right B ht
        rw [Finset.card_erase_of_mem hx]
        omega
      obtain ⟨k, hk, hkcard⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmap hc
      let s' := (s.erase x).filter (fun y => c (y - x) = k)
      by_cases hsame : ∃ y ∈ s', ∃ z ∈ s', y < z ∧ c (z - y) = k
      · obtain ⟨y, hy, z, hz, hyz, hcol⟩ := hsame
        obtain ⟨hye, hyc⟩ := Finset.mem_filter.mp hy
        obtain ⟨hze, hzc⟩ := Finset.mem_filter.mp hz
        exact ⟨x, hx, y, Finset.mem_of_mem_erase hye, z, Finset.mem_of_mem_erase hze,
          hlt y hye, hyz, hyc.trans hcol.symm, hyc.trans hzc.symm⟩
      · have hsub : s' ⊆ s := fun _ h => Finset.mem_of_mem_erase (Finset.mem_filter.mp h).1
        have htc : (t.erase k).card ≤ r := by rw [Finset.card_erase_of_mem hk]; omega
        obtain ⟨u, hu, v, hv, w, hw, huv, hvw, ha, hb⟩ :=
          ih c s' (t.erase k) htc (Nat.le_of_lt hkcard) (fun u hu v hv huv =>
            Finset.mem_erase.mpr ⟨fun hc' => hsame ⟨u, hu, v, hv, huv, hc'⟩,
              hm u (hsub hu) v (hsub hv) huv⟩)
        exact ⟨u, hsub hu, v, hsub hv, w, hsub hw, huv, hvw, ha, hb⟩
  obtain ⟨B, _, hB⟩ := h (Fintype.card α)
  refine ⟨B, fun c => ?_⟩
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, ha, hb⟩ :=
    hB c (Finset.range B) Finset.univ le_rfl (by simp) (by simp)
  simp only [Finset.mem_range] at hz
  refine ⟨y - x, z - y, by omega, by omega, by omega, ha, ?_⟩
  rwa [show y - x + (z - y) = z - x by omega]

end OMA.Shalev

open scoped TensorProduct

namespace OMA.Shalev

def BracketSpans (F L : Type*) [CommRing F] [LieRing L] [LieAlgebra F L] : Prop :=
  Submodule.span F {z : L | ∃ x y : L, ⁅x, y⁆ = z} = ⊤

lemma span_lie_right {F L : Type*} [CommRing F] [LieRing L] [LieAlgebra F L]
    (S : Set L) (hs : LieSubalgebra.lieSpan F L S = ⊤) (P : Submodule F L)
    (h : ∀ x y : L, y ∈ S → ⁅x, y⁆ ∈ P) : ∀ x y : L, ⁅x, y⁆ ∈ P := by
  let H : LieSubalgebra F L :=
    { carrier := {y | ∀ x : L, ⁅x, y⁆ ∈ P}
      zero_mem' := by intro x; simp
      add_mem' := by intro y z hy hz x; exact lie_add x y z ▸ P.add_mem (hy x) (hz x)
      smul_mem' := by intro a y hy x; exact lie_smul a x y ▸ P.smul_mem a (hy x)
      lie_mem' := by
        intro y z hy hz x
        rw [leibniz_lie, ← lie_skew y ⁅x, z⁆]
        exact P.add_mem (hz ⁅x, y⁆) (P.neg_mem (hy ⁅x, z⁆)) }
  have hH : LieSubalgebra.lieSpan F L S ≤ H := LieSubalgebra.lieSpan_le.mpr (fun y hy x => h x y hy)
  rw [hs] at hH
  exact fun x y => (hH (LieSubalgebra.mem_top y)) x

/-- The perfect case of the graded Kreknin theorem. Eliminate the degrees in increasing order.
See E. I. Khukhro, On Solvability of Lie Rings with an Automorphism of Finite Order,
Siberian Mathematical Journal 42 (2001), 996–1000, Theorem 1, doi:10.1023/A:1011936231858. -/
lemma graded_perfect_zero {F L : Type*} [CommRing F] [LieRing L] [LieAlgebra F L]
    {m : ℕ} (hm : 0 < m) (E : Fin m → Submodule F L) (h0 : E ⟨0, hm⟩ = ⊥)
    (hi : iSupIndep E) (ht : (⨆ i, E i) = ⊤)
    (hbr : ∀ i j : Fin m, ∀ x ∈ E i, ∀ y ∈ E j,
      ⁅x, y⁆ ∈ E ⟨(i.val + j.val) % m, Nat.mod_lt _ hm⟩)
    (hp : BracketSpans F L) : ∀ x : L, x = 0 := by
  classical
  let S (k : ℕ) : Set L := {x | ∃ i : Fin m, k ≤ i.val ∧ x ∈ E i}
  let A (k : ℕ) := LieSubalgebra.lieSpan F L (S k)
  have hmem (k : ℕ) (i : Fin m) (hik : k ≤ i.val) {x : L} (hx : x ∈ E i) : x ∈ A k :=
    LieSubalgebra.subset_lieSpan ⟨i, hik, hx⟩
  have htop (k : ℕ) (hk : k ≤ m) : A k = ⊤ := by
    induction k with
    | zero =>
      apply top_unique
      change (⊤ : Submodule F L) ≤ (A 0).toSubmodule
      rw [← ht]
      exact iSup_le fun i x hx => hmem 0 i (Nat.zero_le _) hx
    | succ k ih =>
      have hkt : k < m := by omega
      let ik : Fin m := ⟨k, hkt⟩
      let U : Submodule F L := ⨆ (i : Fin m) (_ : i ≠ ik), E i
      let P : Submodule F L := (E ik ⊓ (A (k + 1)).toSubmodule) ⊔ U
      have hP : P = ⊤ := by
        have hgen (x y : L) (h : y ∈ S k) : ⁅x, y⁆ ∈ P := by
          obtain ⟨j, hj, hy⟩ := h
          have hle : (⨆ i, E i) ≤ P.comap (-(LieAlgebra.ad F L y)) := by
            apply iSup_le
            intro i u hu
            change -⁅y, u⁆ ∈ P
            rw [lie_skew]
            let r : Fin m := ⟨(i.val + j.val) % m, Nat.mod_lt _ hm⟩
            have hw : ⁅u, y⁆ ∈ E r := hbr i j u hu y hy
            by_cases hr : r = ik
            · rw [hr] at hw
              have he : (i.val + j.val) % m = k := congrArg Fin.val hr
              by_cases hij : i.val + j.val < m
              · rw [Nat.mod_eq_of_lt hij] at he
                have hi0 : i.val = 0 := by omega
                have hi0 : i = ⟨0, hm⟩ := Fin.ext hi0
                rw [hi0, h0] at hu
                have hu0 : u = 0 := by simpa using hu
                simp [hu0]
              · rw [Nat.mod_eq_sub_mod (by omega : m ≤ i.val + j.val), Nat.mod_eq_of_lt (by omega)] at he
                have hui : u ∈ A (k + 1) := hmem _ i (by omega) hu
                have hyj : y ∈ A (k + 1) := hmem _ j (by omega) hy
                exact (le_sup_left : E ik ⊓ (A (k + 1)).toSubmodule ≤ P)
                  (show ⁅u, y⁆ ∈ E ik ⊓ (A (k + 1)).toSubmodule from
                  ⟨hw, (A _).lie_mem hui hyj⟩)
            · have hU : E r ≤ U := le_iSup_of_le r (le_iSup_of_le hr le_rfl)
              exact (le_sup_right : U ≤ P) (hU hw)
          have hx : x ∈ ⨆ i, E i := by rw [ht]; trivial
          have hxx := hle hx
          change -⁅y, x⁆ ∈ P at hxx
          rwa [lie_skew] at hxx
        apply top_unique
        rw [← hp]
        apply Submodule.span_le.mpr
        rintro _ ⟨x, y, rfl⟩
        exact span_lie_right (S k) (ih (by omega)) P hgen x y
      have hEk : E ik ≤ (A (k + 1)).toSubmodule := by
        intro x hx
        have hxP : x ∈ P := by rw [hP]; trivial
        obtain ⟨u, hu, v, hv, heq⟩ := Submodule.mem_sup.mp hxP
        have hv' : v ∈ E ik := by
          have he : v = x - u := by rw [← heq]; abel
          rw [he]
          exact (E ik).sub_mem hx hu.1
        have hv0 : v = 0 := by
          have hd : E ik ⊓ U = ⊥ := (iSupIndep_def.mp hi ik).eq_bot
          have : v ∈ E ik ⊓ U := ⟨hv', hv⟩
          simpa [hd] using this
        rw [hv0, add_zero] at heq
        exact heq ▸ hu.2
      apply top_unique
      rw [← ih (by omega)]
      apply LieSubalgebra.lieSpan_le.mpr
      rintro x ⟨i, hik, hxi⟩
      by_cases h' : i = ik
      · subst i; exact hEk hxi
      · exact hmem _ i (by have hn : i.val ≠ k := fun he => h' (Fin.ext he); omega) hxi
  have hempty : S m = ∅ := by
    ext x
    simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨i, hi, _⟩
    exact (Nat.not_le_of_lt i.isLt) hi
  have hbot : A m ≤ ⊥ := LieSubalgebra.lieSpan_le.mpr (by rw [hempty]; exact Set.empty_subset _)
  rw [htop m le_rfl] at hbot
  intro x
  exact hbot (LieSubalgebra.mem_top x)

lemma perfect_baseChange {F K L : Type*} [Field F] [Field K] [Algebra F K]
    [LieRing L] [LieAlgebra F L] (hp : BracketSpans F L) : BracketSpans K (K ⊗[F] L) := by
  let P : Submodule K (K ⊗[F] L) := Submodule.span K {z | ∃ x y : K ⊗[F] L, ⁅x, y⁆ = z}
  change P = ⊤
  apply top_unique
  suffices ∀ z, z ∈ P from fun z _ => this z
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact P.zero_mem
  | add x y hx hy => exact P.add_mem hx hy
  | tmul a x =>
    have h : (⊤ : Submodule F L) ≤ (P.restrictScalars F).comap (TensorProduct.mk F K L a) := by
      rw [← hp]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨u, v, rfl⟩
      change a ⊗ₜ[F] ⁅u, v⁆ ∈ P
      refine Submodule.subset_span ⟨a ⊗ₜ[F] u, 1 ⊗ₜ[F] v, ?_⟩
      rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
    exact h (Submodule.mem_top (x := x))

lemma baseChange_bracket {F K L : Type*} [Field F] [Field K] [Algebra F K]
    [LieRing L] [LieAlgebra F L] (f : L →ₗ⁅F⁆ L) (x y : K ⊗[F] L) :
    f.toLinearMap.baseChange K ⁅x, y⁆ =
      ⁅f.toLinearMap.baseChange K x, f.toLinearMap.baseChange K y⁆ := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp [add_lie, h₁, h₂]
  | tmul a u =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp [lie_add, h₁, h₂]
    | tmul b v => simp [LieAlgebra.ExtendScalars.bracket_tmul]

lemma perfect_periodic_zero {K L : Type*} [Field K] [IsAlgClosed K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] {m : ℕ} (hm : 0 < m) (hmK : (m : K) ≠ 0)
    (f : Module.End K L) (hfm : f ^ m = 1) (hfix : ∀ x : L, f x = x → x = 0)
    (hfbr : ∀ x y : L, f ⁅x, y⁆ = ⁅f x, f y⁆) (hp : BracketSpans K L) :
    ∀ x : L, x = 0 := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (m : K) := ⟨hmK⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K m
  have hss : f.IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.separable_X_pow_sub_C (1 : K) hmK one_ne_zero).squarefree (by simp [hfm])
  let E (i : Fin m) := f.eigenspace (ζ ^ i.val)
  have h0 : E ⟨0, hm⟩ = ⊥ := by
    apply bot_unique
    intro x hx
    exact (show x = 0 from hfix x (by simpa [E, Module.End.mem_eigenspace_iff] using hx)) ▸
      (show (0 : L) ∈ (⊥ : Submodule K L) from Submodule.zero_mem _)
  have hi : iSupIndep E := f.eigenspaces_iSupIndep.comp
    (fun i j h => Fin.ext (hζ.pow_inj i.isLt j.isLt h))
  have ht : (⨆ i, E i) = ⊤ := by
    apply top_unique
    rw [← hss.iSup_eigenspace_eq_top]
    apply iSup_le
    intro μ x hx
    by_cases hx0 : x = 0
    · subst x; exact Submodule.zero_mem _
    have he := Module.End.mem_eigenspace_iff.mp hx
    have happ (j : ℕ) : (f ^ j) x = μ ^ j • x := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, he, smul_smul, ← pow_succ]
    have hμ : μ ^ m = 1 := by
      have h := happ m
      rw [hfm] at h
      change x = _ at h
      have hh : (μ ^ m - 1) • x = 0 := by rw [sub_smul, one_smul, ← h, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right hx0)
    obtain ⟨i, hi, rfl⟩ := hζ.eq_pow_of_pow_eq_one hμ
    exact le_iSup E ⟨i, hi⟩ hx
  apply graded_perfect_zero hm E h0 hi ht _ hp
  intro i j x hx y hy
  have hx' : f x = ζ ^ i.val • x := Module.End.mem_eigenspace_iff.mp hx
  have hy' : f y = ζ ^ j.val • y := Module.End.mem_eigenspace_iff.mp hy
  have hz : ζ ^ ((i.val + j.val) % m) = ζ ^ (i.val + j.val) := by
    conv_rhs => rw [← Nat.mod_add_div (i.val + j.val) m, pow_add, pow_mul, hζ.pow_eq_one,
      one_pow, mul_one]
  change ⁅x, y⁆ ∈ f.eigenspace _
  rw [Module.End.mem_eigenspace_iff, hfbr, hx', hy', smul_lie, lie_smul, smul_smul, hz, pow_add]

lemma finite_perfect_zero {p : ℕ} [hp : Fact p.Prime] {L : Type*} [LieRing L]
    [LieAlgebra (ZMod p) L] [Finite L] (f : L →ₗ⁅ZMod p⁆ L) (hf : Function.Bijective f)
    (hfix : ∀ x : L, f x = x → x = 0) (hperf : BracketSpans (ZMod p) L) : ∀ x : L, x = 0 := by
  classical
  intro x
  by_contra hx
  let F := ZMod p
  let K := AlgebraicClosure F
  let W := K ⊗[F] L
  let g : Module.End K W := f.toLinearMap.baseChange K
  have hxt : (1 : K) ⊗ₜ[F] x ≠ (0 : W) := by
    intro he
    apply hx
    apply (Module.Flat.tensorProduct_mk_injective F L K)
    simpa using he
  have : Nontrivial W := ⟨_, _, hxt⟩
  have : CharP K p := charP_of_injective_ringHom (algebraMap F K).injective p
  have : CharP (Module.End K W) p :=
    charP_of_injective_ringHom (algebraMap K (Module.End K W)).injective p
  have hf0 : Function.Injective (f.toLinearMap - (1 : Module.End F L)) := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro a ha
    have he : f a - a = 0 := ha
    simpa using hfix a (sub_eq_zero.mp he)
  have hg0 : Function.Injective (g - 1 : Module.End K W) := by
    have h := Module.Flat.lTensor_preserves_injective_linearMap (M := K) _ hf0
    change Function.Injective ((f.toLinearMap - (1 : Module.End F L)).baseChange K) at h
    simpa [g, LinearMap.baseChange_sub, LinearMap.baseChange_one] using h
  let e : Equiv.Perm L := Equiv.ofBijective f hf
  let r := orderOf e
  have hr : 0 < r := orderOf_pos e
  have hfr : (f.toLinearMap : Module.End F L) ^ r = 1 := by
    ext a
    have h := congrArg (fun u : Equiv.Perm L => u a) (pow_orderOf_eq_one e)
    change (e ^ orderOf e) a = a at h
    rw [Module.End.pow_apply]
    change (⇑e)^[orderOf e] a = a
    simpa only [Equiv.Perm.coe_pow] using h
  have hgr : g ^ r = 1 := by
    change f.toLinearMap.baseChange K ^ r = 1
    rw [← LinearMap.baseChange_pow, hfr, LinearMap.baseChange_one]
  -- Remove the characteristic part of the order without adding any fixed vectors.
  let m := ordCompl[p] r
  let s := r.factorization p
  let v := g ^ (p ^ s)
  have hm : 0 < m := Nat.ordCompl_pos p hr.ne'
  have hmK : (m : K) ≠ 0 := fun h => Nat.not_dvd_ordCompl hp.out hr.ne'
    ((CharP.cast_eq_zero_iff K p m).mp h)
  have hvp : v ^ m = 1 := by
    change (g ^ (p ^ s)) ^ m = 1
    rw [← pow_mul, show p ^ s * m = r from Nat.ordProj_mul_ordCompl_eq_self r p, hgr]
  have hvfix (a : W) (ha : v a = a) : a = 0 := by
    have h := sub_pow_char_pow_of_commute p s (Commute.one_right g)
    have he : ((g - 1) ^ (p ^ s)) a = 0 := by
      rw [h, one_pow]
      exact sub_eq_zero.mpr ha
    have hinj : Function.Injective ((g - 1) ^ (p ^ s) : Module.End K W) := by
      simpa only [Module.End.coe_pow] using hg0.iterate (p ^ s)
    exact hinj (he.trans (map_zero _).symm)
  have hvb : ∀ a b : W, v ⁅a, b⁆ = ⁅v a, v b⁆ := by
    have h (j : ℕ) (a b : W) : (g ^ j) ⁅a, b⁆ = ⁅(g ^ j) a, (g ^ j) b⁆ := by
      induction j with
      | zero => simp
      | succ j ih =>
        simp only [pow_succ', Module.End.mul_apply, ih]
        exact baseChange_bracket f _ _
    exact h _
  have hw := perfect_periodic_zero hm hmK v hvp hvfix hvb (perfect_baseChange (K := K) hperf)
  exact hxt (hw _)

/-- A total Lie relation with equal kernels is the graph of a map on the common quotient. -/
lemma perfect_relation_zero {p : ℕ} [Fact p.Prime] {L : Type*} [LieRing L]
    [LieAlgebra (ZMod p) L] [Finite L] (hp : BracketSpans (ZMod p) L)
    (R : LieSubalgebra (ZMod p) (L × L))
    (hleft : ∀ x : L, ∃ y : L, (x, y) ∈ R)
    (hright : ∀ y : L, ∃ x : L, (x, y) ∈ R)
    (hker : ∀ x : L, (x, (0 : L)) ∈ R ↔ ((0 : L), x) ∈ R)
    (hdiag : ∀ x : L, (x, x) ∈ R → (x, (0 : L)) ∈ R) :
    ∀ x : L, (x, (0 : L)) ∈ R := by
  let F := ZMod p
  let inl : L →ₗ[F] L × L := (LinearMap.id (R := F) (M := L)).prod 0
  let I : LieIdeal F L :=
    { R.toSubmodule.comap inl with
      lie_mem := by
        intro x y hy
        obtain ⟨z, hz⟩ := hleft x
        change (y, (0 : L)) ∈ R at hy
        change (⁅x, y⁆, (0 : L)) ∈ R
        have h := R.lie_mem hz hy
        change (⁅x, y⁆, ⁅z, (0 : L)⁆) ∈ R at h
        simpa using h }
  let Q := L ⧸ I
  let q : L →ₗ⁅F⁆ Q := { I.toSubmodule.mkQ with map_lie' := fun {_ _} => rfl }
  have hq : Function.Surjective q := Quotient.mk_surjective
  have hq0 (x : L) : q x = 0 ↔ (x, (0 : L)) ∈ R :=
    Submodule.Quotient.mk_eq_zero I.toSubmodule
  let u : R →ₗ⁅F⁆ Q := q.comp ((LieHom.fst (R := F) (L₁ := L) (L₂ := L)).comp R.incl)
  let v : R →ₗ⁅F⁆ Q := q.comp ((LieHom.snd (R := F) (L₁ := L) (L₂ := L)).comp R.incl)
  have hu : Function.Surjective u := by
    intro z
    obtain ⟨x, rfl⟩ := hq z
    obtain ⟨y, h⟩ := hleft x
    exact ⟨⟨(x, y), h⟩, rfl⟩
  have hv : Function.Surjective v := by
    intro z
    obtain ⟨y, rfl⟩ := hq z
    obtain ⟨x, h⟩ := hright y
    exact ⟨⟨(x, y), h⟩, rfl⟩
  let u₀ := u.toLinearMap.toAddMonoidHom
  let v₀ := v.toLinearMap.toAddMonoidHom
  have huv : u₀.ker ≤ v₀.ker := by
    rintro ⟨⟨x, y⟩, hxy⟩ hx
    change q x = 0 at hx
    change q y = 0
    apply (hq0 y).2
    apply (hker y).2
    have h := R.sub_mem hxy ((hq0 x).1 hx)
    change (x - x, y - 0) ∈ R at h
    simpa using h
  let f₀ := u₀.liftOfSurjective hu ⟨v₀, huv⟩
  have hfu (w : R) : f₀ (u w) = v w := AddMonoidHom.liftOfRightInverse_comp_apply ..
  let f : Q →ₗ⁅F⁆ Q :=
    { f₀.toZModLinearMap p with
      map_lie' := by
        intro x y
        obtain ⟨a, rfl⟩ := hu x
        obtain ⟨b, rfl⟩ := hu y
        change f₀ ⁅u a, u b⁆ = ⁅f₀ (u a), f₀ (u b)⁆
        rw [← LieHom.map_lie u, hfu, hfu, hfu, LieHom.map_lie] }
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨w, rfl⟩ := hv z
    exact ⟨u w, hfu w⟩
  have hfix (z : Q) (hz : f z = z) : z = 0 := by
    obtain ⟨⟨⟨x, y⟩, hxy⟩, rfl⟩ := hu z
    have hyx : q y = q x := (hfu ⟨(x, y), hxy⟩).symm.trans hz
    have hyx' : (y - x, (0 : L)) ∈ R := (hq0 _).1 (by rw [map_sub, hyx, sub_self])
    have hh := R.sub_mem hxy ((hker (y - x)).1 hyx')
    change (x - 0, y - (y - x)) ∈ R at hh
    have hxx : (x, x) ∈ R := by simpa [sub_sub_cancel] using hh
    exact (hq0 x).2 (hdiag x hxx)
  have hpQ : BracketSpans F Q := by
    let P : Submodule F Q := Submodule.span F {z | ∃ x y : Q, ⁅x, y⁆ = z}
    change P = ⊤
    apply top_unique
    have h : (⊤ : Submodule F L) ≤ P.comap q.toLinearMap := by
      rw [← hp]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, b, rfl⟩
      exact Submodule.subset_span ⟨q a, q b, (q.map_lie a b).symm⟩
    intro z _
    obtain ⟨x, rfl⟩ := hq z
    exact h (Submodule.mem_top (x := x))
  have : Finite Q := Finite.of_surjective q hq
  have hz := finite_perfect_zero f (Finite.surjective_iff_bijective.mp hf) hfix hpQ
  exact fun x => (hq0 x).1 (hz (q x))

end OMA.Shalev

open OMA.S_mo_504499
open scoped commutatorElement

namespace OMA.Shalev

lemma bracket_congr_mod {G : Type*} [Group G] (H : Subgroup G) [H.Normal]
    (a a' b b' : G) (h₁ : ⁅a'⁻¹ * a, b⁆ ∈ H) (h₂ : ⁅a', b'⁻¹ * b⁆ ∈ H) :
    QuotientGroup.mk' H ⁅a, b⁆ = QuotientGroup.mk' H ⁅a', b'⁆ := by
  let q := QuotientGroup.mk' H
  have h₁' : ⁅(q a')⁻¹ * q a, q b⁆ = 1 := by
    have he : q ⁅a'⁻¹ * a, b⁆ = 1 := (QuotientGroup.eq_one_iff _).2 h₁
    simpa only [map_commutatorElement, map_mul, map_inv] using he
  have h₂' : ⁅q a', (q b')⁻¹ * q b⁆ = 1 := by
    have he : q ⁅a', b'⁻¹ * b⁆ = 1 := (QuotientGroup.eq_one_iff _).2 h₂
    simpa only [map_commutatorElement, map_mul, map_inv] using he
  change q ⁅a, b⁆ = q ⁅a', b'⁆
  simp only [map_commutatorElement]
  calc
    ⁅q a, q b⁆ = ⁅q a' * ((q a')⁻¹ * q a), q b⁆ := by simp
    _ = ⁅q a', q b⁆ := by rw [commutatorElement_mul_left_eq_conj_mul, h₁']; simp
    _ = ⁅q a', q b' * ((q b')⁻¹ * q b)⁆ := by simp
    _ = ⁅q a', q b'⁆ := by rw [commutatorElement_mul_right_eq_mul_conj, h₂']; simp

section Layers

variable {p n : ℕ} (N : Subgroup (cong p n 1)) [N.Normal]

noncomputable def layerHom (o : Fin n) {d : ℕ} (hd : 0 < d) :
    Multiplicative (Sl p n) →* (CongQuot N ⧸ congImage N (d + 1)) :=
  (leadHom (p := p) (n := n) hd).liftOfSurjective (fun x => lift_lead hd o x.toAdd)
    ⟨(QuotientGroup.mk' (congImage N (d + 1))).comp (imageIncl N hd), by
      rw [leadHom_ker]
      intro u hu
      change QuotientGroup.mk' (congImage N (d + 1)) (imageIncl N hd u) = 1
      apply (QuotientGroup.eq_one_iff _).2
      exact (congImage_mem N (Nat.zero_lt_succ d) _).2 ⟨⟨u.val, hu⟩, rfl⟩⟩

lemma layerHom_lift (o : Fin n) {d : ℕ} (hd : 0 < d) (u : cong p n d) :
    layerHom N o hd (Multiplicative.ofAdd (slLead hd u)) =
      QuotientGroup.mk' (congImage N (d + 1)) (imageIncl N hd u) :=
  MonoidHom.liftOfRightInverse_comp_apply ..

variable (φ : MulAut (CongQuot N)) (hφ : ∀ d, 0 < d → (congImage N d).Characteristic)

include hφ in
lemma auto_image_mem {d : ℕ} (hd : 0 < d) (x : CongQuot N) :
    φ x ∈ congImage N d ↔ x ∈ congImage N d := by
  change x ∈ (congImage N d).comap φ.toMonoidHom ↔ _
  rw [(hφ d hd).fixed]

noncomputable def autoLayer {d : ℕ} :
    (CongQuot N ⧸ congImage N (d + 1)) →* (CongQuot N ⧸ congImage N (d + 1)) :=
  QuotientGroup.map _ _ φ.toMonoidHom (fun x hx => (auto_image_mem N φ hφ (Nat.zero_lt_succ d) x).2 hx)

lemma autoLayer_mk {d : ℕ} (x : CongQuot N) :
    autoLayer N φ hφ (QuotientGroup.mk' (congImage N (d + 1)) x) =
      QuotientGroup.mk' (congImage N (d + 1)) (φ x) := rfl

/-- Pull back the graph of the automorphism on layer `d` to pairs of trace-zero matrices. -/
noncomputable def layerRel (o : Fin n) {d : ℕ} (hd : 0 < d) : AddSubgroup (Sl p n × Sl p n) where
  carrier := {uv | autoLayer N φ hφ (layerHom N o hd (Multiplicative.ofAdd uv.1)) =
    layerHom N o hd (Multiplicative.ofAdd uv.2)}
  zero_mem' := by
    change autoLayer N φ hφ (layerHom N o hd 1) = layerHom N o hd 1
    simp
  add_mem' := by
    intro uv wz h₁ h₂
    change autoLayer N φ hφ (layerHom N o hd (Multiplicative.ofAdd uv.1)) = _ at h₁
    change autoLayer N φ hφ (layerHom N o hd (Multiplicative.ofAdd wz.1)) = _ at h₂
    change autoLayer N φ hφ (layerHom N o hd (Multiplicative.ofAdd uv.1 * Multiplicative.ofAdd wz.1)) =
      layerHom N o hd (Multiplicative.ofAdd uv.2 * Multiplicative.ofAdd wz.2)
    rw [map_mul, map_mul, h₁, h₂, map_mul]
  neg_mem' := by
    intro uv h
    change autoLayer N φ hφ (layerHom N o hd (Multiplicative.ofAdd uv.1)) = _ at h
    change autoLayer N φ hφ (layerHom N o hd (Multiplicative.ofAdd uv.1)⁻¹) =
      layerHom N o hd (Multiplicative.ofAdd uv.2)⁻¹
    rw [map_inv, map_inv, h, map_inv]

lemma layerRel_lifts (o : Fin n) {d : ℕ} (hd : 0 < d) (u v : cong p n d) :
    (slLead hd u, slLead hd v) ∈ layerRel N φ hφ o hd ↔
      (imageIncl N hd v)⁻¹ * φ (imageIncl N hd u) ∈ congImage N (d + 1) := by
  let q := QuotientGroup.mk' (congImage N (d + 1))
  change autoLayer N φ hφ (layerHom N o hd (Multiplicative.ofAdd (slLead hd u))) =
    layerHom N o hd (Multiplicative.ofAdd (slLead hd v)) ↔ _
  rw [layerHom_lift, layerHom_lift, autoLayer_mk, ← QuotientGroup.eq_one_iff]
  change q (φ (imageIncl N hd u)) = q (imageIncl N hd v) ↔
    q ((imageIncl N hd v)⁻¹ * φ (imageIncl N hd u)) = 1
  rw [map_mul, map_inv, inv_mul_eq_one]
  exact eq_comm

lemma layerRel_total (o : Fin n) {d : ℕ} (hd : 0 < d) (x : Sl p n) :
    ∃ y : Sl p n, (x, y) ∈ layerRel N φ hφ o hd := by
  obtain ⟨u, hu⟩ := lift_lead hd o x
  change slLead hd u = x at hu
  have h := (auto_image_mem N φ hφ hd _).2 ((congImage_mem N hd _).2 ⟨u, rfl⟩)
  obtain ⟨v, hv⟩ := (congImage_mem N hd _).1 h
  refine ⟨slLead hd v, ?_⟩
  rw [← hu, layerRel_lifts, hv, inv_mul_cancel]
  exact Subgroup.one_mem _

lemma layerRel_onto (o : Fin n) {d : ℕ} (hd : 0 < d) (y : Sl p n) :
    ∃ x : Sl p n, (x, y) ∈ layerRel N φ hφ o hd := by
  obtain ⟨v, hv⟩ := lift_lead hd o y
  change slLead hd v = y at hv
  have h : φ.symm (imageIncl N hd v) ∈ congImage N d := (auto_image_mem N φ hφ hd _).1
    (by simpa using (congImage_mem N hd _).2 ⟨v, rfl⟩)
  obtain ⟨u, hu⟩ := (congImage_mem N hd _).1 h
  refine ⟨slLead hd u, ?_⟩
  rw [← hv, layerRel_lifts, hu, MulEquiv.apply_symm_apply, inv_mul_cancel]
  exact Subgroup.one_mem _

lemma slLead_one {d : ℕ} (hd : 0 < d) : slLead (p := p) (n := n) hd 1 = 0 :=
  (leadHom (p := p) (n := n) hd).map_one

lemma layerRel_kernel (o : Fin n) {d : ℕ} (hd : 0 < d) (x : Sl p n) :
    (x, 0) ∈ layerRel N φ hφ o hd ↔ (0, x) ∈ layerRel N φ hφ o hd := by
  obtain ⟨u, hu⟩ := lift_lead hd o x
  change slLead hd u = x at hu
  rw [← hu, ← slLead_one hd, layerRel_lifts, layerRel_lifts, map_one, map_one,
    inv_one, one_mul, mul_one, Subgroup.inv_mem_iff]
  exact auto_image_mem N φ hφ (Nat.zero_lt_succ d) _

lemma layerRel_diag [Finite (CongQuot N)] (hf : ∀ x, φ x = x → x = 1)
    (o : Fin n) {d : ℕ} (hd : 0 < d) (x : Sl p n) :
    (x, x) ∈ layerRel N φ hφ o hd → (x, 0) ∈ layerRel N φ hφ o hd := by
  obtain ⟨u, hu⟩ := lift_lead hd o x
  change slLead hd u = x at hu
  rw [← hu, ← slLead_one hd, layerRel_lifts, layerRel_lifts, map_one, inv_one, one_mul]
  intro h
  apply (auto_image_mem N φ hφ (Nat.zero_lt_succ d) _).2
  exact displacement_mem_imp φ hf _
    (fun z hz => (auto_image_mem N φ hφ (Nat.zero_lt_succ d) z).2 hz) h

lemma lead_congrBracket {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (u : cong p n a) (v : cong p n b) :
    slLead (Nat.add_pos_left ha b) (congrBracket ha hb u v) = ⁅slLead ha u, slLead hb v⁆ := by
  apply Subtype.ext
  exact (lead_commutator ha hb u.val v.val u.2 v.2).2

lemma layerRel_bracket (o : Fin n) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {x x' y y' : Sl p n} (hx : (x, x') ∈ layerRel N φ hφ o ha)
    (hy : (y, y') ∈ layerRel N φ hφ o hb) :
    (⁅x, y⁆, ⁅x', y'⁆) ∈ layerRel N φ hφ o (Nat.add_pos_left ha b) := by
  obtain ⟨u, hu⟩ := lift_lead ha o x
  obtain ⟨u', hu'⟩ := lift_lead ha o x'
  obtain ⟨v, hv⟩ := lift_lead hb o y
  obtain ⟨v', hv'⟩ := lift_lead hb o y'
  change slLead ha u = x at hu
  change slLead ha u' = x' at hu'
  change slLead hb v = y at hv
  change slLead hb v' = y' at hv'
  rw [← hu, ← hu', layerRel_lifts] at hx
  rw [← hv, ← hv', layerRel_lifts] at hy
  rw [← hu, ← hu', ← hv, ← hv', ← lead_congrBracket, ← lead_congrBracket,
    layerRel_lifts, imageIncl_bracket, imageIncl_bracket, map_commutatorElement]
  let K := congImage N (a + b + 1)
  let g := φ (imageIncl N ha u)
  let g' := imageIncl N ha u'
  let h := φ (imageIncl N hb v)
  let h' := imageIncl N hb v'
  have h₁ : ⁅g'⁻¹ * g, h⁆ ∈ K := by
    have h₁' := congImage_commutator_le N (Nat.zero_lt_succ a) hb
      (Subgroup.commutator_mem_commutator hx
        ((auto_image_mem N φ hφ hb _).2 ((congImage_mem N hb _).2 ⟨v, rfl⟩)))
    rwa [show a + 1 + b = a + b + 1 by omega] at h₁'
  have h₂ : ⁅g', h'⁻¹ * h⁆ ∈ K := by
    have h₂' := congImage_commutator_le N ha (Nat.zero_lt_succ b)
      (Subgroup.commutator_mem_commutator ((congImage_mem N ha _).2 ⟨u', rfl⟩) hy)
    simpa [K, Nat.add_assoc] using h₂'
  apply (QuotientGroup.eq_one_iff _).1
  change QuotientGroup.mk' K (⁅g', h'⁆⁻¹ * ⁅g, h⁆) = 1
  rw [map_mul, map_inv, bracket_congr_mod K g g' h h' h₁ h₂, inv_mul_cancel]

lemma layerRel_collapses (o : Fin n) {d : ℕ} (hd : 0 < d)
    (h : ∀ x : Sl p n, (x, 0) ∈ layerRel N φ hφ o hd) :
    congImage N d ≤ congImage N (d + 1) := by
  intro z hz
  obtain ⟨u, rfl⟩ := (congImage_mem N hd _).1 hz
  have h' := h (slLead hd u)
  rw [← slLead_one hd, layerRel_lifts, map_one, inv_one, one_mul] at h'
  exact (auto_image_mem N φ hφ (Nat.zero_lt_succ d) _).1 h'

lemma layerCollapse_bot [Fact p.Prime] (o : Fin n) (h2 : (2 : ZMod p) ≠ 0)
    {d k : ℕ} (hd : 0 < d) (hN : (cong p n k).subgroupOf (cong p n 1) ≤ N)
    (h : congImage N d ≤ congImage N (d + 1)) : congImage N d = ⊥ := by
  have he : ∀ j : ℕ, congImage N (d + j) = congImage N d := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, ← congImage_commutator_eq N o h2 hN (Nat.add_pos_left hd j) Nat.one_pos,
        ih, congImage_commutator_eq N o h2 hN hd Nat.one_pos]
      exact le_antisymm (congImage_antitone N (Nat.le_succ d)) h
  have hb := congImage_antitone N (show k ≤ d + k by omega)
  rw [congImage_bot N hN, he] at hb
  exact le_antisymm hb bot_le

lemma derived_le_image (j : ℕ) : derivedSeries (CongQuot N) j ≤ congImage N (j + 1) := by
  induction j with
  | zero => rw [derivedSeries_zero, Nat.zero_add, congImage_one]
  | succ j ih =>
    rw [derivedSeries_succ]
    exact (Subgroup.commutator_mono ih ih).trans
      ((congImage_commutator_le N (Nat.zero_lt_succ j) (Nat.zero_lt_succ j)).trans
        (congImage_antitone N (by omega)))

end Layers

end OMA.Shalev

open OMA.S_mo_504499

namespace OMA.Shalev

/-- A bound for the congruence filtration, uniform in the level, the quotient, and the order
of its automorphism. For positive levels, this is the lower central series. -/
lemma uniform_congImage_bot (p n : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hn : 2 ≤ n) :
    ∃ B : ℕ, ∀ (k : ℕ) (N : Subgroup (cong p n 1)) [N.Normal],
      (cong p n k).subgroupOf (cong p n 1) ≤ N →
      ∀ φ : MulAut (CongQuot N), (∀ x, φ x = x → x = 1) → congImage N (B + 1) = ⊥ := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let o : Fin n := ⟨0, by omega⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact fun h => (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).1 h))
  have : Finite (Sl p n) := Finite.of_injective Subtype.val Subtype.val_injective
  have hpL : BracketSpans (ZMod p) (Sl p n) := by
    let P : Submodule (ZMod p) (Sl p n) := Submodule.span _ {z | ∃ x y : Sl p n, ⁅x, y⁆ = z}
    have he : P.toAddSubgroup = ⊤ := sl_brackets_generate o h2 _ fun x y =>
      Submodule.subset_span ⟨x, y, rfl⟩
    change P = ⊤
    apply top_unique
    intro x _
    change x ∈ P.toAddSubgroup
    rw [he]
    trivial
  obtain ⟨B, hB⟩ := finiteSchur (Set (Sl p n × Sl p n))
  refine ⟨B, ?_⟩
  intro k N _ hN φ hfix
  have : Finite (CongQuot N) := finite_cong_quotient N hN
  have hφ (d : ℕ) (hd : 0 < d) : (congImage N d).Characteristic := by
    have he : (⊤ : Subgroup (CongQuot N)).lowerCentralSeries (d - 1) = congImage N d := by
      rw [congImage_lowerCentral N o h2 hN, show d - 1 + 1 = d by omega]
    rw [← he]
    exact Subgroup.lowerCentralSeries_characteristic _ _
  -- Color each degree by the lifted graph of the action on that layer.
  let col (d : ℕ) : Set (Sl p n × Sl p n) :=
    if h : 0 < d then ↑(layerRel N φ hφ o h) else ∅
  obtain ⟨a, b, ha, hb, habB, hab, habsum⟩ := hB col
  have hc (d : ℕ) (hd : 0 < d) : col d = ↑(layerRel N φ hφ o hd) := dif_pos hd
  let hd := Nat.add_pos_left ha b
  have h₁ : (layerRel N φ hφ o ha : Set (Sl p n × Sl p n)) = ↑(layerRel N φ hφ o hb) :=
    (hc a ha).symm.trans (hab.trans (hc b hb))
  have h₂ : (layerRel N φ hφ o ha : Set (Sl p n × Sl p n)) = ↑(layerRel N φ hφ o hd) :=
    (hc a ha).symm.trans (habsum.trans (hc (a + b) hd))
  -- Equal colors at `a`, `b`, and `a + b` make the common relation closed under brackets.
  let R : LieSubalgebra (ZMod p) (Sl p n × Sl p n) :=
    { (layerRel N φ hφ o ha).toZModSubmodule p with
      lie_mem' := by
        rintro ⟨x, x'⟩ ⟨y, y'⟩ hx hy
        change (x, x') ∈ (layerRel N φ hφ o ha : Set (Sl p n × Sl p n)) at hx
        change (y, y') ∈ (layerRel N φ hφ o ha : Set (Sl p n × Sl p n)) at hy
        change (⁅x, y⁆, ⁅x', y'⁆) ∈ (layerRel N φ hφ o ha : Set (Sl p n × Sl p n))
        rw [h₁] at hy
        rw [h₂]
        exact layerRel_bracket N φ hφ o ha hb hx hy }
  have hr := perfect_relation_zero hpL R (layerRel_total N φ hφ o ha) (layerRel_onto N φ hφ o ha)
    (layerRel_kernel N φ hφ o ha) (layerRel_diag N φ hφ hfix o ha)
  have hcollapse := layerRel_collapses N φ hφ o ha hr
  have hebot := layerCollapse_bot N o h2 ha hN hcollapse
  apply bot_unique
  rw [← hebot]
  exact congImage_antitone N (by omega)

end OMA.Shalev

open OMA.S_mo_504499 OMA.Shalev

theorem OMA.solution : type_of% @OMA.S_mo_504499.main := by
  intro p n hp hp3 hn _ _
  obtain ⟨B, hB⟩ := uniform_congImage_bot p n hp hp3 hn
  refine ⟨B, ?_⟩
  intro k N _ hN φ _ hfix
  apply bot_unique
  exact (derived_le_image N B).trans (hB k N hN φ hfix).le
