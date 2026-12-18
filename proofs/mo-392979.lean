import OMAStatements.S_mo_392979

/- Crux. For every pair of finite fields F and K, every field embedding i : F →+* K
with 1 < |F| and |K| = |F|³, every pair of nonscalar A, B ∈ GL₂(F), and every
g ∈ GL₂(K) with [g i(A) g⁻¹] = [i(B)] in PGL₂(K), there exist u ∈ Fˣ and
p ∈ GL₂(F) with p A p⁻¹ = u B and g i(A) g⁻¹ = i(u B).
Here brackets denote projective classes and u B denotes scalar multiplication. -/

namespace OMA.PGLWork
open OMA.S_mo_392979 Matrix
open Polynomial

private abbrev GL2 (F : Type*) [Field F] := Matrix.GeneralLinearGroup (Fin 2) F
private abbrev proj (F : Type*) [Field F] : GL2 F →* PGL₂ F :=
  QuotientGroup.mk' (Subgroup.center (GL2 F))

variable {F K : Type*} [Field F] [Field K]

private theorem root_descends [Finite F] [Finite K] (i : F →+* K)
    (hq : 1 < Nat.card F) (hk : Nat.card K = Nat.card F ^ 3)
    (t d : F) (x : K) (h : x ^ 2 - i t * x + i d = 0) :
    ∃ y : F, i y = x := by
  letI : Algebra F K := i.toAlgebra
  have hfin : Module.finrank F K = 3 := by
    apply (Nat.pow_right_injective hq)
    exact (Module.natCard_eq_pow_finrank (K := F) (V := K)).symm.trans hk
  let f : F[X] := C 1 * X ^ 2 + C (-t) * X + C d
  have hz : aeval x f = 0 := by
    simpa [f, RingHom.algebraMap_toAlgebra, sub_eq_add_neg, neg_mul] using h
  have hf : f.natDegree = 2 := Polynomial.natDegree_quadratic one_ne_zero
  have hx : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have hd := minpoly.degree_dvd hx
  rw [hfin] at hd
  have hl := Polynomial.natDegree_le_of_dvd (minpoly.dvd F x hz)
    (by intro he; simp [he] at hf)
  rw [hf] at hl
  have hm : (minpoly F x).natDegree = 1 := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with hh | hh
    · exact hh
    · omega
  exact minpoly.natDegree_eq_one_iff.mp hm

private theorem proj_eq_iff (A B : GL2 F) :
    proj F A = proj F B ↔ ∃ u : Fˣ, A = GeneralLinearGroup.scalar (Fin 2) u * B := by
  change ((A : PGL₂ F) = (B : PGL₂ F)) ↔ _
  rw [QuotientGroup.eq_iff_div_mem, GeneralLinearGroup.center_eq_range_scalar]
  simp only [MonoidHom.mem_range]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨u, (eq_div_iff_mul_eq'.mp hu).symm⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, eq_div_iff_mul_eq'.mpr hu.symm⟩

private theorem proj_map_injective (i : F →+* K) :
    Function.Injective (QuotientGroup.map (Subgroup.center (GL2 F))
      (Subgroup.center (GL2 K)) (GeneralLinearGroup.map i)
      (GeneralLinearGroup.map_center_le i)) := by
  intro a b hab
  induction a using QuotientGroup.induction_on with | _ A =>
  induction b using QuotientGroup.induction_on with | _ B =>
  change proj K (GeneralLinearGroup.map i A) = proj K (GeneralLinearGroup.map i B) at hab
  rw [proj_eq_iff] at hab
  obtain ⟨u, hu⟩ := hab
  have hc : GeneralLinearGroup.map i (A / B) = GeneralLinearGroup.scalar (Fin 2) u := by
    rw [_root_.map_div, hu, mul_div_cancel_right]
  change proj F A = proj F B
  apply QuotientGroup.eq_iff_div_mem.mpr
  apply GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
  refine ⟨(A / B) 0 0, ?_⟩
  have hij (j k : Fin 2) := congrArg (fun g : GL2 K => g j k) hc
  simp only [GeneralLinearGroup.map_apply, GeneralLinearGroup.coe_scalar] at hij
  have h00 := hij 0 0
  simp [Matrix.scalar_apply] at h00
  ext j k
  apply i.injective
  rw [hij, ← h00]
  by_cases hjk : j = k <;> simp [Matrix.scalar_apply, hjk]

private def companion (t d : F) : Matrix (Fin 2) (Fin 2) F := !![0, -d; 1, t]

private def cyclicBasis (A : Matrix (Fin 2) (Fin 2) F) (x y : F) :
    Matrix (Fin 2) (Fin 2) F :=
  !![x, A 0 0 * x + A 0 1 * y; y, A 1 0 * x + A 1 1 * y]

private theorem cyclicBasis_intertwines (A : Matrix (Fin 2) (Fin 2) F) (x y : F) :
    A * cyclicBasis A x y = cyclicBasis A x y * companion A.trace A.det := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [cyclicBasis, companion, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

private theorem cyclicBasis_exists (A : Matrix (Fin 2) (Fin 2) F)
    (h : A ∉ Set.range (Matrix.scalar (Fin 2))) :
    ∃ x y, (cyclicBasis A x y).det ≠ 0 := by
  by_cases hc : A 1 0 = 0
  · by_cases hb : A 0 1 = 0
    · refine ⟨1, 1, ?_⟩
      have hd : A 0 0 ≠ A 1 1 := by
        intro he
        apply h
        refine ⟨A 0 0, ?_⟩
        ext j k
        fin_cases j <;> fin_cases k <;> simp [Matrix.scalar_apply, he, hb, hc]
      simpa [cyclicBasis, Matrix.det_fin_two, hb, hc] using sub_ne_zero.mpr hd.symm
    · exact ⟨0, 1, by simpa [cyclicBasis, Matrix.det_fin_two] using hb⟩
  · exact ⟨1, 0, by simpa [cyclicBasis, Matrix.det_fin_two] using hc⟩

private theorem conjugate_of_trace_det (A B : GL2 F)
    (hA : A.val ∉ Set.range (Matrix.scalar (Fin 2)))
    (hB : B.val ∉ Set.range (Matrix.scalar (Fin 2)))
    (ht : A.val.trace = B.val.trace) (hd : A.val.det = B.val.det) :
    ∃ p : GL2 F, p * A * p⁻¹ = B := by
  obtain ⟨ax, ay, ha⟩ := cyclicBasis_exists A.val hA
  obtain ⟨bx, by_, hb⟩ := cyclicBasis_exists B.val hB
  let U := GeneralLinearGroup.mkOfDetNeZero _ ha
  let V := GeneralLinearGroup.mkOfDetNeZero _ hb
  have he : U⁻¹ * A * U = V⁻¹ * B * V := by
    apply Units.ext
    simp only [Units.val_mul, Matrix.mul_assoc]
    change (U⁻¹ : GL2 F).val * (A.val * cyclicBasis A.val ax ay) =
      (V⁻¹ : GL2 F).val * (B.val * cyclicBasis B.val bx by_)
    rw [cyclicBasis_intertwines, cyclicBasis_intertwines, ht, hd]
    change (U⁻¹ : GL2 F).val * (U.val * _) = (V⁻¹ : GL2 F).val * (V.val * _)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul, Units.inv_mul]
  refine ⟨V * U⁻¹, ?_⟩
  calc
    (V * U⁻¹) * A * (V * U⁻¹)⁻¹ = V * (U⁻¹ * A * U) * V⁻¹ := by simp [mul_assoc]
    _ = B := by simp [he, mul_assoc]

private theorem proj_eq_one_iff (A : GL2 F) :
    proj F A = 1 ↔ A.val ∈ Set.range (Matrix.scalar (Fin 2)) :=
  (QuotientGroup.eq_one_iff A).trans
    GeneralLinearGroup.mem_center_iff_val_mem_range_scalar

private theorem trace_scalar_mul (u : Fˣ) (A : GL2 F) :
    (GeneralLinearGroup.scalar (Fin 2) u * A).val.trace = (u : F) * A.val.trace := by
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul, trace_smul, smul_eq_mul]

private theorem det_scalar_mul (u : Fˣ) (A : GL2 F) :
    (GeneralLinearGroup.scalar (Fin 2) u * A).val.det = (u : F) ^ 2 * A.val.det := by
  rw [Units.val_mul, Matrix.det_mul, GeneralLinearGroup.coe_scalar]
  simp [Matrix.scalar_apply, Matrix.det_diagonal, pow_two]

private theorem proj_scalar_mul (u : Fˣ) (A : GL2 F) :
    proj F (GeneralLinearGroup.scalar (Fin 2) u * A) = proj F A :=
  (proj_eq_iff _ _).mpr ⟨u, rfl⟩

private theorem map_val (i : F →+* K) (A : GL2 F) :
    (GeneralLinearGroup.map i A).val = A.val.map i := rfl

private theorem det_conj (A g : GL2 F) : (g * A * g⁻¹).val.det = A.val.det := by
  simp only [Units.val_mul, Matrix.det_mul]
  rw [mul_comm (g.val.det * _) _, ← mul_assoc, ← Matrix.det_mul, Units.inv_mul,
    Matrix.det_one, one_mul]

private theorem conjugacy_descends [Finite F] [Finite K] (i : F →+* K)
    (hq : 1 < Nat.card F) (hk : Nat.card K = Nat.card F ^ 3)
    (A B : GL2 F) (g : GL2 K) (hA : A.val ∉ Set.range (Matrix.scalar (Fin 2)))
    (hB : B.val ∉ Set.range (Matrix.scalar (Fin 2)))
    (h : proj K (g * GeneralLinearGroup.map i A * g⁻¹) =
      proj K (GeneralLinearGroup.map i B)) :
    ∃ u : Fˣ, ∃ p : GL2 F,
      p * A * p⁻¹ = GeneralLinearGroup.scalar (Fin 2) u * B ∧
      g * GeneralLinearGroup.map i A * g⁻¹ =
        GeneralLinearGroup.map i (GeneralLinearGroup.scalar (Fin 2) u * B) := by
  obtain ⟨v, hv⟩ := (proj_eq_iff _ _).mp h
  have hd : i A.val.det = (v : K) ^ 2 * i B.val.det := by
    have hh := congrArg (fun M : GL2 K => M.val.det) hv
    change (g * GeneralLinearGroup.map i A * g⁻¹).val.det =
      (GeneralLinearGroup.scalar (Fin 2) v * GeneralLinearGroup.map i B).val.det at hh
    rw [det_conj, det_scalar_mul, map_val, map_val] at hh
    exact (i.map_det A.val).trans (hh.trans (congrArg (fun x => (v : K) ^ 2 * x)
      (i.map_det B.val).symm))
  have hs : (v : K) ^ 2 = i (A.val.det / B.val.det) := by
    rw [map_div₀, eq_div_iff ((_root_.map_ne_zero i).mpr B.det_ne_zero)]
    exact hd.symm
  obtain ⟨u', hu'⟩ := root_descends i hq hk 0 (-(A.val.det / B.val.det)) (v : K)
    (by simpa [sub_eq_add_neg] using sub_eq_zero.mpr hs)
  have hun : u' ≠ 0 := fun he => v.ne_zero (by simpa [he] using hu'.symm)
  let u : Fˣ := Units.mk0 u' hun
  have hu : Units.map i u = v := Units.ext hu'
  let D := GeneralLinearGroup.scalar (Fin 2) u * B
  have hD : g * GeneralLinearGroup.map i A * g⁻¹ = GeneralLinearGroup.map i D := by
    simpa [D, GeneralLinearGroup.map_scalar, hu] using hv
  have ht' := congrArg (fun M : GL2 K => M.val.trace) hD
  simp only [Units.val_mul, trace_units_conj, map_val,
    ← AddMonoidHom.map_trace] at ht'
  have hd' : A.val.det = D.val.det := by
    apply i.injective
    change i A.val.det = i (GeneralLinearGroup.scalar (Fin 2) u * B).val.det
    rw [det_scalar_mul, map_mul, map_pow]
    exact hd.trans (by change _ = i u' ^ 2 * _; rw [hu'])
  have hnD : D.val ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rw [← proj_eq_one_iff, show D = GeneralLinearGroup.scalar (Fin 2) u * B from rfl,
      proj_scalar_mul, proj_eq_one_iff]
    exact hB
  obtain ⟨p, hp⟩ := conjugate_of_trace_det A D hA hnD (i.injective ht') hd'
  exact ⟨u, p, hp, hD⟩

private def linMat (A : Matrix (Fin 2) (Fin 2) F) (a b : F) :
    Matrix (Fin 2) (Fin 2) F := a • 1 + b • A

private theorem linMat_apply (A : Matrix (Fin 2) (Fin 2) F) (a b : F) (j k : Fin 2) :
    linMat A a b j k = (if j = k then a else 0) + b * A j k := by
  by_cases h : j = k <;> simp [linMat, h]

private theorem linMat_det (A : Matrix (Fin 2) (Fin 2) F) (a b : F) :
    (linMat A a b).det = a ^ 2 + a * b * A.trace + b ^ 2 * A.det := by
  simp [Matrix.det_fin_two, Matrix.trace_fin_two, linMat_apply]
  ring

private theorem linMat_injective (A : Matrix (Fin 2) (Fin 2) F)
    (hA : A ∉ Set.range (Matrix.scalar (Fin 2))) {a b c d : F}
    (h : linMat A a b = linMat A c d) : a = c ∧ b = d := by
  by_cases hbd : b = d
  · have eq := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) h
    exact ⟨by simpa [linMat_apply, hbd] using eq, hbd⟩
  exfalso
  apply hA
  have he : (b-d) • A = (c-a) • (1 : Matrix (Fin 2) (Fin 2) F) := by
    apply eq_of_sub_eq_zero
    calc
      _ = linMat A a b - linMat A c d := by
        unfold linMat
        module
      _ = 0 := sub_eq_zero.mpr h
  have hs := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => (b-d)⁻¹ • M) he
  simp only [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hbd), one_smul] at hs
  exact ⟨(b-d)⁻¹ * (c-a), by
    rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, ← hs]⟩

private theorem commute_linMat (A B : Matrix (Fin 2) (Fin 2) F) (a b : F)
    (h : Commute A B) : Commute (linMat A a b) B := by
  change (a • 1 + b • A) * B = B * (a • 1 + b • A)
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, h.eq]

private theorem commute_iff_linMat (A B : Matrix (Fin 2) (Fin 2) F)
    (hA : A ∉ Set.range (Matrix.scalar (Fin 2))) :
    Commute A B ↔ ∃ a b, B = linMat A a b := by
  refine ⟨?_, ?_⟩
  · intro h
    have eq (j k : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M j k) h.eq
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at eq
    have e00 := eq 0 0
    have e01 := eq 0 1
    have e10 := eq 1 0
    by_cases hc : A 1 0 = 0
    · by_cases hb : A 0 1 = 0
      · have hd : A 0 0 ≠ A 1 1 := fun hh => hA ⟨A 0 0, by
          ext j k
          fin_cases j <;> fin_cases k <;> simp [Matrix.scalar_apply, hb, hc, hh]⟩
        let b := (B 0 0 - B 1 1) / (A 0 0 - A 1 1)
        have hmul : b * (A 0 0 - A 1 1) = B 0 0 - B 1 1 :=
          div_mul_cancel₀ _ (sub_ne_zero.mpr hd)
        have h01 : B 0 1 = 0 := (mul_eq_zero.mp (show (A 0 0 - A 1 1) * B 0 1 = 0 by
          simp only [hb, zero_mul, mul_zero, add_zero, zero_add] at e01
          linear_combination e01)).resolve_left (sub_ne_zero.mpr hd)
        have h10 : B 1 0 = 0 := (mul_eq_zero.mp (show (A 0 0 - A 1 1) * B 1 0 = 0 by
          simp only [hc, zero_mul, mul_zero, add_zero, zero_add] at e10
          linear_combination -e10)).resolve_left (sub_ne_zero.mpr hd)
        refine ⟨B 0 0 - b * A 0 0, b, ?_⟩
        ext j k
        fin_cases j <;> fin_cases k <;> simp [linMat_apply, h01, h10, hb, hc]
        · linear_combination hmul
      · let b := B 0 1 / A 0 1
        have hmul : b * A 0 1 = B 0 1 := div_mul_cancel₀ _ hb
        have h10 : B 1 0 = 0 := (mul_eq_zero.mp (show A 0 1 * B 1 0 = 0 by
          simp only [hc, mul_zero, add_zero] at e00
          linear_combination e00)).resolve_left hb
        refine ⟨B 0 0 - b * A 0 0, b, ?_⟩
        ext j k
        fin_cases j <;> fin_cases k <;> simp [linMat_apply, h10, hc]
        · exact hmul.symm
        · apply mul_left_cancel₀ hb
          linear_combination (norm := ring_nf) e01 + (A 0 0 - A 1 1) * hmul
    · let b := B 1 0 / A 1 0
      have hmul : b * A 1 0 = B 1 0 := div_mul_cancel₀ _ hc
      refine ⟨B 0 0 - b * A 0 0, b, ?_⟩
      ext j k
      fin_cases j <;> fin_cases k <;> simp [linMat_apply]
      · apply mul_left_cancel₀ hc
        linear_combination (norm := ring_nf) -e00 - A 0 1 * hmul
      · exact hmul.symm
      · apply mul_left_cancel₀ hc
        linear_combination (norm := ring_nf) -e10 + (A 0 0 - A 1 1) * hmul
  · rintro ⟨a, b, rfl⟩
    exact (commute_linMat A A a b (Commute.refl A)).symm

private def matCentral (A : GL2 F) : Subgroup (PGL₂ F) :=
  (Subgroup.centralizer ({A} : Set (GL2 F))).map (proj F)

private theorem mem_matCentral (A : GL2 F) (x : PGL₂ F) :
    x ∈ matCentral A ↔ ∃ B : GL2 F, Commute A B ∧ proj F B = x := by
  simp [matCentral, Subgroup.mem_map, Subgroup.mem_centralizer_iff, Commute, SemiconjBy]

private theorem matCentral_le (A : GL2 F) :
    matCentral A ≤ Subgroup.centralizer ({proj F A} : Set (PGL₂ F)) := by
  intro x hx
  obtain ⟨B, hB, rfl⟩ := (mem_matCentral A x).mp hx
  rw [Subgroup.mem_centralizer_iff]
  simpa using (hB.map (proj F)).eq

private theorem scalar_mul_val (u : Fˣ) (B : GL2 F) :
    (GeneralLinearGroup.scalar (Fin 2) u * B).val = (u : F) • B.val := by
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
    Matrix.smul_eq_diagonal_mul]

private theorem linMat_smul (A : Matrix (Fin 2) (Fin 2) F) (u a b : F) :
    u • linMat A a b = linMat A (u * a) (u * b) := by
  simp [linMat, smul_add, mul_smul]

private def rootPred (A : GL2 F) (r : F) : Prop :=
  r ^ 2 - A.val.trace * r + A.val.det = 0

private theorem linMat_root (A : GL2 F) (r : F) :
    (linMat A.val (-r) 1).det = r ^ 2 - A.val.trace * r + A.val.det := by
  rw [linMat_det]
  ring

-- Each projective class has a scalar representative or a unique representative A - r I.
private theorem matCentral_card [Finite F] (A : GL2 F)
    (hA : A.val ∉ Set.range (Matrix.scalar (Fin 2))) :
    Nat.card (matCentral A) = Nat.card F - Nat.card {r // rootPred A r} + 1 := by
  classical
  let mk : {r // ¬ rootPred A r} → GL2 F := fun r =>
    GeneralLinearGroup.mkOfDetNeZero (linMat A.val (-r.val) 1) (by
      simpa only [linMat_root, rootPred] using r.property)
  have hmk (r : {r // ¬ rootPred A r}) : (mk r).val = linMat A.val (-r.val) 1 := rfl
  let f : Option {r // ¬ rootPred A r} → matCentral A := fun r =>
    r.elim 1 (fun x => ⟨proj F (mk x), (mem_matCentral A _).mpr ⟨mk x, by
      apply Units.ext
      change A.val * (mk x).val = (mk x).val * A.val
      rw [hmk]
      exact ((commute_iff_linMat A.val _ hA).mpr ⟨_, _, rfl⟩).eq, rfl⟩⟩)
  have hn (r : {r // ¬ rootPred A r}) : proj F (mk r) ≠ 1 := by
    rw [Ne, proj_eq_one_iff]
    rintro ⟨a, ha⟩
    have hl : Matrix.scalar (Fin 2) a = linMat A.val a 0 := by
      simp [linMat, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
    rw [hmk, hl] at ha
    exact zero_ne_one ((linMat_injective A.val hA ha).2)
  have hf : Function.Bijective f := by
    constructor
    · intro r s hrs
      have hv := congrArg Subtype.val hrs
      cases r with
      | none =>
        cases s with
        | none => rfl
        | some s => exact (hn s hv.symm).elim
      | some r =>
        cases s with
        | none => exact (hn r hv).elim
        | some s =>
          change proj F (mk r) = proj F (mk s) at hv
          obtain ⟨u, hu⟩ := (proj_eq_iff _ _).mp hv
          have he := congrArg Units.val hu
          rw [scalar_mul_val, hmk, hmk, linMat_smul, mul_one] at he
          obtain ⟨he, hu⟩ := linMat_injective A.val hA he
          have hrs : r.val = s.val := by simpa [← hu] using he
          exact congrArg some (Subtype.ext hrs)
    · rintro ⟨x, hx⟩
      obtain ⟨B, hB, rfl⟩ := (mem_matCentral A x).mp hx
      have hB' : Commute A.val B.val := hB.map (Units.coeHom _)
      obtain ⟨a, b, hab⟩ := (commute_iff_linMat _ _ hA).mp hB'
      by_cases hb : b = 0
      · refine ⟨none, Subtype.ext ?_⟩
        change 1 = proj F B
        rw [eq_comm, proj_eq_one_iff]
        refine ⟨a, ?_⟩
        simp [hab, hb, linMat, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
      · let u : Fˣ := Units.mk0 b hb
        let C := GeneralLinearGroup.scalar (Fin 2) u⁻¹ * B
        have hc : C.val = linMat A.val (a / b) 1 := by
          rw [scalar_mul_val, hab, linMat_smul]
          change linMat A.val (b⁻¹ * a) (b⁻¹ * b) = _
          rw [inv_mul_cancel₀ hb, div_eq_mul_inv, mul_comm b⁻¹ a]
        let r := -(a / b)
        have hr : ¬ rootPred A r := by
          intro he
          apply C.det_ne_zero
          rw [hc, ← neg_neg (a / b), linMat_root]
          exact he
        refine ⟨some ⟨r, hr⟩, Subtype.ext ?_⟩
        change proj F (mk ⟨r, hr⟩) = proj F B
        have hC : mk ⟨r, hr⟩ = C := by
          apply Units.ext
          rw [hmk, hc]
          simp [r]
        rw [hC, proj_scalar_mul]
  letI := Fintype.ofFinite F
  letI := Fintype.ofFinite {r // rootPred A r}
  letI := Fintype.ofFinite {r // ¬ rootPred A r}
  rw [← Nat.card_congr (Equiv.ofBijective f hf)]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_option] using
    congrArg (· + 1) (Fintype.card_subtype_compl (rootPred A))

private theorem root_count_le (A : GL2 F) :
    Nat.card {r // rootPred A r} ≤ 2 := by
  let p : F[X] := C 1 * X ^ 2 + C (-A.val.trace) * X + C A.val.det
  have hp : p.natDegree = 2 := Polynomial.natDegree_quadratic one_ne_zero
  have hpred : {r | rootPred A r} = p.rootSet F := by
    ext r
    have hp0 : p ≠ 0 := by intro he; simp [he] at hp
    rw [Polynomial.mem_rootSet_of_ne hp0]
    simp [p, rootPred, Polynomial.aeval_def, sub_eq_add_neg, neg_mul]
  change Set.ncard {r | rootPred A r} ≤ 2
  rw [hpred, ← hp]
  exact p.ncard_rootSet_le F

private theorem root_count_map [Finite F] [Finite K] (i : F →+* K)
    (hq : 1 < Nat.card F) (hk : Nat.card K = Nat.card F ^ 3) (A : GL2 F) :
    Nat.card {r // rootPred (GeneralLinearGroup.map i A) r} =
      Nat.card {r // rootPred A r} := by
  have hr (r : K) : rootPred (GeneralLinearGroup.map i A) r ↔
      r ^ 2 - i A.val.trace * r + i A.val.det = 0 := by
    rw [rootPred, map_val, ← AddMonoidHom.map_trace]
    have hd : (A.val.map i).det = i A.val.det := (i.map_det A.val).symm
    rw [hd]
  have hi (r : F) : rootPred (GeneralLinearGroup.map i A) (i r) ↔ rootPred A r := by
    rw [hr, rootPred, ← map_pow, ← map_mul, ← map_sub, ← map_add, map_eq_zero_iff i i.injective]
  let f : {r // rootPred A r} → {r // rootPred (GeneralLinearGroup.map i A) r} :=
    fun r => ⟨i r.val, (hi _).mpr r.property⟩
  apply (Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
  · intro x y h
    exact Subtype.ext (i.injective (congrArg Subtype.val h))
  · intro x
    obtain ⟨r, hr⟩ := root_descends i hq hk _ _ _ ((hr _).mp x.property)
    refine ⟨⟨r, (hi _).mp ?_⟩, Subtype.ext hr⟩
    rw [hr]
    exact x.property

private abbrev projMap (i : F →+* K) : PGL₂ F →* PGL₂ K :=
  QuotientGroup.map (Subgroup.center (GL2 F)) (Subgroup.center (GL2 K))
    (GeneralLinearGroup.map i) (GeneralLinearGroup.map_center_le i)

private theorem range_projMap (i : F →+* K) :
    (projMap i).range = subfieldPGL₂ i := by
  ext x
  change (∃ a : PGL₂ F, projMap i a = x) ↔
    ∃ A : GL2 F, proj K (GeneralLinearGroup.map i A) = x
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨A, rfl⟩ := (QuotientGroup.mk'_surjective _) a
    exact ⟨A, ha⟩
  · rintro ⟨A, hA⟩
    exact ⟨proj F A, hA⟩

private theorem proj_sq_of_trace_zero (A : GL2 F) (h : A.val.trace = 0) :
    (proj F A) ^ 2 = 1 := by
  rw [← map_pow, proj_eq_one_iff]
  refine ⟨-A.val.det, ?_⟩
  have he := Matrix.aeval_self_charpoly A.val
  rw [Matrix.charpoly_fin_two] at he
  simp [h, Algebra.algebraMap_eq_smul_one, Matrix.scalar_apply,
    ← Matrix.smul_one_eq_diagonal] at he ⊢
  exact (eq_neg_of_add_eq_zero_left he).symm

private theorem commute_of_proj_commute (A B : GL2 F)
    (h : A.val.trace ≠ 0 ∨ (2 : F) = 0)
    (hc : Commute (proj F A) (proj F B)) : Commute A B := by
  have hq : proj F (B * A * B⁻¹) = proj F A := by
    rw [map_mul, map_mul, map_inv, ← hc.eq, mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨u, hu⟩ := (proj_eq_iff _ _).mp hq
  have h1 : (u : F) = 1 := by
    rcases h with ht | ht
    · have he := congrArg (fun M : GL2 F => M.val.trace) hu
      change (B * A * B⁻¹).val.trace =
        (GeneralLinearGroup.scalar (Fin 2) u * A).val.trace at he
      rw [trace_scalar_mul, Units.val_mul, Units.val_mul, trace_units_conj] at he
      exact mul_right_cancel₀ ht (he.symm.trans (one_mul _).symm)
    · have he := congrArg (fun M : GL2 F => M.val.det) hu
      change (B * A * B⁻¹).val.det =
        (GeneralLinearGroup.scalar (Fin 2) u * A).val.det at he
      rw [det_conj, det_scalar_mul] at he
      have hsq : (u : F) ^ 2 = 1 :=
        mul_right_cancel₀ A.det_ne_zero (he.symm.trans (one_mul _).symm)
      have hz : ((u : F) - 1) ^ 2 = 0 := by
        calc
          _ = (u : F) ^ 2 - 2 * (u : F) + 1 := by ring
          _ = 0 := by rw [hsq, ht, zero_mul, sub_zero, one_add_one_eq_two, ht]
      exact sub_eq_zero.mp ((pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hz)
  have hunit : u = 1 := Units.ext h1
  rw [hunit, map_one, one_mul] at hu
  exact (mul_inv_eq_iff_eq_mul.mp hu).symm

private theorem matCentral_all (A : GL2 F) (h : A.val.trace ≠ 0 ∨ (2 : F) = 0) :
    matCentral A = Subgroup.centralizer ({proj F A} : Set (PGL₂ F)) := by
  apply le_antisymm (matCentral_le A)
  intro x hx
  obtain ⟨B, rfl⟩ := (QuotientGroup.mk'_surjective _) x
  refine (mem_matCentral A _).mpr ⟨B, commute_of_proj_commute A B h ?_, rfl⟩
  exact (Subgroup.mem_centralizer_iff.mp hx _ (Set.mem_singleton _))

private theorem matCentral_comm (A : GL2 F)
    (h : A.val ∉ Set.range (Matrix.scalar (Fin 2))) {x y : PGL₂ F}
    (hx : x ∈ matCentral A) (hy : y ∈ matCentral A) : Commute x y := by
  obtain ⟨X, hX, rfl⟩ := (mem_matCentral A _).mp hx
  obtain ⟨Y, hY, rfl⟩ := (mem_matCentral A _).mp hy
  apply Commute.map _ (proj F)
  apply Units.ext
  obtain ⟨a, b, he⟩ := (commute_iff_linMat _ _ h).mp (hX.map (Units.coeHom _))
  change X.val * Y.val = Y.val * X.val
  change X.val = linMat A.val a b at he
  rw [he]
  exact (commute_linMat _ _ _ _ (hY.map (Units.coeHom _))).eq

private theorem type_data [Finite F] {S : Type*} [Group S] [Finite S]
    (hq : 3 < Nat.card F) (ht : intersectionType F S) :
    (Nat.card S = Nat.card F - 1 ∨ Nat.card S = Nat.card F ∨
     Nat.card S = Nat.card F + 1) ∧
    (∀ a b : S, Commute a b) ∧
    ∃ a : S, a ≠ 1 ∧ (a ^ 2 ≠ 1 ∨ (2 : F) = 0) := by
  have cyclic (hc : IsCyclic S) (hm : 2 < Nat.card S) :
      (∀ a b : S, Commute a b) ∧ ∃ a : S, a ≠ 1 ∧ (a ^ 2 ≠ 1 ∨ (2 : F) = 0) := by
    letI := hc
    refine ⟨fun a b => mul_comm' a b, ?_⟩
    obtain ⟨a, ha⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hc
    have ho := orderOf_eq_card_of_zpowers_eq_top ha
    have hn : a ^ 2 ≠ 1 := fun he => by
      have := orderOf_le_of_pow_eq_one (by decide : 0 < (2 : ℕ)) he
      omega
    exact ⟨a, fun he => hn (by simp [he]), Or.inl hn⟩
  rcases ht with ⟨hc, hm⟩ | ⟨hc, hm⟩ | e
  · exact ⟨Or.inl hm, cyclic hc (by omega)⟩
  · exact ⟨Or.inr (Or.inr hm), cyclic hc (by omega)⟩
  obtain ⟨e⟩ := e
  refine ⟨Or.inr (Or.inl (Nat.card_congr e.toEquiv)), ?_, ?_⟩
  · intro a b
    apply e.injective
    rw [map_mul, map_mul, mul_comm]
  let a := e.symm (Multiplicative.ofAdd (1 : F))
  have ha : e a = Multiplicative.ofAdd (1 : F) := e.apply_symm_apply _
  refine ⟨a, ?_, ?_⟩
  · intro he
    rw [he, map_one] at ha
    exact one_ne_zero (congrArg Multiplicative.toAdd ha.symm)
  · by_cases hz : (2 : F) = 0
    · exact Or.inr hz
    · refine Or.inl (fun he => hz ?_)
      have hp : (Multiplicative.ofAdd (1 : F)) ^ (2 : ℕ) = (1 : Multiplicative F) := by
        calc
          _ = e a ^ (2 : ℕ) := by rw [ha]
          _ = e (a ^ (2 : ℕ)) := (map_pow e a 2).symm
          _ = 1 := (congrArg (fun x : S => e x) he).trans (map_one e)
      rw [pow_two] at hp
      have hp' : (1 : F) + 1 = 0 := congrArg Multiplicative.toAdd hp
      exact one_add_one_eq_two.symm.trans hp'

private theorem relIndex_of_factor {G : Type*} [Group G] (C N H : Subgroup G)
    (hCN : C ≤ N)
    (hf : ∀ n ∈ N, ∃ c ∈ C, ∃ h ∈ H, n = c * h) :
    H.relIndex N = H.relIndex C := by
  let f := Subgroup.quotientSubgroupOfEmbeddingOfLE H hCN
  symm
  apply Nat.card_congr (Equiv.ofBijective f ⟨f.injective, ?_⟩)
  intro q
  induction q using QuotientGroup.induction_on with | _ n =>
  obtain ⟨c, hc, h, hh, he⟩ := hf n.val n.property
  refine ⟨QuotientGroup.mk (⟨c, hc⟩ : C), ?_⟩
  change (QuotientGroup.mk (⟨c, hCN hc⟩ : N) : N ⧸ H.subgroupOf N) =
    QuotientGroup.mk n
  apply QuotientGroup.eq.mpr
  change c⁻¹ * n.val ∈ H
  simpa [he] using hh

private theorem relIndex_eq_div {G : Type*} [Group G] [Finite G] (A B : Subgroup G) :
    A.relIndex B = Nat.card B / Nat.card (A.subgroupOf B) := by
  have h := (A.subgroupOf B).index_mul_card
  rw [← h, Nat.mul_div_cancel _ Nat.card_pos]
  rfl

private theorem pgl_card [Finite F] (hq : 1 < Nat.card F) :
    Nat.card (PGL₂ F) = Nat.card F * (Nat.card F ^ 2 - 1) := by
  classical
  letI := Fintype.ofFinite F
  let q := Nat.card F
  have hcen : Nat.card (Subgroup.center (GL2 F)) = q - 1 := by
    rw [GeneralLinearGroup.center_eq_range_scalar, ← Nat.card_units]
    apply (Nat.card_congr (MonoidHom.ofInjective (f := GeneralLinearGroup.scalar (Fin 2)) ?_).toEquiv).symm
    intro u v he
    apply Units.ext
    exact Matrix.scalar_inj.mp (congrArg Units.val he)
  have hgl : Nat.card (GL2 F) = (q ^ 2 - 1) * (q ^ 2 - q) := by
    rw [Matrix.card_GL_field, Fin.prod_univ_two]
    simp [q, Nat.card_eq_fintype_card]
  have he := (Subgroup.center (GL2 F)).index_mul_card
  change Nat.card (PGL₂ F) * Nat.card (Subgroup.center (GL2 F)) = _ at he
  rw [hcen, hgl] at he
  have hsub : q ^ 2 - q = q * (q - 1) := by rw [Nat.mul_sub, mul_one, pow_two]
  apply Nat.eq_of_mul_eq_mul_right (show 0 < q - 1 by omega)
  rw [he, hsub]
  ring

end OMA.PGLWork

open OMA.PGLWork OMA.S_mo_392979 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_392979.main := by
  intro F K _ _ _ _ i hq hk
  let j := projMap i
  intro H L hLH ht
  let N := Subgroup.normalizer (L : Set (PGL₂ K))
  change Nat.card N / Nat.card (N.subgroupOf H) - 1 = L.relIndex H
  have hj : Function.Injective j := proj_map_injective i
  have hH : j.range = H := range_projMap i
  have hHcard : Nat.card H = Nat.card F ^ 3 - Nat.card F := by
    rw [← hH, ← Nat.card_congr (MonoidHom.ofInjective hj).toEquiv,
      pgl_card (by omega : 1 < Nat.card F), Nat.mul_sub, mul_one, ← pow_succ']
  obtain ⟨hsize, hcomm, a, ha, ha2⟩ := type_data hq ht
  obtain ⟨A, hA⟩ : ∃ A : GL2 F, proj K (GeneralLinearGroup.map i A) = a.val :=
    hLH a.property
  let AK := GeneralLinearGroup.map i A
  let aF := proj F A
  let aK := proj K AK
  have haK : aK = a.val := hA
  have haF : j aF = aK := rfl
  have hnK : aK ≠ 1 := by
    intro he
    apply ha
    exact Subtype.ext (haK.symm.trans he)
  have hnF : aF ≠ 1 := by
    intro he
    apply hnK
    rw [← haF, he, map_one]
  have hAK : AK.val ∉ Set.range (Matrix.scalar (Fin 2)) :=
    fun he => hnK ((proj_eq_one_iff AK).mpr he)
  have hnA : A.val ∉ Set.range (Matrix.scalar (Fin 2)) :=
    fun he => hnF ((proj_eq_one_iff A).mpr he)
  have hgF : A.val.trace ≠ 0 ∨ (2 : F) = 0 := by
    rcases ha2 with ha2 | ha2
    · left
      intro hz
      apply ha2
      apply Subtype.ext
      change a.val ^ 2 = 1
      rw [← haK, ← haF, ← map_pow, proj_sq_of_trace_zero A hz, map_one]
    · exact Or.inr ha2
  have hgK : AK.val.trace ≠ 0 ∨ (2 : K) = 0 := by
    rcases hgF with h | h
    · left
      change (GeneralLinearGroup.map i A).val.trace ≠ 0
      rw [map_val, ← AddMonoidHom.map_trace]
      exact (_root_.map_ne_zero i).mpr h
    · right
      simpa only [map_ofNat, map_zero] using congrArg i h
  let C := matCentral AK
  let C₀ := matCentral A
  have hC : C = Subgroup.centralizer ({aK} : Set (PGL₂ K)) := matCentral_all AK hgK
  have hC₀ : C₀ = Subgroup.centralizer ({aF} : Set (PGL₂ F)) := matCentral_all A hgF
  have hLC : L ≤ C := by
    intro x hx
    rw [hC, Subgroup.mem_centralizer_iff]
    intro y hy
    have he : y = aK := hy
    rw [he, haK]
    exact congrArg Subtype.val (hcomm a ⟨x, hx⟩).eq
  have hCH : C ⊓ H = C₀.map j := by
    ext x
    have hiff (z : PGL₂ F) : j z ∈ C ↔ z ∈ C₀ := by
      rw [hC, hC₀, Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
      simp only [Set.mem_singleton_iff, forall_eq, ← haF, ← map_mul, hj.eq_iff]
    constructor
    · rintro ⟨hxC, hxH⟩
      obtain ⟨z, rfl⟩ : x ∈ j.range := by rwa [hH]
      exact Subgroup.mem_map.mpr ⟨z, (hiff z).mp hxC, rfl⟩
    · intro hx
      obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.mp hx
      refine ⟨(hiff z).mpr hz, ?_⟩
      rw [← hH]
      exact ⟨z, rfl⟩
  have hCHcard : Nat.card (C ⊓ H : Subgroup (PGL₂ K)) = Nat.card C₀ := by
    rw [hCH, Nat.card_congr (Subgroup.equivMapOfInjective C₀ j hj).toEquiv]
  let r := Nat.card {x // rootPred A x}
  have hr : r ≤ 2 := root_count_le A
  have hrq : r ≤ Nat.card F := by omega
  have hcardC₀ : Nat.card C₀ = Nat.card F - r + 1 := matCentral_card A hnA
  have hcardC : Nat.card C = Nat.card F ^ 3 - r + 1 := by
    rw [matCentral_card AK hAK, root_count_map i (by omega) hk A, hk]
  have hle : L ≤ C ⊓ H := le_inf hLC hLH
  have hLcard : Nat.card L = Nat.card C₀ := by
    have hd := Subgroup.card_dvd_of_le hle
    rw [hCHcard] at hd
    have hm : Nat.card C₀ < 2 * Nat.card L := by
      rw [hcardC₀]
      rcases hsize with hm | hm | hm <;> omega
    have hpos : 0 < Nat.card C₀ := Nat.card_pos
    obtain ⟨k, hk'⟩ := hd
    have hk1 : k = 1 := by
      by_contra hn
      have hn0 : k ≠ 0 := by intro he; simp [he] at hk'; omega
      have hk2 : 2 ≤ k := by omega
      have hb := Nat.mul_le_mul_left (Nat.card L) hk2
      omega
    simpa [hk1] using hk'.symm
  -- The three intersection types are large enough to fill the subfield centralizer.
  have hLCeq : L = C ⊓ H :=
    Subgroup.eq_of_le_of_card_ge hle (by rw [hCHcard, hLcard])
  have hCN : C ≤ N := by
    apply le_trans ?_ (Subgroup.centralizer_le_normalizer _)
    intro x hx
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    exact (matCentral_comm AK hAK (hLC hy) hx).eq
  -- Descend the action of each normalizer element on the chosen matrix.
  have hf : ∀ n ∈ N, ∃ h ∈ H, ∃ c ∈ C, n = h * c := by
    intro n hn
    obtain ⟨g, rfl⟩ := (QuotientGroup.mk'_surjective _) n
    have hx : proj K g * aK * (proj K g)⁻¹ ∈ L := by
      apply (Subgroup.mem_normalizer_iff.mp hn aK).mp
      exact haK ▸ a.property
    obtain ⟨B, hB⟩ : ∃ B : GL2 F, proj K (GeneralLinearGroup.map i B) =
        proj K g * aK * (proj K g)⁻¹ := hLH hx
    have hnB : B.val ∉ Set.range (Matrix.scalar (Fin 2)) := by
      intro he
      have he' : proj F B = 1 := (proj_eq_one_iff B).mpr he
      have hmap : j (proj F B) = proj K (GeneralLinearGroup.map i B) := rfl
      rw [he', map_one, hB] at hmap
      apply hnK
      calc
        aK = (proj K g)⁻¹ * (proj K g * aK * (proj K g)⁻¹) * proj K g := by group
        _ = 1 := by rw [← hmap]; simp
    have hb : proj K (g * AK * g⁻¹) = proj K (GeneralLinearGroup.map i B) := by
      rw [hB]
      simp only [map_mul, map_inv, aK]
    obtain ⟨u, p, hp, hg⟩ := conjugacy_descends i (by omega) hk A B g hnA hnB hb
    let PK := GeneralLinearGroup.map i p
    let d := PK⁻¹ * g
    have hPK : PK * AK * PK⁻¹ =
        GeneralLinearGroup.map i (GeneralLinearGroup.scalar (Fin 2) u * B) := by
      simpa only [map_mul, map_inv] using congrArg (GeneralLinearGroup.map i) hp
    have hd : Commute AK d := by
      have he : g * AK * g⁻¹ = PK * AK * PK⁻¹ := hg.trans hPK.symm
      have he' := congrArg (fun z : GL2 K => PK⁻¹ * z * g) he
      change AK * d = d * AK
      simpa [d, mul_assoc] using he'.symm
    refine ⟨proj K PK, ⟨p, rfl⟩, proj K d, (mem_matCentral AK _).mpr ⟨d, hd, rfl⟩, ?_⟩
    rw [← map_mul, show PK * d = g by simp [d]]
  have hidx : H.relIndex N = H.relIndex C := by
    apply relIndex_of_factor C N H hCN
    intro n hn
    obtain ⟨h, hh, c, hc, he⟩ := hf n⁻¹ (N.inv_mem hn)
    exact ⟨_, C.inv_mem hc, _, H.inv_mem hh, by
      simpa using congrArg (fun x : PGL₂ K => x⁻¹) he⟩
  have hsub (U V : Subgroup (PGL₂ K)) :
      Nat.card (U.subgroupOf V) = Nat.card (U ⊓ V : Subgroup (PGL₂ K)) := by
    have he : U.subgroupOf V = (U ⊓ V).subgroupOf V := by
      ext x
      exact ⟨fun hx => ⟨hx, x.property⟩, fun hx => hx.1⟩
    rw [he]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv
  have hswap : Nat.card (N.subgroupOf H) = Nat.card (H.subgroupOf N) := by
    rw [hsub, hsub, inf_comm]
  have hden : Nat.card (H.subgroupOf C) = Nat.card L := by
    rw [hsub, inf_comm, ← hLCeq]
  have hprod : L.relIndex H * Nat.card L = Nat.card H := by
    have h := (L.subgroupOf H).index_mul_card
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hLH).toEquiv] at h
    exact h
  rw [hswap, ← relIndex_eq_div, hidx, relIndex_eq_div, hden]
  have hkq : Nat.card F ≤ Nat.card F ^ 3 := by
    simpa using (Nat.pow_le_pow_right (show 0 < Nat.card F by omega) (show 1 ≤ 3 by decide))
  -- The centralizer count differs over the two fields by the order of H.
  have hnum : Nat.card C = (L.relIndex H + 1) * Nat.card L := by
    rw [hcardC, Nat.add_mul, one_mul, hprod, hHcard, hLcard, hcardC₀]
    omega
  rw [hnum, Nat.mul_div_cancel _ Nat.card_pos, Nat.add_sub_cancel]
