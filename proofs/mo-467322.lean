import OMAStatements.S_mo_467322

namespace OMA.Disp

open Polynomial

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

lemma padic_sq_ne (q : ℚ_[3]) : q ^ 2 ≠ -1 := by
  intro h
  have hn : ‖q‖ = 1 := by
    have : ‖q‖ ^ 2 = 1 := by rw [← norm_pow, h, norm_neg, norm_one]
    nlinarith [norm_nonneg q]
  let z : ℤ_[3] := ⟨q, hn.le⟩
  have hz : z ^ 2 = -1 := by
    apply Subtype.ext
    show ((z ^ 2 : ℤ_[3]) : ℚ_[3]) = ((-1 : ℤ_[3]) : ℚ_[3])
    push_cast; exact h
  have := congrArg (PadicInt.toZMod (p := 3)) hz
  simp at this
  generalize PadicInt.toZMod z = t at this
  revert t; decide


noncomputable abbrev fpol : ℚ_[3][X] := X ^ 2 + 1

lemma fpol_monic : fpol.Monic := by
  unfold fpol; monicity!

lemma fpol_natDegree : fpol.natDegree = 2 := by
  unfold fpol; compute_degree!

lemma fpol_irr : Irreducible fpol := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [fpol_natDegree]; decide
  · intro x hx
    apply padic_sq_ne x
    simp [fpol] at hx
    linear_combination hx

instance fpol_fact : Fact (Irreducible fpol) := ⟨fpol_irr⟩

abbrev LL0 := AdjoinRoot fpol

instance : Module.Finite ℚ_[3] LL0 := fpol_monic.finite_adjoinRoot

noncomputable abbrev ι0 : LL0 := AdjoinRoot.root fpol

lemma ι0_sq : ι0 ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root fpol
  simp [fpol] at h
  linear_combination h

noncomputable abbrev emb0 (a : ℚ_[3]) : LL0 := algebraMap ℚ_[3] LL0 a

lemma LL0_repr (x : LL0) : ∃ a b : ℚ_[3], x = emb0 a + emb0 b * ι0 := by
  induction x using AdjoinRoot.induction_on with
  | ih g =>
    have hd : degree (g %ₘ fpol) ≤ 1 := by
      have := Polynomial.degree_modByMonic_lt g fpol_monic
      rw [Polynomial.degree_eq_natDegree fpol_monic.ne_zero, fpol_natDegree] at this
      have h2 : ((2 : ℕ) : WithBot ℕ) = 1 + 1 := rfl
      rw [h2] at this
      exact Order.le_of_lt_succ this
    refine ⟨(g %ₘ fpol).coeff 0, (g %ₘ fpol).coeff 1, ?_⟩
    have e1 : AdjoinRoot.mk fpol g = AdjoinRoot.mk fpol (g %ₘ fpol) := by
      conv_lhs => rw [← Polynomial.modByMonic_add_div g fpol]
      simp [AdjoinRoot.mk_self]
    rw [e1, Polynomial.eq_X_add_C_of_degree_le_one hd]
    simp [emb0, AdjoinRoot.algebraMap_eq]
    ring

noncomputable def σ0 : LL0 →ₐ[ℚ_[3]] LL0 :=
  AdjoinRoot.liftAlgHom fpol (Algebra.ofId ℚ_[3] LL0) (-ι0) (by
    simp [fpol, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    have := ι0_sq; linear_combination this)

lemma σ0_ι : σ0 ι0 = -ι0 := by
  simp [σ0, ι0, AdjoinRoot.liftAlgHom_root]




universe u

abbrev LL : Type u := ULift.{u} LL0

noncomputable abbrev eL : LL ≃ₐ[ℚ_[3]] LL0 := ULift.algEquiv

instance : Module.Finite ℚ_[3] LL := Module.Finite.equiv eL.symm.toLinearEquiv

noncomputable abbrev ι : LL := ULift.up ι0

lemma eL_ι : eL ι = ι0 := rfl

lemma ι_sq : ι ^ 2 = -1 := by
  apply eL.injective
  rw [map_pow, map_neg, map_one, eL_ι, ι0_sq]

noncomputable abbrev emb (a : ℚ_[3]) : LL := algebraMap ℚ_[3] LL a

lemma LL_repr (x : LL) : ∃ a b : ℚ_[3], x = emb a + emb b * ι := by
  obtain ⟨a, b, h⟩ := LL0_repr (eL x)
  refine ⟨a, b, ?_⟩
  apply eL.injective
  rw [h, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes, eL_ι]

noncomputable def σ : LL.{u} →ₐ[ℚ_[3]] LL.{u} :=
  ((eL.{u}.symm : LL0 →ₐ[ℚ_[3]] LL.{u}).comp σ0).comp (eL.{u} : LL.{u} →ₐ[ℚ_[3]] LL0)

lemma σ_ι : σ.{u} ι = -ι := by
  apply eL.{u}.injective
  show eL.{u} (eL.{u}.symm (σ0 (eL.{u} ι.{u}))) = eL.{u} (-ι.{u})
  rw [AlgEquiv.apply_symm_apply, eL_ι, σ0_ι, map_neg, eL_ι]

lemma σ_emb (a : ℚ_[3]) : σ (emb a) = emb a := σ.commutes a

lemma emb_inj {a b : ℚ_[3]} (h : emb a = emb b) : a = b :=
  (algebraMap ℚ_[3] LL).injective h

lemma LL_coord_unique {a b c d : ℚ_[3]} (h : emb a + emb b * ι = emb c + emb d * ι) :
    a = c ∧ b = d := by
  by_cases hbd : b = d
  · subst hbd
    refine ⟨emb_inj (by linear_combination h), rfl⟩
  · exfalso
    have hne : emb (b - d) ≠ 0 := by
      intro h0; apply hbd; have := emb_inj (h0.trans (map_zero _).symm); linear_combination this
    have hι : ι = emb ((c - a) / (b - d)) := by
      unfold emb at *
      rw [map_div₀]
      field_simp
      simp only [map_sub] at *
      linear_combination h
    apply padic_sq_ne ((c - a) / (b - d))
    apply emb_inj
    unfold emb at *
    rw [map_pow, ← hι, ι_sq, map_neg, map_one]


lemma σ_repr (a b : ℚ_[3]) : σ (emb a + emb b * ι) = emb a - emb b * ι := by
  rw [map_add, map_mul, σ_emb, σ_emb, σ_ι]; ring

noncomputable abbrev AZ : Algebra ℤ_[3] LL :=
  ((algebraMap ℚ_[3] LL).comp PadicInt.Coe.ringHom).toAlgebra

lemma isInt_emb {q : ℚ_[3]} (h : @IsIntegral ℤ_[3] LL _ _ AZ (emb q)) : ‖q‖ ≤ 1 := by
  have h2 : IsIntegral ℤ_[3] q := by
    obtain ⟨p, hm, hp⟩ := h
    refine ⟨p, hm, ?_⟩
    apply emb_inj
    unfold emb
    rw [map_zero, ← hp, Polynomial.hom_eval₂]
    rfl
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := ℚ_[3])).1 h2
  rw [← hy]
  exact PadicInt.norm_le_one y

lemma two_norm : ‖(2 : ℚ_[3])‖ = 1 := by
  have h1 : ‖((2:ℤ) : ℤ_[3])‖ = 1 := by
    have := PadicInt.norm_le_one ((2:ℤ) : ℤ_[3])
    have h2 := (PadicInt.norm_int_lt_one_iff_dvd (p := 3) 2).not.2 (by decide)
    push Not at h2; linarith
  have : ((((2:ℤ) : ℤ_[3])) : ℚ_[3]) = 2 := by push_cast; rfl
  rw [← this]; exact h1

lemma e2a (a b : ℚ_[3]) : emb (2 * a) = (emb a + emb b * ι) + (emb a - emb b * ι) := by
  unfold emb; rw [map_mul, map_ofNat]; ring

lemma eab (a b : ℚ_[3]) : emb (a ^ 2 + b ^ 2) = (emb a + emb b * ι) * (emb a - emb b * ι) := by
  unfold emb; simp only [map_add, map_pow]
  linear_combination ((algebraMap ℚ_[3] LL b) ^ 2) * ι_sq

lemma R_repr (x : LL) (hx : @IsIntegral ℤ_[3] LL _ _ AZ x) :
    ∃ a b : ℚ_[3], ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ x = emb a + emb b * ι := by
  letI := AZ
  obtain ⟨a, b, rfl⟩ := LL_repr x
  have hσ : IsIntegral ℤ_[3] (σ (emb a + emb b * ι)) := by
    refine IsIntegral.map_of_comp_eq (RingHom.id _) σ.toRingHom ?_ hx
    refine RingHom.ext fun z => ?_
    show emb (z : ℚ_[3]) = σ (emb (z : ℚ_[3]))
    rw [σ_emb]
  rw [σ_repr] at hσ
  have hs : IsIntegral ℤ_[3] (emb (2 * a)) := by
    rw [e2a a b]; exact hx.add hσ
  have hp : IsIntegral ℤ_[3] (emb (a ^ 2 + b ^ 2)) := by
    rw [eab a b]; exact hx.mul hσ
  have h1 := isInt_emb hs
  have h2 := isInt_emb hp
  rw [norm_mul, two_norm, one_mul] at h1
  refine ⟨a, b, h1, ?_, rfl⟩
  have h3 : ‖b ^ 2‖ ≤ 1 := by
    let x1 : ℤ_[3] := ⟨a ^ 2 + b ^ 2, h2⟩
    let x2 : ℤ_[3] := ⟨a, h1⟩
    have e1 : (x1 : ℚ_[3]) = a ^ 2 + b ^ 2 := rfl
    have e2 : (x2 : ℚ_[3]) = a := rfl
    let u : ℤ_[3] := x1 - x2 ^ 2
    have : (u : ℚ_[3]) = b ^ 2 := by
      simp only [u, PadicInt.coe_sub, PadicInt.coe_pow, e1, e2]; ring
    rw [← this]; exact PadicInt.norm_le_one u
  rw [norm_pow] at h3
  nlinarith [norm_nonneg b]


lemma Z3_dvd_iff (x : ℤ_[3]) : (3 : ℤ_[3]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton]
  norm_num

lemma Z3_unit_iff (x : ℤ_[3]) : IsUnit x ↔ ¬ (3 : ℤ_[3]) ∣ x := by
  have := PadicInt.norm_lt_one_iff_dvd (p := 3) x
  have h2 := PadicInt.not_isUnit_iff (p := 3) (z := x)
  have e : ((3 : ℕ) : ℤ_[3]) = 3 := by norm_num
  rw [e] at this
  tauto

lemma Z3_sumsq_unit (a b : ℤ_[3]) (h : ¬ ((3 : ℤ_[3]) ∣ a ∧ (3 : ℤ_[3]) ∣ b)) :
    IsUnit (a ^ 2 + b ^ 2) := by
  rw [Z3_unit_iff]
  intro h3
  apply h
  rw [Z3_dvd_iff] at h3 ⊢
  rw [Z3_dvd_iff]
  simp only [map_add, map_pow] at h3
  generalize PadicInt.toZMod a = u at *
  generalize PadicInt.toZMod b = v at *
  revert u v; decide

lemma Z3_dvd_pow_all (x : ℤ_[3]) (h : ∀ n : ℕ, (3 : ℤ_[3]) ^ n ∣ x) : x = 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ¬ (3 : ℤ_[3]) ^ n ∣ x := by
    refine ⟨x.valuation + 1, ?_⟩
    intro hd
    have e : ((3 : ℕ) : ℤ_[3]) = 3 := by norm_num
    have := (PadicInt.mem_span_pow_iff_le_valuation (p := 3) x hx (x.valuation + 1)).1
      (by rw [Ideal.mem_span_singleton, e]; exact hd)
    omega
  exact hn (h n)


abbrev RR := ↥(OMA.S_mo_467322.ringOfIntegers 3 LL)

lemma mem_RR (x : LL) : x ∈ OMA.S_mo_467322.ringOfIntegers 3 LL ↔
    @IsIntegral ℤ_[3] LL _ _ AZ x := Iff.rfl

noncomputable def zh : ℤ_[3] →+* RR :=
  RingHom.codRestrict ((algebraMap ℚ_[3] LL).comp PadicInt.Coe.ringHom) _ (fun a => by
    rw [mem_RR]
    letI := AZ
    exact isIntegral_algebraMap)

lemma zh_val (a : ℤ_[3]) : ((zh a : RR) : LL) = emb (a : ℚ_[3]) := rfl

noncomputable def ιR : RR := ⟨ι, by
  rw [mem_RR]
  letI := AZ
  refine ⟨X ^ 2 + 1, by monicity!, ?_⟩
  simp [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have := ι_sq; linear_combination this⟩

lemma ιR_val : ((ιR : RR) : LL) = ι := rfl

lemma ιR_sq : ιR ^ 2 = -1 := by
  apply Subtype.ext
  show ι ^ 2 = ((-1 : RR) : LL)
  rw [ι_sq]; simp

lemma RR_repr (r : RR) : ∃ a b : ℤ_[3], r = zh a + zh b * ιR := by
  obtain ⟨a, b, ha, hb, h⟩ := R_repr r.1 ((mem_RR _).1 r.2)
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_⟩
  apply Subtype.ext
  simp only [Subring.coe_add, Subring.coe_mul, zh_val, ιR_val]
  exact h

lemma RR_coord {a b c d : ℤ_[3]} (h : zh a + zh b * ιR = zh c + zh d * ιR) :
    a = c ∧ b = d := by
  have h' := congrArg Subtype.val h
  simp only [Subring.coe_add, Subring.coe_mul, zh_val, ιR_val] at h'
  obtain ⟨h1, h2⟩ := LL_coord_unique h'
  exact ⟨Subtype.ext h1, Subtype.ext h2⟩

lemma RR_dvd3 (a b : ℤ_[3]) (n : ℕ) :
    (3 : RR) ^ n ∣ zh a + zh b * ιR ↔ (3 : ℤ_[3]) ^ n ∣ a ∧ (3 : ℤ_[3]) ^ n ∣ b := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨c, d, rfl⟩ := RR_repr r
    have : zh a + zh b * ιR = zh (3 ^ n * c) + zh (3 ^ n * d) * ιR := by
      rw [hr]; simp only [map_mul, map_pow, map_ofNat]; ring
    obtain ⟨h1, h2⟩ := RR_coord this
    exact ⟨⟨c, h1⟩, ⟨d, h2⟩⟩
  · rintro ⟨⟨c, rfl⟩, ⟨d, rfl⟩⟩
    exact ⟨zh c + zh d * ιR, by simp only [map_mul, map_pow, map_ofNat]; ring⟩

lemma RR_unit (r : RR) (h : ¬ (3 : RR) ∣ r) : IsUnit r := by
  obtain ⟨a, b, rfl⟩ := RR_repr r
  have h' : ¬ ((3 : ℤ_[3]) ∣ a ∧ (3 : ℤ_[3]) ∣ b) := by
    have := RR_dvd3 a b 1; simp only [pow_one] at this; rwa [this] at h
  obtain ⟨u, hu⟩ := Z3_sumsq_unit a b h'
  refine isUnit_iff_exists_inv.2 ⟨zh (↑u⁻¹ * a) - zh (↑u⁻¹ * b) * ιR, ?_⟩
  have e : (zh a + zh b * ιR) * (zh (↑u⁻¹ * a) - zh (↑u⁻¹ * b) * ιR)
      = zh (↑u⁻¹ * (a ^ 2 + b ^ 2)) := by
    simp only [map_mul, map_add, map_pow]
    linear_combination (-(zh ↑u⁻¹ * zh b ^ 2)) * ιR_sq
  rw [e, ← hu]; simp

lemma RR_three_not_unit : ¬ IsUnit (3 : RR) := by
  rintro ⟨u, hu⟩
  have h1 : (3 : RR) ∣ 1 := ⟨↑u⁻¹, by rw [← hu]; simp⟩
  have e : (1 : RR) = zh 1 + zh 0 * ιR := by simp
  rw [e] at h1
  have := ((RR_dvd3 1 0 1).1 (by simpa using h1)).1
  rw [pow_one] at this
  exact (Z3_unit_iff 1).1 isUnit_one this

lemma RR_pow_dvd_all (r : RR) (h : ∀ n : ℕ, (3 : RR) ^ n ∣ r) : r = 0 := by
  obtain ⟨a, b, rfl⟩ := RR_repr r
  have ha : a = 0 := Z3_dvd_pow_all a (fun n => ((RR_dvd3 a b n).1 (h n)).1)
  have hb : b = 0 := Z3_dvd_pow_all b (fun n => ((RR_dvd3 a b n).1 (h n)).2)
  simp [ha, hb]


lemma RR_three_mem_max (I : Ideal RR) (hI : I.IsMaximal) : (3 : RR) ∈ I := by
  by_contra h3
  obtain ⟨y, i, hi, hyi⟩ := hI.exists_inv h3
  have hu : IsUnit i := by
    apply RR_unit
    rintro ⟨c, hc⟩
    apply RR_three_not_unit
    exact isUnit_of_dvd_one ⟨y + c, by linear_combination hyi.symm + hc⟩
  exact hI.ne_top (Ideal.eq_top_of_isUnit_mem _ hi hu)

lemma mem_jac (x : RR) : x ∈ Ring.jacobson RR ↔ (3 : RR) ∣ x := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  constructor
  · intro h
    by_contra hx
    obtain ⟨I, hI⟩ := Ideal.exists_maximal RR
    exact hI.ne_top (Ideal.eq_top_of_isUnit_mem _ (h I hI) (RR_unit x hx))
  · rintro ⟨c, rfl⟩ I hI
    exact Ideal.mul_mem_right c I (RR_three_mem_max I hI)


abbrev Mat := Matrix (Fin 2) (Fin 2) RR

def F (n : ℕ) (M : Mat) : Prop :=
  (3 : RR) ^ ((n + 1) / 2) ∣ M 0 0 ∧ (3 : RR) ^ (n / 2 + 1) ∣ M 0 1 ∧
    (3 : RR) ^ (n / 2) ∣ M 1 0 ∧ (3 : RR) ^ ((n + 1) / 2) ∣ M 1 1

lemma F_add {n : ℕ} {X Y : Mat} (hX : F n X) (hY : F n Y) : F n (X + Y) := by
  obtain ⟨a1, a2, a3, a4⟩ := hX
  obtain ⟨b1, b2, b3, b4⟩ := hY
  simp only [F, Matrix.add_apply]
  exact ⟨dvd_add a1 b1, dvd_add a2 b2, dvd_add a3 b3, dvd_add a4 b4⟩

lemma F_neg {n : ℕ} {X : Mat} (hX : F n X) : F n (-X) := by
  obtain ⟨a1, a2, a3, a4⟩ := hX
  simp only [F, Matrix.neg_apply, dvd_neg]
  exact ⟨a1, a2, a3, a4⟩

lemma F_sub {n : ℕ} {X Y : Mat} (hX : F n X) (hY : F n Y) : F n (X - Y) := by
  rw [sub_eq_add_neg]; exact F_add hX (F_neg hY)

lemma F_zero (n : ℕ) : F n 0 := by
  simp [F]

lemma F_mono {n k : ℕ} (h : k ≤ n) {X : Mat} (hX : F n X) : F k X := by
  obtain ⟨a1, a2, a3, a4⟩ := hX
  refine ⟨(pow_dvd_pow 3 ?_).trans a1, (pow_dvd_pow 3 ?_).trans a2,
    (pow_dvd_pow 3 ?_).trans a3, (pow_dvd_pow 3 ?_).trans a4⟩ <;> omega

lemma dvd_aux {e1 e2 e : ℕ} {x y : RR} (h1 : (3 : RR) ^ e1 ∣ x) (h2 : (3 : RR) ^ e2 ∣ y)
    (he : e ≤ e1 + e2) : (3 : RR) ^ e ∣ x * y :=
  (pow_dvd_pow 3 he).trans (by rw [pow_add]; exact mul_dvd_mul h1 h2)

lemma F_mul {a b : ℕ} {X Y : Mat} (hX : F a X) (hY : F b Y) : F (a + b) (X * Y) := by
  obtain ⟨a1, a2, a3, a4⟩ := hX
  obtain ⟨b1, b2, b3, b4⟩ := hY
  simp only [F, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨dvd_add (dvd_aux a1 b1 ?_) (dvd_aux a2 b3 ?_), dvd_add (dvd_aux a1 b2 ?_) (dvd_aux a2 b4 ?_),
    dvd_add (dvd_aux a3 b1 ?_) (dvd_aux a4 b3 ?_), dvd_add (dvd_aux a3 b2 ?_) (dvd_aux a4 b4 ?_)⟩ <;>
    omega

lemma F_one : F 0 1 := by
  simp [F]

def Ap (n : ℕ) (M X : Mat) : Prop := F n X ∧ F (n + 1) (M - 1 - X)

lemma ap_comm {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {x y xi yi X Y : Mat}
    (hx : Ap a x X) (hy : Ap b y Y) (hxi : x * xi = 1) (hyi : y * yi = 1)
    (hyx : y * x * xi * yi = 1)
    (hxi0 : F 0 xi) (hyi0 : F 0 yi) :
    Ap (a + b) (x * y * xi * yi) (X * Y - Y * X) := by
  obtain ⟨hX, hE⟩ := hx
  obtain ⟨hY, hE'⟩ := hy
  set E := x - 1 - X with hEdef
  set E' := y - 1 - Y with hE'def
  have hA : x = 1 + X + E := by rw [hEdef]; abel
  have hB : y = 1 + Y + E' := by rw [hE'def]; abel
  have hXi : xi - 1 = -((X + E) * xi) := by
    have : (1 + X + E) * xi = 1 := hA ▸ hxi
    calc xi - 1 = xi - (1 + X + E) * xi := by rw [this]
      _ = _ := by noncomm_ring
  have hYi : yi - 1 = -((Y + E') * yi) := by
    have : (1 + Y + E') * yi = 1 := hB ▸ hyi
    calc yi - 1 = yi - (1 + Y + E') * yi := by rw [this]
      _ = _ := by noncomm_ring
  have hAF : F a (X + E) := F_add hX (F_mono (by omega) hE)
  have hBF : F b (Y + E') := F_add hY (F_mono (by omega) hE')
  have hXiF : F 1 (xi - 1) := by
    rw [hXi]; exact F_neg (F_mono (n := a) (by omega) (by simpa using F_mul hAF hxi0))
  have hYiF : F 1 (yi - 1) := by
    rw [hYi]; exact F_neg (F_mono (n := b) (by omega) (by simpa using F_mul hBF hyi0))
  have hC : F 1 (xi * yi - 1) := by
    have : xi * yi - 1 = (xi - 1) * (yi - 1) + (xi - 1) + (yi - 1) := by noncomm_ring
    rw [this]
    exact F_add (F_add (F_mono (by omega) (F_mul hXiF hYiF)) hXiF) hYiF
  refine ⟨F_sub (by simpa using F_mul hX hY) (by simpa [add_comm] using F_mul hY hX), ?_⟩
  have key : x * y * xi * yi - 1 = (x * y - y * x) + (x * y - y * x) * (xi * yi - 1) := by
    have : y * x * (xi * yi) = 1 := by rw [← mul_assoc]; exact hyx
    calc x * y * xi * yi - 1 = (x * y - y * x) * (xi * yi) := by
          rw [sub_mul, this, mul_assoc (x * y)]
      _ = _ := by noncomm_ring
  have hcomm : x * y - y * x = (X * Y - Y * X) + ((X * E' + E * Y + E * E') - (Y * E + E' * X + E' * E)) := by
    rw [hA, hB]; noncomm_ring
  have h1 : F (a + b + 1) ((X * E' + E * Y + E * E') - (Y * E + E' * X + E' * E)) := by
    refine F_sub (F_add (F_add ?_ ?_) ?_) (F_add (F_add ?_ ?_) ?_)
    · exact F_mono (by omega) (F_mul hX hE')
    · exact F_mono (by omega) (F_mul hE hY)
    · exact F_mono (by omega) (F_mul hE hE')
    · exact F_mono (by omega) (F_mul hY hE)
    · exact F_mono (by omega) (F_mul hE' hX)
    · exact F_mono (by omega) (F_mul hE' hE)
  have h2 : F (a + b + 1) ((x * y - y * x) * (xi * yi - 1)) := by
    have hxy : F (a + b) (x * y - y * x) := by
      rw [hcomm]; exact F_add (F_sub (by simpa using F_mul hX hY) (by simpa [add_comm] using F_mul hY hX))
        (F_mono (by omega) h1)
    exact F_mul hxy hC
  have eq : x * y * xi * yi - 1 - (X * Y - Y * X) =
      ((X * E' + E * Y + E * E') - (Y * E + E' * X + E' * E)) + (x * y - y * x) * (xi * yi - 1) := by
    rw [key]; nth_rewrite 1 [hcomm]; abel
  rw [eq]; exact F_add h1 h2

lemma σ_int (x : LL) (hx : x ∈ OMA.S_mo_467322.ringOfIntegers 3 LL) :
    σ x ∈ OMA.S_mo_467322.ringOfIntegers 3 LL := by
  rw [mem_RR] at *
  letI := AZ
  refine IsIntegral.map_of_comp_eq (RingHom.id _) σ.toRingHom ?_ hx
  refine RingHom.ext fun z => ?_
  show emb (z : ℚ_[3]) = σ (emb (z : ℚ_[3]))
  rw [σ_emb]

noncomputable def σR : RR →+* RR :=
  RingHom.codRestrict (σ.toRingHom.comp (OMA.S_mo_467322.ringOfIntegers 3 LL).subtype) _
    (fun r => σ_int r.1 r.2)

lemma σR_val (r : RR) : ((σR r : RR) : LL) = σ r := rfl

lemma σR_zh (a : ℤ_[3]) : σR (zh a) = zh a := by
  apply Subtype.ext; rw [σR_val, zh_val, σ_emb]

lemma σR_ι : σR ιR = -ιR := by
  apply Subtype.ext; rw [σR_val, ιR_val, σ_ι]; rfl

lemma σR_σR (r : RR) : σR (σR r) = r := by
  obtain ⟨a, b, rfl⟩ := RR_repr r
  simp only [map_add, map_mul, σR_zh, σR_ι, map_neg]; ring

lemma σR_three : σR 3 = 3 := map_ofNat σR 3

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) RR
noncomputable abbrev mJ : Ideal RR := Ring.jacobson RR
noncomputable abbrev KK : Subgroup SL2 := OMA.S_mo_467322.firstCongruence mJ

def gcond (M : Mat) : Prop := M 1 1 = σR (M 0 0) ∧ M 0 1 = 3 * σR (M 1 0)

lemma gcond_mul {A B : Mat} (hA : gcond A) (hB : gcond B) : gcond (A * B) := by
  obtain ⟨a1, a2⟩ := hA
  obtain ⟨b1, b2⟩ := hB
  simp only [gcond, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
  rw [a1, a2, b1, b2]
  simp only [map_mul, σR_σR, σR_three]
  constructor <;> ring

lemma gcond_adj {A : Mat} (hA : gcond A) : gcond A.adjugate := by
  obtain ⟨a1, a2⟩ := hA
  rw [Matrix.adjugate_fin_two]
  simp only [gcond, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, map_neg]
  rw [a1, a2]
  refine ⟨?_, ?_⟩ <;> simp [σR_σR, σR_three]

lemma gcond_one : gcond (1 : Mat) := by
  simp [gcond]

def GG : Subgroup KK where
  carrier := {g | gcond (((g : KK) : SL2) : Mat)}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Subgroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at *
    exact gcond_mul ha hb
  one_mem' := by
    simp only [Set.mem_setOf_eq, OneMemClass.coe_one, Matrix.SpecialLinearGroup.coe_one]
    exact gcond_one
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq, InvMemClass.coe_inv, Matrix.SpecialLinearGroup.coe_inv] at *
    exact gcond_adj ha

end OMA.Disp

namespace OMA.Disp

lemma three_ne : (3 : RR) ≠ 0 := by
  intro h
  have h2 : ((3 : RR) : LL) = 0 := by rw [h]; rfl
  have h3 : ((3 : RR) : LL) = algebraMap ℚ_[3] LL 3 := by rw [map_ofNat]; rfl
  rw [h3] at h2
  have := (algebraMap ℚ_[3] LL).injective (h2.trans (map_zero _).symm)
  norm_num at this

lemma nat_not_dvd (n : ℕ) (hn : ¬ 3 ∣ n) : ¬ (3 : RR) ∣ (n : RR) := by
  intro h
  have e : (n : RR) = zh (n : ℤ_[3]) + zh 0 * ιR := by simp
  rw [e] at h
  have := ((RR_dvd3 (n : ℤ_[3]) 0 1).1 (by simpa using h)).1
  rw [pow_one, Z3_dvd_iff, map_natCast] at this
  exact hn ((ZMod.natCast_eq_zero_iff n 3).1 this)

lemma dvd3_of_mul {x y : RR} (h : (3 : RR) ∣ x * y) : (3 : RR) ∣ x ∨ (3 : RR) ∣ y := by
  by_cases hx : (3 : RR) ∣ x
  · exact Or.inl hx
  · exact Or.inr ((RR_unit x hx).dvd_mul_left.1 h)

lemma σR_dvd {x : RR} {n : ℕ} (h : (3 : RR) ^ n ∣ x) : (3 : RR) ^ n ∣ σR x := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨σR c, by rw [map_mul, map_pow, σR_three]⟩

def T (r : ℕ) (M : Mat) : Prop := ∀ i j, (3 : RR) ^ r ∣ M i j

lemma T_add {r : ℕ} {X Y : Mat} (hX : T r X) (hY : T r Y) : T r (X + Y) :=
  fun i j => by simpa using dvd_add (hX i j) (hY i j)

lemma T_sub {r : ℕ} {X Y : Mat} (hX : T r X) (hY : T r Y) : T r (X - Y) :=
  fun i j => by simpa using dvd_sub (hX i j) (hY i j)

lemma T_neg {r : ℕ} {X : Mat} (hX : T r X) : T r (-X) :=
  fun i j => by simpa using hX i j

lemma T_mono {r s : ℕ} (h : s ≤ r) {X : Mat} (hX : T r X) : T s X :=
  fun i j => (pow_dvd_pow 3 h).trans (hX i j)

lemma T_zero (X : Mat) : T 0 X := fun i j => by simp

lemma T_mul {a b : ℕ} {X Y : Mat} (hX : T a X) (hY : T b Y) : T (a + b) (X * Y) := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rw [pow_add]
  exact dvd_add (mul_dvd_mul (hX i 0) (hY 0 j)) (mul_dvd_mul (hX i 1) (hY 1 j))

lemma T_smul {r : ℕ} (c : RR) {X : Mat} (hX : T r X) : T r (c • X) :=
  fun i j => by simpa using dvd_mul_of_dvd_right (hX i j) c

lemma T_three_smul {r : ℕ} {X : Mat} (hX : T r X) : T (r + 1) ((3 : RR) • X) := by
  intro i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [pow_succ, mul_comm (3 ^ r)]
  exact mul_dvd_mul_left 3 (hX i j)

lemma T_pow_smul (r : ℕ) (Z : Mat) : T r ((3 : RR) ^ r • Z) :=
  fun i j => by simp

lemma T_cancel {r s : ℕ} {X : Mat} (h : T (r + s) ((3 : RR) ^ r • X)) : T s X := by
  intro i j
  have := h i j
  simp only [Matrix.smul_apply, smul_eq_mul, pow_add] at this
  exact (mul_dvd_mul_iff_left (pow_ne_zero r three_ne)).1 this

lemma T_unit_cancel {r : ℕ} {u : RR} (hu : IsUnit u) {X : Mat} (h : T r (u • X)) : T r X := by
  intro i j
  have := h i j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact hu.dvd_mul_left.1 this

lemma T_eq_zero {E : Mat} (h : ∀ r, T r E) : E = 0 := by
  funext i j
  exact RR_pow_dvd_all _ (fun r => h r i j)

lemma F2_T1 {X : Mat} (h : F 2 X) : T 1 X := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  intro i j
  fin_cases i <;> fin_cases j
  · simpa using a1
  · exact (pow_dvd_pow 3 (by norm_num)).trans a2
  · simpa using a3
  · simpa using a4

lemma gcond_sub {A B : Mat} (hA : gcond A) (hB : gcond B) : gcond (A - B) := by
  obtain ⟨a1, a2⟩ := hA
  obtain ⟨b1, b2⟩ := hB
  simp only [gcond, Matrix.sub_apply, map_sub]
  rw [a1, a2, b1, b2]
  constructor <;> ring

lemma gcond_cancel {r : ℕ} {M : Mat} (h : gcond ((3 : RR) ^ r • M)) : gcond M := by
  obtain ⟨a1, a2⟩ := h
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, σR_three] at a1 a2
  have hne := pow_ne_zero r three_ne
  refine ⟨mul_left_cancel₀ hne a1, mul_left_cancel₀ hne ?_⟩
  rw [a2]; ring

lemma pow_expand (E : Mat) (N : ℕ) : ∃ Q : Mat, (1 + E) ^ N = 1 + (N : RR) • E + E * E * Q := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨(n : RR) • 1 + Q + Q * E, ?_⟩
    rw [pow_succ, hQ]
    simp only [Nat.cast_succ, add_smul, one_smul, mul_add, add_mul, Matrix.mul_smul,
      Matrix.smul_mul, mul_one, one_mul, mul_assoc]
    abel

lemma torsion_free {E : Mat} {N : ℕ} (hN : ¬ 3 ∣ N) (hE : F 1 E) (hp : (1 + E) ^ N = 1) :
    E = 0 := by
  obtain ⟨Q, hQ⟩ := pow_expand E N
  rw [hp] at hQ
  have key : (N : RR) • E = -(E * E * Q) := by
    rw [eq_neg_iff_add_eq_zero]
    have := congrArg (fun X => X - 1) hQ
    simp only [sub_self] at this
    rw [this]; abel
  have hu : IsUnit (N : RR) := RR_unit _ (nat_not_dvd N hN)
  have base : T 1 E := by
    apply T_unit_cancel hu
    rw [key]
    exact T_neg (by simpa using T_mul (F2_T1 (by simpa using F_mul hE hE)) (T_zero Q))
  apply T_eq_zero
  intro r
  induction r with
  | zero => exact T_zero E
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0; exact base
    · apply T_unit_cancel hu
      rw [key]
      exact T_neg (T_mono (by omega) (T_mul (T_mul ih ih) (T_zero Q)))

end OMA.Disp

namespace OMA.Disp

noncomputable def Z0 : Mat := !![450, 780; 260, 450]
noncomputable def Z0' : Mat := !![0, 0; 260, 0]

lemma Z0_T : T 1 (Z0 - Z0') := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Z0, Z0']
  · exact ⟨150, by norm_num⟩
  · exact ⟨260, by norm_num⟩
  · exact ⟨150, by norm_num⟩

lemma Z0'_conj (h h' : Mat) (i j : Fin 2) : (h' * Z0' * h) i j = h' i 1 * 260 * h 0 j := by
  simp [Z0', Matrix.mul_apply, Fin.sum_univ_two]

lemma not_dvd_260 : ¬ (3 : RR) ∣ 260 := by
  have := nat_not_dvd 260 (by norm_num)
  simpa using this

lemma dvd3_cancel260 {x : RR} (h : (3 : RR) ∣ x * 260) : (3 : RR) ∣ x := by
  rcases dvd3_of_mul h with h | h
  · exact h
  · exact absurd h not_dvd_260

lemma lemA_mat (h h' g Z : Mat) (r : ℕ) (hh' : h' * h = 1) (hh : h * h' = 1)
    (hg : g - 1 = (3 : RR) ^ r • Z) (hZ : T 1 (Z - Z0)) (hc : gcond (h' * g * h)) :
    (3 : RR) ∣ h 0 1 := by
  have h1 : gcond (h' * (g - 1) * h) := by
    have := gcond_sub hc (show gcond (h' * 1 * h) by rw [mul_one, hh']; exact gcond_one)
    have e : h' * (g - 1) * h = h' * g * h - h' * 1 * h := by noncomm_ring
    rwa [e]
  rw [hg, Matrix.mul_smul, Matrix.smul_mul] at h1
  obtain ⟨c1, c2⟩ := gcond_cancel h1
  have hZ' : T 1 (Z - Z0') := by
    have := T_add hZ Z0_T
    simpa using this
  have hD : T 1 (h' * Z * h - h' * Z0' * h) := by
    have e : h' * Z * h - h' * Z0' * h = h' * (Z - Z0') * h := by noncomm_ring
    rw [e]
    simpa using T_mul (T_mul (T_zero h') hZ') (T_zero h)
  have hM : ∀ i j, (3 : RR) ∣ (h' * Z * h) i j - h' i 1 * 260 * h 0 j := by
    intro i j
    have := hD i j
    rw [Matrix.sub_apply, Z0'_conj] at this
    simpa using this
  set M := h' * Z * h with hMdef
  have d01 : (3 : RR) ∣ M 0 1 := ⟨σR (M 1 0), c2⟩
  have e01 : (3 : RR) ∣ h' 0 1 * h 0 1 := by
    apply dvd3_cancel260
    have := dvd_sub d01 (hM 0 1)
    have e : M 0 1 - (M 0 1 - h' 0 1 * 260 * h 0 1) = h' 0 1 * h 0 1 * 260 := by ring
    rwa [e] at this
  by_contra hn
  have a1 : (3 : RR) ∣ h' 0 1 := by
    rcases dvd3_of_mul e01 with h | h
    · exact h
    · exact absurd h hn
  have d00 : (3 : RR) ∣ M 0 0 := by
    have := dvd_add (hM 0 0) (show (3 : RR) ∣ h' 0 1 * 260 * h 0 0 from
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left a1 _) _)
    simpa using this
  have d11 : (3 : RR) ∣ M 1 1 := by
    rw [c1]; simpa using σR_dvd (n := 1) (by simpa using d00)
  have e11 : (3 : RR) ∣ h' 1 1 * h 0 1 := by
    apply dvd3_cancel260
    have := dvd_sub d11 (hM 1 1)
    have e : M 1 1 - (M 1 1 - h' 1 1 * 260 * h 0 1) = h' 1 1 * h 0 1 * 260 := by ring
    rwa [e] at this
  have a2 : (3 : RR) ∣ h' 1 1 := by
    rcases dvd3_of_mul e11 with h | h
    · exact h
    · exact absurd h hn
  have h11 := congrArg (fun X => X 1 1) hh
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h11
  have : (3 : RR) ∣ 1 := by
    rw [← h11]
    exact dvd_add (dvd_mul_of_dvd_right a1 _) (dvd_mul_of_dvd_right a2 _)
  exact RR_three_not_unit (isUnit_of_dvd_one this)

noncomputable abbrev φ : RR →+* RR ⧸ Ideal.span {(3 : RR)} := Ideal.Quotient.mk _

lemma φ_eq_zero (x : RR) : φ x = 0 ↔ (3 : RR) ∣ x := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma q00 {X Y : Mat} (hX : φ (X 0 1) = 0) : φ ((X * Y) 0 0) = φ (X 0 0) * φ (Y 0 0) := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, hX]

lemma q11 {X Y : Mat} (hY : φ (Y 0 1) = 0) : φ ((X * Y) 1 1) = φ (X 1 1) * φ (Y 1 1) := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, hY]

lemma q01 {X Y : Mat} (hX : φ (X 0 1) = 0) (hY : φ (Y 0 1) = 0) : φ ((X * Y) 0 1) = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, hX, hY]

lemma comm_F1 {A B A' B' : Mat} (hA : φ (A 0 1) = 0) (hB : φ (B 0 1) = 0)
    (hA' : φ (A' 0 1) = 0) (hB' : φ (B' 0 1) = 0) (hAA : A * A' = 1) (hBB : B * B' = 1) :
    F 1 (A * B * A' * B' - 1) := by
  have u1 : φ (A 0 0) * φ (A' 0 0) = 1 := by
    rw [← q00 hA, hAA]; simp
  have u2 : φ (B 0 0) * φ (B' 0 0) = 1 := by
    rw [← q00 hB, hBB]; simp
  have v1 : φ (A 1 1) * φ (A' 1 1) = 1 := by
    rw [← q11 hA', hAA]; simp
  have v2 : φ (B 1 1) * φ (B' 1 1) = 1 := by
    rw [← q11 hB', hBB]; simp
  have hAB := q01 hA hB
  have hABA := q01 hAB hA'
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (3 : RR) ^ 1 ∣ _
    rw [pow_one, ← φ_eq_zero]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, map_sub, map_one]
    rw [q00 hABA, q00 hAB, q00 hA]
    rw [sub_eq_zero]
    linear_combination (φ (B 0 0) * φ (B' 0 0)) * u1 + u2
  · rw [show (1 / 2 + 1 : ℕ) = 1 from rfl, pow_one, ← φ_eq_zero]
    simp only [Matrix.sub_apply, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      sub_zero]
    exact q01 hABA hB'
  · simp
  · show (3 : RR) ^ 1 ∣ _
    rw [pow_one, ← φ_eq_zero]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, map_sub, map_one]
    rw [q11 hB', q11 hA', q11 hB]
    rw [sub_eq_zero]
    linear_combination (φ (B 1 1) * φ (B' 1 1)) * v1 + v2

lemma H_comm (H : Subgroup (GL (Fin 2) RR)) (hcop : Nat.Coprime (Nat.card H) 3)
    (hA : ∀ h ∈ H, (3 : RR) ∣ (h : Mat) 0 1) : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a := by
  intro a ha b hb
  have hk : a * b * a⁻¹ * b⁻¹ ∈ H :=
    H.mul_mem (H.mul_mem (H.mul_mem ha hb) (H.inv_mem ha)) (H.inv_mem hb)
  set k := a * b * a⁻¹ * b⁻¹ with hkdef
  have hN : ¬ 3 ∣ orderOf k := by
    intro h
    have h3 : 3 ∣ Nat.card H := dvd_trans h (by
      have := orderOf_dvd_natCard (⟨k, hk⟩ : H); simpa using this)
    have := Nat.dvd_gcd h3 (dvd_refl 3)
    rw [hcop] at this
    norm_num at this
  have hpow : ((k : Mat)) ^ orderOf k = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  have hφ : ∀ h ∈ H, φ ((h : Mat) 0 1) = 0 := fun h hh => (φ_eq_zero _).2 (hA h hh)
  have hkm : (k : Mat) = (a : Mat) * (b : Mat) * ((a⁻¹ : GL (Fin 2) RR) : Mat) *
      ((b⁻¹ : GL (Fin 2) RR) : Mat) := by
    simp [hkdef]
  have hF : F 1 ((k : Mat) - 1) := by
    rw [hkm]
    exact comm_F1 (hφ a ha) (hφ b hb) (hφ _ (H.inv_mem ha)) (hφ _ (H.inv_mem hb))
      (by simp) (by simp)
  have hE := torsion_free hN hF (by rw [add_sub_cancel]; exact hpow)
  have hk1 : k = 1 := by
    ext i j
    have := congrArg (fun X => X i j) hE
    simpa [sub_eq_zero] using this
  calc a * b = k * (b * a) := by rw [hkdef]; group
    _ = b * a := by rw [hk1, one_mul]

end OMA.Disp

namespace OMA.Disp

open Filter Topology

noncomputable instance topRR : TopologicalSpace RR := mJ.adicTopology

lemma mJ_eq : mJ = Ideal.span {(3 : RR)} := by
  ext x; rw [mem_jac, Ideal.mem_span_singleton]

lemma mem_pow (n : ℕ) (x : RR) : x ∈ mJ ^ n ↔ (3 : RR) ^ n ∣ x := by
  rw [mJ_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

noncomputable def g1 : Mat := !![1351, 2340; 780, 1351]

def P (r : ℕ) (M : Mat) : Prop := T (r + 1) (M - 1 - (3 : RR) ^ r • Z0)

lemma three_smul_eq (X : Mat) : (3 : RR) • X = X + X + X := by
  rw [show (3 : RR) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]

lemma P_T {r : ℕ} {M : Mat} (h : P r M) : T r (M - 1) := by
  have := T_add (T_mono (Nat.le_succ r) h) (T_pow_smul r Z0)
  simpa using this

lemma cube_step {r : ℕ} (hr : 1 ≤ r) {M : Mat} (h : P r M) : P (r + 1) (M ^ 3) := by
  have hE := P_T h
  unfold P at *
  set W := (3 : RR) ^ r • Z0 with hW
  have eW : (3 : RR) ^ (r + 1) • Z0 = (3 : RR) • W := by
    rw [hW, smul_smul, pow_succ, mul_comm]
  rw [eW]
  have key : M ^ 3 - 1 - (3 : RR) • W = (3 : RR) • (M - 1 - W) + (3 : RR) • ((M - 1) * (M - 1)) +
      (M - 1) * (M - 1) * (M - 1) := by
    simp only [three_smul_eq]; noncomm_ring
  rw [key]
  refine T_add (T_add (T_three_smul h) (T_three_smul (T_mono (by omega) (T_mul hE hE))))
    (T_mono (by omega) (T_mul (T_mul hE hE) hE))

lemma seq_P (n : ℕ) : P (n + 1) (g1 ^ (3 ^ n)) := by
  induction n with
  | zero =>
    have : g1 ^ (3 ^ 0) - 1 - (3 : RR) ^ (0 + 1) • Z0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [g1, Z0, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
          Matrix.head_cons, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.zero_apply, pow_zero, pow_one,
          zero_add, smul_eq_mul, Fin.isValue, Matrix.cons_val, ne_eq] <;> norm_num
    unfold P; rw [this]; intro i j; simp
  | succ n ih =>
    rw [pow_succ, pow_mul]
    exact cube_step (by omega) ih

lemma seq_decomp (n : ℕ) : ∃ Z : Mat, g1 ^ (3 ^ n) - 1 = (3 : RR) ^ (n + 1) • Z ∧ T 1 (Z - Z0) := by
  have hP := seq_P n
  have hT := P_T hP
  choose Z hZ using hT
  refine ⟨Matrix.of Z, ?_, ?_⟩
  · ext i j; simp [hZ i j]
  · have e : g1 ^ (3 ^ n) - 1 - (3 : RR) ^ (n + 1) • Z0 = (3 : RR) ^ (n + 1) • (Matrix.of Z - Z0) := by
      rw [smul_sub]; congr 1; ext i j; simp [hZ i j]
    unfold P at hP
    rw [e] at hP
    exact T_cancel hP

lemma g1_det : g1.det = 1 := by
  rw [Matrix.det_fin_two]; simp [g1]; norm_num

noncomputable def g1SL : SL2 := ⟨g1, g1_det⟩

lemma mem_KK (A : SL2) (h : T 1 ((A : Mat) - 1)) : A ∈ KK := by
  show A ∈ (Matrix.SpecialLinearGroup.map (Ideal.Quotient.mk mJ)).ker
  rw [MonoidHom.mem_ker]
  ext i j
  simp only [Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.SpecialLinearGroup.coe_one]
  have := h i j
  rw [Matrix.sub_apply, pow_one, ← mem_jac, ← Ideal.Quotient.eq] at this
  rw [this]
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [Matrix.one_apply_ne hij]

lemma g1_gcond : gcond g1 := by
  refine ⟨?_, ?_⟩ <;>
    simp only [g1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Fin.isValue, Matrix.cons_val]
  · exact (map_ofNat σR 1351).symm
  · rw [map_ofNat]; norm_num

lemma g1_T : T 1 (g1 - 1) := by
  have := P_T (seq_P 0)
  simpa using this

noncomputable def g1G : GG := ⟨⟨g1SL, mem_KK g1SL g1_T⟩, g1_gcond⟩

lemma g1G_pow (m : ℕ) : ((((g1G ^ m : GG) : KK) : SL2) : Mat) = g1 ^ m := by
  show ((g1SL ^ m : SL2) : Mat) = g1 ^ m
  rw [Matrix.SpecialLinearGroup.coe_pow]; rfl

lemma tendsto_seq : Tendsto (fun n : ℕ => g1G ^ (3 ^ n)) atTop (𝓝 1) := by
  rw [tendsto_subtype_rng, tendsto_subtype_rng]
  refine (Topology.IsInducing.subtypeVal.tendsto_nhds_iff).2 ?_
  refine Tendsto.congr (fun n => (g1G_pow (3 ^ n)).symm) ?_
  show Tendsto (fun n : ℕ => g1 ^ (3 ^ n)) atTop (𝓝 (1 : Mat))
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  rw [(mJ.hasBasis_nhds_adic _).tendsto_right_iff]
  intro k _
  filter_upwards [eventually_ge_atTop k] with n hn
  refine ⟨(g1 ^ (3 ^ n)) i j - (1 : Mat) i j, ?_, by ring⟩
  rw [SetLike.mem_coe, mem_pow]
  have := P_T (seq_P n) i j
  rw [Matrix.sub_apply] at this
  exact (pow_dvd_pow 3 (by omega)).trans this

noncomputable def cm (u v : GG) : GG := u * v * u⁻¹ * v⁻¹

noncomputable def matG : GG →* Mat :=
  Matrix.SpecialLinearGroup.coeMonoidHom.comp (KK.subtype.comp GG.subtype)

lemma matG_apply (g : GG) : matG g = (((g : KK) : SL2) : Mat) := rfl

lemma F0_G (g : GG) : F 0 (matG g) := by
  have hg : gcond (((g : KK) : SL2) : Mat) := g.2
  refine ⟨by simp, ?_, by simp, by simp⟩
  rw [matG_apply, hg.2]; simp

noncomputable def Pm (c : RR) : Mat := !![0, 3 * σR c; c, 0]
noncomputable def Dg (a : RR) : Mat := !![a, 0; 0, σR a]

lemma comm_PP (c d : RR) (m : ℕ) :
    ((3 : RR) ^ m • Pm c) * ((3 : RR) ^ m • Pm d) - ((3 : RR) ^ m • Pm d) * ((3 : RR) ^ m • Pm c)
      = (3 : RR) ^ (2 * m + 1) • Dg (σR c * d - σR d * c) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, ← pow_add,
    show 2 * m + 1 = (m + m) + 1 by ring, pow_succ, ← smul_smul]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Pm, Dg, map_mul, map_sub, σR_σR] <;> ring

lemma comm_DP (a c : RR) (m : ℕ) :
    ((3 : RR) ^ (2 * m + 1) • Dg a) * ((3 : RR) ^ m • Pm c) - ((3 : RR) ^ m • Pm c) * ((3 : RR) ^ (2 * m + 1) • Dg a)
      = (3 : RR) ^ (3 * m + 1) • Pm (c * (σR a - a)) := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← pow_add, ← pow_add,
    show 2 * m + 1 + m = 3 * m + 1 by ring, show m + (2 * m + 1) = 3 * m + 1 by ring, ← smul_sub]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Pm, Dg, map_mul, map_sub, σR_σR] <;> ring

lemma ap_G {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {u v : GG} {X Y : Mat}
    (hu : Ap a (matG u) X) (hv : Ap b (matG v) Y) :
    Ap (a + b) (matG (cm u v)) (X * Y - Y * X) := by
  have e : matG (cm u v) = matG u * matG v * matG u⁻¹ * matG v⁻¹ := by
    simp only [cm, map_mul]
  rw [e]
  refine ap_comm ha hb hu hv ?_ ?_ ?_ (F0_G _) (F0_G _)
  · rw [← map_mul, mul_inv_cancel, map_one]
  · rw [← map_mul, mul_inv_cancel, map_one]
  · rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel_right, mul_inv_cancel, map_one]

lemma not3_sigma {x : RR} (h : ¬ (3 : RR) ∣ x) : ¬ (3 : RR) ∣ σR x := by
  intro h'
  apply h
  have := σR_dvd (n := 1) (by simpa using h')
  rw [σR_σR] at this; simpa using this

lemma not3_unit : ¬ (3 : RR) ∣ (-4 * ιR) := by
  intro h
  have h2 : (3 : RR) ∣ (-4 * ιR) * ιR := dvd_mul_of_dvd_left h _
  have e : (-4 * ιR) * ιR = ((4 : ℕ) : RR) := by
    have := ιR_sq; push_cast; linear_combination (-4) * this
  rw [e] at h2
  exact nat_not_dvd 4 (by decide) h2

lemma mu_not3 {l : RR} (hl : ¬ (3 : RR) ∣ l) :
    ¬ (3 : RR) ∣ l * (σR (σR l * (l * ιR) - σR (l * ιR) * l) - (σR l * (l * ιR) - σR (l * ιR) * l)) := by
  have e : l * (σR (σR l * (l * ιR) - σR (l * ιR) * l) - (σR l * (l * ιR) - σR (l * ιR) * l))
      = (-4 * ιR) * l * l * σR l := by
    simp only [map_mul, map_sub, σR_σR, σR_ι, map_neg]; ring
  rw [e]
  intro h
  rcases dvd3_of_mul h with h | h
  · rcases dvd3_of_mul h with h | h
    · rcases dvd3_of_mul h with h | h
      · exact not3_unit h
      · exact hl h
    · exact hl h
  · exact not3_sigma hl h

lemma comm_mem {N : Subgroup GG} [N.Normal] {w u : GG} (hw : w ∈ N) : cm w u ∈ N := by
  unfold cm
  have := N.mul_mem hw (‹N.Normal›.conj_mem _ (N.inv_mem hw) u)
  simpa [mul_assoc] using this

lemma F_of (n : ℕ) (a b c d : RR) (h1 : (3 : RR) ^ ((n + 1) / 2) ∣ a)
    (h2 : (3 : RR) ^ (n / 2 + 1) ∣ b) (h3 : (3 : RR) ^ (n / 2) ∣ c)
    (h4 : (3 : RR) ^ ((n + 1) / 2) ∣ d) : F n !![a, b; c, d] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simpa

noncomputable def h1 : Mat := !![1351, -2340 * ιR; 780 * ιR, 1351]

lemma h1_det : h1.det = 1 := by
  rw [Matrix.det_fin_two]; simp only [h1, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  linear_combination (1825200 : RR) * ιR_sq

noncomputable def h1SL : SL2 := ⟨h1, h1_det⟩

lemma h1_T : T 1 (h1 - 1) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h1]
  · exact ⟨450, by norm_num⟩
  · exact ⟨780 * ιR, by ring⟩
  · exact ⟨260 * ιR, by ring⟩
  · exact ⟨450, by norm_num⟩

lemma h1_gcond : gcond h1 := by
  refine ⟨?_, ?_⟩ <;> simp [h1, map_ofNat, σR_ι]
  all_goals first | exact (map_ofNat σR 1351).symm | ring

noncomputable def h1G : GG := ⟨⟨h1SL, mem_KK h1SL h1_T⟩, h1_gcond⟩

lemma inv_step (k : ℕ) : ∃ m : ℕ, 1 ≤ m ∧ ∃ l : RR, ¬ (3 : RR) ∣ l ∧
    ∃ u ∈ derivedSeries GG k, ∃ v ∈ derivedSeries GG k,
      Ap (2 * m + 1) (matG u) ((3 : RR) ^ m • Pm l) ∧
      Ap (2 * m + 1) (matG v) ((3 : RR) ^ m • Pm (l * ιR)) := by
  induction k with
  | zero =>
    refine ⟨1, le_refl _, 260, nat_not_dvd 260 (by decide), g1G, by simp, h1G, by simp, ?_, ?_⟩
    · rw [show (3 : RR) ^ 1 • Pm 260 = !![0, 2340; 780, 0] by
        refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [Pm, map_ofNat] <;> norm_num]
      refine ⟨F_of _ _ _ _ _ (by simp) ⟨260, by norm_num⟩ ⟨260, by norm_num⟩ (by simp), ?_⟩
      rw [matG_apply, show (((g1G : KK) : SL2) : Mat) = g1 from rfl,
        show g1 - 1 - !![0, 2340; 780, 0] = !![1350, 0; 0, 1350] by
        refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [g1] <;> norm_num]
      exact F_of _ _ _ _ _ ⟨150, by norm_num⟩ (by simp) (by simp) ⟨150, by norm_num⟩
    · rw [show (3 : RR) ^ 1 • Pm (260 * ιR) = !![0, -2340 * ιR; 780 * ιR, 0] by
        refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [Pm, map_ofNat, σR_ι] <;> ring]
      refine ⟨F_of _ _ _ _ _ (by simp) ⟨-260 * ιR, by ring⟩ ⟨260 * ιR, by ring⟩ (by simp), ?_⟩
      rw [matG_apply, show (((h1G : KK) : SL2) : Mat) = h1 from rfl,
        show h1 - 1 - !![0, -2340 * ιR; 780 * ιR, 0] = !![1350, 0; 0, 1350] by
        refine Matrix.ext fun i j => ?_; fin_cases i <;> fin_cases j <;> simp [h1] <;> norm_num]
      exact F_of _ _ _ _ _ ⟨150, by norm_num⟩ (by simp) (by simp) ⟨150, by norm_num⟩
  | succ k ih =>
    obtain ⟨m, hm, l, hl, u, hu, v, hv, hAu, hAv⟩ := ih
    have hw := ap_G (by omega) (by omega) hAu hAv
    rw [comm_PP] at hw
    set a := σR l * (l * ιR) - σR (l * ιR) * l
    have hwm : cm u v ∈ derivedSeries GG (k + 1) := by
      rw [derivedSeries_succ]
      have := Subgroup.commutator_mem_commutator hu hv
      rwa [commutatorElement_def] at this
    refine ⟨3 * m + 1, by omega, l * (σR a - a), mu_not3 hl, cm (cm u v) u, comm_mem hwm,
      cm (cm u v) v, comm_mem hwm, ?_, ?_⟩
    · have h := ap_G (by omega) (by omega) hw hAu
      rw [comm_DP] at h
      rw [show 2 * (3 * m + 1) + 1 = 2 * m + 1 + (2 * m + 1) + (2 * m + 1) by ring]
      exact h
    · have h := ap_G (by omega) (by omega) hw hAv
      rw [comm_DP] at h
      rw [show 2 * (3 * m + 1) + 1 = 2 * m + 1 + (2 * m + 1) + (2 * m + 1) by ring,
        show l * (σR a - a) * ιR = l * ιR * (σR a - a) by ring]
      exact h

lemma GG_not_solvable : ¬ Group.IsSolvable GG := by
  intro hs
  obtain ⟨k, hk⟩ := hs.solvable
  obtain ⟨m, -, l, hl, u, hu, -, -, hAu, -⟩ := inv_step k
  rw [hk, Subgroup.mem_bot] at hu
  subst hu
  obtain ⟨-, h⟩ := hAu
  obtain ⟨-, -, h10, -⟩ := h
  rw [map_one] at h10
  simp only [sub_self, zero_sub, Matrix.neg_apply, Matrix.smul_apply, Pm, smul_eq_mul, dvd_neg,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one] at h10
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, pow_succ] at h10
  exact hl ((mul_dvd_mul_iff_left (pow_ne_zero m three_ne)).1 (by simpa using h10))

lemma entry_nhds (g : KK) (i j : Fin 2) (n : ℕ) :
    ∀ᶠ (g' : KK) in 𝓝 g, (3 : RR) ^ n ∣ (((g' : SL2) : Mat) i j - ((g : SL2) : Mat) i j) := by
  have hc : Continuous fun g' : KK => (((g' : SL2) : Mat) i j) :=
    (continuous_apply j).comp
      (Matrix.SpecialLinearGroup.continuous_apply (fun g' : KK => (g' : SL2)) continuous_subtype_val i)
  have hm : (fun y => (((g : SL2) : Mat) i j) + y) '' ((mJ ^ n : Ideal RR) : Set RR) ∈
      𝓝 (((g : SL2) : Mat) i j) := (mJ.hasBasis_nhds_adic _).mem_of_mem trivial
  filter_upwards [hc.continuousAt.preimage_mem_nhds hm] with g' hg'
  have hg2 : (((g' : SL2) : Mat) i j) ∈
      (fun y => (((g : SL2) : Mat) i j) + y) '' ((mJ ^ n : Ideal RR) : Set RR) := hg'
  obtain ⟨y, hy, hy'⟩ := hg2
  rw [SetLike.mem_coe, mem_pow] at hy
  have e : (((g' : SL2) : Mat) i j) - (((g : SL2) : Mat) i j) = y := by
    rw [← hy']; ring
  rw [e]; exact hy

lemma GG_closed : IsClosed (GG : Set KK) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro g hg
  have hng : ¬ gcond (((g : SL2) : Mat)) := hg
  have hex : ∃ n : ℕ, ¬ (3 : RR) ^ n ∣ ((((g : SL2) : Mat) 1 1) - σR (((g : SL2) : Mat) 0 0)) ∨
      ¬ (3 : RR) ^ n ∣ ((((g : SL2) : Mat) 0 1) - 3 * σR (((g : SL2) : Mat) 1 0)) := by
    by_contra hc
    push Not at hc
    apply hng
    refine ⟨?_, ?_⟩
    · exact sub_eq_zero.1 (RR_pow_dvd_all _ fun n => (hc n).1)
    · exact sub_eq_zero.1 (RR_pow_dvd_all _ fun n => (hc n).2)
  obtain ⟨n, hn⟩ := hex
  filter_upwards [entry_nhds g 0 0 n, entry_nhds g 0 1 n, entry_nhds g 1 0 n, entry_nhds g 1 1 n]
    with g' h00 h01 h10 h11
  intro hg'
  have hc : gcond (((g' : SL2) : Mat)) := hg'
  obtain ⟨c1, c2⟩ := hc
  rcases hn with hn | hn
  · apply hn
    have e : ((g : SL2) : Mat) 1 1 - σR (((g : SL2) : Mat) 0 0) =
        -(((g' : SL2) : Mat) 1 1 - ((g : SL2) : Mat) 1 1) +
          σR (((g' : SL2) : Mat) 0 0 - ((g : SL2) : Mat) 0 0) := by
      rw [map_sub, c1]; ring
    rw [e]; exact dvd_add (dvd_neg.2 h11) (σR_dvd h00)
  · apply hn
    have e : ((g : SL2) : Mat) 0 1 - 3 * σR (((g : SL2) : Mat) 1 0) =
        -(((g' : SL2) : Mat) 0 1 - ((g : SL2) : Mat) 0 1) +
          3 * σR (((g' : SL2) : Mat) 1 0 - ((g : SL2) : Mat) 1 0) := by
      rw [map_sub, c2]; ring
    rw [e]; exact dvd_add (dvd_neg.2 h01) (dvd_mul_of_dvd_right (σR_dvd h10) _)

end OMA.Disp

open OMA.Disp Filter Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467322.main) := by
  intro hmain
  have h0 := hmain 3 (by decide) LL.{u_1}
  obtain ⟨H, hfin, hcop, hnc, hopen⟩ := h0 GG GG_closed GG_not_solvable
  apply hnc
  have hA : ∀ h ∈ H, (3 : RR) ∣ (h : Mat) 0 1 := by
    intro h hh
    have h1 : (1 : GG) ∈ ((OMA.S_mo_467322.conjugateIntersection
        (GG.map (Matrix.SpecialLinearGroup.toGL.comp KK.subtype)) H).comap
        ((Matrix.SpecialLinearGroup.toGL.comp KK.subtype).comp GG.subtype) : Set GG) :=
      Subgroup.one_mem _
    obtain ⟨n, hn⟩ := (tendsto_seq.eventually (hopen.mem_nhds h1)).exists
    have hn2 : g1G ^ 3 ^ n ∈ (OMA.S_mo_467322.conjugateIntersection
        (GG.map (Matrix.SpecialLinearGroup.toGL.comp KK.subtype)) H).comap
        ((Matrix.SpecialLinearGroup.toGL.comp KK.subtype).comp GG.subtype) := hn
    clear hn
    have hn := Subgroup.mem_comap.1 hn2
    unfold OMA.S_mo_467322.conjugateIntersection at hn
    rw [Subgroup.mem_iInf] at hn
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.1 (hn ⟨h, hh⟩)
    obtain ⟨z, hz, rfl⟩ := Subgroup.mem_map.1 hy
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hyx
    have hm := congrArg Units.val hyx
    simp only [Units.val_mul, MonoidHom.comp_apply, Subgroup.coe_subtype,
      Matrix.SpecialLinearGroup.coe_GL_coe_matrix] at hm
    rw [g1G_pow] at hm
    have hzM : ((z : SL2) : Mat) = ((h⁻¹ : GL (Fin 2) RR) : Mat) * g1 ^ (3 ^ n) * (h : Mat) := by
      rw [← hm]
      simp only [← mul_assoc, Units.inv_mul, one_mul]
      rw [mul_assoc, Units.inv_mul, mul_one]
    have hc : gcond (((h⁻¹ : GL (Fin 2) RR) : Mat) * g1 ^ (3 ^ n) * (h : Mat)) := by
      rw [← hzM]; exact hz
    obtain ⟨Z, hZ1, hZ2⟩ := seq_decomp n
    exact lemA_mat _ _ _ Z (n + 1) (Units.inv_mul h) (Units.mul_inv h) hZ1 hZ2 hc
  exact ⟨⟨fun a b => Subtype.ext (H_comm H hcop hA a a.2 b b.2)⟩⟩
