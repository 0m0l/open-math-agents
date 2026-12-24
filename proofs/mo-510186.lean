import OMAStatements.S_mo_510186
import Mathlib

open Complex Finset
open OMA.S_mo_510186

private lemma norm_char_eq_one_or_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ZMod q) :
    (IsUnit x → ‖χ x‖ = 1) ∧ (¬ IsUnit x → χ x = 0) := by
  constructor
  · intro hx
    obtain ⟨u, rfl⟩ := hx
    have hpow : (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one]
    have hc : χ (u : ZMod q) ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← map_pow, hpow, map_one]
    have hnorm_pow : ‖χ (u : ZMod q)‖ ^ Fintype.card (ZMod q)ˣ = 1 := by
      rw [← norm_pow, hc, norm_one]
    have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp hnorm_pow
  · intro hnx; exact χ.map_nonunit hnx

private lemma conj_char_eq_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ZMod q) :
    starRingEnd ℂ (χ x) = χ⁻¹ x := by
  by_cases hx : IsUnit x
  · have h1 := (norm_char_eq_one_or_zero χ x).1 hx
    have hmul : χ x * starRingEnd ℂ (χ x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; norm_num
    have hmul2 : χ x * χ⁻¹ x = 1 := by
      rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hx]
    have hne : χ x ≠ 0 := by intro h0; rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    exact mul_left_cancel₀ hne (hmul.trans hmul2.symm)
  · rw [(norm_char_eq_one_or_zero χ x).2 hx, map_zero, (norm_char_eq_one_or_zero χ⁻¹ x).2 hx]

private lemma sum_stdAddChar {q : ℕ} [NeZero q] (a : ZMod q) :
    ∑ b : ZMod q, ZMod.stdAddChar (b * a) = if a = 0 then (q : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha; simp [ZMod.card]
  · rw [if_neg ha]
    have hne1 : ZMod.stdAddChar a ≠ 1 := by
      rw [ZMod.stdAddChar_apply]
      intro h1
      have hz : ZMod.toCircle a = 1 := Subtype.ext h1
      have h0 : a = 0 := by
        have hcoe : (ZMod.toCircle a : ℂ) = 1 := congrArg Subtype.val hz
        rw [← ZMod.natCast_zmod_val a, ZMod.toCircle_natCast, Complex.exp_eq_one_iff] at hcoe
        obtain ⟨k, hk⟩ := hcoe
        have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
          mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
        have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
        have hdiv : (a.val : ℂ) = (k : ℂ) * (q : ℂ) := by
          apply mul_left_cancel₀ hpi
          rw [show (2 : ℂ) * Real.pi * Complex.I * (a.val : ℂ) =
              (2 * Real.pi * Complex.I * (a.val : ℂ) / (q : ℂ)) * (q : ℂ) by field_simp [hq_ne], hk]
          ring
        have hint : (a.val : ℤ) = k * (q : ℤ) := by exact_mod_cast hdiv
        have hlt : a.val < q := a.val_lt
        have hk0 : k = 0 := by nlinarith
        have hv0 : a.val = 0 := by rw [hk0, zero_mul] at hint; exact_mod_cast hint
        rw [← ZMod.natCast_zmod_val a, hv0, Nat.cast_zero]
      exact ha h0
    have hshift : ZMod.stdAddChar a * ∑ b : ZMod q, ZMod.stdAddChar (b * a) =
        ∑ b : ZMod q, ZMod.stdAddChar (b * a) := by
      rw [Finset.mul_sum]
      have : ∀ b : ZMod q, ZMod.stdAddChar a * ZMod.stdAddChar (b * a) =
          ZMod.stdAddChar ((b + 1) * a) := fun b ↦ by
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      simp_rw [this]
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) (fun b : ZMod q ↦ ZMod.stdAddChar (b * a))
    exact eq_zero_of_mul_eq_self_left hne1 hshift

private lemma conj_stdAddChar {q : ℕ} [NeZero q] (x : ZMod q) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have hnorm : ‖ZMod.stdAddChar x‖ = 1 := by
    rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _
  have h1 : ZMod.stdAddChar x * starRingEnd ℂ (ZMod.stdAddChar x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have h2 : ZMod.stdAddChar x * ZMod.stdAddChar (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have hne : ZMod.stdAddChar x ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma gaussSum_conj_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) = χ (-1) * gaussSum χ⁻¹ ZMod.stdAddChar := by
  have hinv_prim : χ⁻¹.IsPrimitive := by
    show χ⁻¹.conductor = q
    rw [DirichletCharacter.conductor_inv]; exact hχ
  have h1 : starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) =
      gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift (-1)) := by
    unfold gaussSum
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul, conj_char_eq_inv, conj_stdAddChar]
    congr 1; simp [AddChar.mulShift_apply, mul_comm]
  rw [h1, gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hinv_prim (-1), inv_inv]

private lemma gaussSum_norm_sq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := by
  have hlhs : ∑ b : ZMod q, ((‖gaussSum χ (ZMod.stdAddChar.mulShift b)‖ ^ 2 : ℝ) : ℂ) =
      (q.totient : ℂ) * ((‖gaussSum χ ZMod.stdAddChar‖ ^ 2 : ℝ) : ℂ) := by
    have hterm : ∀ b : ZMod q, gaussSum χ (ZMod.stdAddChar.mulShift b) =
        χ⁻¹ b * gaussSum χ ZMod.stdAddChar := fun b ↦
      gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ b
    simp_rw [hterm, norm_mul, mul_pow, Complex.ofReal_mul, ← Finset.sum_mul]
    congr 1
    calc ∑ b : ZMod q, ((‖χ⁻¹ b‖ ^ 2 : ℝ) : ℂ)
        = ∑ b : ZMod q, if IsUnit b then (1 : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hb : IsUnit b
          · simp [hb, (norm_char_eq_one_or_zero χ⁻¹ b).1 hb]
          · simp [hb, (norm_char_eq_one_or_zero χ⁻¹ b).2 hb]
      _ = ((Finset.univ.filter fun b : ZMod q ↦ IsUnit b).card : ℂ) := by
          simp
      _ = (q.totient : ℂ) := by
          congr 1
          rw [← ZMod.card_units_eq_totient, ← Finset.card_univ]
          exact Finset.card_bij (fun x hx ↦ (mem_filter.mp hx).2.unit)
            (fun _ _ ↦ mem_univ _)
            (fun a ha b hb h ↦ by
              have := congrArg (fun u : (ZMod q)ˣ ↦ (u : ZMod q)) h
              simpa [IsUnit.unit_spec] using this)
            (fun u _ ↦ ⟨(u : ZMod q), mem_filter.mpr ⟨mem_univ _, u.isUnit⟩, by ext; simp [IsUnit.unit_spec]⟩)
  have hrhs : ∑ b : ZMod q, ((‖gaussSum χ (ZMod.stdAddChar.mulShift b)‖ ^ 2 : ℝ) : ℂ) =
      (q : ℂ) * (q.totient : ℂ) := by
    have hsq : ∀ b : ZMod q, ((‖gaussSum χ (ZMod.stdAddChar.mulShift b)‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : ZMod q, ∑ y : ZMod q,
          χ x * χ⁻¹ y * ZMod.stdAddChar (b * (x - y)) := by
      intro b
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      unfold gaussSum
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [map_mul, conj_char_eq_inv, AddChar.mulShift_apply, AddChar.mulShift_apply,
        conj_stdAddChar]
      rw [show χ x * ZMod.stdAddChar (b * x) * (χ⁻¹ y * ZMod.stdAddChar (-(b * y))) =
          χ x * χ⁻¹ y * (ZMod.stdAddChar (b * x) * ZMod.stdAddChar (-(b * y))) by ring,
        ← AddChar.map_add_eq_mul]
      congr 2; ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    calc ∑ x : ZMod q, ∑ b : ZMod q, ∑ y : ZMod q, χ x * χ⁻¹ y * ZMod.stdAddChar (b * (x - y))
        = ∑ x : ZMod q, ∑ y : ZMod q, χ x * χ⁻¹ y * ∑ b : ZMod q, ZMod.stdAddChar (b * (x - y)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.mul_sum]
      _ = ∑ x : ZMod q, χ x * χ⁻¹ x * (q : ℂ) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp_rw [sum_stdAddChar]
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hne; simp [sub_eq_zero, Ne.symm hne]
          · intro h; exact (h (mem_univ x)).elim
      _ = (q : ℂ) * ∑ x : ZMod q, if IsUnit x then (1 : ℂ) else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : IsUnit x
          · rw [if_pos hx, ← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply hx]; ring
          · rw [if_neg hx, (norm_char_eq_one_or_zero χ x).2 hx]; ring
      _ = (q : ℂ) * (q.totient : ℂ) := by
          congr 1
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
          congr 1
          rw [← ZMod.card_units_eq_totient, ← Finset.card_univ]
          exact Finset.card_bij (fun x hx ↦ (mem_filter.mp hx).2.unit)
            (fun _ _ ↦ mem_univ _)
            (fun a ha b hb h ↦ by
              have := congrArg (fun u : (ZMod q)ˣ ↦ (u : ZMod q)) h
              simpa [IsUnit.unit_spec] using this)
            (fun u _ ↦ ⟨(u : ZMod q), mem_filter.mpr ⟨mem_univ _, u.isUnit⟩, by ext; simp [IsUnit.unit_spec]⟩)
  have heq : (q.totient : ℂ) * ((‖gaussSum χ ZMod.stdAddChar‖ ^ 2 : ℝ) : ℂ) =
      (q.totient : ℂ) * (q : ℂ) := by
    rw [← hlhs, hrhs]; ring
  have hphi_ne : (q.totient : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have hc := mul_left_cancel₀ hphi_ne heq
  exact_mod_cast hc

private lemma gaussSum_pair {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) :
    gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar = χ (-1) * (q : ℂ) ∧
    gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ) =
      χ (-1) * (gaussSum χ ZMod.stdAddChar / gaussSum χ⁻¹ ZMod.stdAddChar) ∧
    ‖gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ)‖ = 1 := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hnsq : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = (q : ℝ) := gaussSum_norm_sq χ hχ
  have hmul_conj : gaussSum χ ZMod.stdAddChar * starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) = (q : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnsq]; rfl
  have hneg1_sq : χ (-1) * χ (-1) = 1 := by
    rw [← map_mul]; norm_num
  have hprod : gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar = χ (-1) * (q : ℂ) := by
    rw [gaussSum_conj_eq χ hχ] at hmul_conj
    calc gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar
        = (χ (-1) * χ (-1)) * (gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar) := by
          rw [hneg1_sq, one_mul]
      _ = χ (-1) * (gaussSum χ ZMod.stdAddChar * (χ (-1) * gaussSum χ⁻¹ ZMod.stdAddChar)) := by ring
      _ = χ (-1) * (q : ℂ) := by rw [hmul_conj]
  have hginv_ne : gaussSum χ⁻¹ ZMod.stdAddChar ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hprod
    have hneg1_ne : χ (-1) ≠ 0 := fun h ↦ by rw [h, zero_mul] at hneg1_sq; exact zero_ne_one hneg1_sq
    exact mul_ne_zero hneg1_ne hq_ne hprod.symm
  have hratio : gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ) =
      χ (-1) * (gaussSum χ ZMod.stdAddChar / gaussSum χ⁻¹ ZMod.stdAddChar) := by
    rw [div_eq_iff hq_ne]
    calc gaussSum χ ZMod.stdAddChar ^ 2
        = gaussSum χ ZMod.stdAddChar * (gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar) /
            gaussSum χ⁻¹ ZMod.stdAddChar := by field_simp [hginv_ne]
      _ = gaussSum χ ZMod.stdAddChar * (χ (-1) * (q : ℂ)) / gaussSum χ⁻¹ ZMod.stdAddChar := by
            rw [hprod]
      _ = χ (-1) * (gaussSum χ ZMod.stdAddChar / gaussSum χ⁻¹ ZMod.stdAddChar) * (q : ℂ) := by ring
  have hnorm1 : ‖gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ)‖ = 1 := by
    rw [norm_div, norm_pow, hnsq, Complex.norm_natCast, div_self (Nat.cast_ne_zero.mpr (NeZero.ne q))]
  exact ⟨hprod, hratio, hnorm1⟩

private lemma gaussSum_sq_real {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hreal : χ ^ 2 = 1) :
    gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ) = χ (-1) := by
  have hinv : χ⁻¹ = χ := inv_eq_of_mul_eq_one_right (by simpa [sq] using hreal)
  have hprod := (gaussSum_pair χ hχ).1
  rw [hinv, ← sq] at hprod
  rw [hprod, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne q))]

theorem OMA.solution : type_of% @OMA.S_mo_510186.main := by
  refine ⟨fun q _ χ hχ ↦ gaussSum_pair χ hχ,
    fun q _ χ hχ hr ↦ gaussSum_sq_real χ hχ hr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- unimodularity
    intro N q _ χ eps0 hχ hcop heps
    unfold twistedEps
    have hu : IsUnit (N : ZMod q) := (ZMod.isUnit_iff_coprime N q).mpr hcop
    rw [norm_mul, norm_mul, (norm_char_eq_one_or_zero χ _).1 hu,
      (gaussSum_pair χ hχ).2.2, heps, one_mul, one_mul]
  · -- quadratic twist sign
    intro N q _ χ eps0 hχ hreal
    unfold twistedEps
    rw [gaussSum_sq_real χ hχ hreal, ← map_mul]
    congr 2; ring
  · -- double twist inversion
    intro N q _ χ eps0 hχ hcop
    have hinv_prim : χ⁻¹.IsPrimitive := by
      show χ⁻¹.conductor = q
      rw [DirichletCharacter.conductor_inv]; exact hχ
    have hu : IsUnit (N : ZMod q) := (ZMod.isUnit_iff_coprime N q).mpr hcop
    have hchi_inv : χ⁻¹ (N : ZMod q) * χ (N : ZMod q) = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]
    have hprod := (gaussSum_pair χ hχ).1
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have hgs_prod : (gaussSum χ⁻¹ ZMod.stdAddChar ^ 2 / (q : ℂ)) *
        (gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ)) = 1 := by
      have : (gaussSum χ⁻¹ ZMod.stdAddChar ^ 2 / (q : ℂ)) *
          (gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ)) =
          (gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar) ^ 2 / (q : ℂ) ^ 2 := by ring
      rw [this, hprod, mul_pow, sq, ← map_mul, show (-1 : ZMod q) * (-1) = 1 by norm_num, map_one,
        one_mul, div_self (pow_ne_zero 2 hq_ne)]
    unfold twistedEps
    calc χ⁻¹ (N : ZMod q) * (gaussSum χ⁻¹ ZMod.stdAddChar ^ 2 / (q : ℂ)) *
          (χ (N : ZMod q) * (gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ)) * eps0)
        = (χ⁻¹ (N : ZMod q) * χ (N : ZMod q)) *
          ((gaussSum χ⁻¹ ZMod.stdAddChar ^ 2 / (q : ℂ)) *
            (gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ))) * eps0 := by ring
      _ = eps0 := by rw [hchi_inv, hgs_prod, one_mul, one_mul]
  · -- trivial character q = 1
    intro N eps0
    unfold twistedEps gaussSum
    have h1 : (1 : DirichletCharacter ℂ 1) (N : ZMod 1) = 1 := by
      rw [Subsingleton.elim (N : ZMod 1) 1, map_one]
    have hg : ∑ x : ZMod 1, (1 : DirichletCharacter ℂ 1) x * ZMod.stdAddChar x = 1 := by
      rw [show (Finset.univ : Finset (ZMod 1)) = {0} by decide, Finset.sum_singleton]
      have hc : (1 : DirichletCharacter ℂ 1) 0 = 1 := by
        rw [Subsingleton.elim (0 : ZMod 1) 1, map_one]
      rw [hc, AddChar.map_zero_eq_one, mul_one]
    rw [h1, hg]; norm_num
  · -- general nebentypus ψ
    intro N q _ _ ψ χ eps0 hχ hcop
    refine ⟨?_, ?_⟩
    · unfold twistedEpsNeb twistedEps
      have huN : IsUnit (q : ZMod N) := (ZMod.isUnit_iff_coprime q N).mpr hcop.symm
      rw [MulChar.one_apply huN, mul_one]
    · have huq : IsUnit (N : ZMod q) := (ZMod.isUnit_iff_coprime N q).mpr hcop
      have huN : IsUnit (q : ZMod N) := (ZMod.isUnit_iff_coprime q N).mpr hcop.symm
      have hchi_inv : χ⁻¹ (N : ZMod q) * χ (N : ZMod q) = 1 := by
        rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply huq]
      have hpsi_inv : ψ⁻¹ (q : ZMod N) * ψ (q : ZMod N) = 1 := by
        rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply huN]
      have hprod := (gaussSum_pair χ hχ).1
      have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      have hgs_prod : (gaussSum χ⁻¹ ZMod.stdAddChar ^ 2 / (q : ℂ)) *
          (gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ)) = 1 := by
        have : (gaussSum χ⁻¹ ZMod.stdAddChar ^ 2 / (q : ℂ)) *
            (gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ)) =
            (gaussSum χ ZMod.stdAddChar * gaussSum χ⁻¹ ZMod.stdAddChar) ^ 2 / (q : ℂ) ^ 2 := by ring
        rw [this, hprod, mul_pow, sq, ← map_mul, show (-1 : ZMod q) * (-1) = 1 by norm_num, map_one,
          one_mul, div_self (pow_ne_zero 2 hq_ne)]
      unfold twistedEpsNeb
      calc χ⁻¹ (N : ZMod q) * ψ⁻¹ (q : ZMod N) * (gaussSum χ⁻¹ ZMod.stdAddChar ^ 2 / (q : ℂ)) *
            (χ (N : ZMod q) * ψ (q : ZMod N) * (gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ)) * eps0)
          = (χ⁻¹ (N : ZMod q) * χ (N : ZMod q)) * (ψ⁻¹ (q : ZMod N) * ψ (q : ZMod N)) *
            ((gaussSum χ⁻¹ ZMod.stdAddChar ^ 2 / (q : ℂ)) *
              (gaussSum χ ZMod.stdAddChar ^ 2 / (q : ℂ))) * eps0 := by ring
        _ = eps0 := by rw [hchi_inv, hpsi_inv, hgs_prod]; ring
  · -- concrete witness χ₃
    intro N eps0
    have hchi3_val : ∀ x : ZMod 3,
        chi3 x = if x = 0 then 0 else if x = 1 then 1 else -1 := by
      intro x
      change ((quadraticChar (ZMod 3) x : ℤ) : ℂ) = _
      have hq : quadraticChar (ZMod 3) x = if x = 0 then 0 else if x = 1 then 1 else -1 := by
        fin_cases x
        · exact quadraticChar_zero
        · change quadraticChar (ZMod 3) 1 = if (1 : ZMod 3) = 0 then 0 else if (1 : ZMod 3) = 1 then 1 else -1
          rw [if_neg (by decide : (1 : ZMod 3) ≠ 0), if_pos rfl]
          exact (quadraticChar_one_iff_isSquare (by decide : (1 : ZMod 3) ≠ 0)).mpr ⟨1, (mul_one 1).symm⟩
        · have hns : ¬ IsSquare (2 : ZMod 3) := by
            rintro ⟨r, hr⟩
            have : ∀ t : ZMod 3, t * t ≠ 2 := by decide
            exact this r hr.symm
          have hne1 : quadraticChar (ZMod 3) 2 ≠ 1 := fun h ↦
            hns ((quadraticChar_one_iff_isSquare (by decide : (2 : ZMod 3) ≠ 0)).mp h)
          have hneg : quadraticChar (ZMod 3) 2 = -1 :=
            (quadraticChar_eq_neg_one_iff_not_one (by decide : (2 : ZMod 3) ≠ 0)).mpr hne1
          change quadraticChar (ZMod 3) 2 = if (2 : ZMod 3) = 0 then 0 else if (2 : ZMod 3) = 1 then 1 else -1
          rw [if_neg (by decide : (2 : ZMod 3) ≠ 0), if_neg (by decide : (2 : ZMod 3) ≠ 1)]
          exact hneg
      rw [hq]; split_ifs <;> norm_num
    have hchi3_sq : chi3 ^ 2 = 1 := by
      ext x
      rw [sq, MulChar.mul_apply, hchi3_val]
      have hcases : ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
      rcases hcases (x : ZMod 3) with h0 | h1 | h2
      · exact absurd h0 x.isUnit.ne_zero
      · rw [h1, if_neg (by decide : (1 : ZMod 3) ≠ 0), if_pos rfl, mul_one, map_one]
      · rw [h2, if_neg (by decide : (2 : ZMod 3) ≠ 0), if_neg (by decide : (2 : ZMod 3) ≠ 1),
          MulChar.one_apply (by decide : IsUnit (2 : ZMod 3))]
        norm_num
    have hchi3_ne1 : chi3 ≠ 1 := by
      intro h
      have := congrArg (fun χ : DirichletCharacter ℂ 3 ↦ χ 2) h
      rw [hchi3_val 2] at this
      have h1 : (1 : DirichletCharacter ℂ 3) 2 = 1 := MulChar.one_apply (by decide : IsUnit (2 : ZMod 3))
      rw [h1, if_neg (by decide : (2 : ZMod 3) ≠ 0), if_neg (by decide : (2 : ZMod 3) ≠ 1)] at this
      norm_num at this
    have hprim : chi3.IsPrimitive := by
      show chi3.conductor = 3
      have hdvd : chi3.conductor ∣ 3 := DirichletCharacter.conductor_dvd_level chi3
      have hcases : chi3.conductor = 1 ∨ chi3.conductor = 3 :=
        (Nat.dvd_prime Nat.prime_three).mp hdvd
      rcases hcases with h1 | h3
      · exfalso
        have hf : chi3.FactorsThrough 1 := by
          rw [← h1]; exact DirichletCharacter.factorsThrough_conductor chi3
        obtain ⟨hdvd1, χ₀, hχ₀⟩ := hf
        have hχ₀_one : χ₀ = 1 := by
          ext u
          rw [Subsingleton.elim u 1, Units.val_one, map_one, map_one]
        rw [hχ₀_one, map_one] at hχ₀
        exact hchi3_ne1 hχ₀
      · exact h3
    have hneg1 : chi3 (-1) = -1 := by
      rw [hchi3_val (-1), if_neg (by decide : (-1 : ZMod 3) ≠ 0), if_neg (by decide : (-1 : ZMod 3) ≠ 1)]
    have hgs_sq : gaussSum chi3 ZMod.stdAddChar ^ 2 = -3 := by
      have h := gaussSum_sq_real chi3 hprim hchi3_sq
      push_cast at h
      rw [hneg1, div_eq_iff (by norm_num : (3 : ℂ) ≠ 0)] at h
      simpa using h
    refine ⟨hprim, hgs_sq, ?_⟩
    unfold twistedEps
    rw [hgs_sq]; ring
