-- Credit: @dynamicwebpaige
import OMAStatements.S_arxiv_2108_03664

namespace OMA.R_arxiv_2108_03664_R1

open OMA.S_arxiv_2108_03664

lemma ofDigits_append (b : ℕ) (l₁ l₂ : List ℕ) :
    Nat.ofDigits b (l₁ ++ l₂) = Nat.ofDigits b l₁ + b ^ l₁.length * Nat.ofDigits b l₂ := by
  induction l₁ with
  | nil => simp [Nat.ofDigits]
  | cons d t ih =>
    simp only [List.cons_append, List.length_cons, Nat.ofDigits, ih, pow_succ]
    ring

lemma base_pow_length_digits_sub_one_le {b a : ℕ} (hb : 2 ≤ b) (ha : 1 ≤ a) :
    b ^ ((Nat.digits b a).length - 1) ≤ a := by
  have hlen : (Nat.digits b a).length = Nat.log b a + 1 :=
    Nat.length_digits b a hb (by omega)
  rw [hlen, Nat.add_sub_cancel]
  exact Nat.pow_log_le_self b (by omega)

lemma floor_mul_pow_succ_eq (b : ℕ) (x : ℝ) (k : ℕ) :
    Int.floor (x * (b : ℝ) ^ (k + 1)) =
      (b : ℤ) * Int.floor (x * (b : ℝ) ^ k) + (positionalDigit b x k : ℤ) := by
  unfold positionalDigit
  have hle : (b : ℤ) * Int.floor (x * (b : ℝ) ^ k) ≤ Int.floor (x * (b : ℝ) ^ (k + 1)) := by
    rw [Int.le_floor]
    push_cast
    have hfl : (Int.floor (x * (b : ℝ) ^ k) : ℝ) ≤ x * (b : ℝ) ^ k := Int.floor_le _
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
    calc
      (b : ℝ) * (Int.floor (x * (b : ℝ) ^ k) : ℝ)
          ≤ (b : ℝ) * (x * (b : ℝ) ^ k) := mul_le_mul_of_nonneg_left hfl hb0
      _ = x * (b : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have hsub : 0 ≤ Int.floor (x * (b : ℝ) ^ (k + 1)) - (b : ℤ) * Int.floor (x * (b : ℝ) ^ k) := by
    omega
  rw [Int.toNat_of_nonneg hsub]
  omega

lemma floor_mul_pow_eq_ofDigits {b : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ∀ ds : List ℕ,
      ds = List.ofFn (fun j : Fin ds.length => positionalDigit b x j.val) →
      Int.floor (x * (b : ℝ) ^ ds.length) = ((Nat.ofDigits b ds.reverse : ℕ) : ℤ) := by
  intro ds
  induction ds using List.reverseRecOn with
  | nil =>
    intro _
    simp only [List.length_nil, pow_zero, mul_one, List.reverse_nil, Nat.ofDigits, Nat.cast_zero]
    exact Int.floor_eq_zero_iff.mpr ⟨hx0.le, hx1⟩
  | append_singleton ds' d ih =>
    intro hds
    have hlen : (ds' ++ [d]).length = ds'.length + 1 := by simp
    have hget_all : ∀ (i : ℕ) (hi : i < (ds' ++ [d]).length),
        (ds' ++ [d])[i] = positionalDigit b x i := by
      intro i hi
      have h := congrArg (fun l => l[i]?) hds
      rw [List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi),
        List.getElem_ofFn] at h
      exact Option.some.inj h
    have hds' : ds' = List.ofFn (fun j : Fin ds'.length => positionalDigit b x j.val) := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        have hi_all : i < (ds' ++ [d]).length := by simp; omega
        have h := hget_all i hi_all
        rw [List.getElem_append_left hi₁] at h
        simpa [List.getElem_ofFn] using h
    have hd : d = positionalDigit b x ds'.length := by
      have hi_all : ds'.length < (ds' ++ [d]).length := by simp
      have h := hget_all ds'.length hi_all
      simpa [List.getElem_append_right le_rfl] using h
    have hih := ih hds'
    rw [hlen, floor_mul_pow_succ_eq, hih, ← hd]
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, Nat.ofDigits]
    push_cast
    ring

lemma prefix_bounds {b : ℕ} {x : ℝ} (ht : IsTrott b x) (n : ℕ) :
    let ds := concatenatedPrefix b x n
    ((Nat.ofDigits b ds.reverse : ℕ) : ℝ) ≤ x * (b : ℝ) ^ ds.length ∧
      x * (b : ℝ) ^ ds.length < ((Nat.ofDigits b ds.reverse : ℕ) : ℝ) + 1 := by
  rcases ht with ⟨_, hx0, hx1, _, hdig⟩
  intro ds
  have hfl : Int.floor (x * (b : ℝ) ^ ds.length) = ((Nat.ofDigits b ds.reverse : ℕ) : ℤ) :=
    floor_mul_pow_eq_ofDigits hx0 hx1 ds (hdig n)
  constructor
  · have h1 : (Int.floor (x * (b : ℝ) ^ ds.length) : ℝ) ≤ x * (b : ℝ) ^ ds.length :=
      Int.floor_le _
    rw [hfl] at h1
    exact_mod_cast h1
  · have h2 : x * (b : ℝ) ^ ds.length < (Int.floor (x * (b : ℝ) ^ ds.length) : ℝ) + 1 :=
      Int.lt_floor_add_one _
    rw [hfl] at h2
    exact_mod_cast h2

lemma inv_ne_int_of_irrational {x : ℝ} (hirr : Irrational x) (k : ℤ) : x⁻¹ ≠ (k : ℝ) := by
  intro h
  have hk0 : k ≠ 0 := by
    intro hk
    rw [hk, Int.cast_zero, inv_eq_zero] at h
    exact hirr.ne_zero h
  have hxeq : x = ((k : ℚ)⁻¹ : ℚ) := by
    have : x = (k : ℝ)⁻¹ := by rw [← h, inv_inv]
    simpa using this
  exact hirr ⟨(k : ℚ)⁻¹, hxeq.symm⟩

lemma continuedDigit_zero_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x) :
    let a₁ := continuedDigit x 0
    1 ≤ a₁ ∧ 1 < x * ((a₁ : ℝ) + 1) ∧ x * (a₁ : ℝ) < 1 := by
  intro a₁
  have hfl0 : Int.floor x = 0 := Int.floor_eq_zero_iff.mpr ⟨hx0.le, hx1⟩
  have hstep1 : completeQuotientStep x = x⁻¹ := by
    simp [completeQuotientStep, hfl0]
  have h1lt : (1 : ℝ) < x⁻¹ := one_lt_inv_iff₀.mpr ⟨hx0, hx1⟩
  have hfl_ge : (1 : ℤ) ≤ Int.floor x⁻¹ := Int.le_floor.mpr (by exact_mod_cast h1lt.le)
  have ha1_eq : (a₁ : ℤ) = Int.floor x⁻¹ := by
    dsimp [a₁, continuedDigit]
    rw [hstep1]
    exact Int.toNat_of_nonneg (by omega)
  have ha1_ge : 1 ≤ a₁ := by omega
  have ha1_le : (a₁ : ℝ) ≤ x⁻¹ := by
    have := Int.floor_le x⁻¹
    rw [← ha1_eq] at this
    exact_mod_cast this
  have ha1_ne : x⁻¹ ≠ (a₁ : ℝ) := by
    simpa using inv_ne_int_of_irrational hirr (a₁ : ℤ)
  have ha1_lt : (a₁ : ℝ) < x⁻¹ := lt_of_le_of_ne ha1_le ha1_ne.symm
  have hlt_a1 : x⁻¹ < (a₁ : ℝ) + 1 := by
    have := Int.lt_floor_add_one x⁻¹
    rw [← ha1_eq] at this
    exact_mod_cast this
  refine ⟨ha1_ge, ?_, ?_⟩
  · have hmul := mul_lt_mul_of_pos_left hlt_a1 hx0
    rwa [mul_inv_cancel₀ hx0.ne'] at hmul
  · have hmul := mul_lt_mul_of_pos_left ha1_lt hx0
    rwa [mul_inv_cancel₀ hx0.ne'] at hmul

lemma continuedDigit_one_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hirr : Irrational x) :
    let a₁ := continuedDigit x 0
    let a₂ := continuedDigit x 1
    1 ≤ a₂ ∧
      1 < (1 - (a₁ : ℝ) * x) * ((a₁ : ℝ) * ((a₂ : ℝ) + 1) + 1) ∧
      (1 - (a₁ : ℝ) * x) * ((a₁ : ℝ) * (a₂ : ℝ) + 1) < 1 := by
  intro a₁ a₂
  have hfl0 : Int.floor x = 0 := Int.floor_eq_zero_iff.mpr ⟨hx0.le, hx1⟩
  have hstep1 : completeQuotientStep x = x⁻¹ := by
    simp [completeQuotientStep, hfl0]
  have h1lt : (1 : ℝ) < x⁻¹ := one_lt_inv_iff₀.mpr ⟨hx0, hx1⟩
  have hfl_ge : (1 : ℤ) ≤ Int.floor x⁻¹ := Int.le_floor.mpr (by exact_mod_cast h1lt.le)
  have ha1_eq : (a₁ : ℤ) = Int.floor x⁻¹ := by
    dsimp [a₁, continuedDigit]
    rw [hstep1]
    exact Int.toNat_of_nonneg (by omega)
  have hstep2 : completeQuotientStep (completeQuotientStep x) = (x⁻¹ - (a₁ : ℝ))⁻¹ := by
    rw [hstep1]
    unfold completeQuotientStep
    rw [← ha1_eq]
    norm_cast
  have hfrac_pos : 0 < x⁻¹ - (a₁ : ℝ) := by
    have hle : (a₁ : ℝ) ≤ x⁻¹ := by
      have := Int.floor_le x⁻¹; rw [← ha1_eq] at this; exact_mod_cast this
    have hne : x⁻¹ ≠ (a₁ : ℝ) := by
      simpa using inv_ne_int_of_irrational hirr (a₁ : ℤ)
    linarith [lt_of_le_of_ne hle hne.symm]
  have hfrac_lt1 : x⁻¹ - (a₁ : ℝ) < 1 := by
    have := Int.lt_floor_add_one x⁻¹
    rw [← ha1_eq] at this
    have : x⁻¹ < (a₁ : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hy_gt1 : (1 : ℝ) < (x⁻¹ - (a₁ : ℝ))⁻¹ := one_lt_inv_iff₀.mpr ⟨hfrac_pos, hfrac_lt1⟩
  have hfl2_ge : (1 : ℤ) ≤ Int.floor (x⁻¹ - (a₁ : ℝ))⁻¹ :=
    Int.le_floor.mpr (by exact_mod_cast hy_gt1.le)
  have ha2_eq : (a₂ : ℤ) = Int.floor (x⁻¹ - (a₁ : ℝ))⁻¹ := by
    dsimp [a₂, continuedDigit]
    rw [hstep2]
    exact Int.toNat_of_nonneg (by omega)
  have ha2_ge : 1 ≤ a₂ := by omega
  have hy_ne : (x⁻¹ - (a₁ : ℝ))⁻¹ ≠ (a₂ : ℝ) := by
    intro h
    have ha2_ne : (a₂ : ℝ) ≠ 0 := by positivity
    have h1 : x⁻¹ - (a₁ : ℝ) = (a₂ : ℝ)⁻¹ := by rw [← h, inv_inv]
    have h2 : x⁻¹ = (a₁ : ℝ) + (a₂ : ℝ)⁻¹ := by linarith
    have h3 : x = (((a₁ : ℚ) + (a₂ : ℚ)⁻¹)⁻¹ : ℚ) := by
      have : x = ((a₁ : ℝ) + (a₂ : ℝ)⁻¹)⁻¹ := by rw [← h2, inv_inv]
      simpa using this
    exact hirr ⟨((a₁ : ℚ) + (a₂ : ℚ)⁻¹)⁻¹, h3.symm⟩
  have ha2_lt : (a₂ : ℝ) < (x⁻¹ - (a₁ : ℝ))⁻¹ := by
    have hle : (a₂ : ℝ) ≤ (x⁻¹ - (a₁ : ℝ))⁻¹ := by
      have := Int.floor_le (x⁻¹ - (a₁ : ℝ))⁻¹; rw [← ha2_eq] at this; exact_mod_cast this
    exact lt_of_le_of_ne hle hy_ne.symm
  have hlt_a2 : (x⁻¹ - (a₁ : ℝ))⁻¹ < (a₂ : ℝ) + 1 := by
    have := Int.lt_floor_add_one (x⁻¹ - (a₁ : ℝ))⁻¹
    rw [← ha2_eq] at this
    exact_mod_cast this
  have hmul1 : (x⁻¹ - (a₁ : ℝ)) * (a₂ : ℝ) < 1 := by
    have h := mul_lt_mul_of_pos_left ha2_lt hfrac_pos
    rwa [mul_inv_cancel₀ hfrac_pos.ne'] at h
  have hmul2 : 1 < (x⁻¹ - (a₁ : ℝ)) * ((a₂ : ℝ) + 1) := by
    have h := mul_lt_mul_of_pos_left hlt_a2 hfrac_pos
    rwa [mul_inv_cancel₀ hfrac_pos.ne'] at h
  have hsub : (x⁻¹ - (a₁ : ℝ)) * x = 1 - (a₁ : ℝ) * x := by
    rw [sub_mul, inv_mul_cancel₀ hx0.ne']
  refine ⟨ha2_ge, ?_, ?_⟩
  · have h := mul_lt_mul_of_pos_right hmul2 hx0
    have h' : x < (1 - (a₁ : ℝ) * x) * ((a₂ : ℝ) + 1) := by
      calc
        x = 1 * x := (one_mul x).symm
        _ < (x⁻¹ - (a₁ : ℝ)) * ((a₂ : ℝ) + 1) * x := h
        _ = (x⁻¹ - (a₁ : ℝ)) * x * ((a₂ : ℝ) + 1) := by ring
        _ = (1 - (a₁ : ℝ) * x) * ((a₂ : ℝ) + 1) := by rw [hsub]
    have ha1_pos : (0 : ℝ) < (a₁ : ℝ) := by
      have : 1 ≤ a₁ := by omega
      positivity
    have h'' := mul_lt_mul_of_pos_left h' ha1_pos
    nlinarith
  · have h := mul_lt_mul_of_pos_right hmul1 hx0
    have h' : (1 - (a₁ : ℝ) * x) * (a₂ : ℝ) < x := by
      calc
        (1 - (a₁ : ℝ) * x) * (a₂ : ℝ)
            = (x⁻¹ - (a₁ : ℝ)) * x * (a₂ : ℝ) := by rw [hsub]
        _ = (x⁻¹ - (a₁ : ℝ)) * (a₂ : ℝ) * x := by ring
        _ < 1 * x := h
        _ = x := one_mul x
    have ha1_pos : (0 : ℝ) < (a₁ : ℝ) := by
      have : 1 ≤ a₁ := by omega
      positivity
    have h'' := mul_lt_mul_of_pos_left h' ha1_pos
    nlinarith

lemma concatenatedPrefix_one (b : ℕ) (x : ℝ) :
    concatenatedPrefix b x 1 = (Nat.digits b (continuedDigit x 0)).reverse := by
  simp [concatenatedPrefix]

lemma concatenatedPrefix_two (b : ℕ) (x : ℝ) :
    concatenatedPrefix b x 2 =
      (Nat.digits b (continuedDigit x 0)).reverse ++
        (Nat.digits b (continuedDigit x 1)).reverse := by
  simp [concatenatedPrefix, List.ofFn_succ]

lemma stage1_pinning {b : ℕ} {x : ℝ} (ht : IsTrott b x) :
    let a₁ := continuedDigit x 0
    (Nat.digits b a₁).length = 1 ∧ a₁ ^ 2 < b ∧ b < (a₁ + 1) ^ 2 ∧ a₁ = Nat.sqrt b := by
  rcases ht with ⟨hb, hx0, hx1, hirr, hdig⟩
  intro a₁
  have ⟨ha1_ge, hx_gt, hx_lt⟩ := continuedDigit_zero_bounds hx0 hx1 hirr
  have hpb := prefix_bounds ⟨hb, hx0, hx1, hirr, hdig⟩ 1
  rw [concatenatedPrefix_one] at hpb
  simp only [List.reverse_reverse, List.length_reverse] at hpb
  rw [Nat.ofDigits_digits b a₁] at hpb
  set L₁ := (Nat.digits b a₁).length
  have hL1_pos : 1 ≤ L₁ := by
    have hne : Nat.digits b a₁ ≠ [] := by
      intro h
      have := Nat.ofDigits_digits b a₁
      rw [h] at this
      simp [Nat.ofDigits] at this
      omega
    exact List.length_pos_of_ne_nil hne
  have hbL_pos : (0 : ℝ) < (b : ℝ) ^ L₁ := by positivity
  have ha1_pos : (0 : ℝ) < (a₁ : ℝ) := by positivity
  have hsq_lt : a₁ ^ 2 < b ^ L₁ := by
    have hR : ((a₁ : ℝ) ^ 2) < (b : ℝ) ^ L₁ := by
      calc
        (a₁ : ℝ) ^ 2 = (a₁ : ℝ) * (a₁ : ℝ) := sq (a₁ : ℝ)
        _ ≤ (x * (b : ℝ) ^ L₁) * (a₁ : ℝ) := mul_le_mul_of_nonneg_right hpb.1 ha1_pos.le
        _ = (x * (a₁ : ℝ)) * (b : ℝ) ^ L₁ := by ring
        _ < 1 * (b : ℝ) ^ L₁ := mul_lt_mul_of_pos_right hx_lt hbL_pos
        _ = (b : ℝ) ^ L₁ := one_mul _
    exact_mod_cast hR
  have hlt_sq : b ^ L₁ < (a₁ + 1) ^ 2 := by
    have hR : (b : ℝ) ^ L₁ < ((a₁ + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      calc
        (b : ℝ) ^ L₁ = 1 * (b : ℝ) ^ L₁ := (one_mul _).symm
        _ < (x * ((a₁ : ℝ) + 1)) * (b : ℝ) ^ L₁ := mul_lt_mul_of_pos_right hx_gt hbL_pos
        _ = (x * (b : ℝ) ^ L₁) * ((a₁ : ℝ) + 1) := by ring
        _ < ((a₁ : ℝ) + 1) * ((a₁ : ℝ) + 1) := mul_lt_mul_of_pos_right hpb.2 (by positivity)
        _ = ((a₁ : ℝ) + 1) ^ 2 := (sq _).symm
    exact_mod_cast hR
  have hL1_eq : L₁ = 1 := by
    by_contra hne
    have h2 : 2 ≤ L₁ := by omega
    have hpow_le : b ^ (L₁ - 1) ≤ a₁ := base_pow_length_digits_sub_one_le hb ha1_ge
    have hsq_pow : b ^ (2 * (L₁ - 1)) ≤ a₁ ^ 2 := by
      calc
        b ^ (2 * (L₁ - 1)) = (b ^ (L₁ - 1)) ^ 2 := by rw [pow_mul']
        _ ≤ a₁ ^ 2 := Nat.pow_le_pow_left hpow_le 2
    have hlt_pow : b ^ (2 * (L₁ - 1)) < b ^ L₁ := lt_of_le_of_lt hsq_pow hsq_lt
    have hexp : 2 * (L₁ - 1) < L₁ := (Nat.pow_lt_pow_iff_right (by omega : 1 < b)).mp hlt_pow
    omega
  rw [hL1_eq, pow_one] at hsq_lt hlt_sq
  have hsqrt : a₁ = Nat.sqrt b := by
    have hle : a₁ ≤ Nat.sqrt b := Nat.le_sqrt.mpr (by nlinarith)
    have hlt : Nat.sqrt b < a₁ + 1 := Nat.sqrt_lt.mpr (by nlinarith)
    omega
  exact ⟨hL1_eq, hsq_lt, hlt_sq, hsqrt⟩

lemma stage2_digit_bounds {b : ℕ} {x : ℝ} (ht : IsTrott b x) :
    let a₁ := continuedDigit x 0
    let a₂ := continuedDigit x 1
    let L := (Nat.digits b a₂).length
    1 ≤ L ∧
      (a₁ : ℝ) * (b : ℝ) ^ L + (a₂ : ℝ) ≤ x * (b : ℝ) ^ (L + 1) ∧
      x * (b : ℝ) ^ (L + 1) < (a₁ : ℝ) * (b : ℝ) ^ L + (a₂ : ℝ) + 1 := by
  have h1 := stage1_pinning ht
  rcases ht with ⟨hb, hx0, hx1, hirr, hdig⟩
  have h2 := continuedDigit_one_bounds hx0 hx1 hirr
  intro a₁ a₂ L
  have hL_pos : 1 ≤ L := by
    have hne : Nat.digits b a₂ ≠ [] := by
      intro h
      have := Nat.ofDigits_digits b a₂
      rw [h] at this
      simp [Nat.ofDigits] at this
      have := h2.1
      omega
    exact List.length_pos_of_ne_nil hne
  have hpb := prefix_bounds ⟨hb, hx0, hx1, hirr, hdig⟩ 2
  dsimp only at hpb
  rw [concatenatedPrefix_two] at hpb
  have h1_len : (Nat.digits b a₁).length = 1 := h1.1
  have hlen : ((Nat.digits b a₁).reverse ++ (Nat.digits b a₂).reverse).length = L + 1 := by
    rw [List.length_append, List.length_reverse, List.length_reverse, h1_len, add_comm]
  have hval :
      Nat.ofDigits b ((Nat.digits b a₁).reverse ++ (Nat.digits b a₂).reverse).reverse =
        a₁ * b ^ L + a₂ := by
    rw [List.reverse_append, List.reverse_reverse, List.reverse_reverse, ofDigits_append,
      Nat.ofDigits_digits, Nat.ofDigits_digits]
    simp only [L]
    ring
  rw [hlen, hval] at hpb
  push_cast at hpb
  exact ⟨hL_pos, hpb.1, hpb.2⟩

lemma stage2_residual_bounds {b : ℕ} {x : ℝ} (ht : IsTrott b x) :
    let a₁ := continuedDigit x 0
    let a₂ := continuedDigit x 1
    let L := (Nat.digits b a₂).length
    let r := b - a₁ ^ 2
    let η := 1 - (a₁ : ℝ) * x
    η * (b : ℝ) ^ (L + 1) ≤ (r : ℝ) * (b : ℝ) ^ L - (a₁ : ℝ) * (a₂ : ℝ) ∧
      (r : ℝ) * (b : ℝ) ^ L - (a₁ : ℝ) * (a₂ : ℝ) < (a₁ : ℝ) + η * (b : ℝ) ^ (L + 1) := by
  have h1 := stage1_pinning ht
  have h2 := stage2_digit_bounds ht
  rcases ht with ⟨hb, hx0, hx1, hirr, _⟩
  have h0 := continuedDigit_zero_bounds hx0 hx1 hirr
  intro a₁ a₂ L r η
  have ha1_pos : (0 : ℝ) < (a₁ : ℝ) := by
    have := h0.1; positivity
  have hr_cast : (r : ℝ) = (b : ℝ) - (a₁ : ℝ) ^ 2 := by
    have hsq : a₁ ^ 2 ≤ b := h1.2.1.le
    dsimp [r]
    rw [Nat.cast_sub hsq]
    push_cast
    rfl
  have hid :
      (a₁ : ℝ) * (x * (b : ℝ) ^ (L + 1) - ((a₁ : ℝ) * (b : ℝ) ^ L + (a₂ : ℝ))) =
        (r : ℝ) * (b : ℝ) ^ L - (a₁ : ℝ) * (a₂ : ℝ) - η * (b : ℝ) ^ (L + 1) := by
    rw [hr_cast]
    dsimp [η]
    rw [pow_succ]
    ring
  have hlow : 0 ≤ (a₁ : ℝ) * (x * (b : ℝ) ^ (L + 1) - ((a₁ : ℝ) * (b : ℝ) ^ L + (a₂ : ℝ))) :=
    mul_nonneg ha1_pos.le (by linarith [h2.2.1])
  have hhi : (a₁ : ℝ) * (x * (b : ℝ) ^ (L + 1) - ((a₁ : ℝ) * (b : ℝ) ^ L + (a₂ : ℝ))) < (a₁ : ℝ) := by
    have hdiff : x * (b : ℝ) ^ (L + 1) - ((a₁ : ℝ) * (b : ℝ) ^ L + (a₂ : ℝ)) < 1 := by
      linarith [h2.2.2]
    nlinarith
  rw [hid] at hlow hhi
  exact ⟨by linarith, by linarith⟩

lemma stage2_length_lt {b c : ℕ} {x : ℝ} (hbc : b < c)
    (htb : IsTrott b x) (htc : IsTrott c x) :
    (Nat.digits c (continuedDigit x 1)).length < (Nat.digits b (continuedDigit x 1)).length := by
  have h1b := stage1_pinning htb
  have h2b := stage2_digit_bounds htb
  have h2c := stage2_digit_bounds htc
  rcases htb with ⟨hb, hx0, hx1, hirr, _⟩
  rcases htc with ⟨hc, _, _, _, _⟩
  have h0 := continuedDigit_zero_bounds hx0 hx1 hirr
  set a₁ := continuedDigit x 0
  set a₂ := continuedDigit x 1
  set Lb := (Nat.digits b a₂).length
  set Lc := (Nat.digits c a₂).length
  by_contra hle
  push Not at hle
  have hpow_lt : b ^ Lb < c ^ Lc := by
    calc
      b ^ Lb < c ^ Lb := Nat.pow_lt_pow_left hbc (by omega)
      _ ≤ c ^ Lc := Nat.pow_le_pow_right (by omega) hle
  have hbL_pos : (0 : ℝ) < (b : ℝ) ^ Lb := by positivity
  have hcL_pos : (0 : ℝ) < (c : ℝ) ^ Lc := by positivity
  have hbx : (a₁ : ℝ) + (a₂ : ℝ) / (b : ℝ) ^ Lb ≤ (b : ℝ) * x := by
    have h := h2b.2.1
    rw [pow_succ] at h
    have hdiv := (div_le_iff₀ hbL_pos).mpr (show (a₁ : ℝ) * (b : ℝ) ^ Lb + (a₂ : ℝ) ≤ ((b : ℝ) * x) * (b : ℝ) ^ Lb by linarith)
    have heq : ((a₁ : ℝ) * (b : ℝ) ^ Lb + (a₂ : ℝ)) / (b : ℝ) ^ Lb = (a₁ : ℝ) + (a₂ : ℝ) / (b : ℝ) ^ Lb := by
      rw [add_div, mul_div_cancel_right₀ _ hbL_pos.ne']
    linarith
  have hcx : (c : ℝ) * x < (a₁ : ℝ) + ((a₂ : ℝ) + 1) / (c : ℝ) ^ Lc := by
    have h := h2c.2.2
    rw [pow_succ] at h
    have hdiv := (lt_div_iff₀ hcL_pos).mpr (show ((c : ℝ) * x) * (c : ℝ) ^ Lc < (a₁ : ℝ) * (c : ℝ) ^ Lc + (a₂ : ℝ) + 1 by linarith)
    have heq : ((a₁ : ℝ) * (c : ℝ) ^ Lc + (a₂ : ℝ) + 1) / (c : ℝ) ^ Lc = (a₁ : ℝ) + ((a₂ : ℝ) + 1) / (c : ℝ) ^ Lc := by
      rw [add_assoc, add_div, mul_div_cancel_right₀ _ hcL_pos.ne']
    linarith
  have hdiff_lt : ((c : ℝ) - (b : ℝ)) * x < ((a₂ : ℝ) + 1) / (c : ℝ) ^ Lc - (a₂ : ℝ) / (b : ℝ) ^ Lb := by
    linarith
  have ha2_div : (a₂ : ℝ) / (c : ℝ) ^ Lc ≤ (a₂ : ℝ) / (b : ℝ) ^ Lb := by
    have hpow_R : (b : ℝ) ^ Lb ≤ (c : ℝ) ^ Lc := by exact_mod_cast hpow_lt.le
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg a₂) hbL_pos hpow_R
  have hc_le_cLc : (c : ℝ) ≤ (c : ℝ) ^ Lc := by
    have : c ^ 1 ≤ c ^ Lc := Nat.pow_le_pow_right (by omega) h2c.1
    simpa using (show ((c ^ 1 : ℕ) : ℝ) ≤ ((c ^ Lc : ℕ) : ℝ) by exact_mod_cast this)
  have h1_div : 1 / (c : ℝ) ^ Lc ≤ 1 / (c : ℝ) :=
    one_div_le_one_div_of_le (by positivity) hc_le_cLc
  have hcb_ge1 : (1 : ℝ) ≤ (c : ℝ) - (b : ℝ) := by
    have : b + 1 ≤ c := hbc
    have : (b : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast this
    linarith
  have hx_lt_inv_c : x < 1 / (c : ℝ) := by
    have h1 : x ≤ ((c : ℝ) - (b : ℝ)) * x := by nlinarith
    have h2 : ((a₂ : ℝ) + 1) / (c : ℝ) ^ Lc - (a₂ : ℝ) / (b : ℝ) ^ Lb ≤ 1 / (c : ℝ) ^ Lc := by
      rw [add_div]
      linarith
    linarith
  have hc_gt : a₁ + 1 < c := by
    have ha1_ge : 1 ≤ a₁ := h0.1
    have hsq : a₁ ^ 2 < b := h1b.2.1
    nlinarith
  have hc_gt_R : (a₁ : ℝ) + 1 < (c : ℝ) := by exact_mod_cast hc_gt
  have hmul : (c : ℝ) * x < 1 := by
    have := (lt_div_iff₀ (show (0 : ℝ) < (c : ℝ) by positivity)).mp hx_lt_inv_c
    linarith
  nlinarith [h0.2.1]

lemma stage2_upper_half_elim {b c : ℕ} {x : ℝ} (hbc : b < c)
    (htb : IsTrott b x) (htc : IsTrott c x) :
    c ≤ (Nat.sqrt b) ^ 2 + Nat.sqrt b := by
  have h1b := stage1_pinning htb
  have h1c := stage1_pinning htc
  have h2b := stage2_digit_bounds htb
  have h2c := stage2_digit_bounds htc
  have hLlt := stage2_length_lt hbc htb htc
  rcases htb with ⟨hb, hx0, hx1, hirr, _⟩
  rcases htc with ⟨hc, _, _, _, hdigc⟩
  have h0 := continuedDigit_zero_bounds hx0 hx1 hirr
  have h1 := continuedDigit_one_bounds hx0 hx1 hirr
  set a₁ := continuedDigit x 0
  set a₂ := continuedDigit x 1
  rw [← h1b.2.2.2]
  by_contra hgt
  push Not at hgt
  have h2_le_Lb : 2 ≤ (Nat.digits b a₂).length := by
    have := h2c.1
    omega
  have hb_le_a2 : b ≤ a₂ := by
    have hpow := base_pow_length_digits_sub_one_le hb h1.1
    have hmono : b ^ 1 ≤ b ^ ((Nat.digits b a₂).length - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one] at hmono
    exact le_trans hmono hpow
  have hpbc1 := prefix_bounds ⟨hc, hx0, hx1, hirr, hdigc⟩ 1
  rw [concatenatedPrefix_one] at hpbc1
  simp only [List.reverse_reverse, List.length_reverse] at hpbc1
  rw [Nat.ofDigits_digits c a₁, h1c.1, pow_one] at hpbc1
  have ha1_pos : (0 : ℝ) < (a₁ : ℝ) := by
    have := h0.1; positivity
  have hxc : (a₁ : ℝ) * x * (c : ℝ) < (a₁ : ℝ) ^ 2 + (a₁ : ℝ) := by
    nlinarith [hpbc1.2]
  have hc_ge : (a₁ : ℝ) ^ 2 + (a₁ : ℝ) + 1 ≤ (c : ℝ) := by
    have : a₁ ^ 2 + a₁ + 1 ≤ c := hgt
    exact_mod_cast this
  have h1_lt : 1 < (1 - (a₁ : ℝ) * x) * (c : ℝ) := by linarith
  have heta_pos : 0 < 1 - (a₁ : ℝ) * x := by linarith [h0.2.2]
  have hprod_lt : (1 - (a₁ : ℝ) * x) * ((a₁ : ℝ) * (a₂ : ℝ) + 1) < (1 - (a₁ : ℝ) * x) * (c : ℝ) :=
    lt_trans h1.2.2 h1_lt
  have hlt_R : (a₁ : ℝ) * (a₂ : ℝ) + 1 < (c : ℝ) :=
    lt_of_mul_lt_mul_left hprod_lt heta_pos.le
  have hlt_nat : a₁ * a₂ + 1 < c := by exact_mod_cast hlt_R
  have hc_le : c ≤ a₁ ^ 2 + 2 * a₁ := by
    have := h1c.2.2.1
    nlinarith
  have ha2_ge : a₁ ^ 2 + 1 ≤ a₂ := by
    have := h1b.2.1
    omega
  have ha1_ge : 1 ≤ a₁ := h0.1
  nlinarith

def H1 : Prop :=
  ∀ (b c : ℕ) (x : ℝ),
    b < c → Nat.sqrt b ≤ 3 →
    (Nat.sqrt b) ^ 2 < b → c ≤ (Nat.sqrt b) ^ 2 + Nat.sqrt b →
    OMA.S_arxiv_2108_03664.IsTrott b x → OMA.S_arxiv_2108_03664.IsTrott c x → False

def H2 : Prop :=
  ∀ (b c : ℕ) (x : ℝ),
    b < c → 4 ≤ Nat.sqrt b →
    (Nat.sqrt b) ^ 2 < b → c ≤ (Nat.sqrt b) ^ 2 + Nat.sqrt b →
    OMA.S_arxiv_2108_03664.IsTrott b x → OMA.S_arxiv_2108_03664.IsTrott c x → False

lemma main_lt (h1 : H1) (h2 : H2) {b c : ℕ} {x : ℝ} (hbc : b < c)
    (htb : IsTrott b x) (htc : IsTrott c x) : False := by
  have h1b := stage1_pinning htb
  have hsq : (Nat.sqrt b) ^ 2 < b := by
    rw [← h1b.2.2.2]
    exact h1b.2.1
  have hup : c ≤ (Nat.sqrt b) ^ 2 + Nat.sqrt b := stage2_upper_half_elim hbc htb htc
  by_cases h3 : Nat.sqrt b ≤ 3
  · exact h1 b c x hbc h3 hsq hup htb htc
  · exact h2 b c x hbc (by omega) hsq hup htb htc

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2108_03664.main := by
  intro h1 h2 b c x hne htb htc
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact main_lt h1 h2 hlt htb htc
  · exact main_lt h1 h2 hlt htc htb

end OMA.R_arxiv_2108_03664_R1
