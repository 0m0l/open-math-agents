import OMAReductions.R_arxiv_2210_03789_R1

-- Credit: @dynamicwebpaige
/-!
# Proof of H1 for arxiv-2210.03789.R1

We prove Theorem 1.1 of McDonald, Sahay, and Wyman: for every `ε > 0`, every sufficiently large
finite field `F` of odd characteristic contains a subset `Y` shattered by nonzero squares of size
at least `(1 / 2 - ε) log₂ |F|`.

The proof is completely elementary and self-contained via the second moment of quadratic character
sums over `k`-tuples and Cauchy-Schwarz, without invoking the Weil bound.
-/

namespace OMA.Proof_arxiv_2210_03789_R1_H1

section Character

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Real-valued quadratic character on a finite field. -/
private def chi (x : F) : ℝ := (quadraticChar F x : ℝ)

private lemma chi_zero : chi (0 : F) = 0 := by
  simp [chi]

private lemma chi_one : chi (1 : F) = 1 := by
  simp [chi]

private lemma chi_mul (a b : F) : chi (a * b) = chi a * chi b := by
  simp [chi, map_mul]

private lemma chi_sq_of_ne_zero {a : F} (ha : a ≠ 0) : chi (a ^ 2) = 1 := by
  simp [chi, quadraticChar_sq_one' ha]

private lemma chi_dichotomy {a : F} (ha : a ≠ 0) : chi a = 1 ∨ chi a = -1 := by
  rcases quadraticChar_dichotomy ha with h | h <;> simp [chi, h]

private lemma chi_eq_one_iff_isSquare {a : F} (ha : a ≠ 0) : chi a = 1 ↔ IsSquare a := by
  rw [← quadraticChar_one_iff_isSquare ha]
  simp [chi]

private lemma sum_chi_eq_zero (hF : ringChar F ≠ 2) : ∑ x : F, chi x = 0 := by
  have h : (∑ x : F, (quadraticChar F x : ℝ)) = ((∑ x : F, quadraticChar F x : ℤ) : ℝ) := by
    push_cast
    rfl
  rw [show (∑ x : F, chi x) = ∑ x : F, (quadraticChar F x : ℝ) from rfl, h,
    quadraticChar_sum_zero hF, Int.cast_zero]

/-- Orthogonality of shifted quadratic characters for distinct shifts. -/
private lemma sum_chi_mul_sub (hF : ringChar F ≠ 2) {x₁ x₂ : F} (hne : x₁ ≠ x₂) :
    ∑ u : F, chi ((u - x₁) * (u - x₂)) = -1 := by
  have hx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₂)]
  have hzero : chi ((x₂ - x₁) * (x₂ - x₂)) = 0 := by
    rw [sub_self, mul_zero, chi_zero]
  rw [hzero, zero_add]
  have hbij :
      ∑ u ∈ Finset.univ.erase x₂, chi ((u - x₁) * (u - x₂)) =
        ∑ v ∈ Finset.univ.erase (1 : F), chi v := by
    refine Finset.sum_bij (fun u _ => 1 + (x₂ - x₁) * (u - x₂)⁻¹) ?_ ?_ ?_ ?_
    · intro u hu
      have hu' : u - x₂ ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hu)
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h1
      have h0 : (x₂ - x₁) * (u - x₂)⁻¹ = 0 := by
        have := congrArg (fun z : F => z - 1) h1
        simpa using this
      exact mul_ne_zero hx (inv_ne_zero hu') h0
    · intro u₁ _hu₁ u₂ _hu₂ h
      have h1 : (x₂ - x₁) * (u₁ - x₂)⁻¹ = (x₂ - x₁) * (u₂ - x₂)⁻¹ := add_left_cancel h
      have h2 : (u₁ - x₂)⁻¹ = (u₂ - x₂)⁻¹ := mul_left_cancel₀ hx h1
      have h3 : u₁ - x₂ = u₂ - x₂ := inv_injective h2
      exact sub_left_inj.mp h3
    · intro v hv
      have hv' : v - 1 ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hv)
      refine ⟨x₂ + (x₂ - x₁) * (v - 1)⁻¹, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro h
        have h0 : (x₂ - x₁) * (v - 1)⁻¹ = 0 := by
          have := congrArg (fun z : F => z - x₂) h
          simpa using this
        exact mul_ne_zero hx (inv_ne_zero hv') h0
      · have hsub : x₂ + (x₂ - x₁) * (v - 1)⁻¹ - x₂ = (x₂ - x₁) * (v - 1)⁻¹ :=
          add_sub_cancel_left _ _
        rw [hsub]
        field_simp [hx, hv']
        ring
    · intro u hu
      have hu' : u - x₂ ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hu)
      have halg : (u - x₁) * (u - x₂) = (1 + (x₂ - x₁) * (u - x₂)⁻¹) * (u - x₂) ^ 2 := by
        field_simp [hu']
        ring
      rw [halg, chi_mul, chi_sq_of_ne_zero hu', mul_one]
  rw [hbij]
  have htot := sum_chi_eq_zero hF
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : F)), chi_one] at htot
  linarith

private lemma sum_chi_mul_sub_self (x : F) :
    ∑ u : F, chi ((u - x) * (u - x)) = (Fintype.card F : ℝ) - 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
  have hzero : chi ((x - x) * (x - x)) = 0 := by
    rw [sub_self, mul_zero, chi_zero]
  rw [hzero, zero_add]
  have hconst : ∑ u ∈ Finset.univ.erase x, chi ((u - x) * (u - x)) =
      ∑ _u ∈ Finset.univ.erase x, (1 : ℝ) := by
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' : u - x ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hu)
    rw [← sq, chi_sq_of_ne_zero hu']
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

end Character

section SecondMoment

private lemma sum_prod_comp {F : Type} [Fintype F] {k : ℕ} (g : F → ℝ) (I : Finset (Fin k)) :
    ∑ y : Fin k → F, ∏ i ∈ I, g (y i) =
      (Fintype.card F : ℝ) ^ (k - I.card) * (∑ u : F, g u) ^ I.card := by
  have hrewrite :
      ∑ y : Fin k → F, ∏ i ∈ I, g (y i) =
        ∑ y : Fin k → F, ∏ i : Fin k, (if i ∈ I then g (y i) else 1) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  rw [hrewrite]
  have hpi :
      ∑ y : Fin k → F, ∏ i : Fin k, (if i ∈ I then g (y i) else 1) =
        ∏ i : Fin k, ∑ u : F, (if i ∈ I then g u else 1) := by
    have h := Finset.sum_prod_piFinset (Finset.univ : Finset F)
      (fun (i : Fin k) (u : F) => if i ∈ I then g u else 1)
    simpa [Fintype.piFinset_univ] using h
  rw [hpi]
  have hsplit :
      ∏ i : Fin k, ∑ u : F, (if i ∈ I then g u else 1) =
        ∏ i : Fin k, (if i ∈ I then ∑ u : F, g u else (Fintype.card F : ℝ)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · rfl
    · simp
  rw [hsplit, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard1 : (Finset.univ.filter (fun i : Fin k => i ∈ I)).card = I.card := by
    congr 1
    ext i
    simp
  have hcard2 : (Finset.univ.filter (fun i : Fin k => i ∉ I)).card = k - I.card := by
    have hfilt : Finset.univ.filter (fun i : Fin k => i ∉ I) = Iᶜ := by
      ext i
      simp
    rw [hfilt, Finset.card_compl, Fintype.card_fin]
  rw [hcard1, hcard2, mul_comm]

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Sum of squared character correlations over all nonempty subsets of coordinates. -/
private noncomputable def T {k : ℕ} (y : Fin k → F) : ℝ :=
  ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
    (∑ x : F, ∏ i ∈ I, chi (y i - x)) ^ 2

private lemma T_nonneg {k : ℕ} (y : Fin k → F) : 0 ≤ T y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma elem_pow_ineq {q : ℝ} (hq : 2 ≤ q) {m : ℕ} (hm : 1 ≤ m) :
    q * ((q - 1) ^ m + (q - 1) * (-1 : ℝ) ^ m) ≤ q ^ (m + 1) := by
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 1 ≤ q - 1 := by linarith
  cases m with
  | zero => omega
  | succ r =>
    cases r with
    | zero =>
      have : (q - 1) ^ 1 + (q - 1) * (-1 : ℝ) ^ 1 = 0 := by ring
      rw [this, mul_zero]
      positivity
    | succ s =>
      have hneg : (-1 : ℝ) ^ (s + 2) ≤ 1 := by
        rcases Nat.even_or_odd (s + 2) with h | h
        · rw [h.neg_one_pow]
        · rw [h.neg_one_pow]; norm_num
      have h1 : (q - 1) * (-1 : ℝ) ^ (s + 2) ≤ q - 1 := by nlinarith
      have h2 : q - 1 ≤ (q - 1) ^ (s + 1) := by
        calc q - 1 = (q - 1) ^ 1 := (pow_one _).symm
          _ ≤ (q - 1) ^ (s + 1) := pow_le_pow_right₀ hq1 (by omega)
      have h3 : (q - 1) ^ (s + 2) + (q - 1) ^ (s + 1) = (q - 1) ^ (s + 1) * q := by
        rw [pow_succ]
        ring
      have h4 : (q - 1) ^ (s + 1) ≤ q ^ (s + 1) :=
        pow_le_pow_left₀ (by linarith) (by linarith) (s + 1)
      have h5 : (q - 1) ^ (s + 2) + (q - 1) * (-1 : ℝ) ^ (s + 2) ≤ q ^ (s + 2) := by
        calc (q - 1) ^ (s + 2) + (q - 1) * (-1 : ℝ) ^ (s + 2)
            ≤ (q - 1) ^ (s + 2) + (q - 1) ^ (s + 1) := by linarith
          _ = (q - 1) ^ (s + 1) * q := h3
          _ ≤ q ^ (s + 1) * q := mul_le_mul_of_nonneg_right h4 hq0
          _ = q ^ (s + 2) := (pow_succ q (s + 1)).symm
      calc q * ((q - 1) ^ (s + 2) + (q - 1) * (-1 : ℝ) ^ (s + 2))
          ≤ q * q ^ (s + 2) := mul_le_mul_of_nonneg_left h5 hq0
        _ = q ^ (s + 3) := (pow_succ' q (s + 2)).symm

private lemma sum_sq_le_pow (hF : ringChar F ≠ 2) {k : ℕ}
    (I : Finset (Fin k)) (hI : I ≠ ∅) :
    ∑ y : Fin k → F, (∑ x : F, ∏ i ∈ I, chi (y i - x)) ^ 2 ≤
      (Fintype.card F : ℝ) ^ (k + 1) := by
  have hstep1 :
      ∑ y : Fin k → F, (∑ x : F, ∏ i ∈ I, chi (y i - x)) ^ 2 =
        ∑ x₁ : F, ∑ x₂ : F, ∑ y : Fin k → F,
          ∏ i ∈ I, chi ((y i - x₁) * (y i - x₂)) := by
    have hexpand : ∀ y : Fin k → F,
        (∑ x : F, ∏ i ∈ I, chi (y i - x)) ^ 2 =
          ∑ x₁ : F, ∑ x₂ : F, ∏ i ∈ I, chi ((y i - x₁) * (y i - x₂)) := by
      intro y
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← chi_mul]
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_comm
  rw [hstep1]
  have hstep2 :
      ∑ x₁ : F, ∑ x₂ : F, ∑ y : Fin k → F, ∏ i ∈ I, chi ((y i - x₁) * (y i - x₂)) =
        (Fintype.card F : ℝ) ^ (k - I.card) *
          ∑ x₁ : F, ∑ x₂ : F, (∑ u : F, chi ((u - x₁) * (u - x₂))) ^ I.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    exact sum_prod_comp (fun u => chi ((u - x₁) * (u - x₂))) I
  rw [hstep2]
  have hinner : ∀ x₁ : F,
      ∑ x₂ : F, (∑ u : F, chi ((u - x₁) * (u - x₂))) ^ I.card =
        ((Fintype.card F : ℝ) - 1) ^ I.card +
          ((Fintype.card F : ℝ) - 1) * (-1 : ℝ) ^ I.card := by
    intro x₁
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₁), sum_chi_mul_sub_self]
    congr 1
    have hconst :
        ∑ x₂ ∈ Finset.univ.erase x₁, (∑ u : F, chi ((u - x₁) * (u - x₂))) ^ I.card =
          ∑ _x₂ ∈ Finset.univ.erase x₁, (-1 : ℝ) ^ I.card := by
      refine Finset.sum_congr rfl fun x₂ hx₂ => ?_
      rw [sum_chi_mul_sub hF (Finset.ne_of_mem_erase hx₂).symm]
    rw [hconst, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ x₁), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hq2 : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card
  have hm1 : 1 ≤ I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hI)
  have hmk : I.card ≤ k := by
    simpa [Fintype.card_fin] using Finset.card_le_univ I
  have hineq := elem_pow_ineq hq2 hm1
  have hqpow : 0 ≤ (Fintype.card F : ℝ) ^ (k - I.card) := by positivity
  calc (Fintype.card F : ℝ) ^ (k - I.card) *
        ((Fintype.card F : ℝ) * (((Fintype.card F : ℝ) - 1) ^ I.card +
          ((Fintype.card F : ℝ) - 1) * (-1 : ℝ) ^ I.card))
      ≤ (Fintype.card F : ℝ) ^ (k - I.card) * (Fintype.card F : ℝ) ^ (I.card + 1) :=
        mul_le_mul_of_nonneg_left hineq hqpow
    _ = (Fintype.card F : ℝ) ^ (k - I.card + (I.card + 1)) := (pow_add _ _ _).symm
    _ = (Fintype.card F : ℝ) ^ (k + 1) := by congr 1; omega

private lemma sum_T_le (hF : ringChar F ≠ 2) (k : ℕ) :
    ∑ y : Fin k → F, T y ≤ (2 : ℝ) ^ k * (Fintype.card F : ℝ) ^ (k + 1) := by
  unfold T
  rw [Finset.sum_comm]
  have h1 :
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
        ∑ y : Fin k → F, (∑ x : F, ∏ i ∈ I, chi (y i - x)) ^ 2 ≤
      ∑ _I ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
        (Fintype.card F : ℝ) ^ (k + 1) :=
    Finset.sum_le_sum fun I hI => sum_sq_le_pow hF I (Finset.ne_of_mem_erase hI)
  have hcard :
      (((Finset.univ : Finset (Finset (Fin k))).erase ∅).card : ℝ) ≤ (2 : ℝ) ^ k := by
    have hle : ((Finset.univ : Finset (Finset (Fin k))).erase ∅).card ≤
        (Finset.univ : Finset (Finset (Fin k))).card :=
      Finset.card_erase_le
    rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hle
    exact_mod_cast hle
  calc ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
        ∑ y : Fin k → F, (∑ x : F, ∏ i ∈ I, chi (y i - x)) ^ 2
      ≤ ∑ _I ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
          (Fintype.card F : ℝ) ^ (k + 1) := h1
    _ = (((Finset.univ : Finset (Finset (Fin k))).erase ∅).card : ℝ) *
          (Fintype.card F : ℝ) ^ (k + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ k * (Fintype.card F : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)

end SecondMoment

section Averaging

private lemma card_filter_injective {F : Type} [Fintype F] [DecidableEq F] (k : ℕ) :
    ((Finset.univ : Finset (Fin k → F)).filter Function.Injective).card =
      Nat.descFactorial (Fintype.card F) k := by
  classical
  have e : (Fin k ↪ F) ≃ {y : Fin k → F // Function.Injective y} :=
    { toFun := fun f => ⟨f, f.injective⟩
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin]

private lemma descFactorial_lower_bound {q : ℕ} (hq : 1 ≤ q) :
    ∀ n : ℕ, n ≤ q →
      (1 - (n : ℝ) ^ 2 / (2 * (q : ℝ))) * (q : ℝ) ^ n ≤ (Nat.descFactorial q n : ℝ) := by
  intro n
  induction n with
  | zero =>
    intro _
    simp
  | succ n ih =>
    intro hn
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hq_ne : (q : ℝ) ≠ 0 := hq_pos.ne'
    have hqn_nonneg : (0 : ℝ) ≤ (q : ℝ) - (n : ℝ) := by
      have : (n : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show n ≤ q by omega)
      linarith
    have hih := ih (by omega)
    have hstep :
        (1 - ((n : ℝ) + 1) ^ 2 / (2 * (q : ℝ))) * (q : ℝ) ^ (n + 1) ≤
          ((q : ℝ) - (n : ℝ)) * ((1 - (n : ℝ) ^ 2 / (2 * (q : ℝ))) * (q : ℝ) ^ n) := by
      have hdiff :
          ((q : ℝ) - (n : ℝ)) * ((1 - (n : ℝ) ^ 2 / (2 * (q : ℝ))) * (q : ℝ) ^ n) -
            (1 - ((n : ℝ) + 1) ^ 2 / (2 * (q : ℝ))) * (q : ℝ) ^ (n + 1) =
          ((q : ℝ) ^ n / (2 * (q : ℝ))) * ((q : ℝ) + (n : ℝ) ^ 3) := by
        field_simp [hq_ne]
        ring
      have hpos : 0 ≤ ((q : ℝ) ^ n / (2 * (q : ℝ))) * ((q : ℝ) + (n : ℝ) ^ 3) := by positivity
      linarith
    have hdesc : (Nat.descFactorial q (n + 1) : ℝ) =
        ((q : ℝ) - (n : ℝ)) * (Nat.descFactorial q n : ℝ) := by
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega)]
    rw [hdesc, Nat.cast_succ]
    exact le_trans hstep (mul_le_mul_of_nonneg_left hih hqn_nonneg)

private lemma exists_injective_T_le {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {k : ℕ} (hkq : k ^ 2 ≤ Fintype.card F) :
    ∃ y : Fin k → F, Function.Injective y ∧
      T y ≤ 2 * (2 : ℝ) ^ k * (Fintype.card F : ℝ) := by
  classical
  set Inj := (Finset.univ : Finset (Fin k → F)).filter Function.Injective
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos
  have hk_le_q : k ≤ Fintype.card F := by
    have : k ≤ k ^ 2 := by nlinarith
    omega
  have hcard_ge : (Fintype.card F : ℝ) ^ k / 2 ≤ (Inj.card : ℝ) := by
    rw [card_filter_injective]
    have hlb := descFactorial_lower_bound hq_pos k hk_le_q
    have hq_rpos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq_pos
    have hratio : (k : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ)) ≤ 1 / 2 := by
      have hkqr : (k : ℝ) ^ 2 ≤ (Fintype.card F : ℝ) := by exact_mod_cast hkq
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hhalf : (1 / 2 : ℝ) * (Fintype.card F : ℝ) ^ k ≤
        (1 - (k : ℝ) ^ 2 / (2 * (Fintype.card F : ℝ))) * (Fintype.card F : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hInj_nonempty : Inj.Nonempty := by
    rw [← Finset.card_pos]
    have hpos : (0 : ℝ) < (Inj.card : ℝ) := by
      have : (0 : ℝ) < (Fintype.card F : ℝ) ^ k / 2 := by
        have : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast hq_pos
        positivity
      linarith
    exact_mod_cast hpos
  have hsum_Inj : ∑ y ∈ Inj, T y ≤ (Inj.card : ℝ) * (2 * (2 : ℝ) ^ k * (Fintype.card F : ℝ)) := by
    have hsub : ∑ y ∈ Inj, T y ≤ ∑ y : Fin k → F, T y :=
      Finset.sum_le_univ_sum_of_nonneg T_nonneg
    have htot := sum_T_le hF k
    have hmul : (2 : ℝ) ^ k * (Fintype.card F : ℝ) ^ (k + 1) =
        ((Fintype.card F : ℝ) ^ k / 2) * (2 * (2 : ℝ) ^ k * (Fintype.card F : ℝ)) := by
      rw [pow_succ]
      ring
    have hstep :
        ((Fintype.card F : ℝ) ^ k / 2) * (2 * (2 : ℝ) ^ k * (Fintype.card F : ℝ)) ≤
          (Inj.card : ℝ) * (2 * (2 : ℝ) ^ k * (Fintype.card F : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard_ge (by positivity)
    linarith
  by_contra hnone
  push Not at hnone
  have hlt : ∑ _y ∈ Inj, (2 * (2 : ℝ) ^ k * (Fintype.card F : ℝ)) < ∑ y ∈ Inj, T y :=
    Finset.sum_lt_sum_of_nonempty hInj_nonempty fun y hy =>
      hnone y (Finset.mem_filter.mp hy).2
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  linarith

end Averaging

section Shattering

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private lemma shatters_of_T_le {k : ℕ} (y : Fin k → F) (hy : Function.Injective y)
    (hT : T y ≤ 2 * (2 : ℝ) ^ k * (Fintype.card F : ℝ))
    (hbound : (2 : ℝ) ^ k * Real.sqrt (2 * (Fintype.card F : ℝ)) +
        (k : ℝ) * (2 : ℝ) ^ (k - 1) < (Fintype.card F : ℝ)) :
    OMA.S_arxiv_2210_03789.Shatters (Finset.univ.image y) := by
  set Y : Finset F := Finset.univ.image y
  have hYcard : Y.card = k := by
    rw [Finset.card_image_of_injective _ hy, Finset.card_univ, Fintype.card_fin]
  intro A _hAY
  let σ : Fin k → ℝ := fun i => if y i ∈ A then 1 else -1
  have hσ_sq : ∀ i : Fin k, (σ i) ^ 2 = 1 := by
    intro i
    dsimp only [σ]
    split_ifs <;> norm_num
  have hσ_prod_sq : ∀ I : Finset (Fin k), (∏ i ∈ I, σ i) ^ 2 = 1 := by
    intro I
    rw [← Finset.prod_pow]
    simp [hσ_sq]
  have hfac_bounds : ∀ (i : Fin k) (x : F),
      0 ≤ 1 + σ i * chi (y i - x) ∧ 1 + σ i * chi (y i - x) ≤ 2 := by
    intro i x
    by_cases h0 : y i - x = 0
    · rw [h0, chi_zero, mul_zero, add_zero]
      constructor <;> norm_num
    · rcases chi_dichotomy h0 with hc | hc <;> dsimp only [σ] <;> split_ifs <;>
        rw [hc] <;> constructor <;> norm_num
  set f : F → ℝ := fun x => ∏ i : Fin k, (1 + σ i * chi (y i - x))
  set W : ℝ := ∑ x : F, f x
  have hW_expand :
      W - (Fintype.card F : ℝ) =
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin k))).erase ∅,
          (∏ i ∈ I, σ i) * (∑ x : F, ∏ i ∈ I, chi (y i - x)) := by
    have hfx : ∀ x : F,
        f x = ∑ I : Finset (Fin k), (∏ i ∈ I, σ i) * (∏ i ∈ I, chi (y i - x)) := by
      intro x
      dsimp only [f]
      rw [Finset.prod_one_add, Finset.powerset_univ]
      refine Finset.sum_congr rfl fun I _ => Finset.prod_mul_distrib
    have hW : W = ∑ I : Finset (Fin k),
        (∏ i ∈ I, σ i) * (∑ x : F, ∏ i ∈ I, chi (y i - x)) := by
      dsimp only [W]
      simp_rw [hfx]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun I _ => by rw [← Finset.mul_sum]
    rw [hW, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (∅ : Finset (Fin k)))]
    simp
  have hW_lower :
      (Fintype.card F : ℝ) - (2 : ℝ) ^ k * Real.sqrt (2 * (Fintype.card F : ℝ)) ≤ W := by
    set S := (Finset.univ : Finset (Finset (Fin k))).erase ∅
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun I => ∏ i ∈ I, σ i) (fun I => ∑ x : F, ∏ i ∈ I, chi (y i - x))
    rw [← hW_expand] at hcs
    have hS_sum : ∑ I ∈ S, (∏ i ∈ I, σ i) ^ 2 = (S.card : ℝ) := by
      simp [hσ_prod_sq]
    have hS_card : (S.card : ℝ) ≤ (2 : ℝ) ^ k := by
      have hle : S.card ≤ (Finset.univ : Finset (Finset (Fin k))).card := Finset.card_erase_le
      rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hle
      exact_mod_cast hle
    have hsq_le :
        (W - (Fintype.card F : ℝ)) ^ 2 ≤
          ((2 : ℝ) ^ k * Real.sqrt (2 * (Fintype.card F : ℝ))) ^ 2 := by
      have hBsq :
          ((2 : ℝ) ^ k * Real.sqrt (2 * (Fintype.card F : ℝ))) ^ 2 =
            (2 : ℝ) ^ k * (2 * (2 : ℝ) ^ k * (Fintype.card F : ℝ)) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      rw [hBsq]
      calc (W - (Fintype.card F : ℝ)) ^ 2
          ≤ (∑ I ∈ S, (∏ i ∈ I, σ i) ^ 2) * T y := hcs
        _ = (S.card : ℝ) * T y := by rw [hS_sum]
        _ ≤ (2 : ℝ) ^ k * (2 * (2 : ℝ) ^ k * (Fintype.card F : ℝ)) :=
            mul_le_mul hS_card hT (T_nonneg y) (by positivity)
    have hB_nonneg : 0 ≤ (2 : ℝ) ^ k * Real.sqrt (2 * (Fintype.card F : ℝ)) := by positivity
    nlinarith
  have hY_upper : ∑ x ∈ Y, f x ≤ (k : ℝ) * (2 : ℝ) ^ (k - 1) := by
    have hfx_le : ∀ x ∈ Y, f x ≤ (2 : ℝ) ^ (k - 1) := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      dsimp only [f]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), sub_self, chi_zero,
        mul_zero, add_zero, one_mul]
      have hprod_le :
          ∏ i ∈ Finset.univ.erase j, (1 + σ i * chi (y i - y j)) ≤
            ∏ _i ∈ Finset.univ.erase j, (2 : ℝ) :=
        Finset.prod_le_prod (fun i _ => (hfac_bounds i (y j)).1)
          (fun i _ => (hfac_bounds i (y j)).2)
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin] at hprod_le
      exact hprod_le
    calc ∑ x ∈ Y, f x ≤ ∑ _x ∈ Y, (2 : ℝ) ^ (k - 1) := Finset.sum_le_sum hfx_le
      _ = (Y.card : ℝ) * (2 : ℝ) ^ (k - 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (k : ℝ) * (2 : ℝ) ^ (k - 1) := by rw [hYcard]
  have hcompl_pos : 0 < ∑ x ∈ Yᶜ, f x := by
    have hsplit : ∑ x ∈ Y, f x + ∑ x ∈ Yᶜ, f x = W := Finset.sum_add_sum_compl Y f
    linarith
  have hex : ∃ x ∈ Yᶜ, 0 < f x := by
    by_contra hno
    push Not at hno
    have hle : ∑ x ∈ Yᶜ, f x ≤ 0 := Finset.sum_nonpos hno
    linarith
  obtain ⟨x, hx_compl, hfx_pos⟩ := hex
  have hx_not_mem : x ∉ Y := Finset.mem_compl.mp hx_compl
  refine ⟨x, hx_not_mem, ?_⟩
  intro z hz
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
  have hne : y i - x ≠ 0 := by
    intro h0
    have heq : y i = x := sub_eq_zero.mp h0
    exact hx_not_mem (heq ▸ Finset.mem_image_of_mem y (Finset.mem_univ i))
  have hfac_ne : 1 + σ i * chi (y i - x) ≠ 0 := by
    intro h0
    have hprod0 : f x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h0
    linarith
  constructor
  · intro hmem
    have hσi : σ i = 1 := if_pos hmem
    rw [hσi, one_mul] at hfac_ne
    have hchi1 : chi (y i - x) = 1 := by
      rcases chi_dichotomy hne with hc | hc
      · exact hc
      · exfalso; apply hfac_ne; linarith
    exact ⟨hne, (chi_eq_one_iff_isSquare hne).mp hchi1⟩
  · intro hsq
    have hchi1 : chi (y i - x) = 1 := (chi_eq_one_iff_isSquare hne).mpr hsq.2
    rw [hchi1, mul_one] at hfac_ne
    by_contra hnotmem
    have hσi : σ i = -1 := if_neg hnotmem
    apply hfac_ne
    linarith

end Shattering

section Asymptotics

private lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith

private lemma exists_shatters_of_lt_half {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 2) :
    ∃ Q : ℕ, ∀ (F : Type) [Field F] [Fintype F], ringChar F ≠ 2 → Q ≤ Fintype.card F →
      ∃ Y : Finset F, OMA.S_arxiv_2210_03789.Shatters Y ∧
        (1 / 2 - ε) * Real.logb 2 (Fintype.card F) ≤ (Y.card : ℝ) := by
  refine ⟨max 1024 (Nat.ceil ((5 : ℝ) ^ (2 / ε))), ?_⟩
  intro F _ _ hchar hQ
  classical
  set q : ℕ := Fintype.card F
  have hq_1024 : 1024 ≤ q := le_trans (le_max_left _ _) hQ
  have hq_ceil : Nat.ceil ((5 : ℝ) ^ (2 / ε)) ≤ q := le_trans (le_max_right _ _) hQ
  have hq_five : (5 : ℝ) ^ (2 / ε) ≤ (q : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hq_ceil)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq_1024r : (1024 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_1024
  have hlogb_ge : 2 / ε ≤ Real.logb 2 (q : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hq_pos]
    have h25 : (2 : ℝ) ^ (2 / ε) ≤ (5 : ℝ) ^ (2 / ε) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by positivity)
    exact le_trans h25 hq_five
  have hlogb_nonneg : 0 ≤ Real.logb 2 (q : ℝ) := by
    have : (0 : ℝ) < 2 / ε := by positivity
    linarith
  set k : ℕ := Nat.floor ((1 / 2 - ε / 2) * Real.logb 2 (q : ℝ))
  have hk_le : (k : ℝ) ≤ (1 / 2 - ε / 2) * Real.logb 2 (q : ℝ) :=
    Nat.floor_le (mul_nonneg (by linarith) hlogb_nonneg)
  have hk_ge : (1 / 2 - ε) * Real.logb 2 (q : ℝ) ≤ (k : ℝ) := by
    have hfl : (1 / 2 - ε / 2) * Real.logb 2 (q : ℝ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
    have hgap : (1 : ℝ) ≤ (ε / 2) * Real.logb 2 (q : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogb_ge (show (0 : ℝ) ≤ ε / 2 by linarith)
      have hmul : (ε / 2) * (2 / ε) = 1 := by field_simp
      linarith
    linarith
  have hk_le_log : (k : ℝ) ≤ Real.log (q : ℝ) := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by linarith)
    have hstep1 : (k : ℝ) ≤ (1 / 2) * Real.logb 2 (q : ℝ) := by
      nlinarith
    rw [Real.logb] at hstep1
    have hstep2 : (1 / 2) * (Real.log (q : ℝ) / Real.log 2) ≤ Real.log (q : ℝ) := by
      rw [show (1 / 2 : ℝ) * (Real.log (q : ℝ) / Real.log 2) =
        Real.log (q : ℝ) / (2 * Real.log 2) by ring]
      exact div_le_self hlogq (by linarith)
    exact le_trans hstep1 hstep2
  have hkq : k ^ 2 ≤ q := by
    have hlog_quarter : Real.log (q : ℝ) ≤ 4 * (q : ℝ) ^ ((1 : ℝ) / 4) := by
      have h := log_le_rpow_div hq_pos (show (0 : ℝ) < 1 / 4 by norm_num)
      linarith
    have hk_bound : (k : ℝ) ≤ 4 * (q : ℝ) ^ ((1 : ℝ) / 4) := le_trans hk_le_log hlog_quarter
    have hk_sq : (k : ℝ) ^ 2 ≤ 16 * (q : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsq : (k : ℝ) ^ 2 ≤ (4 * (q : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) hk_bound 2
      have hrpow : ((q : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = (q : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
        congr 1
        norm_num
      linarith [show (4 * (q : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = 16 * ((q : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 by ring]
    have h16_le : (16 : ℝ) ≤ (q : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      have : (16 : ℝ) = Real.sqrt 256 := by
        rw [show (256 : ℝ) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]
      exact Real.sqrt_le_sqrt (by linarith)
    have h16q : 16 * (q : ℝ) ^ ((1 : ℝ) / 2) ≤ (q : ℝ) := by
      have hprod : (q : ℝ) ^ ((1 : ℝ) / 2) * (q : ℝ) ^ ((1 : ℝ) / 2) = (q : ℝ) := by
        rw [← Real.rpow_add hq_pos]
        norm_num
      nlinarith [Real.rpow_nonneg hq_pos.le ((1 : ℝ) / 2)]
    have hk_sq_r : ((k ^ 2 : ℕ) : ℝ) ≤ (q : ℝ) := by
      push_cast
      linarith
    exact_mod_cast hk_sq_r
  have h2k_le : (2 : ℝ) ^ k ≤ (q : ℝ) ^ (1 / 2 - ε / 2) := by
    calc (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      _ ≤ (2 : ℝ) ^ ((1 / 2 - ε / 2) * Real.logb 2 (q : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le
      _ = ((2 : ℝ) ^ (Real.logb 2 (q : ℝ))) ^ (1 / 2 - ε / 2) := by
          rw [mul_comm, Real.rpow_mul (by norm_num)]
      _ = (q : ℝ) ^ (1 / 2 - ε / 2) := by
          rw [Real.rpow_logb (by norm_num) (by norm_num) hq_pos]
  have hbound : (2 : ℝ) ^ k * Real.sqrt (2 * (q : ℝ)) + (k : ℝ) * (2 : ℝ) ^ (k - 1) < (q : ℝ) := by
    have hsqrt_le : Real.sqrt (2 * (q : ℝ)) ≤ 2 * (q : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (q : ℝ)]
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        norm_num
      exact mul_le_mul_of_nonneg_right hsqrt2 (Real.rpow_nonneg hq_pos.le _)
    have hterm1 : (2 : ℝ) ^ k * Real.sqrt (2 * (q : ℝ)) ≤ 2 * (q : ℝ) ^ (1 - ε / 2) := by
      have hprod : (q : ℝ) ^ (1 / 2 - ε / 2) * (q : ℝ) ^ ((1 : ℝ) / 2) = (q : ℝ) ^ (1 - ε / 2) := by
        rw [← Real.rpow_add hq_pos]
        congr 1
        ring
      calc (2 : ℝ) ^ k * Real.sqrt (2 * (q : ℝ))
          ≤ (q : ℝ) ^ (1 / 2 - ε / 2) * (2 * (q : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul h2k_le hsqrt_le (Real.sqrt_nonneg _) (Real.rpow_nonneg hq_pos.le _)
        _ = 2 * ((q : ℝ) ^ (1 / 2 - ε / 2) * (q : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ = 2 * (q : ℝ) ^ (1 - ε / 2) := by rw [hprod]
    have hterm2 : (k : ℝ) * (2 : ℝ) ^ (k - 1) ≤ 2 * (q : ℝ) ^ (1 - ε / 2) := by
      have hk_half : (k : ℝ) ≤ 2 * (q : ℝ) ^ ((1 : ℝ) / 2) := by
        have h := log_le_rpow_div hq_pos (show (0 : ℝ) < 1 / 2 by norm_num)
        linarith
      have h2km1 : (2 : ℝ) ^ (k - 1) ≤ (q : ℝ) ^ (1 / 2 - ε / 2) :=
        le_trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)) h2k_le
      have hprod : (q : ℝ) ^ ((1 : ℝ) / 2) * (q : ℝ) ^ (1 / 2 - ε / 2) = (q : ℝ) ^ (1 - ε / 2) := by
        rw [← Real.rpow_add hq_pos]
        congr 1
        ring
      calc (k : ℝ) * (2 : ℝ) ^ (k - 1)
          ≤ (2 * (q : ℝ) ^ ((1 : ℝ) / 2)) * (q : ℝ) ^ (1 / 2 - ε / 2) :=
            mul_le_mul hk_half h2km1 (by positivity) (by positivity)
        _ = 2 * ((q : ℝ) ^ ((1 : ℝ) / 2) * (q : ℝ) ^ (1 / 2 - ε / 2)) := by ring
        _ = 2 * (q : ℝ) ^ (1 - ε / 2) := by rw [hprod]
    have hfive_rpow : (5 : ℝ) ≤ (q : ℝ) ^ (ε / 2) := by
      have h := Real.rpow_le_rpow (by positivity) hq_five (show (0 : ℝ) ≤ ε / 2 by linarith)
      rw [← Real.rpow_mul (by norm_num), show (2 / ε) * (ε / 2) = 1 by field_simp,
        Real.rpow_one] at h
      exact h
    have h4_lt : (4 : ℝ) < (q : ℝ) ^ (ε / 2) := by linarith
    have hq_split : (q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (1 - ε / 2) = (q : ℝ) := by
      rw [← Real.rpow_add hq_pos, add_sub_cancel, Real.rpow_one]
    have h4q : 4 * (q : ℝ) ^ (1 - ε / 2) < (q : ℝ) := by
      calc 4 * (q : ℝ) ^ (1 - ε / 2)
          < (q : ℝ) ^ (ε / 2) * (q : ℝ) ^ (1 - ε / 2) :=
            mul_lt_mul_of_pos_right h4_lt (Real.rpow_pos_of_pos hq_pos _)
        _ = (q : ℝ) := hq_split
    linarith
  obtain ⟨y, hy_inj, hTy⟩ := exists_injective_T_le hchar hkq
  refine ⟨Finset.univ.image y, shatters_of_T_le y hy_inj hTy hbound, ?_⟩
  rw [Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin]
  exact hk_ge

end Asymptotics

end OMA.Proof_arxiv_2210_03789_R1_H1

theorem OMA.solution : OMA.R_arxiv_2210_03789_R1.H1 := by
  intro ε hε
  by_cases hhalf : 1 / 2 ≤ ε
  · refine ⟨1, fun F _ _ _ _ => ⟨∅, ?_, ?_⟩⟩
    · intro A _
      exact ⟨0, Finset.notMem_empty 0, fun y hy => (Finset.notMem_empty y hy).elim⟩
    · have h1 : (1 : ℝ) ≤ (Fintype.card F : ℝ) := by
        exact_mod_cast Fintype.one_lt_card.le
      have hlog : 0 ≤ Real.logb 2 (Fintype.card F) :=
        Real.logb_nonneg (by norm_num) h1
      simp only [Finset.card_empty, Nat.cast_zero]
      nlinarith
  · exact OMA.Proof_arxiv_2210_03789_R1_H1.exists_shatters_of_lt_half hε (lt_of_not_ge hhalf)
