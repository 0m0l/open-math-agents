import OMAStatements.S_mo_320243

open OMA.S_mo_320243

namespace OMA.P_mo_320243

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def signVal (b : Bool) : ℤ := if b then 1 else -1

lemma signVal_sq (b : Bool) : (signVal b : ℝ) * (signVal b : ℝ) = 1 := by
  cases b <;> norm_num [signVal]

lemma signVal_int_sq (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> decide

lemma signVal_abs (b : Bool) : |(signVal b : ℝ)| = 1 := by
  cases b <;> norm_num [signVal]

lemma signVal_not (b : Bool) : signVal (!b) = -signVal b := by
  cases b <;> decide

lemma signVal_beq (b₁ b₂ : Bool) : signVal (b₁ == b₂) = signVal b₁ * signVal b₂ := by
  cases b₁ <;> cases b₂ <;> decide

lemma prod_signVal_eq_one_or_neg_one {n : ℕ} (b : Fin n → Bool) :
    (∏ i : Fin n, signVal (b i)) = 1 ∨ (∏ i : Fin n, signVal (b i)) = -1 := by
  have hsq : (∏ i : Fin n, signVal (b i)) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [sq, signVal_int_sq]
  exact sq_eq_one_iff.mp hsq

noncomputable def mkIso {n : ℕ} (b : Fin n → Bool) (k : Fin n → ℤ) : E n ≃ᵢ E n where
  toFun x := WithLp.toLp 2 (fun i => (signVal (b i) : ℝ) * x i + 2 * Real.pi * (k i : ℝ))
  invFun y := WithLp.toLp 2 (fun i =>
    (signVal (b i) : ℝ) * y i + 2 * Real.pi * ((-signVal (b i) * k i : ℤ) : ℝ))
  left_inv x := by
    ext i
    simp only [WithLp.ofLp_toLp, Int.cast_mul, Int.cast_neg]
    have hs := signVal_sq (b i)
    linear_combination x i * hs + 2 * Real.pi * (k i : ℝ) * (0 : ℝ)
  right_inv y := by
    ext i
    simp only [WithLp.ofLp_toLp, Int.cast_mul, Int.cast_neg]
    have hs := signVal_sq (b i)
    linear_combination y i * hs + (-2 * Real.pi * (k i : ℝ)) * hs
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.dist_eq, Real.dist_eq]
    simp only [WithLp.ofLp_toLp]
    have hsub :
        (signVal (b i) : ℝ) * x i + 2 * Real.pi * (k i : ℝ) -
          ((signVal (b i) : ℝ) * y i + 2 * Real.pi * (k i : ℝ)) =
        (signVal (b i) : ℝ) * (x i - y i) := by ring
    rw [hsub, abs_mul, signVal_abs, one_mul]

noncomputable def gammaSubgroup (n : ℕ) : Subgroup (E n ≃ᵢ E n) where
  carrier := {g | ∃ (b : Fin n → Bool) (k : Fin n → ℤ),
    (∏ i : Fin n, signVal (b i)) = 1 ∧ g = mkIso b k}
  one_mem' := by
    refine ⟨fun _ => true, fun _ => 0, by simp [signVal], ?_⟩
    ext x i
    simp [mkIso, signVal]
  mul_mem' := by
    rintro g₁ g₂ ⟨b₁, k₁, hb₁, rfl⟩ ⟨b₂, k₂, hb₂, rfl⟩
    refine ⟨fun i => (b₁ i == b₂ i), fun i => signVal (b₁ i) * k₂ i + k₁ i, ?_, ?_⟩
    · calc
        ∏ i : Fin n, signVal (b₁ i == b₂ i)
            = ∏ i : Fin n, (signVal (b₁ i) * signVal (b₂ i)) := by
              refine Finset.prod_congr rfl fun i _ => signVal_beq _ _
        _ = (∏ i : Fin n, signVal (b₁ i)) * (∏ i : Fin n, signVal (b₂ i)) :=
              Finset.prod_mul_distrib
        _ = 1 := by rw [hb₁, hb₂, one_mul]
    · ext x i
      simp only [IsometryEquiv.coe_mul, Function.comp_apply, mkIso, WithLp.ofLp_toLp,
        IsometryEquiv.coe_mk, Equiv.coe_fn_mk, Int.cast_add, Int.cast_mul, signVal_beq]
      ring
  inv_mem' := by
    rintro g ⟨b, k, hb, rfl⟩
    refine ⟨b, fun i => -signVal (b i) * k i, hb, ?_⟩
    ext x i
    rfl

lemma properly_discontinuous (n : ℕ) (K L : Set (E n)) (hK : IsCompact K) (hL : IsCompact L) :
    {g : E n ≃ᵢ E n | g ∈ gammaSubgroup n ∧ ((fun x => g x) '' K ∩ L).Nonempty}.Finite := by
  obtain ⟨R₁, hR₁⟩ := hK.isBounded.subset_closedBall (0 : E n)
  obtain ⟨R₂, hR₂⟩ := hL.isBounded.subset_closedBall (0 : E n)
  set R : ℝ := max 0 (max R₁ R₂)
  set M : ℤ := ⌈R / Real.pi⌉
  let S : Finset ((Fin n → Bool) × (Fin n → ℤ)) :=
    (Finset.univ : Finset (Fin n → Bool)) ×ˢ
      Fintype.piFinset (fun _ : Fin n => Finset.Icc (-M) M)
  refine (S.finite_toSet.image (fun p => mkIso p.1 p.2)).subset ?_
  rintro g ⟨⟨b, k, _, rfl⟩, ⟨y, ⟨x, hxK, rfl⟩, hyL⟩⟩
  refine ⟨(b, k), ?_, rfl⟩
  simp only [Finset.mem_coe, S, Finset.mem_product, Finset.mem_univ, true_and,
    Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hxR : ‖x‖ ≤ R := by
    have h1 : x ∈ Metric.closedBall (0 : E n) R₁ := hR₁ hxK
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    exact le_trans h1 (le_trans (le_max_left _ _) (le_max_right _ _))
  have hyR : ‖mkIso b k x‖ ≤ R := by
    have h2 : mkIso b k x ∈ Metric.closedBall (0 : E n) R₂ := hR₂ hyL
    rw [Metric.mem_closedBall, dist_zero_right] at h2
    exact le_trans h2 (le_trans (le_max_right _ _) (le_max_right _ _))
  have hxi : |x i| ≤ R := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i) hxR
  have hyi : |(mkIso b k x) i| ≤ R :=
    le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (mkIso b k x) i) hyR
  have hki_eq : 2 * Real.pi * (k i : ℝ) = (mkIso b k x) i - (signVal (b i) : ℝ) * x i := by
    simp [mkIso]
  have hki_abs : |2 * Real.pi * (k i : ℝ)| ≤ 2 * R := by
    rw [hki_eq]
    calc
      |(mkIso b k x) i - (signVal (b i) : ℝ) * x i|
          ≤ |(mkIso b k x) i| + |(signVal (b i) : ℝ) * x i| := abs_sub _ _
      _ = |(mkIso b k x) i| + |x i| := by rw [abs_mul, signVal_abs, one_mul]
      _ ≤ R + R := add_le_add hyi hxi
      _ = 2 * R := by ring
  have h2pi : 0 < 2 * Real.pi := by positivity
  rw [abs_mul, abs_of_pos h2pi] at hki_abs
  have hki_le : |(k i : ℝ)| ≤ (M : ℝ) := by
    have h1 : |(k i : ℝ)| ≤ R / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith
    exact le_trans h1 (Int.le_ceil _)
  have hki_bounds := abs_le.mp hki_le
  exact ⟨by exact_mod_cast hki_bounds.1, by exact_mod_cast hki_bounds.2⟩

noncomputable def F {n : ℕ} (x : E n) : E (n + 1) :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin n => Real.cos (x i)) (∏ i : Fin n, Real.sin (x i)))

lemma F_castSucc {n : ℕ} (x : E n) (i : Fin n) : F x (Fin.castSucc i) = Real.cos (x i) := by
  simp [F]

lemma F_last {n : ℕ} (x : E n) : F x (Fin.last n) = ∏ i : Fin n, Real.sin (x i) := by
  simp [F]

lemma F_ne_zero {n : ℕ} (x : E n) : F x ≠ 0 := by
  intro h
  have hcos : ∀ i : Fin n, Real.cos (x i) = 0 := fun i => by
    have := congr_arg (fun v : E (n + 1) => v (Fin.castSucc i)) h
    simpa [F_castSucc] using this
  have hlast : (∏ i : Fin n, Real.sin (x i)) = 0 := by
    have := congr_arg (fun v : E (n + 1) => v (Fin.last n)) h
    simpa [F_last] using this
  have hsq : (∏ i : Fin n, Real.sin (x i)) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Real.sin_sq, hcos i]
    norm_num
  rw [hlast] at hsq
  norm_num at hsq

lemma F_continuous {n : ℕ} : Continuous (F (n := n)) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [Fin.snoc_last]
    refine continuous_finset_prod _ fun i _ => Real.continuous_sin.comp ?_
    exact (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  · simp only [Fin.snoc_castSucc]
    exact Real.continuous_cos.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))

lemma cos_sign_add_two_pi (b : Bool) (x : ℝ) (k : ℤ) :
    Real.cos ((signVal b : ℝ) * x + 2 * Real.pi * (k : ℝ)) = Real.cos x := by
  have h : (signVal b : ℝ) * x + 2 * Real.pi * (k : ℝ) = (signVal b : ℝ) * x + (k : ℤ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_int_mul_two_pi]
  cases b <;> simp [signVal]

lemma sin_sign_add_two_pi (b : Bool) (x : ℝ) (k : ℤ) :
    Real.sin ((signVal b : ℝ) * x + 2 * Real.pi * (k : ℝ)) = (signVal b : ℝ) * Real.sin x := by
  have h : (signVal b : ℝ) * x + 2 * Real.pi * (k : ℝ) = (signVal b : ℝ) * x + (k : ℤ) * (2 * Real.pi) := by ring
  rw [h, Real.sin_add_int_mul_two_pi]
  cases b <;> simp [signVal]

lemma F_invariant {n : ℕ} (g : E n ≃ᵢ E n) (hg : g ∈ gammaSubgroup n) (x : E n) :
    F (g x) = F x := by
  rcases hg with ⟨b, k, hb, rfl⟩
  ext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [F_last, mkIso, WithLp.ofLp_toLp, IsometryEquiv.coe_mk, Equiv.coe_fn_mk]
    calc
      ∏ i : Fin n, Real.sin ((signVal (b i) : ℝ) * x i + 2 * Real.pi * (k i : ℝ))
          = ∏ i : Fin n, ((signVal (b i) : ℝ) * Real.sin (x i)) := by
            refine Finset.prod_congr rfl fun i _ => sin_sign_add_two_pi _ _ _
      _ = (∏ i : Fin n, (signVal (b i) : ℝ)) * (∏ i : Fin n, Real.sin (x i)) :=
            Finset.prod_mul_distrib
      _ = ((∏ i : Fin n, signVal (b i) : ℤ) : ℝ) * (∏ i : Fin n, Real.sin (x i)) := by
            push_cast; rfl
      _ = ∏ i : Fin n, Real.sin (x i) := by rw [hb]; simp
  · simp only [F_castSucc, mkIso, WithLp.ofLp_toLp, IsometryEquiv.coe_mk, Equiv.coe_fn_mk]
    exact cos_sign_add_two_pi _ _ _

noncomputable def Phi {n : ℕ} (x : E n) : Metric.sphere (0 : E (n + 1)) 1 :=
  ⟨‖F x‖⁻¹ • F x, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (F_ne_zero x))⟩

lemma Phi_continuous {n : ℕ} : Continuous (Phi (n := n)) := by
  refine Continuous.subtype_mk ?_ _
  exact (F_continuous.norm.inv₀ fun x => norm_ne_zero_iff.mpr (F_ne_zero x)).smul F_continuous

lemma Phi_invariant {n : ℕ} (g : E n ≃ᵢ E n) (hg : g ∈ gammaSubgroup n) (x : E n) :
    Phi (g x) = Phi x := by
  apply Subtype.ext
  simp [Phi, F_invariant g hg x]

def inM {n : ℕ} (p : E (n + 1)) : Prop :=
  (∀ i : Fin n, |p (Fin.castSucc i)| ≤ 1) ∧
    (p (Fin.last n)) ^ 2 = ∏ i : Fin n, (1 - (p (Fin.castSucc i)) ^ 2)

lemma F_inM {n : ℕ} (x : E n) : inM (F x) := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [F_castSucc]
    exact Real.abs_cos_le_one _
  · rw [F_last, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [F_castSucc, Real.sin_sq]

lemma F_surj_M {n : ℕ} (hn : 1 ≤ n) {p : E (n + 1)} (hp : inM p) : ∃ x : E n, F x = p := by
  let x₀ : E n := WithLp.toLp 2 (fun i => Real.arccos (p (Fin.castSucc i)))
  have hcos₀ : ∀ i : Fin n, Real.cos (x₀ i) = p (Fin.castSucc i) := fun i => by
    simp only [x₀, WithLp.ofLp_toLp]
    have hi := abs_le.mp (hp.1 i)
    exact Real.cos_arccos hi.1 hi.2
  have hprod₀ : ∏ i : Fin n, Real.sin (x₀ i) = |p (Fin.last n)| := by
    have hnonneg : ∀ i : Fin n, 0 ≤ 1 - (p (Fin.castSucc i)) ^ 2 := fun i => by
      have hi := abs_le.mp (hp.1 i)
      nlinarith
    calc
      ∏ i : Fin n, Real.sin (x₀ i)
          = ∏ i : Fin n, √(1 - (p (Fin.castSucc i)) ^ 2) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            simp [x₀, Real.sin_arccos]
      _ = √(∏ i : Fin n, (1 - (p (Fin.castSucc i)) ^ 2)) :=
            (Real.sqrt_prod Finset.univ (fun i _ => hnonneg i)).symm
      _ = √((p (Fin.last n)) ^ 2) := by rw [hp.2]
      _ = |p (Fin.last n)| := Real.sqrt_sq_eq_abs _
  by_cases hv : 0 ≤ p (Fin.last n)
  · refine ⟨x₀, ?_⟩
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [F_last, hprod₀, abs_of_nonneg hv]
    · rw [F_castSucc, hcos₀]
  · push_neg at hv
    let i₀ : Fin n := ⟨0, by omega⟩
    let x : E n := WithLp.toLp 2 (fun i => if i = i₀ then -x₀ i else x₀ i)
    refine ⟨x, ?_⟩
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [F_last]
      have hprod : ∏ i : Fin n, Real.sin (x i) = -(∏ i : Fin n, Real.sin (x₀ i)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h1 : Real.sin (x i₀) = -Real.sin (x₀ i₀) := by simp [x, Real.sin_neg]
        have h2 : ∏ i ∈ Finset.univ.erase i₀, Real.sin (x i) =
            ∏ i ∈ Finset.univ.erase i₀, Real.sin (x₀ i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
          simp [x, hne]
        rw [h1, h2, neg_mul]
      rw [hprod, hprod₀, abs_of_neg hv, neg_neg]
    · rw [F_castSucc]
      by_cases hi : i = i₀
      · simp [x, hi, Real.cos_neg, hcos₀]
      · simp [x, hi, hcos₀]

lemma sphere_sum_sq {n : ℕ} (a : Metric.sphere (0 : E (n + 1)) 1) :
    (∑ i : Fin n, (a.1 (Fin.castSucc i)) ^ 2) + (a.1 (Fin.last n)) ^ 2 = 1 := by
  have hnorm : ‖a.1‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using a.2
  have hsq : ‖a.1‖ ^ 2 = 1 := by rw [hnorm]; norm_num
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_castSucc] using hsq

lemma radial_unique {n : ℕ} (a : Metric.sphere (0 : E (n + 1)) 1) {t₁ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (h₁ : inM (t₁ • a.1)) (h₂ : inM (t₂ • a.1)) : t₁ = t₂ := by
  suffices h : ∀ {u v : ℝ}, 0 < u → u < v → inM (u • a.1) → inM (v • a.1) → False by
    rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · exact (h ht₁ hlt h₁ h₂).elim
    · exact heq
    · exact (h ht₂ hgt h₂ h₁).elim
  intro u v hu huv hMu hMv
  have hsu : u ^ 2 < v ^ 2 := by nlinarith
  have hu2 : u ^ 2 * (a.1 (Fin.last n)) ^ 2 = ∏ i : Fin n, (1 - u ^ 2 * (a.1 (Fin.castSucc i)) ^ 2) := by
    have := hMu.2
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow] at this
    exact this
  have hv2 : v ^ 2 * (a.1 (Fin.last n)) ^ 2 = ∏ i : Fin n, (1 - v ^ 2 * (a.1 (Fin.castSucc i)) ^ 2) := by
    have := hMv.2
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow] at this
    exact this
  by_cases ha : ∀ i : Fin n, a.1 (Fin.castSucc i) = 0
  · have hlast : (a.1 (Fin.last n)) ^ 2 = 1 := by
      have hsum := sphere_sum_sq a
      simp [ha] at hsum
      rcases hsum with h | h <;> rw [h] <;> norm_num
    simp [ha, hlast] at hu2 hv2
    rcases hu2 with rfl | rfl <;> rcases hv2 with rfl | rfl <;> linarith
  · push_neg at ha
    rcases ha with ⟨j, hj⟩
    have hv_le : ∀ i : Fin n, v ^ 2 * (a.1 (Fin.castSucc i)) ^ 2 ≤ 1 := fun i => by
      have hi := hMv.1 i
      simp only [PiLp.smul_apply, smul_eq_mul] at hi
      have h1 := abs_le.mp hi
      nlinarith
    have hprod_lt :
        ∏ i : Fin n, (1 - v ^ 2 * (a.1 (Fin.castSucc i)) ^ 2) <
          ∏ i : Fin n, (1 - u ^ 2 * (a.1 (Fin.castSucc i)) ^ 2) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hj_lt : 1 - v ^ 2 * (a.1 (Fin.castSucc j)) ^ 2 <
          1 - u ^ 2 * (a.1 (Fin.castSucc j)) ^ 2 := by
        have hpos : 0 < (a.1 (Fin.castSucc j)) ^ 2 := sq_pos_of_ne_zero hj
        nlinarith
      have hj_nonneg : 0 ≤ 1 - v ^ 2 * (a.1 (Fin.castSucc j)) ^ 2 := by linarith [hv_le j]
      have hrest_le :
          ∏ i ∈ Finset.univ.erase j, (1 - v ^ 2 * (a.1 (Fin.castSucc i)) ^ 2) ≤
            ∏ i ∈ Finset.univ.erase j, (1 - u ^ 2 * (a.1 (Fin.castSucc i)) ^ 2) := by
        refine Finset.prod_le_prod (fun i _ => by linarith [hv_le i]) (fun i _ => ?_)
        have : 0 ≤ (a.1 (Fin.castSucc i)) ^ 2 := sq_nonneg _
        nlinarith
      have hrest_pos : 0 < ∏ i ∈ Finset.univ.erase j, (1 - u ^ 2 * (a.1 (Fin.castSucc i)) ^ 2) := by
        refine Finset.prod_pos fun i _ => ?_
        by_cases hi : a.1 (Fin.castSucc i) = 0
        · simp [hi]
        · have hpos : 0 < (a.1 (Fin.castSucc i)) ^ 2 := sq_pos_of_ne_zero hi
          have := hv_le i
          nlinarith
      calc
        (1 - v ^ 2 * (a.1 (Fin.castSucc j)) ^ 2) *
            ∏ i ∈ Finset.univ.erase j, (1 - v ^ 2 * (a.1 (Fin.castSucc i)) ^ 2)
            ≤ (1 - v ^ 2 * (a.1 (Fin.castSucc j)) ^ 2) *
                ∏ i ∈ Finset.univ.erase j, (1 - u ^ 2 * (a.1 (Fin.castSucc i)) ^ 2) :=
              mul_le_mul_of_nonneg_left hrest_le hj_nonneg
        _ < (1 - u ^ 2 * (a.1 (Fin.castSucc j)) ^ 2) *
              ∏ i ∈ Finset.univ.erase j, (1 - u ^ 2 * (a.1 (Fin.castSucc i)) ^ 2) :=
              mul_lt_mul_of_pos_right hj_lt hrest_pos
    have hlast_le : u ^ 2 * (a.1 (Fin.last n)) ^ 2 ≤ v ^ 2 * (a.1 (Fin.last n)) ^ 2 :=
      mul_le_mul_of_nonneg_right hsu.le (sq_nonneg _)
    linarith

lemma radial_exists {n : ℕ} (hn : 1 ≤ n) (a : Metric.sphere (0 : E (n + 1)) 1) :
    ∃ t : ℝ, 0 < t ∧ inM (t • a.1) := by
  by_cases ha : ∀ i : Fin n, a.1 (Fin.castSucc i) = 0
  · refine ⟨1, zero_lt_one, ?_⟩
    have hlast : (a.1 (Fin.last n)) ^ 2 = 1 := by
      have hsum := sphere_sum_sq a
      simp [ha] at hsum
      rcases hsum with h | h <;> rw [h] <;> norm_num
    refine ⟨fun i => by simp [ha i], ?_⟩
    simp [ha, hlast]
  · push_neg at ha
    rcases ha with ⟨j, hj⟩
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j, Finset.mem_univ j⟩
    let M : ℝ := Finset.univ.sup' hne (fun i : Fin n => (a.1 (Fin.castSucc i)) ^ 2)
    have hM_pos : 0 < M := lt_of_lt_of_le (sq_pos_of_ne_zero hj)
      (Finset.le_sup' (f := fun i : Fin n => (a.1 (Fin.castSucc i)) ^ 2) (Finset.mem_univ j))
    let smax : ℝ := M⁻¹
    have hsmax_pos : 0 < smax := inv_pos.mpr hM_pos
    let g : ℝ → ℝ := fun s =>
      s * (a.1 (Fin.last n)) ^ 2 - ∏ i : Fin n, (1 - s * (a.1 (Fin.castSucc i)) ^ 2)
    have hg_cont : Continuous g := by
      refine (continuous_id.mul continuous_const).sub ?_
      exact continuous_finset_prod _ fun i _ => continuous_const.sub (continuous_id.mul continuous_const)
    have hg0 : g 0 = -1 := by simp [g]
    have hgsmax : 0 ≤ g smax := by
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup' hne (fun i : Fin n => (a.1 (Fin.castSucc i)) ^ 2)
      have hprod0 : ∏ i : Fin n, (1 - smax * (a.1 (Fin.castSucc i)) ^ 2) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        have hM_eq : (a.1 (Fin.castSucc i₀)) ^ 2 = M := hi₀.symm
        rw [hM_eq]
        change 1 - M⁻¹ * M = 0
        rw [inv_mul_cancel₀ hM_pos.ne', sub_self]
      simp only [g, hprod0, sub_zero]
      exact mul_nonneg hsmax_pos.le (sq_nonneg _)
    have hzero_mem : (0 : ℝ) ∈ Set.Icc (g 0) (g smax) := ⟨by linarith, hgsmax⟩
    obtain ⟨s, hsIcc, hgs⟩ :=
      intermediate_value_Icc hsmax_pos.le hg_cont.continuousOn hzero_mem
    have hs_pos : 0 < s := by
      rcases lt_or_eq_of_le hsIcc.1 with hlt | heq
      · exact hlt
      · rw [← heq, hg0] at hgs
        norm_num at hgs
    refine ⟨√s, Real.sqrt_pos.mpr hs_pos, ?_⟩
    have htsq : (√s) ^ 2 = s := Real.sq_sqrt hs_pos.le
    refine ⟨fun i => ?_, ?_⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]
      have hi_le : (a.1 (Fin.castSucc i)) ^ 2 ≤ M :=
        Finset.le_sup' (f := fun k : Fin n => (a.1 (Fin.castSucc k)) ^ 2) (Finset.mem_univ i)
      have hsq : (√s * a.1 (Fin.castSucc i)) ^ 2 ≤ 1 := by
        rw [mul_pow, htsq]
        calc
          s * (a.1 (Fin.castSucc i)) ^ 2 ≤ smax * M :=
            mul_le_mul hsIcc.2 hi_le (sq_nonneg _) hsmax_pos.le
          _ = 1 := inv_mul_cancel₀ hM_pos.ne'
      rw [abs_le]
      constructor <;> nlinarith
    · simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, htsq]
      linarith [show s * (a.1 (Fin.last n)) ^ 2 -
        ∏ i : Fin n, (1 - s * (a.1 (Fin.castSucc i)) ^ 2) = 0 from hgs]

lemma F_eq_iff_gamma {n : ℕ} (x y : E n) :
    F x = F y ↔ ∃ g ∈ gammaSubgroup n, g x = y := by
  constructor
  · intro hF
    have hcos : ∀ i : Fin n, Real.cos (x i) = Real.cos (y i) := fun i => by
      have := congr_arg (fun v : E (n + 1) => v (Fin.castSucc i)) hF
      simpa [F_castSucc] using this
    have hsin : ∏ i : Fin n, Real.sin (x i) = ∏ i : Fin n, Real.sin (y i) := by
      have := congr_arg (fun v : E (n + 1) => v (Fin.last n)) hF
      simpa [F_last] using this
    have hex : ∀ i : Fin n, ∃ (b : Bool) (k : ℤ),
        y i = (signVal b : ℝ) * x i + 2 * Real.pi * (k : ℝ) := fun i => by
      obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp (hcos i)
      · exact ⟨true, k, by simp [signVal]; linarith⟩
      · exact ⟨false, k, by simp [signVal]; linarith⟩
    choose b k hbk using hex
    rcases prod_signVal_eq_one_or_neg_one b with hprod1 | hprod_neg
    · refine ⟨mkIso b k, ⟨b, k, hprod1, rfl⟩, ?_⟩
      ext i
      simp [mkIso, ← hbk i]
    · have hsin_eq : ∏ i : Fin n, Real.sin (y i) = -(∏ i : Fin n, Real.sin (x i)) := by
        calc
          ∏ i : Fin n, Real.sin (y i)
              = ∏ i : Fin n, Real.sin ((signVal (b i) : ℝ) * x i + 2 * Real.pi * (k i : ℝ)) := by
                refine Finset.prod_congr rfl fun i _ => by rw [hbk i]
          _ = ∏ i : Fin n, ((signVal (b i) : ℝ) * Real.sin (x i)) := by
                refine Finset.prod_congr rfl fun i _ => sin_sign_add_two_pi _ _ _
          _ = (∏ i : Fin n, (signVal (b i) : ℝ)) * (∏ i : Fin n, Real.sin (x i)) :=
                Finset.prod_mul_distrib
          _ = ((∏ i : Fin n, signVal (b i) : ℤ) : ℝ) * (∏ i : Fin n, Real.sin (x i)) := by
                push_cast; rfl
          _ = -(∏ i : Fin n, Real.sin (x i)) := by rw [hprod_neg]; simp
      have hprod0 : ∏ i : Fin n, Real.sin (x i) = 0 := by linarith
      obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod0
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hj0
      let b' : Fin n → Bool := Function.update b j (!b j)
      let k' : Fin n → ℤ := Function.update k j (k j + signVal (b j) * m)
      have hb' : ∏ i : Fin n, signVal (b' i) = 1 := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have h1 : signVal (b' j) = -signVal (b j) := by
          simp [b', signVal_not]
        have h2 : ∏ i ∈ Finset.univ.erase j, signVal (b' i) =
            ∏ i ∈ Finset.univ.erase j, signVal (b i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ j := Finset.ne_of_mem_erase hi
          simp [b', hne]
        rw [h1, h2, neg_mul, Finset.mul_prod_erase Finset.univ (fun i => signVal (b i)) (Finset.mem_univ j), hprod_neg]
        norm_num
      refine ⟨mkIso b' k', ⟨b', k', hb', rfl⟩, ?_⟩
      ext i
      by_cases hi : i = j
      · subst hi
        simp only [mkIso, WithLp.ofLp_toLp, IsometryEquiv.coe_mk, Equiv.coe_fn_mk,
          b', k', Function.update_self, signVal_not, Int.cast_neg, Int.cast_add, Int.cast_mul]
        rw [hbk i, ← hm]
        ring
      · simp [mkIso, b', k', hi, ← hbk i]
  · rintro ⟨g, hg, rfl⟩
    exact (F_invariant g hg x).symm

lemma Phi_eq_iff_gamma {n : ℕ} (x y : E n) :
    Phi x = Phi y ↔ ∃ g ∈ gammaSubgroup n, g x = y := by
  rw [← F_eq_iff_gamma]
  constructor
  · intro hPhi
    have hval : ‖F x‖⁻¹ • F x = ‖F y‖⁻¹ • F y := congr_arg Subtype.val hPhi
    have hxpos : 0 < ‖F x‖ := norm_pos_iff.mpr (F_ne_zero x)
    have hypos : 0 < ‖F y‖ := norm_pos_iff.mpr (F_ne_zero y)
    have hx_eq : ‖F x‖ • (Phi x).1 = F x := by
      simp [Phi, smul_smul, mul_inv_cancel₀ hxpos.ne']
    have hy_eq : ‖F y‖ • (Phi x).1 = F y := by
      rw [hPhi]
      simp [Phi, smul_smul, mul_inv_cancel₀ hypos.ne']
    have hnorm_eq : ‖F x‖ = ‖F y‖ :=
      radial_unique (Phi x) hxpos hypos (hx_eq.symm ▸ F_inM x) (hy_eq.symm ▸ F_inM y)
    rw [← hx_eq, ← hy_eq, hnorm_eq]
  · intro hF
    apply Subtype.ext
    simp [Phi, hF]

lemma Phi_surjective {n : ℕ} (hn : 1 ≤ n) : Function.Surjective (Phi (n := n)) := by
  intro a
  obtain ⟨t, ht, hM⟩ := radial_exists hn a
  obtain ⟨x, hx⟩ := F_surj_M hn hM
  refine ⟨x, ?_⟩
  apply Subtype.ext
  have ha_norm : ‖a.1‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using a.2
  simp only [Phi, hx, norm_smul, Real.norm_eq_abs, abs_of_pos ht, ha_norm, mul_one,
    smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

abbrev rel (n : ℕ) : E n → E n → Prop := fun x y => ∃ g ∈ gammaSubgroup n, g x = y

lemma compactSpace_quot (n : ℕ) : CompactSpace (Quot (rel n)) := by
  let box : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 (2 * Real.pi))
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_Icc
  have hB : IsCompact (WithLp.toLp 2 '' box) := hbox.image (PiLp.continuous_toLp 2 _)
  have himg : IsCompact (Quot.mk (rel n) '' (WithLp.toLp 2 '' box)) :=
    hB.image continuous_quot_mk
  rw [← isCompact_univ_iff]
  convert himg using 1
  ext q
  simp only [Set.mem_univ, Set.mem_image, true_iff]
  induction q using Quot.ind with
  | _ x =>
    let k : Fin n → ℤ := fun i => -⌊x i / (2 * Real.pi)⌋
    let g := mkIso (fun _ => true) k
    have hg : g ∈ gammaSubgroup n := ⟨fun _ => true, k, by simp [signVal], rfl⟩
    refine ⟨g x, ?_, ?_⟩
    · refine ⟨fun i => (g x) i, fun i _ => ?_, by ext i; rfl⟩
      simp only [g, mkIso, WithLp.ofLp_toLp, IsometryEquiv.coe_mk, Equiv.coe_fn_mk,
        signVal, ↓reduceIte, Int.cast_one, one_mul, k, Int.cast_neg]
      have h2pi : 0 < 2 * Real.pi := by positivity
      have h1 : (⌊x i / (2 * Real.pi)⌋ : ℝ) ≤ x i / (2 * Real.pi) := Int.floor_le _
      have h2 : x i / (2 * Real.pi) < (⌊x i / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
      rw [le_div_iff₀ h2pi] at h1
      rw [div_lt_iff₀ h2pi] at h2
      constructor <;> linarith
    · exact (Quot.sound (⟨g, hg, rfl⟩ : rel n x (g x))).symm

noncomputable def quotHomeo {n : ℕ} (hn : 1 ≤ n) :
    Quot (rel n) ≃ₜ Metric.sphere (0 : E (n + 1)) 1 := by
  haveI : CompactSpace (Quot (rel n)) := compactSpace_quot n
  let f : Quot (rel n) → Metric.sphere (0 : E (n + 1)) 1 :=
    Quot.lift Phi (fun x y ⟨g, hg, hgx⟩ => by rw [← hgx, Phi_invariant g hg x])
  have hf_cont : Continuous f := continuous_quot_lift _ Phi_continuous
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      induction q₁ using Quot.ind with
      | _ x =>
        induction q₂ using Quot.ind with
        | _ y =>
          have hrel : rel n x y := (Phi_eq_iff_gamma x y).mp hq
          exact Quot.sound hrel
    · intro a
      obtain ⟨x, hx⟩ := Phi_surjective hn a
      exact ⟨Quot.mk (rel n) x, hx⟩
  exact hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)

end OMA.P_mo_320243

theorem OMA.solution : type_of% @OMA.S_mo_320243.main := by
  intro n hn
  refine ⟨OMA.P_mo_320243.gammaSubgroup n,
    OMA.P_mo_320243.properly_discontinuous n,
    ⟨OMA.P_mo_320243.quotHomeo (by omega)⟩⟩
