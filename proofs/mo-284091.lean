import OMAStatements.S_mo_284091
-- Earlier partial proof by: gemini-4-neon-xhigh
open OMA.S_mo_284091
open scoped Pointwise



namespace OMA_mo284091

/-! ### Section 1: Basic definitions and properties -/

def mOf (X : ℕ) : ℕ :=
  Nat.findGreatest (fun a => a ^ 4 < X) X

theorem mOf_pow_lt {X : ℕ} (hX : 1 ≤ X) : (mOf X) ^ 4 < X := by
  unfold mOf
  have h0 : (0 : ℕ) ^ 4 < X := by omega
  exact Nat.findGreatest_spec (P := fun a => a ^ 4 < X) (m := 0) (Nat.zero_le X) h0

theorem mOf_le_iff {X : ℕ} (hX : 1 ≤ X) (a : ℕ) : a ^ 4 < X ↔ a ≤ mOf X := by
  constructor
  · intro ha
    have haX : a ≤ X := by
      have : a ≤ a ^ 4 := by
        rcases a with _ | a
        · simp
        · exact Nat.le_self_pow (by norm_num) (a + 1)
      omega
    exact Nat.le_findGreatest haX ha
  · intro ha
    exact lt_of_le_of_lt (Nat.pow_le_pow_left ha 4) (mOf_pow_lt hX)

theorem mOf_pos {X : ℕ} (hX : 2 ≤ X) : 1 ≤ mOf X := by
  rw [← mOf_le_iff (by omega)]
  norm_num
  omega

theorem le_mOf_succ_pow {X : ℕ} (hX : 1 ≤ X) : X ≤ (mOf X + 1) ^ 4 := by
  by_contra h
  push Not at h
  have := (mOf_le_iff hX (mOf X + 1)).mp h
  omega

theorem tendsto_mOf : Filter.Tendsto mOf Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  refine ⟨(b + 1) ^ 4 + 1, fun X hX => ?_⟩
  have h1 : 1 ≤ X := by omega
  have hlt : b ^ 4 < X := by
    have : b ^ 4 ≤ (b + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ b) 4
    omega
  exact (mOf_le_iff h1 b).mp hlt

theorem bounds {d : ℕ} (f : ReducedForm d) :
    0 < f.1.a ∧ f.1.a ≤ d ∧ -(d : ℤ) ≤ f.1.b ∧ f.1.b ≤ d ∧ 0 < f.1.c ∧ f.1.c ≤ d := by
  obtain ⟨h1, h2, h3, -, h5, -⟩ := f.2
  have hb := abs_le.mp h2
  have hb2 : f.1.b ^ 2 ≤ f.1.a ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hac : f.1.a * f.1.a ≤ f.1.a * f.1.c := mul_le_mul_of_nonneg_left h3 h1.le
  have ha1 : 1 ≤ f.1.a := by omega
  have hc1 : f.1.c ≤ f.1.a * f.1.c := by
    nlinarith [mul_le_mul_of_nonneg_right ha1 (by linarith : (0 : ℤ) ≤ f.1.c)]
  have h3ac : 3 * (f.1.a * f.1.c) ≤ d := by nlinarith
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

instance instFiniteReducedForm (d : ℕ) : Finite (ReducedForm d) := by
  let S : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (-(d : ℤ)) d
  have hS : ∀ f : ReducedForm d, (f.1.a, f.1.b, f.1.c) ∈ S := by
    intro f
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := bounds f
    simp only [S, Finset.mem_product, Finset.mem_Icc]
    omega
  refine Finite.of_injective (fun f : ReducedForm d => (⟨(f.1.a, f.1.b, f.1.c), hS f⟩ : S)) ?_
  rintro ⟨⟨a, b, c⟩, hf⟩ ⟨⟨a', b', c'⟩, hg⟩ h
  simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

theorem isEmpty_of_mod (d : ℕ) (h : d % 4 = 1 ∨ d % 4 = 2) : IsEmpty (ReducedForm d) := by
  refine ⟨fun f => ?_⟩
  obtain ⟨-, -, -, -, h5, -⟩ := f.2
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' f.1.b
  · rw [hk] at h5
    have : (d : ℤ) = 4 * (f.1.a * f.1.c - k ^ 2) := by linear_combination h5
    generalize f.1.a * f.1.c - k ^ 2 = t at this
    omega
  · rw [hk] at h5
    have : (d : ℤ) = 4 * (f.1.a * f.1.c - k ^ 2 - k) - 1 := by linear_combination h5
    generalize f.1.a * f.1.c - k ^ 2 - k = t at this
    omega

theorem b_mem_Ioc {d : ℕ} (f : ReducedForm d) : -f.1.a < f.1.b ∧ f.1.b ≤ f.1.a := by
  obtain ⟨ha, hb, _, hbd, _, _⟩ := f.2
  have h1 := abs_le.mp hb
  refine ⟨?_, h1.2⟩
  by_contra h
  push Not at h
  have hba : f.1.b = -f.1.a := le_antisymm h h1.1
  have habs : |f.1.b| = f.1.a := by rw [hba, abs_neg, abs_of_pos ha]
  have hnn : 0 ≤ f.1.b := hbd (Or.inl habs)
  omega

theorem d_ge_three_of_reduced {d : ℕ} (f : ReducedForm d) : 3 ≤ d := by
  obtain ⟨ha, hb, hc, _, hdisc, _⟩ := f.2
  have hb2 : f.1.b ^ 2 ≤ f.1.a ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hac : f.1.a * f.1.a ≤ f.1.a * f.1.c := mul_le_mul_of_nonneg_left hc ha.le
  have : 3 * f.1.a ^ 2 ≤ (d : ℤ) := by nlinarith
  have : 1 ≤ f.1.a ^ 2 := by nlinarith
  omega

def principalForm (d : ℕ) (hd : 3 ≤ d) (h : d % 4 = 0 ∨ d % 4 = 3) : ReducedForm d :=
  ⟨⟨1, ((d % 2 : ℕ) : ℤ), (((d + d % 2) / 4 : ℕ) : ℤ)⟩, by
    dsimp only
    have h2 : d % 2 = 0 ∨ d % 2 = 1 := by omega
    refine ⟨one_pos, ?_, ?_, fun _ => by positivity, ?_, by simp⟩
    · rw [abs_of_nonneg (by positivity)]; omega
    · omega
    · rcases h2 with h2 | h2 <;> simp only [h2] <;> norm_num <;> omega⟩

theorem formIdeal_principal (d : ℕ) (hd : 3 ≤ d) (h : d % 4 = 0 ∨ d % 4 = 3) :
    formIdeal (principalForm d hd h) = quadraticOrder d := by
  unfold formIdeal quadraticOrder principalForm
  dsimp only
  generalize d % 2 = e
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro x (rfl | rfl) <;>
    rw [SetLike.mem_coe, Submodule.mem_span_pair]
  · refine ⟨1, 0, ?_⟩; ext
    · simp [QuadraticAlgebra.re_one]
    · simp [QuadraticAlgebra.im_one]
  · refine ⟨-(e : ℤ), 1, ?_⟩; ext
    · simp [QuadraticAlgebra.re_one]; ring
    · simp [QuadraticAlgebra.im_one]
  · refine ⟨1, 0, ?_⟩; ext
    · simp [QuadraticAlgebra.re_one]
    · simp [QuadraticAlgebra.im_one]
  · refine ⟨(e : ℤ), 1, ?_⟩; ext
    · simp [QuadraticAlgebra.re_one]; ring
    · simp [QuadraticAlgebra.im_one]

theorem order_sq_mem (d : ℕ) (h : d % 4 = 0 ∨ d % 4 = 3) :
    (⟨((d % 2 : ℕ) : ℚ) / 2, 1 / 2⟩ : QuadraticField d) * ⟨((d % 2 : ℕ) : ℚ) / 2, 1 / 2⟩ ∈
      quadraticOrder d := by
  unfold quadraticOrder
  rw [Submodule.mem_span_pair]
  rcases h with h | h
  · obtain ⟨k, hk⟩ : ∃ k, d = 4 * k := ⟨d / 4, by omega⟩
    have he : d % 2 = 0 := by omega
    have hd : (d : ℚ) = 4 * (k : ℚ) := by rw [hk]; push_cast; ring
    refine ⟨-(k : ℤ), 0, ?_⟩
    rw [he]
    ext
    · simp [hd]; ring
    · simp
  · obtain ⟨k, hk⟩ : ∃ k, d = 4 * k + 3 := ⟨d / 4, by omega⟩
    have he : d % 2 = 1 := by omega
    have hd : (d : ℚ) = 4 * (k : ℚ) + 3 := by rw [hk]; push_cast; ring
    refine ⟨-(k : ℤ) - 1, 1, ?_⟩
    rw [he]
    ext
    · simp [QuadraticAlgebra.re_one, hd]; ring
    · simp [QuadraticAlgebra.im_one]; ring

theorem order_mul_self (d : ℕ) (h : d % 4 = 0 ∨ d % 4 = 3) :
    quadraticOrder d * quadraticOrder d = quadraticOrder d := by
  have h1 : (1 : QuadraticField d) ∈ quadraticOrder d :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hw : (⟨((d % 2 : ℕ) : ℚ) / 2, 1 / 2⟩ : QuadraticField d) ∈ quadraticOrder d :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  apply le_antisymm
  · conv_lhs => rw [quadraticOrder, Submodule.span_mul_span]
    rw [Submodule.span_le]
    rintro x ⟨y, hy, z, hz, rfl⟩
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · simpa using h1
    · simpa using hw
    · simpa using hw
    · exact order_sq_mem d h
  · intro x hx
    have := Submodule.mul_mem_mul hx h1
    rwa [mul_one] at this

theorem order_pow_succ (d : ℕ) (h : d % 4 = 0 ∨ d % 4 = 3) (n : ℕ) :
    quadraticOrder d ^ (n + 1) = quadraticOrder d := by
  induction n with
  | zero => exact pow_one _
  | succ n ih => rw [pow_succ, ih, order_mul_self d h]

theorem one_le_fourTorsionCount (d : ℕ) (hd : 3 ≤ d) (h : d % 4 = 0 ∨ d % 4 = 3) :
    1 ≤ fourTorsionCount d := by
  have h4 : quadraticOrder d ^ 4 = quadraticOrder d := order_pow_succ d h 3
  have : Nonempty {f : ReducedForm d // SameClass (formIdeal f ^ 4) (quadraticOrder d)} :=
    ⟨⟨principalForm d hd h, 1, by rw [formIdeal_principal, h4, Units.val_one, one_smul]⟩⟩
  exact Nat.card_pos

/-! ### Section 2: Ambiguous forms and 4-torsion lower bound -/

theorem quadraticOrder_eq_span_of_odd {d : ℕ} (hd2 : d % 2 = 1) (b : ℤ) (hb : Odd b) :
    quadraticOrder d = Submodule.span ℤ {(1 : QuadraticField d), ⟨-(b : ℚ) / 2, 1 / 2⟩} := by
  obtain ⟨k, rfl⟩ := hb
  unfold quadraticOrder
  rw [hd2]
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro x (rfl | rfl) <;>
    rw [SetLike.mem_coe, Submodule.mem_span_pair]
  · refine ⟨1, 0, ?_⟩; ext
    · simp [QuadraticAlgebra.re_one]
    · simp [QuadraticAlgebra.im_one]
  · refine ⟨k + 1, 1, ?_⟩; ext
    · simp [QuadraticAlgebra.re_one]; ring
    · simp [QuadraticAlgebra.im_one]
  · refine ⟨1, 0, ?_⟩; ext
    · simp [QuadraticAlgebra.re_one]
    · simp [QuadraticAlgebra.im_one]
  · refine ⟨-(k + 1), 1, ?_⟩; ext
    · simp [QuadraticAlgebra.re_one]; ring
    · simp [QuadraticAlgebra.im_one]

theorem quadraticOrder_eq_span_of_even {d : ℕ} (hd2 : d % 2 = 0) (b : ℤ) (hb : Even b) :
    quadraticOrder d = Submodule.span ℤ {(1 : QuadraticField d), ⟨-(b : ℚ) / 2, 1 / 2⟩} := by
  obtain ⟨k, rfl⟩ := hb
  unfold quadraticOrder
  rw [hd2]
  apply le_antisymm <;> rw [Submodule.span_le] <;> rintro x (rfl | rfl) <;>
    rw [SetLike.mem_coe, Submodule.mem_span_pair]
  · refine ⟨1, 0, ?_⟩; ext
    · simp [QuadraticAlgebra.re_one]
    · simp [QuadraticAlgebra.im_one]
  · refine ⟨k, 1, ?_⟩; ext
    · simp
    · simp
  · refine ⟨1, 0, ?_⟩; ext
    · simp [QuadraticAlgebra.re_one]
    · simp [QuadraticAlgebra.im_one]
  · refine ⟨-k, 1, ?_⟩; ext
    · simp
    · simp

theorem smul_mul_smul_submodule {d : ℕ} (u v : QuadraticField d)
    (I J : Submodule ℤ (QuadraticField d)) :
    (u • I) * (v • J) = (u * v) • (I * J) := by
  apply le_antisymm
  · rw [Submodule.mul_le]
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    obtain ⟨b, hb, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨a * b, Submodule.mul_mem_mul ha hb, ?_⟩
    simp only [smul_eq_mul]; ring
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      have : (u * v) • (a * b) = (u • a) * (v • b) := by simp only [smul_eq_mul]; ring
      rw [this]
      exact Submodule.mul_mem_mul
        (Submodule.smul_mem_pointwise_smul _ _ _ ha)
        (Submodule.smul_mem_pointwise_smul _ _ _ hb)
    · intro y₁ y₂ hy₁ hy₂
      rw [smul_add]
      exact Submodule.add_mem _ hy₁ hy₂

theorem sameClass_pow_four_of_sq_smul {d : ℕ} (hmod : d % 4 = 0 ∨ d % 4 = 3)
    (f : ReducedForm d) (u : (QuadraticField d)ˣ)
    (hsq : formIdeal f * formIdeal f = (u : QuadraticField d) • quadraticOrder d) :
    SameClass (formIdeal f ^ 4) (quadraticOrder d) := by
  refine ⟨u * u, ?_⟩
  have h4 : formIdeal f ^ 4 = (formIdeal f * formIdeal f) * (formIdeal f * formIdeal f) := by
    rw [pow_succ, pow_succ, pow_succ, pow_one, mul_assoc]
  rw [h4, hsq, smul_mul_smul_submodule, order_mul_self d hmod, Units.val_mul]

/-- Unit in QuadraticField d from a nonzero rational. -/
noncomputable def ratUnit {d : ℕ} (r : ℚ) (hr : r ≠ 0) : (QuadraticField d)ˣ :=
  ⟨⟨r, 0⟩, ⟨r⁻¹, 0⟩,
    by
      ext
      · simp [QuadraticAlgebra.re_one, hr]
      · simp [QuadraticAlgebra.im_one],
    by
      ext
      · simp [QuadraticAlgebra.re_one, hr]
      · simp [QuadraticAlgebra.im_one]⟩

theorem theta_sq {d : ℕ} (a b c : ℤ) (hdisc : b ^ 2 - 4 * a * c = -(d : ℤ)) :
    (⟨-(b : ℚ) / 2, 1 / 2⟩ : QuadraticField d) * ⟨-(b : ℚ) / 2, 1 / 2⟩ =
      (-(a * c : ℤ)) • (1 : QuadraticField d) + (-b) • ⟨-(b : ℚ) / 2, 1 / 2⟩ := by
  have hd : (d : ℚ) = 4 * a * c - b ^ 2 := by
    have : ((b ^ 2 - 4 * a * c : ℤ) : ℚ) = (-(d : ℤ) : ℚ) := by exact_mod_cast hdisc
    push_cast at this
    linarith
  ext
  · simp [zsmul_eq_mul, QuadraticAlgebra.re_one, hd]; ring
  · simp [zsmul_eq_mul, QuadraticAlgebra.im_one]; ring

/-- b = 0 reduced forms are 4-torsion. -/
theorem sameClass_pow_four_of_b_eq_zero {d : ℕ} (f : ReducedForm d) (hb : f.1.b = 0) :
    SameClass (formIdeal f ^ 4) (quadraticOrder d) := by
  obtain ⟨ha, _, _, _, hdisc, hgcd⟩ := f.2
  rw [hb] at hdisc hgcd
  have hmod : d % 4 = 0 := by
    have : (d : ℤ) = 4 * (f.1.a * f.1.c) := by linarith
    omega
  have hd2 : d % 2 = 0 := by omega
  have hO : quadraticOrder d =
      Submodule.span ℤ {(1 : QuadraticField d), ⟨0, 1 / 2⟩} := by
    simpa using quadraticOrder_eq_span_of_even hd2 0 ⟨0, rfl⟩
  have hco : IsCoprime f.1.a f.1.c := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    show Nat.gcd _ _ = 1
    simpa using hgcd
  have ha0 : (f.1.a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  refine sameClass_pow_four_of_sq_smul (Or.inl hmod) f (ratUnit (f.1.a : ℚ) ha0) ?_
  change formIdeal f * formIdeal f = (⟨(f.1.a : ℚ), 0⟩ : QuadraticField d) • quadraticOrder d
  have hI : formIdeal f = Submodule.span ℤ {(⟨(f.1.a : ℚ), 0⟩ : QuadraticField d), ⟨0, 1 / 2⟩} := by
    unfold formIdeal; rw [hb]; simp
  have hth : (⟨0, 1 / 2⟩ : QuadraticField d) * ⟨0, 1 / 2⟩ =
      (-(f.1.a * f.1.c : ℤ)) • (1 : QuadraticField d) := by
    have := theta_sq (d := d) f.1.a 0 f.1.c (by simpa using hdisc)
    simpa using this
  rw [hI, hO]
  apply le_antisymm
  · rw [Submodule.span_mul_span, Submodule.span_le]
    rintro x ⟨y, hy, z, hz, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_smul_pointwise_iff_exists]
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · refine ⟨f.1.a • (1 : QuadraticField d),
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)), ?_⟩
      ext
      · simp [smul_eq_mul, zsmul_eq_mul, QuadraticAlgebra.re_one]
      · simp [smul_eq_mul, zsmul_eq_mul, QuadraticAlgebra.im_one]
    · exact ⟨⟨0, 1 / 2⟩, Submodule.subset_span (Set.mem_insert_of_mem _ rfl), rfl⟩
    · refine ⟨⟨0, 1 / 2⟩,
        Submodule.subset_span (Set.mem_insert_of_mem _ rfl), ?_⟩
      dsimp only; simp only [smul_eq_mul]; ring
    · refine ⟨(-f.1.c) • (1 : QuadraticField d),
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)), ?_⟩
      dsimp only
      rw [hth]
      ext
      · simp [smul_eq_mul, zsmul_eq_mul]
      · simp [smul_eq_mul, zsmul_eq_mul]
  · rw [Submodule.smul_span, Set.smul_set_insert, Set.smul_set_singleton, Submodule.span_le]
    have hp : (⟨(f.1.a : ℚ), 0⟩ : QuadraticField d) ∈
        Submodule.span ℤ {(⟨(f.1.a : ℚ), 0⟩ : QuadraticField d), ⟨0, 1 / 2⟩} :=
      Submodule.subset_span (Set.mem_insert _ _)
    have hq : (⟨0, 1 / 2⟩ : QuadraticField d) ∈
        Submodule.span ℤ {(⟨(f.1.a : ℚ), 0⟩ : QuadraticField d), ⟨0, 1 / 2⟩} :=
      Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    rintro z (rfl | rfl)
    · obtain ⟨s, t, hst⟩ := hco
      have hst' : (s : ℚ) * f.1.a + t * f.1.c = 1 := by exact_mod_cast hst
      have e : (⟨(f.1.a : ℚ), 0⟩ : QuadraticField d) • (1 : QuadraticField d) =
          s • ((⟨(f.1.a : ℚ), 0⟩ : QuadraticField d) * ⟨(f.1.a : ℚ), 0⟩) +
            (-t) • ((⟨0, 1 / 2⟩ : QuadraticField d) * ⟨0, 1 / 2⟩) := by
        rw [hth]
        ext
        · simp [smul_eq_mul, zsmul_eq_mul, QuadraticAlgebra.re_one]
          linear_combination (-(f.1.a : ℚ)) * hst'
        · simp [smul_eq_mul, zsmul_eq_mul, QuadraticAlgebra.im_one]
      rw [SetLike.mem_coe, e]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ s (Submodule.mul_mem_mul hp hp))
        (Submodule.smul_mem _ (-t) (Submodule.mul_mem_mul hq hq))
    · exact Submodule.mul_mem_mul hp hq

/-- b = a reduced forms with d % 4 = 3 are 4-torsion. -/
theorem sameClass_pow_four_of_b_eq_a {d : ℕ} (hmod : d % 4 = 3)
    (f : ReducedForm d) (hba : f.1.b = f.1.a) :
    SameClass (formIdeal f ^ 4) (quadraticOrder d) := by
  obtain ⟨ha, _, _, _, hdisc, hgcd⟩ := f.2
  have hd2 : d % 2 = 1 := by omega
  have hodd : Odd f.1.a := by
    rw [hba] at hdisc
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' f.1.a
    · rw [hk] at hdisc
      have : (d : ℤ) = 4 * (2 * k * f.1.c - k ^ 2) := by linear_combination hdisc
      generalize 2 * k * f.1.c - k ^ 2 = t at this
      omega
    · exact ⟨k, hk⟩
  have hO : quadraticOrder d =
      Submodule.span ℤ {(1 : QuadraticField d), ⟨-(f.1.a : ℚ) / 2, 1 / 2⟩} :=
    quadraticOrder_eq_span_of_odd hd2 f.1.a hodd
  have hco : IsCoprime f.1.a f.1.c := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    show Nat.gcd _ _ = 1
    rw [hba] at hgcd
    have : f.1.a.natAbs.gcd (f.1.a.natAbs.gcd f.1.c.natAbs) = f.1.a.natAbs.gcd f.1.c.natAbs := by
      rw [← Nat.gcd_assoc, Nat.gcd_self]
    rwa [this] at hgcd
  have ha0 : (f.1.a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  refine sameClass_pow_four_of_sq_smul (Or.inr hmod) f (ratUnit (f.1.a : ℚ) ha0) ?_
  change formIdeal f * formIdeal f = (⟨(f.1.a : ℚ), 0⟩ : QuadraticField d) • quadraticOrder d
  set θ : QuadraticField d := ⟨-(f.1.a : ℚ) / 2, 1 / 2⟩
  have hI : formIdeal f = Submodule.span ℤ {(⟨(f.1.a : ℚ), 0⟩ : QuadraticField d), θ} := by
    unfold formIdeal; rw [hba]
  have hth : θ * θ = (-(f.1.a * f.1.c : ℤ)) • (1 : QuadraticField d) + (-f.1.a) • θ :=
    theta_sq f.1.a f.1.a f.1.c (by rwa [hba] at hdisc)
  rw [hI, hO]
  apply le_antisymm
  · rw [Submodule.span_mul_span, Submodule.span_le]
    rintro x ⟨y, hy, z, hz, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_smul_pointwise_iff_exists]
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · refine ⟨f.1.a • (1 : QuadraticField d),
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)), ?_⟩
      ext
      · simp [smul_eq_mul, zsmul_eq_mul, QuadraticAlgebra.re_one]
      · simp [smul_eq_mul, zsmul_eq_mul, QuadraticAlgebra.im_one]
    · exact ⟨θ, Submodule.subset_span (Set.mem_insert_of_mem _ rfl), rfl⟩
    · refine ⟨θ, Submodule.subset_span (Set.mem_insert_of_mem _ rfl), ?_⟩
      dsimp only; simp only [smul_eq_mul]; ring
    · refine ⟨(-f.1.c) • (1 : QuadraticField d) + (-1 : ℤ) • θ,
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))), ?_⟩
      dsimp only
      rw [hth]
      ext
      · simp [θ, smul_eq_mul, zsmul_eq_mul, QuadraticAlgebra.re_one]; ring
      · simp [θ, smul_eq_mul, zsmul_eq_mul, QuadraticAlgebra.im_one]
  · rw [Submodule.smul_span, Set.smul_set_insert, Set.smul_set_singleton, Submodule.span_le]
    have hp : (⟨(f.1.a : ℚ), 0⟩ : QuadraticField d) ∈
        Submodule.span ℤ {(⟨(f.1.a : ℚ), 0⟩ : QuadraticField d), θ} :=
      Submodule.subset_span (Set.mem_insert _ _)
    have hq : θ ∈ Submodule.span ℤ {(⟨(f.1.a : ℚ), 0⟩ : QuadraticField d), θ} :=
      Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    rintro z (rfl | rfl)
    · obtain ⟨s, t, hst⟩ := hco
      have hst' : (s : ℚ) * f.1.a + t * f.1.c = 1 := by exact_mod_cast hst
      have e : (⟨(f.1.a : ℚ), 0⟩ : QuadraticField d) • (1 : QuadraticField d) =
          s • ((⟨(f.1.a : ℚ), 0⟩ : QuadraticField d) * ⟨(f.1.a : ℚ), 0⟩) +
            (-t) • ((⟨(f.1.a : ℚ), 0⟩ : QuadraticField d) * θ + θ * θ) := by
        rw [hth]
        ext
        · simp [θ, smul_eq_mul, zsmul_eq_mul, QuadraticAlgebra.re_one]
          linear_combination (-(f.1.a : ℚ)) * hst'
        · simp [θ, smul_eq_mul, zsmul_eq_mul, QuadraticAlgebra.im_one]
      rw [SetLike.mem_coe, e]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ s (Submodule.mul_mem_mul hp hp))
        (Submodule.smul_mem _ (-t) (Submodule.add_mem _
          (Submodule.mul_mem_mul hp hq) (Submodule.mul_mem_mul hq hq)))
    · exact Submodule.mul_mem_mul hp hq

/-- c = a reduced forms with d % 4 = 3 are 4-torsion. -/
theorem sameClass_pow_four_of_c_eq_a {d : ℕ} (hmod : d % 4 = 3)
    (f : ReducedForm d) (hca : f.1.c = f.1.a) :
    SameClass (formIdeal f ^ 4) (quadraticOrder d) := by
  obtain ⟨ha, _, _, _, hdisc, hgcd⟩ := f.2
  have hd2 : d % 2 = 1 := by omega
  have hodd : Odd f.1.b := by
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' f.1.b
    · rw [hk] at hdisc
      have : (d : ℤ) = 4 * (f.1.a * f.1.c - k ^ 2) := by linear_combination hdisc
      generalize f.1.a * f.1.c - k ^ 2 = t at this
      omega
    · exact ⟨k, hk⟩
  have hO : quadraticOrder d =
      Submodule.span ℤ {(1 : QuadraticField d), ⟨-(f.1.b : ℚ) / 2, 1 / 2⟩} :=
    quadraticOrder_eq_span_of_odd hd2 f.1.b hodd
  have hco : IsCoprime f.1.a f.1.b := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    show Nat.gcd _ _ = 1
    rw [hca] at hgcd
    have : f.1.a.natAbs.gcd (f.1.b.natAbs.gcd f.1.a.natAbs) = f.1.a.natAbs.gcd f.1.b.natAbs := by
      rw [Nat.gcd_comm f.1.b.natAbs f.1.a.natAbs, ← Nat.gcd_assoc, Nat.gcd_self]
    rwa [this] at hgcd
  set θ : QuadraticField d := ⟨-(f.1.b : ℚ) / 2, 1 / 2⟩
  have hth : θ * θ = (-(f.1.a * f.1.a : ℤ)) • (1 : QuadraticField d) + (-f.1.b) • θ :=
    theta_sq f.1.a f.1.b f.1.a (by rwa [hca] at hdisc)
  have ha0 : (f.1.a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hmul : θ * ((-f.1.b) • (1 : QuadraticField d) + (-1 : ℤ) • θ) =
      ⟨(f.1.a : ℚ) * (f.1.a : ℚ), 0⟩ := by
    have h1 : θ * ((-f.1.b) • (1 : QuadraticField d) + (-1 : ℤ) • θ) =
        (-f.1.b) • θ - θ * θ := by
      rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, neg_one_zsmul, sub_eq_add_neg]
    rw [h1, hth]
    ext
    · simp [zsmul_eq_mul, QuadraticAlgebra.re_one]
    · simp [zsmul_eq_mul, QuadraticAlgebra.im_one]
  let uθ : (QuadraticField d)ˣ :=
    ⟨θ, ⟨((f.1.a : ℚ) * f.1.a)⁻¹, 0⟩ * ((-f.1.b) • (1 : QuadraticField d) + (-1 : ℤ) • θ), by
      calc θ * (⟨((f.1.a : ℚ) * f.1.a)⁻¹, 0⟩ * ((-f.1.b) • (1 : QuadraticField d) + (-1 : ℤ) • θ))
          = ⟨((f.1.a : ℚ) * f.1.a)⁻¹, 0⟩ * (θ * ((-f.1.b) • (1 : QuadraticField d) + (-1 : ℤ) • θ)) := by ring
        _ = ⟨((f.1.a : ℚ) * f.1.a)⁻¹, 0⟩ * ⟨(f.1.a : ℚ) * f.1.a, 0⟩ := by rw [hmul]
        _ = 1 := by
          ext
          · simp [QuadraticAlgebra.re_one]; field_simp [ha0]
          · simp [QuadraticAlgebra.im_one], by
      calc (⟨((f.1.a : ℚ) * f.1.a)⁻¹, 0⟩ * ((-f.1.b) • (1 : QuadraticField d) + (-1 : ℤ) • θ)) * θ
          = ⟨((f.1.a : ℚ) * f.1.a)⁻¹, 0⟩ * (θ * ((-f.1.b) • (1 : QuadraticField d) + (-1 : ℤ) • θ)) := by ring
        _ = ⟨((f.1.a : ℚ) * f.1.a)⁻¹, 0⟩ * ⟨(f.1.a : ℚ) * f.1.a, 0⟩ := by rw [hmul]
        _ = 1 := by
          ext
          · simp [QuadraticAlgebra.re_one]; field_simp [ha0]
          · simp [QuadraticAlgebra.im_one]⟩
  refine sameClass_pow_four_of_sq_smul (Or.inr hmod) f uθ ?_
  change formIdeal f * formIdeal f = θ • quadraticOrder d
  have hI : formIdeal f = Submodule.span ℤ {(⟨(f.1.a : ℚ), 0⟩ : QuadraticField d), θ} := rfl
  rw [hI, hO]
  apply le_antisymm
  · rw [Submodule.span_mul_span, Submodule.span_le]
    rintro x ⟨y, hy, z, hz, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_smul_pointwise_iff_exists]
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · refine ⟨(-f.1.b) • (1 : QuadraticField d) + (-1 : ℤ) • θ,
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))), ?_⟩
      change θ * _ = _
      rw [hmul]
      ext <;> simp
    · refine ⟨f.1.a • (1 : QuadraticField d),
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)), ?_⟩
      ext
      · simp [θ, smul_eq_mul, zsmul_eq_mul, QuadraticAlgebra.re_one]; ring
      · simp [θ, smul_eq_mul, zsmul_eq_mul, QuadraticAlgebra.im_one]; ring
    · refine ⟨f.1.a • (1 : QuadraticField d),
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)), ?_⟩
      ext
      · simp [θ, smul_eq_mul, zsmul_eq_mul]
      · simp [θ, smul_eq_mul, zsmul_eq_mul]
    · exact ⟨θ, Submodule.subset_span (Set.mem_insert_of_mem _ rfl), rfl⟩
  · rw [Submodule.smul_span, Set.smul_set_insert, Set.smul_set_singleton, Submodule.span_le]
    have hp : (⟨(f.1.a : ℚ), 0⟩ : QuadraticField d) ∈
        Submodule.span ℤ {(⟨(f.1.a : ℚ), 0⟩ : QuadraticField d), θ} :=
      Submodule.subset_span (Set.mem_insert _ _)
    have hq : θ ∈ Submodule.span ℤ {(⟨(f.1.a : ℚ), 0⟩ : QuadraticField d), θ} :=
      Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    rintro z (rfl | rfl)
    · obtain ⟨s, t, hst⟩ := hco
      have hst' : (s : ℚ) * f.1.a + t * f.1.b = 1 := by exact_mod_cast hst
      have e : θ • (1 : QuadraticField d) =
          s • ((⟨(f.1.a : ℚ), 0⟩ : QuadraticField d) * θ) +
            (-t) • ((⟨(f.1.a : ℚ), 0⟩ : QuadraticField d) * ⟨(f.1.a : ℚ), 0⟩ + θ * θ) := by
        rw [hth]
        ext
        · simp [θ, smul_eq_mul, zsmul_eq_mul, QuadraticAlgebra.re_one]
          linear_combination ((f.1.b : ℚ) / 2) * hst'
        · simp [θ, smul_eq_mul, zsmul_eq_mul, QuadraticAlgebra.im_one]
          linear_combination (-(1 : ℚ) / 2) * hst'
      rw [SetLike.mem_coe, e]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ s (Submodule.mul_mem_mul hp hq))
        (Submodule.smul_mem _ (-t) (Submodule.add_mem _
          (Submodule.mul_mem_mul hp hp) (Submodule.mul_mem_mul hq hq)))
    · exact Submodule.mul_mem_mul hq hq

/-! ### Subset factorization and 4-torsion counting -/

def subsetPart (n : ℕ) (T : Finset ℕ) : ℕ :=
  ∏ p ∈ T, p ^ (n.factorization p)

theorem subsetPart_dvd {n : ℕ} (hn : n ≠ 0) (T : Finset ℕ) : subsetPart n T ∣ n := by
  unfold subsetPart
  have h1 : ∏ p ∈ T, p ^ n.factorization p = ∏ p ∈ T ∩ n.primeFactors, p ^ n.factorization p := by
    symm
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hpT hpnot
    have hp0 : n.factorization p = 0 := by
      by_contra h
      exact hpnot (Finset.mem_inter.2 ⟨hpT, Finsupp.mem_support_iff.2 h⟩)
    simp [hp0]
  rw [h1]
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.inter_subset_right

theorem subsetPart_pos {n : ℕ} (hn : n ≠ 0) (T : Finset ℕ) : 0 < subsetPart n T :=
  Nat.pos_of_dvd_of_pos (subsetPart_dvd hn T) (Nat.pos_of_ne_zero hn)

theorem subsetPart_coprime_div {n : ℕ} (hn : n ≠ 0) (T : Finset ℕ) :
    Nat.Coprime (subsetPart n T) (n / subsetPart n T) := by
  set u := subsetPart n T
  have hu_dvd : u ∣ n := subsetPart_dvd hn T
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hg
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpu : p ∣ u := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpv : p ∣ n / u := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hpT : p ∈ T := by
    obtain ⟨q, hqT, hpq⟩ := hp.prime.exists_mem_finset_dvd hpu
    have hq_prime : q.Prime := by
      have hpos : n.factorization q ≠ 0 := by
        intro h0
        rw [h0, pow_zero] at hpq
        exact hp.not_dvd_one hpq
      exact Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.2 hpos)
    have hpq' : p ∣ q := hp.dvd_of_dvd_pow hpq
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).1 hpq'
    rwa [this]
  have hpow_dvd : p ^ n.factorization p ∣ u := Finset.dvd_prod_of_mem _ hpT
  have hmul : u * (n / u) = n := Nat.mul_div_cancel' hu_dvd
  have hpow_succ : p ^ (n.factorization p + 1) ∣ n := by
    rw [pow_succ]
    nth_rw 2 [← hmul]
    exact mul_dvd_mul hpow_dvd hpv
  have hle := (hp.pow_dvd_iff_le_factorization hn).1 hpow_succ
  omega

theorem mem_of_dvd_subsetPart {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ n) {T : Finset ℕ} (hTS : T ⊆ S) {p : ℕ} (hp : p ∈ S) :
    p ∣ subsetPart n T ↔ p ∈ T := by
  have hp_prime : p.Prime := (hS p hp).1
  have hp_dvd : p ∣ n := (hS p hp).2
  constructor
  · intro hpu
    obtain ⟨q, hqT, hpq⟩ := hp_prime.prime.exists_mem_finset_dvd hpu
    have hq_prime : q.Prime := (hS q (hTS hqT)).1
    have : p = q := (Nat.prime_dvd_prime_iff_eq hp_prime hq_prime).1 (hp_prime.dvd_of_dvd_pow hpq)
    rwa [this]
  · intro hpT
    have hpos : 1 ≤ n.factorization p :=
      (hp_prime.dvd_iff_one_le_factorization hn).1 hp_dvd
    exact dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hpT)

theorem subsetPart_eq_imp {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ n) {T₁ T₂ : Finset ℕ} (hT₁ : T₁ ⊆ S) (hT₂ : T₂ ⊆ S)
    (heq : subsetPart n T₁ = subsetPart n T₂) : T₁ = T₂ := by
  ext p
  by_cases hp : p ∈ S
  · rw [← mem_of_dvd_subsetPart hn hS hT₁ hp, ← mem_of_dvd_subsetPart hn hS hT₂ hp, heq]
  · constructor <;> intro h <;> exact absurd (by first | exact hT₁ h | exact hT₂ h) hp

theorem subsetPart_mul_eq_imp {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ n) {T₁ T₂ : Finset ℕ} (hT₁ : T₁ ⊆ S) (hT₂ : T₂ ⊆ S)
    (hmul : subsetPart n T₁ * subsetPart n T₂ = n) : T₂ = S \ T₁ := by
  ext p
  rw [Finset.mem_sdiff]
  by_cases hp : p ∈ S
  · have hp_prime : p.Prime := (hS p hp).1
    have hp_dvd : p ∣ n := (hS p hp).2
    constructor
    · intro hpT₂
      refine ⟨hp, fun hpT₁ => ?_⟩
      have h1 : p ∣ subsetPart n T₁ := (mem_of_dvd_subsetPart hn hS hT₁ hp).2 hpT₁
      have h2 : p ∣ n / subsetPart n T₁ := by
        have hdiv : subsetPart n T₂ = n / subsetPart n T₁ := by
          have hpos := subsetPart_pos hn T₁
          calc subsetPart n T₂ = subsetPart n T₁ * subsetPart n T₂ / subsetPart n T₁ :=
                (Nat.mul_div_cancel_left _ hpos).symm
            _ = n / subsetPart n T₁ := by rw [hmul]
        rw [← hdiv]
        exact (mem_of_dvd_subsetPart hn hS hT₂ hp).2 hpT₂
      have hco := subsetPart_coprime_div hn T₁
      have : p ∣ 1 := by
        rw [← hco.gcd_eq_one]
        exact Nat.dvd_gcd h1 h2
      exact hp_prime.not_dvd_one this
    · rintro ⟨_, hpnot⟩
      have hndvd : ¬ p ∣ subsetPart n T₁ := by
        rwa [mem_of_dvd_subsetPart hn hS hT₁ hp]
      have hdvd2 : p ∣ subsetPart n T₂ := by
        rw [← hmul] at hp_dvd
        exact (hp_prime.dvd_mul.1 hp_dvd).resolve_left hndvd
      exact (mem_of_dvd_subsetPart hn hS hT₂ hp).1 hdvd2
  · constructor
    · intro h; exact absurd (hT₂ h) hp
    · rintro ⟨h, _⟩; exact absurd h hp

theorem card_powerset_le_two_mul_of_fiber {α : Type*} [Finite α] (S : Finset ℕ)
    (Φ : S.powerset → α)
    (hfib : ∀ T₁ T₂ : S.powerset, Φ T₁ = Φ T₂ → T₂.1 = T₁.1 ∨ T₂.1 = S \ T₁.1) :
    2 ^ S.card ≤ 2 * Nat.card α := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, ← Finset.card_powerset S]
  have h1 : S.powerset.card = ∑ a : α, (Finset.univ.filter (fun T : S.powerset => Φ T = a)).card := by
    rw [← Fintype.card_coe S.powerset, ← Finset.card_univ (α := S.powerset),
      Finset.card_eq_sum_card_fiberwise (f := Φ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [h1]
  calc ∑ a : α, (Finset.univ.filter (fun T : S.powerset => Φ T = a)).card
      ≤ ∑ _a : α, 2 := by
        apply Finset.sum_le_sum
        intro a _
        set F := Finset.univ.filter (fun T : S.powerset => Φ T = a)
        by_cases hne : F.Nonempty
        · obtain ⟨T₁, hT₁⟩ := hne
          have hT₁a : Φ T₁ = a := (Finset.mem_filter.1 hT₁).2
          have hsub : F.image Subtype.val ⊆ {T₁.1, S \ T₁.1} := by
            intro X hX
            obtain ⟨T₂, hT₂, rfl⟩ := Finset.mem_image.1 hX
            have hT₂a : Φ T₂ = a := (Finset.mem_filter.1 hT₂).2
            rcases hfib T₁ T₂ (hT₁a.trans hT₂a.symm) with h | h <;> simp [h]
          calc F.card = (F.image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
            _ ≤ ({T₁.1, S \ T₁.1} : Finset (Finset ℕ)).card := Finset.card_le_card hsub
            _ ≤ 2 := Finset.card_le_two
        · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
          exact Nat.zero_le 2
    _ = 2 * Fintype.card α := by simp [mul_comm]

theorem four_dvd_add_of_mul_mod_four {u v : ℕ} (h : (u * v) % 4 = 3) : 4 ∣ u + v := by
  have hm : (u % 4) * (v % 4) % 4 = 3 := by rwa [← Nat.mul_mod]
  have hu : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 := by omega
  have hv : v % 4 = 0 ∨ v % 4 = 1 ∨ v % 4 = 2 ∨ v % 4 = 3 := by omega
  rcases hu with hu | hu | hu | hu <;> rcases hv with hv | hv | hv | hv <;>
    simp only [hu, hv] at hm <;> omega

theorem two_dvd_sub_of_mul_mod_four {u v : ℕ} (h : (u * v) % 4 = 3) : 2 ∣ v - u := by
  have h1 : (u * v) % 2 = 1 := by omega
  have hm : (u % 2) * (v % 2) % 2 = 1 := by rwa [← Nat.mul_mod]
  have hu : u % 2 = 0 ∨ u % 2 = 1 := by omega
  have hv : v % 2 = 0 ∨ v % 2 = 1 := by omega
  rcases hu with hu | hu <;> rcases hv with hv | hv <;>
    simp only [hu, hv] at hm <;> omega

theorem two_pow_le_two_mul_fourTorsionCount (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (d : ℕ) (hd : 3 ≤ d) (hmod : d % 4 = 0 ∨ d % 4 = 3) :
    2 ^ (P.filter (· ∣ d)).card ≤ 2 * fourTorsionCount d := by
  unfold fourTorsionCount
  set S := P.filter (· ∣ d)
  have hS_d : ∀ p ∈ S, p.Prime ∧ p ∣ d := by
    intro p hp
    have ⟨hpP, hpd⟩ := Finset.mem_filter.1 hp
    exact ⟨(hP p hpP).1, hpd⟩
  rcases hmod with hmod0 | hmod3
  · -- Case d = 4 * m
    set m := d / 4
    have hm_eq : 4 * m = d := by omega
    have hm0 : m ≠ 0 := by omega
    have hS_m : ∀ p ∈ S, p.Prime ∧ p ∣ m := by
      intro p hp
      have ⟨hpP, hpd⟩ := Finset.mem_filter.1 hp
      have ⟨hp_pr, hp2⟩ := hP p hpP
      have hcop : Nat.Coprime p 4 := by
        have : Nat.Coprime p 2 := (Nat.coprime_primes hp_pr Nat.prime_two).2 hp2
        simpa using this.pow_right 2
      rw [← hm_eq] at hpd
      exact ⟨hp_pr, hcop.dvd_of_dvd_mul_left hpd⟩
    let Φ : S.powerset → {f : ReducedForm d // SameClass (formIdeal f ^ 4) (quadraticOrder d)} :=
      fun T =>
        let u := subsetPart m T.1
        let v := m / u
        let a := min u v
        let c := max u v
        have huv : u * v = m := Nat.mul_div_cancel' (subsetPart_dvd hm0 T.1)
        have hco : Nat.Coprime u v := subsetPart_coprime_div hm0 T.1
        have hu_pos : 0 < u := subsetPart_pos hm0 T.1
        have hv_pos : 0 < v := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0)
          (subsetPart_dvd hm0 T.1)) hu_pos
        have hac_mul : a * c = m := by
          rcases le_total u v with h | h
          · simp [a, c, min_eq_left h, max_eq_right h, huv]
          · simp [a, c, min_eq_right h, max_eq_left h, mul_comm, huv]
        have hac_co : Nat.Coprime a c := by
          rcases le_total u v with h | h
          · simpa [a, c, min_eq_left h, max_eq_right h] using hco
          · simpa [a, c, min_eq_right h, max_eq_left h] using hco.symm
        let f : ReducedForm d := ⟨⟨(a : ℤ), 0, (c : ℤ)⟩, by
          dsimp only
          refine ⟨by positivity, by simp, by exact_mod_cast min_le_max (a := u) (b := v),
            fun _ => le_rfl, ?_, ?_⟩
          · have h4ac : (4 * a * c : ℕ) = d := by rw [mul_assoc, hac_mul, hm_eq]
            have h4acZ : 4 * (a : ℤ) * (c : ℤ) = (d : ℤ) := by exact_mod_cast h4ac
            linarith
          · simpa [Nat.Coprime] using hac_co⟩
        ⟨f, sameClass_pow_four_of_b_eq_zero f rfl⟩
    apply card_powerset_le_two_mul_of_fiber S Φ
    intro T₁ T₂ heq
    have ha_eq : min (subsetPart m T₁.1) (m / subsetPart m T₁.1) =
        min (subsetPart m T₂.1) (m / subsetPart m T₂.1) := by
      have h := congrArg (fun x => x.1.1.a) heq
      dsimp only [Φ] at h
      exact_mod_cast h
    have hc_eq : max (subsetPart m T₁.1) (m / subsetPart m T₁.1) =
        max (subsetPart m T₂.1) (m / subsetPart m T₂.1) := by
      have h := congrArg (fun x => x.1.1.c) heq
      dsimp only [Φ] at h
      exact_mod_cast h
    have hT₁ := Finset.mem_powerset.1 T₁.2
    have hT₂ := Finset.mem_powerset.1 T₂.2
    have huv₂ : subsetPart m T₂.1 * (m / subsetPart m T₂.1) = m :=
      Nat.mul_div_cancel' (subsetPart_dvd hm0 T₂.1)
    have hor : subsetPart m T₁.1 = subsetPart m T₂.1 ∨
        subsetPart m T₁.1 = m / subsetPart m T₂.1 := by
      rcases le_total (subsetPart m T₁.1) (m / subsetPart m T₁.1) with h1 | h1 <;>
      rcases le_total (subsetPart m T₂.1) (m / subsetPart m T₂.1) with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2] at ha_eq; exact Or.inl ha_eq
      · rw [min_eq_left h1, min_eq_right h2] at ha_eq; exact Or.inr ha_eq
      · rw [max_eq_left h1, max_eq_right h2] at hc_eq; exact Or.inr hc_eq
      · rw [max_eq_left h1, max_eq_left h2] at hc_eq; exact Or.inl hc_eq
    rcases hor with h | h
    · exact Or.inl (subsetPart_eq_imp hm0 hS_m hT₁ hT₂ h).symm
    · refine Or.inr (subsetPart_mul_eq_imp hm0 hS_m hT₁ hT₂ ?_)
      rw [h, mul_comm, huv₂]
  · -- Case d % 4 = 3
    have hd0 : d ≠ 0 := by omega
    let Φ : S.powerset → {f : ReducedForm d // SameClass (formIdeal f ^ 4) (quadraticOrder d)} :=
      fun T =>
        let u := subsetPart d T.1
        let v := d / u
        let u' := min u v
        let v' := max u v
        have huv : u * v = d := Nat.mul_div_cancel' (subsetPart_dvd hd0 T.1)
        have hco : Nat.Coprime u v := subsetPart_coprime_div hd0 T.1
        have hu'_pos : 0 < u' := lt_min (subsetPart_pos hd0 T.1)
          (Nat.div_pos (Nat.le_of_dvd (by omega) (subsetPart_dvd hd0 T.1)) (subsetPart_pos hd0 T.1))
        have huv'_mul : u' * v' = d := by
          rcases le_total u v with h | h
          · simp [u', v', min_eq_left h, max_eq_right h, huv]
          · simp [u', v', min_eq_right h, max_eq_left h, mul_comm, huv]
        have huv'_co : Nat.Coprime u' v' := by
          rcases le_total u v with h | h
          · simpa [u', v', min_eq_left h, max_eq_right h] using hco
          · simpa [u', v', min_eq_right h, max_eq_left h] using hco.symm
        have huv'_lt : u' < v' := by
          have hle : u' ≤ v' := min_le_max
          rcases hle.eq_or_lt with h | h
          · rw [← h] at huv'_co huv'_mul
            have : u' = 1 := by simpa using huv'_co
            rw [this] at huv'_mul
            omega
          · exact h
        have hsum4 : 4 ∣ u' + v' := four_dvd_add_of_mul_mod_four (by rwa [huv'_mul])
        have hdiff2 : 2 ∣ v' - u' := two_dvd_sub_of_mul_mod_four (by rwa [huv'_mul])
        if hcase : 3 * u' ≤ v' then
          let c := (u' + v') / 4
          have hc4 : 4 * c = u' + v' := Nat.mul_div_cancel' hsum4
          let f : ReducedForm d := ⟨⟨(u' : ℤ), (u' : ℤ), (c : ℤ)⟩, by
            dsimp only
            refine ⟨by positivity, by rw [abs_of_nonneg (by positivity)], by omega,
              fun _ => by positivity, ?_, ?_⟩
            · have hmulZ : (u' : ℤ) * (v' : ℤ) = (d : ℤ) := by exact_mod_cast huv'_mul
              have hc4Z : 4 * (c : ℤ) = (u' : ℤ) + (v' : ℤ) := by exact_mod_cast hc4
              nlinarith
            · have h1 : u'.gcd (u'.gcd c) = u'.gcd c := by rw [← Nat.gcd_assoc, Nat.gcd_self]
              have h2 : u'.gcd c ∣ u'.gcd v' := by
                apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
                have hd1 : u'.gcd c ∣ u' := Nat.gcd_dvd_left _ _
                have hd2 : u'.gcd c ∣ 4 * c := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 4
                rw [hc4] at hd2
                exact (Nat.dvd_add_right hd1).1 hd2
              rw [huv'_co.gcd_eq_one] at h2
              simpa [h1] using Nat.eq_one_of_dvd_one h2⟩
          ⟨f, sameClass_pow_four_of_b_eq_a hmod3 f rfl⟩
        else
          let a := (u' + v') / 4
          let b := (v' - u') / 2
          have ha4 : 4 * a = u' + v' := Nat.mul_div_cancel' hsum4
          have hb2 : 2 * b = v' - u' := Nat.mul_div_cancel' hdiff2
          let f : ReducedForm d := ⟨⟨(a : ℤ), (b : ℤ), (a : ℤ)⟩, by
            dsimp only
            refine ⟨by omega, by rw [abs_of_nonneg (by positivity)]; omega, le_rfl,
              fun _ => by positivity, ?_, ?_⟩
            · have hmulZ : (u' : ℤ) * (v' : ℤ) = (d : ℤ) := by exact_mod_cast huv'_mul
              have ha4Z : 4 * (a : ℤ) = (u' : ℤ) + (v' : ℤ) := by exact_mod_cast ha4
              have hb2Z : 2 * (b : ℤ) = (v' : ℤ) - (u' : ℤ) := by omega
              nlinarith
            · have h1 : a.gcd (b.gcd a) = a.gcd b := by
                rw [Nat.gcd_comm b a, ← Nat.gcd_assoc, Nat.gcd_self]
              have h2 : a.gcd b ∣ u'.gcd v' := by
                have hda : a.gcd b ∣ 2 * a := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
                have hdb : a.gcd b ∣ b := Nat.gcd_dvd_right _ _
                have h2ab_add : 2 * a + b = v' := by omega
                have h2ab_sub : 2 * a - b = u' := by omega
                apply Nat.dvd_gcd
                · rw [← h2ab_sub]; exact Nat.dvd_sub hda hdb
                · rw [← h2ab_add]; exact dvd_add hda hdb
              rw [huv'_co.gcd_eq_one] at h2
              simpa [h1] using Nat.eq_one_of_dvd_one h2⟩
          ⟨f, sameClass_pow_four_of_c_eq_a hmod3 f rfl⟩
    apply card_powerset_le_two_mul_of_fiber S Φ
    intro T₁ T₂ heq
    have hT₁ := Finset.mem_powerset.1 T₁.2
    have hT₂ := Finset.mem_powerset.1 T₂.2
    have hrec : ∀ T : S.powerset,
        ((min (subsetPart d T.1) (d / subsetPart d T.1) : ℕ) : ℤ) =
          if (Φ T).1.1.b = (Φ T).1.1.a then (Φ T).1.1.a else 2 * (Φ T).1.1.a - (Φ T).1.1.b := by
      intro T
      set u := subsetPart d T.1
      set v := d / u
      set u' := min u v
      set v' := max u v
      have huv : u * v = d := Nat.mul_div_cancel' (subsetPart_dvd hd0 T.1)
      have hco : Nat.Coprime u v := subsetPart_coprime_div hd0 T.1
      have huv'_mul : u' * v' = d := by
        rcases le_total u v with h | h
        · simp [u', v', min_eq_left h, max_eq_right h, huv]
        · simp [u', v', min_eq_right h, max_eq_left h, mul_comm, huv]
      have huv'_co : Nat.Coprime u' v' := by
        rcases le_total u v with h | h
        · simpa [u', v', min_eq_left h, max_eq_right h] using hco
        · simpa [u', v', min_eq_right h, max_eq_left h] using hco.symm
      have huv'_lt : u' < v' := by
        have hle : u' ≤ v' := min_le_max
        rcases hle.eq_or_lt with h | h
        · rw [← h] at huv'_co huv'_mul
          have : u' = 1 := by simpa using huv'_co
          rw [this] at huv'_mul; omega
        · exact h
      have hsum4 : 4 ∣ u' + v' := four_dvd_add_of_mul_mod_four (by rwa [huv'_mul])
      have hdiff2 : 2 ∣ v' - u' := two_dvd_sub_of_mul_mod_four (by rwa [huv'_mul])
      by_cases hcase : 3 * u' ≤ v'
      · have hcase' : 3 * min (subsetPart d T.1) (d / subsetPart d T.1) ≤
            max (subsetPart d T.1) (d / subsetPart d T.1) := hcase
        simp only [Φ, dif_pos hcase', if_true]
        rfl
      · have hcase' : ¬ (3 * min (subsetPart d T.1) (d / subsetPart d T.1) ≤
            max (subsetPart d T.1) (d / subsetPart d T.1)) := hcase
        have hne : (((v' - u') / 2 : ℕ) : ℤ) ≠ (((u' + v') / 4 : ℕ) : ℤ) := by
          have ha4 : 4 * ((u' + v') / 4) = u' + v' := Nat.mul_div_cancel' hsum4
          have hb2 : 2 * ((v' - u') / 2) = v' - u' := Nat.mul_div_cancel' hdiff2
          omega
        simp only [Φ, dif_neg hcase']
        change (u' : ℤ) = if (((v' - u') / 2 : ℕ) : ℤ) = (((u' + v') / 4 : ℕ) : ℤ) then
          (((u' + v') / 4 : ℕ) : ℤ) else 2 * (((u' + v') / 4 : ℕ) : ℤ) - (((v' - u') / 2 : ℕ) : ℤ)
        rw [if_neg hne]
        have ha4 : 4 * ((u' + v') / 4) = u' + v' := Nat.mul_div_cancel' hsum4
        have hb2 : 2 * ((v' - u') / 2) = v' - u' := Nat.mul_div_cancel' hdiff2
        omega
    have hu'_eq : min (subsetPart d T₁.1) (d / subsetPart d T₁.1) =
        min (subsetPart d T₂.1) (d / subsetPart d T₂.1) := by
      have h1 := hrec T₁
      have h2 := hrec T₂
      rw [heq] at h1
      exact_mod_cast h1.trans h2.symm
    have huv₁ : subsetPart d T₁.1 * (d / subsetPart d T₁.1) = d :=
      Nat.mul_div_cancel' (subsetPart_dvd hd0 T₁.1)
    have huv₂ : subsetPart d T₂.1 * (d / subsetPart d T₂.1) = d :=
      Nat.mul_div_cancel' (subsetPart_dvd hd0 T₂.1)
    have hmax_eq : max (subsetPart d T₁.1) (d / subsetPart d T₁.1) =
        max (subsetPart d T₂.1) (d / subsetPart d T₂.1) := by
      have hp1 : min (subsetPart d T₁.1) (d / subsetPart d T₁.1) *
          max (subsetPart d T₁.1) (d / subsetPart d T₁.1) = d := by
        rcases le_total (subsetPart d T₁.1) (d / subsetPart d T₁.1) with h | h
        · simp [min_eq_left h, max_eq_right h, huv₁]
        · simp [min_eq_right h, max_eq_left h, mul_comm, huv₁]
      have hp2 : min (subsetPart d T₂.1) (d / subsetPart d T₂.1) *
          max (subsetPart d T₂.1) (d / subsetPart d T₂.1) = d := by
        rcases le_total (subsetPart d T₂.1) (d / subsetPart d T₂.1) with h | h
        · simp [min_eq_left h, max_eq_right h, huv₂]
        · simp [min_eq_right h, max_eq_left h, mul_comm, huv₂]
      have hpos : 0 < min (subsetPart d T₁.1) (d / subsetPart d T₁.1) :=
        lt_min (subsetPart_pos hd0 T₁.1)
          (Nat.div_pos (Nat.le_of_dvd (by omega) (subsetPart_dvd hd0 T₁.1)) (subsetPart_pos hd0 T₁.1))
      rw [← hu'_eq] at hp2
      exact Nat.eq_of_mul_eq_mul_left hpos (hp1.trans hp2.symm)
    have hor : subsetPart d T₁.1 = subsetPart d T₂.1 ∨
        subsetPart d T₁.1 = d / subsetPart d T₂.1 := by
      rcases le_total (subsetPart d T₁.1) (d / subsetPart d T₁.1) with h1 | h1 <;>
      rcases le_total (subsetPart d T₂.1) (d / subsetPart d T₂.1) with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2] at hu'_eq; exact Or.inl hu'_eq
      · rw [min_eq_left h1, min_eq_right h2] at hu'_eq; exact Or.inr hu'_eq
      · rw [max_eq_left h1, max_eq_right h2] at hmax_eq; exact Or.inr hmax_eq
      · rw [max_eq_left h1, max_eq_left h2] at hmax_eq; exact Or.inl hmax_eq
    rcases hor with h | h
    · exact Or.inl (subsetPart_eq_imp hd0 hS_d hT₁ hT₂ h).symm
    · refine Or.inr (subsetPart_mul_eq_imp hd0 hS_d hT₁ hT₂ ?_)
      rw [h, mul_comm, huv₂]

end OMA_mo284091


namespace OMA_mo284091_Sec3

/-! ### Section 3: Upper bound on RHS(X) via finite sets of odd primes and CRT -/

theorem exists_odd_primes_sum_gt (B : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ B < ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
  by_contra h
  push Not at h
  have hsum : Summable (Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / (n : ℝ))) := by
    refine summable_of_sum_le (c := max B 0 + 1 / 2) ?_ ?_
    · intro n
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    · intro s
      set P := s.filter (fun p => p.Prime ∧ p ≠ 2)
      have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => (Finset.mem_filter.1 hp).2
      have hPB : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ≤ B := h P hP
      have hsplit : ∑ n ∈ s, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / (n : ℝ)) n ≤
          (∑ p ∈ P, (1 : ℝ) / (p : ℝ)) + 1 / 2 := by
        have hsub : ∑ n ∈ s, Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / (n : ℝ)) n =
            ∑ n ∈ s.filter Nat.Prime, (1 : ℝ) / (n : ℝ) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro n _
          simp [Set.indicator]
        rw [hsub]
        by_cases h2 : 2 ∈ s.filter Nat.Prime
        · have heq : s.filter Nat.Prime = insert 2 P := by
            ext n
            simp only [Finset.mem_filter, Finset.mem_insert, P]
            constructor
            · rintro ⟨hns, hnp⟩
              by_cases hn2 : n = 2
              · exact Or.inl hn2
              · exact Or.inr ⟨hns, hnp, hn2⟩
            · rintro (rfl | ⟨hns, hnp, _⟩)
              · exact Finset.mem_filter.1 h2
              · exact ⟨hns, hnp⟩
          have h2not : 2 ∉ P := by simp [P]
          rw [heq, Finset.sum_insert h2not]
          norm_num
          linarith
        · have heq : s.filter Nat.Prime = P := by
            ext n
            simp only [Finset.mem_filter, P]
            constructor
            · rintro ⟨hns, hnp⟩
              refine ⟨hns, hnp, fun hn2 => h2 ?_⟩
              rw [Finset.mem_filter]
              exact ⟨hn2 ▸ hns, Nat.prime_two⟩
            · rintro ⟨hns, hnp, _⟩
              exact ⟨hns, hnp⟩
          rw [heq]
          linarith
      linarith [le_max_left B 0]
  exact not_summable_one_div_on_primes hsum

theorem exists_odd_primes_prod_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧
      ∏ p ∈ P, (1 - ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2)) < ε := by
  obtain ⟨P, hP, hsum⟩ := exists_odd_primes_sum_gt (3 / ε)
  refine ⟨P, hP, ?_⟩
  have hterm : ∀ p ∈ P, 1 - ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2) ≤ Real.exp (-(1 / (3 * (p : ℝ)))) := by
    intro p hp
    have ⟨hp_pr, hp2⟩ := hP p hp
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
      have : 3 ≤ p := by
        have := hp_pr.two_le
        omega
      exact_mod_cast this
    have h1 : 1 / (3 * (p : ℝ)) ≤ ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : 1 - ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2) ≤ 1 + (-(1 / (3 * (p : ℝ)))) := by linarith
    exact h2.trans (by simpa [add_comm] using Real.add_one_le_exp (-(1 / (3 * (p : ℝ)))))
  have hnn : ∀ p ∈ P, 0 ≤ 1 - ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2) := by
    intro p hp
    have ⟨hp_pr, _⟩ := hP p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
    have : ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    linarith
  have hprod : ∏ p ∈ P, (1 - ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2)) ≤
      Real.exp (-(1 / 3 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ))) := by
    calc ∏ p ∈ P, (1 - ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2))
        ≤ ∏ p ∈ P, Real.exp (-(1 / (3 * (p : ℝ)))) := Finset.prod_le_prod hnn hterm
      _ = Real.exp (∑ p ∈ P, -(1 / (3 * (p : ℝ)))) := (Real.exp_sum _ _).symm
      _ = Real.exp (-(1 / 3 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ))) := by
          congr 1
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro p _
          ring
  have hS : 1 / ε < 1 / 3 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by
    calc 1 / ε = 1 / 3 * (3 / ε) := by ring
      _ < 1 / 3 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) := by linarith
  have hexp_gt : 1 / ε < Real.exp (1 / 3 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
    have := Real.add_one_le_exp (1 / 3 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ))
    linarith
  have hexp_lt : Real.exp (-(1 / 3 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ))) < ε := by
    rw [Real.exp_neg]
    have hinv : (Real.exp (1 / 3 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)))⁻¹ < (1 / ε)⁻¹ :=
      inv_strictAnti₀ (by positivity) hexp_gt
    simpa [one_div] using hinv
  exact lt_of_le_of_lt hprod hexp_lt

theorem sum_zmod_eq_range {n : ℕ} [NeZero n] (f : ℕ → ℝ) :
    ∑ x : ZMod n, f x.val = ∑ r ∈ Finset.range n, f r := by
  refine Finset.sum_bij (fun (x : ZMod n) _ => x.val) ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_range.2 (ZMod.val_lt x)
  · intro x _ y _ h
    exact ZMod.val_injective n h
  · intro r hr
    refine ⟨(r : ZMod n), Finset.mem_univ _, ?_⟩
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hr)]
  · intro _ _; rfl

theorem crt_prod_sum (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (g : ℕ → ℕ → ℝ) (hg : ∀ p ∈ Q, ∀ n m : ℕ, n % p = m % p → g p n = g p m) :
    ∑ x ∈ Finset.range (∏ p ∈ Q, p), ∏ p ∈ Q, g p x
      = ∏ p ∈ Q, ∑ r ∈ Finset.range p, g p r := by
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert p Q hpQ ih =>
    have hp_pr : p.Prime := hQ p (Finset.mem_insert_self _ _)
    have hQ' : ∀ q ∈ Q, q.Prime := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    have hg' : ∀ q ∈ Q, ∀ n m : ℕ, n % q = m % q → g q n = g q m :=
      fun q hq => hg q (Finset.mem_insert_of_mem hq)
    set M := ∏ q ∈ Q, q
    have hM_pos : 0 < M := Finset.prod_pos (fun q hq => (hQ' q hq).pos)
    have hp_pos : 0 < p := hp_pr.pos
    have hcop : Nat.Coprime p M := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hne : p ≠ q := fun h => hpQ (h ▸ hq)
      exact (Nat.coprime_primes hp_pr (hQ' q hq)).2 hne
    rw [Finset.prod_insert hpQ, Finset.prod_insert hpQ]
    have : NeZero p := ⟨hp_pos.ne'⟩
    have : NeZero M := ⟨hM_pos.ne'⟩
    have : NeZero (p * M) := ⟨(Nat.mul_pos hp_pos hM_pos).ne'⟩
    rw [← sum_zmod_eq_range]
    let e := ZMod.chineseRemainder hcop
    have hbij : ∑ x : ZMod (p * M), ∏ q ∈ insert p Q, g q x.val =
        ∑ y : ZMod p × ZMod M, g p y.1.val * ∏ q ∈ Q, g q y.2.val := by
      refine Fintype.sum_equiv e.toEquiv _ _ (fun x => ?_)
      have hex : e.toEquiv x = ((x.val : ZMod p), (x.val : ZMod M)) := by
        change e x = _
        nth_rw 1 [← ZMod.natCast_zmod_val x]
        rw [map_natCast]
        rfl
      rw [Finset.prod_insert hpQ, hex]
      dsimp only
      congr 1
      · apply hg p (Finset.mem_insert_self _ _)
        rw [ZMod.val_natCast, Nat.mod_mod]
      · apply Finset.prod_congr rfl
        intro q hq
        apply hg' q hq
        rw [ZMod.val_natCast]
        exact (Nat.mod_mod_of_dvd x.val (Finset.dvd_prod_of_mem (fun i => i) hq)).symm
    rw [hbij, Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, sum_zmod_eq_range,
      sum_zmod_eq_range (f := fun j => ∏ q ∈ Q, g q j), ih hQ' hg']

theorem sum_Ico_periodic_full (f : ℕ → ℝ) (M : ℕ) (hper : ∀ x, f (x + M) = f x) (s : ℕ) :
    ∑ x ∈ Finset.Ico s (s + M), f x = ∑ r ∈ Finset.range M, f r := by
  induction s with
  | zero => simp [Nat.Ico_zero_eq_range]
  | succ s ih =>
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · have h1 : s + 1 + M = (s + M) + 1 := by omega
      rw [h1, Finset.sum_Ico_succ_top (by omega)]
      have h2 : ∑ x ∈ Finset.Ico s (s + M), f x =
          f s + ∑ x ∈ Finset.Ico (s + 1) (s + M), f x := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      rw [hper s]
      linarith

theorem sum_Ico_periodic_le (f : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    (hnn : ∀ x, 0 ≤ f x) (hle1 : ∀ x, f x ≤ 1)
    (hper : ∀ x, f (x + M) = f x) (start len : ℕ) :
    ∑ x ∈ Finset.Ico start (start + len), f x
      ≤ ((len : ℝ) / (M : ℝ)) * (∑ r ∈ Finset.range M, f r) + (M : ℝ) := by
  set q := len / M
  set rem := len % M
  have hlen : q * M + rem = len := by
    rw [mul_comm]
    exact Nat.div_add_mod len M
  have hrem : rem < M := Nat.mod_lt len hM
  have hsplit : ∑ x ∈ Finset.Ico start (start + len), f x =
      (∑ x ∈ Finset.Ico start (start + q * M), f x) +
      (∑ x ∈ Finset.Ico (start + q * M) (start + len), f x) := by
    rw [Finset.sum_Ico_consecutive f (by omega) (by omega)]
  have hmain : ∀ k : ℕ, ∑ x ∈ Finset.Ico start (start + k * M), f x =
      (k : ℝ) * ∑ r ∈ Finset.range M, f r := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : start + (k + 1) * M = (start + k * M) + M := by ring
      rw [hk,
        (Finset.sum_Ico_consecutive f (m := start) (n := start + k * M)
          (k := start + k * M + M) (by omega) (by omega)).symm,
        ih, sum_Ico_periodic_full f M hper (start + k * M)]
      push_cast
      ring
  have htail : ∑ x ∈ Finset.Ico (start + q * M) (start + len), f x ≤ (M : ℝ) := by
    calc ∑ x ∈ Finset.Ico (start + q * M) (start + len), f x
        ≤ ∑ _x ∈ Finset.Ico (start + q * M) (start + len), (1 : ℝ) :=
          Finset.sum_le_sum (fun x _ => hle1 x)
      _ = ((start + len - (start + q * M) : ℕ) : ℝ) := by simp
      _ = (rem : ℝ) := by congr 1; omega
      _ ≤ (M : ℝ) := by exact_mod_cast hrem.le
  have hq_le : (q : ℝ) ≤ (len : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    have : q * M ≤ len := by omega
    exact_mod_cast this
  have hS_nn : 0 ≤ ∑ r ∈ Finset.range M, f r := Finset.sum_nonneg (fun r _ => hnn r)
  rw [hsplit, hmain q]
  nlinarith

theorem inner_c_period_sum (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2)
    (a : ℕ) (haQ : ∀ p ∈ Q, ¬ p ∣ a) (b : ℤ) :
    ∑ r ∈ Finset.range (∏ p ∈ Q, p),
      (2 : ℝ)⁻¹ ^ (Q.filter (fun p : ℕ => (p : ℤ) ∣ 4 * (a : ℤ) * (r : ℤ) - b ^ 2)).card
      = ((∏ p ∈ Q, p : ℕ) : ℝ) * ∏ p ∈ Q, (1 - 1 / (2 * (p : ℝ))) := by
  let g : ℕ → ℕ → ℝ := fun p r =>
    if (p : ℤ) ∣ 4 * (a : ℤ) * (r : ℤ) - b ^ 2 then (2 : ℝ)⁻¹ else 1
  have hprod_eq : ∀ r : ℕ,
      (2 : ℝ)⁻¹ ^ (Q.filter (fun p : ℕ => (p : ℤ) ∣ 4 * (a : ℤ) * (r : ℤ) - b ^ 2)).card =
        ∏ p ∈ Q, g p r := by
    intro r
    simp only [g, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  simp_rw [hprod_eq]
  rw [crt_prod_sum Q (fun p hp => (hQ p hp).1) g]
  · rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have ⟨hp_pr, hp2⟩ := hQ p hp
    have hpa : ¬ p ∣ a := haQ p hp
    have : Fact p.Prime := ⟨hp_pr⟩
    have : NeZero p := ⟨hp_pr.ne_zero⟩
    have h4a_ne : ((4 * a : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 4 * a := (ZMod.natCast_eq_zero_iff (4 * a) p).1 h0
      rcases hp_pr.dvd_mul.1 hdvd with h4 | ha
      · have h2 : p ∣ 2 := hp_pr.dvd_of_dvd_pow (by simpa using h4 : p ∣ 2 ^ 2)
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp_pr Nat.prime_two).1 h2)
      · exact hpa ha
    let r0 : ZMod p := ((b : ZMod p) ^ 2) * ((4 * a : ℕ) : ZMod p)⁻¹
    have huniq : ∀ x : ZMod p,
        ((p : ℤ) ∣ 4 * (a : ℤ) * (x.val : ℤ) - b ^ 2) ↔ x = r0 := by
      intro x
      have h1 : ((p : ℤ) ∣ 4 * (a : ℤ) * (x.val : ℤ) - b ^ 2) ↔
          (((4 * (a : ℤ) * (x.val : ℤ) - b ^ 2 : ℤ) : ZMod p) = 0) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).symm
      rw [h1]
      push_cast
      rw [ZMod.natCast_zmod_val, sub_eq_zero]
      constructor
      · intro h
        have h' : ((4 * a : ℕ) : ZMod p) * x = (b : ZMod p) ^ 2 := by
          push_cast; linear_combination h
        calc x = ((4 * a : ℕ) : ZMod p)⁻¹ * (((4 * a : ℕ) : ZMod p) * x) := by
              rw [← mul_assoc, inv_mul_cancel₀ h4a_ne, one_mul]
          _ = r0 := by rw [h']; simp [r0, mul_comm]
      · rintro rfl
        have h' : ((4 * a : ℕ) : ZMod p) * r0 = (b : ZMod p) ^ 2 := by
          simp only [r0]
          rw [mul_comm ((b : ZMod p) ^ 2), ← mul_assoc, mul_inv_cancel₀ h4a_ne, one_mul]
        push_cast at h'
        exact h'
    rw [← sum_zmod_eq_range]
    have hsum_zmod : ∑ x : ZMod p, g p x.val = (p : ℝ) - 1 / 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
      have hg0 : g p r0.val = (2 : ℝ)⁻¹ := by
        simp only [g, huniq r0, if_true]
      have hrest : ∀ x ∈ (Finset.univ : Finset (ZMod p)).erase r0, g p x.val = 1 := by
        intro x hx
        have hne : x ≠ r0 := (Finset.mem_erase.1 hx).1
        simp only [g, huniq x, hne, if_false]
      rw [hg0, Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ r0), Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one, Nat.cast_sub hp_pr.one_le, Nat.cast_one]
      ring
    rw [hsum_zmod]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pr.ne_zero
    field_simp
  · intro p hp n m hnm
    simp only [g]
    have hiff : ((p : ℤ) ∣ 4 * (a : ℤ) * (n : ℤ) - b ^ 2) ↔
        ((p : ℤ) ∣ 4 * (a : ℤ) * (m : ℤ) - b ^ 2) := by
      have hdvd : (p : ℤ) ∣ (n : ℤ) - (m : ℤ) := by
        rw [← Int.modEq_iff_dvd]
        exact Int.natCast_modEq_iff.2 hnm.symm
      have hdiff : (4 * (a : ℤ) * (n : ℤ) - b ^ 2) - (4 * (a : ℤ) * (m : ℤ) - b ^ 2) =
          4 * (a : ℤ) * ((n : ℤ) - (m : ℤ)) := by ring
      have hpdiff : (p : ℤ) ∣ (4 * (a : ℤ) * (n : ℤ) - b ^ 2) - (4 * (a : ℤ) * (m : ℤ) - b ^ 2) := by
        rw [hdiff]; exact dvd_mul_of_dvd_right hdvd _
      constructor
      · intro h
        have := dvd_sub h hpdiff
        simpa using this
      · intro h
        have := dvd_add h hpdiff
        simpa using this
    simp [hiff]

theorem outer_a_period_sum (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∑ a ∈ Finset.range (∏ p ∈ P, p),
      ∏ p ∈ P.filter (fun p => ¬ p ∣ a), (1 - 1 / (2 * (p : ℝ)))
      = ((∏ p ∈ P, p : ℕ) : ℝ) * ∏ p ∈ P, (1 - ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2)) := by
  let g : ℕ → ℕ → ℝ := fun p a => if p ∣ a then 1 else 1 - 1 / (2 * (p : ℝ))
  have hprod_eq : ∀ a : ℕ,
      ∏ p ∈ P.filter (fun p => ¬ p ∣ a), (1 - 1 / (2 * (p : ℝ))) = ∏ p ∈ P, g p a := by
    intro a
    simp only [g, Finset.prod_ite, Finset.prod_const_one, one_mul]
  simp_rw [hprod_eq]
  rw [crt_prod_sum P (fun p hp => (hP p hp).1) g]
  · rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have ⟨hp_pr, _⟩ := hP p hp
    have hp1 : 1 ≤ p := hp_pr.one_le
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pr.ne_zero
    have hsplit : ∑ r ∈ Finset.range p, g p r =
        1 + ((p - 1 : ℕ) : ℝ) * (1 - 1 / (2 * (p : ℝ))) := by
      have h0 : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.2 hp_pr.pos
      rw [← Finset.add_sum_erase _ _ h0]
      have hg0 : g p 0 = 1 := by simp [g]
      rw [hg0]
      congr 1
      have herase : ∀ r ∈ (Finset.range p).erase 0, g p r = 1 - 1 / (2 * (p : ℝ)) := by
        intro r hr
        have ⟨hr0, hrp⟩ := Finset.mem_erase.1 hr
        have hnd : ¬ p ∣ r := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hr0) (Finset.mem_range.1 hrp)
        simp [g, hnd]
      rw [Finset.sum_congr rfl herase, Finset.sum_const, Finset.card_erase_of_mem h0,
        Finset.card_range, nsmul_eq_mul]
    rw [hsplit, Nat.cast_sub hp1, Nat.cast_one]
    field_simp
    ring
  · intro p hp n m hnm
    simp only [g]
    have hiff : p ∣ n ↔ p ∣ m := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hnm]
    simp [hiff]

end OMA_mo284091_Sec3


namespace OMA_mo284091_Sec4

/-! ### Section 4: Lattice fourth power and collision dichotomy -/

theorem theta_sq' {d : ℕ} (a b c : ℤ) (hdisc : b ^ 2 - 4 * a * c = -(d : ℤ)) :
    (⟨-(b : ℚ) / 2, 1 / 2⟩ : QuadraticField d) * ⟨-(b : ℚ) / 2, 1 / 2⟩ =
      (-(a * c : ℤ)) • (1 : QuadraticField d) + (-b) • ⟨-(b : ℚ) / 2, 1 / 2⟩ := by
  have hd : (d : ℚ) = 4 * a * c - b ^ 2 := by
    have : ((b ^ 2 - 4 * a * c : ℤ) : ℚ) = (-(d : ℤ) : ℚ) := by exact_mod_cast hdisc
    push_cast at this
    linarith
  ext
  · simp [zsmul_eq_mul, hd]; ring
  · simp [zsmul_eq_mul]; ring

theorem lattice_mul_self {d : ℕ} (a b c : ℤ) (ha : 0 < a)
    (hdisc : b ^ 2 - 4 * a * c = -(d : ℤ)) (hcop : IsCoprime a b) :
    ∃ b2 c2 : ℤ,
      (2 * a) ∣ (b2 - b) ∧
      b2 ^ 2 - 4 * (a ^ 2) * c2 = -(d : ℤ) ∧
      IsCoprime (a ^ 2) b2 ∧
      Submodule.span ℤ {(⟨(a : ℚ), 0⟩ : QuadraticField d), ⟨-(b : ℚ) / 2, 1 / 2⟩} *
        Submodule.span ℤ {(⟨(a : ℚ), 0⟩ : QuadraticField d), ⟨-(b : ℚ) / 2, 1 / 2⟩} =
      Submodule.span ℤ {(⟨((a ^ 2 : ℤ) : ℚ), 0⟩ : QuadraticField d), ⟨-(b2 : ℚ) / 2, 1 / 2⟩} := by
  obtain ⟨u, v', huv'⟩ := hcop
  set v := -v'
  have huv : u * a - v * b = 1 := by linear_combination huv'
  have huvQ : (u : ℚ) * a - v * b = 1 := by exact_mod_cast huv
  set b2 : ℤ := b + 2 * v * a * c
  set c2 : ℤ := c * (u + v ^ 2 * c)
  refine ⟨b2, c2, ⟨v * c, by ring⟩, ?_, ?_, ?_⟩
  · linear_combination hdisc - 4 * a * c * huv
  · have hcop1 : IsCoprime a b2 := by
      refine ⟨u + 2 * v ^ 2 * c, -v, ?_⟩
      linear_combination huv
    exact hcop1.pow_left
  · set θ : QuadraticField d := ⟨-(b : ℚ) / 2, 1 / 2⟩
    set θ2 : QuadraticField d := ⟨-(b2 : ℚ) / 2, 1 / 2⟩
    have hth : θ * θ = (-(a * c : ℤ)) • (1 : QuadraticField d) + (-b) • θ :=
      theta_sq' a b c hdisc
    have hb2Q : (b2 : ℚ) = (b : ℚ) + 2 * v * a * c := by push_cast [b2]; ring
    apply le_antisymm
    · rw [Submodule.span_mul_span, Submodule.span_le]
      rintro x ⟨y, hy, z, hz, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_span_pair]
      dsimp only
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
      · refine ⟨1, 0, ?_⟩
        ext
        · simp [zsmul_eq_mul]; ring
        · simp [zsmul_eq_mul]
      · refine ⟨v * c, a, ?_⟩
        ext
        · simp [θ, θ2, zsmul_eq_mul, hb2Q]; ring
        · simp [θ, θ2, zsmul_eq_mul]
      · refine ⟨v * c, a, ?_⟩
        ext
        · simp [θ, θ2, zsmul_eq_mul, hb2Q]; ring
        · simp [θ, θ2, zsmul_eq_mul]; ring
      · refine ⟨-(u * c), -b, ?_⟩
        rw [hth]
        ext
        · simp [θ, θ2, zsmul_eq_mul, hb2Q]
          linear_combination -(a : ℚ) * c * huvQ
        · simp [θ, θ2, zsmul_eq_mul]
    · rw [Submodule.span_le]
      have hp : (⟨(a : ℚ), 0⟩ : QuadraticField d) ∈
          Submodule.span ℤ {(⟨(a : ℚ), 0⟩ : QuadraticField d), θ} :=
        Submodule.subset_span (Set.mem_insert _ _)
      have hq : θ ∈ Submodule.span ℤ {(⟨(a : ℚ), 0⟩ : QuadraticField d), θ} :=
        Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
      rintro x (rfl | rfl)
      · have e : (⟨((a ^ 2 : ℤ) : ℚ), 0⟩ : QuadraticField d) = ⟨(a : ℚ), 0⟩ * ⟨(a : ℚ), 0⟩ := by
          ext
          · simp; ring
          · simp
        rw [SetLike.mem_coe, e]
        exact Submodule.mul_mem_mul hp hp
      · have e : θ2 = u • ((⟨(a : ℚ), 0⟩ : QuadraticField d) * θ) + v • (θ * θ) := by
          rw [hth]
          ext
          · simp [θ, θ2, zsmul_eq_mul, hb2Q]
            linear_combination ((b : ℚ) / 2) * huvQ
          · simp [θ, θ2, zsmul_eq_mul]
            linear_combination (-(1 : ℚ) / 2) * huvQ
        rw [SetLike.mem_coe, e]
        exact Submodule.add_mem _
          (Submodule.smul_mem _ u (Submodule.mul_mem_mul hp hq))
          (Submodule.smul_mem _ v (Submodule.mul_mem_mul hq hq))

theorem formIdeal_pow_four_eq {d : ℕ} (f : ReducedForm d) (hcop : IsCoprime f.1.a f.1.b) :
    ∃ b4 c4 : ℤ,
      (2 * f.1.a) ∣ (b4 - f.1.b) ∧
      b4 ^ 2 - 4 * (f.1.a ^ 4) * c4 = -(d : ℤ) ∧
      IsCoprime (f.1.a ^ 4) b4 ∧
      formIdeal f ^ 4 =
        Submodule.span ℤ {(⟨((f.1.a ^ 4 : ℤ) : ℚ), 0⟩ : QuadraticField d), ⟨-(b4 : ℚ) / 2, 1 / 2⟩} := by
  obtain ⟨ha, _, _, _, hdisc, _⟩ := f.2
  obtain ⟨b2, c2, hdiv2, hdisc2, hcop2, hspan2⟩ := lattice_mul_self f.1.a f.1.b f.1.c ha hdisc hcop
  have ha2 : 0 < f.1.a ^ 2 := sq_pos_of_pos ha
  obtain ⟨b4, c4, hdiv4, hdisc4, hcop4, hspan4⟩ := lattice_mul_self (f.1.a ^ 2) b2 c2 ha2 hdisc2 hcop2
  refine ⟨b4, c4, ?_, ?_, ?_, ?_⟩
  · have hdiv4' : (2 * f.1.a) ∣ (b4 - b2) :=
      dvd_trans ⟨f.1.a, by ring⟩ hdiv4
    have : b4 - f.1.b = (b4 - b2) + (b2 - f.1.b) := by ring
    rw [this]
    exact dvd_add hdiv4' hdiv2
  · convert hdisc4 using 1; ring
  · convert hcop4 using 1; ring
  · have h4 : formIdeal f ^ 4 = (formIdeal f * formIdeal f) * (formIdeal f * formIdeal f) := by
      rw [pow_succ, pow_succ, pow_succ, pow_one, mul_assoc]
    rw [h4]
    unfold formIdeal
    rw [hspan2, hspan4]
    have heq : ((f.1.a ^ 2 : ℤ) ^ 2 : ℤ) = f.1.a ^ 4 := by ring
    rw [heq]

/-- Conjugation ring homomorphism on QuadraticField d. -/
def conjHom (d : ℕ) : QuadraticField d →+* QuadraticField d where
  toFun z := ⟨z.re, -z.im⟩
  map_one' := by
    ext
    · simp [QuadraticAlgebra.re_one]
    · simp [QuadraticAlgebra.im_one]
  map_mul' x y := by
    ext
    · simp
    · simp; ring
  map_zero' := by
    ext <;> simp
  map_add' x y := by
    ext
    · simp
    · simp; ring

theorem mul_conjHom_eq_norm {d : ℕ} (z : QuadraticField d) :
    z * conjHom d z = ⟨QuadraticAlgebra.norm z, 0⟩ := by
  ext
  · simp [conjHom, QuadraticAlgebra.norm_def]
  · simp [conjHom]; ring

theorem norm_mk' {d : ℕ} (x y : ℚ) :
    QuadraticAlgebra.norm (⟨x, y⟩ : QuadraticField d) = x ^ 2 + d * y ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  dsimp only
  ring

theorem norm_pos_of_unit {d : ℕ} (u : (QuadraticField d)ˣ) :
    0 < QuadraticAlgebra.norm (u : QuadraticField d) := by
  have hnn : 0 ≤ QuadraticAlgebra.norm (u : QuadraticField d) := by
    rw [QuadraticAlgebra.norm_def]
    have hd : (0 : ℚ) ≤ d := Nat.cast_nonneg d
    nlinarith [sq_nonneg (u : QuadraticField d).re, mul_nonneg hd (sq_nonneg (u : QuadraticField d).im)]
  have hne : QuadraticAlgebra.norm (u : QuadraticField d) ≠ 0 := by
    intro h0
    have h1 : QuadraticAlgebra.norm ((u : QuadraticField d) * ((u⁻¹ : (QuadraticField d)ˣ) : QuadraticField d)) = 1 := by
      rw [Units.mul_inv, map_one]
    rw [map_mul, h0, zero_mul] at h1
    norm_num at h1
  exact lt_of_le_of_ne hnn hne.symm

def conjSub {d : ℕ} (I : Submodule ℤ (QuadraticField d)) : Submodule ℤ (QuadraticField d) :=
  I.map ((conjHom d).toIntAlgHom.toLinearMap)

theorem mem_conjSub_iff {d : ℕ} (I : Submodule ℤ (QuadraticField d)) (z : QuadraticField d) :
    z ∈ conjSub I ↔ ∃ w ∈ I, conjHom d w = z :=
  Submodule.mem_map

theorem conjSub_smul {d : ℕ} (u : QuadraticField d) (I : Submodule ℤ (QuadraticField d)) :
    conjSub (u • I) = (conjHom d u) • conjSub I := by
  apply le_antisymm
  · rintro z hz
    obtain ⟨w, hw, rfl⟩ := (mem_conjSub_iff _ _).1 hz
    obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hw
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨conjHom d x, (mem_conjSub_iff _ _).2 ⟨x, hx, rfl⟩, ?_⟩
    simp only [smul_eq_mul, map_mul]
  · rintro z hz
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
    obtain ⟨x, hx, rfl⟩ := (mem_conjSub_iff _ _).1 hw
    refine (mem_conjSub_iff _ _).2 ⟨u • x, Submodule.smul_mem_pointwise_smul _ _ _ hx, ?_⟩
    simp only [smul_eq_mul, map_mul]

theorem conjSub_span_pair {d : ℕ} (x y : QuadraticField d) :
    conjSub (Submodule.span ℤ {x, y}) = Submodule.span ℤ {conjHom d x, conjHom d y} := by
  unfold conjSub
  rw [Submodule.map_span, Set.image_insert_eq, Set.image_singleton]
  rfl

theorem quadraticOrder_eq_span_of_disc {d : ℕ} (A B C : ℤ)
    (hdisc : B ^ 2 - 4 * A * C = -(d : ℤ)) :
    quadraticOrder d = Submodule.span ℤ {(1 : QuadraticField d), ⟨-(B : ℚ) / 2, 1 / 2⟩} := by
  obtain ⟨k, hk | hk⟩ := Int.even_or_odd' B
  · have hd2 : d % 2 = 0 := by
      rw [hk] at hdisc
      have : (d : ℤ) = 4 * (A * C - k ^ 2) := by linear_combination hdisc
      generalize A * C - k ^ 2 = t at this
      omega
    unfold quadraticOrder
    rw [hd2, hk]
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro x (rfl | rfl) <;>
      rw [SetLike.mem_coe, Submodule.mem_span_pair]
    · refine ⟨1, 0, ?_⟩
      ext
      · simp [QuadraticAlgebra.re_one]
      · simp [QuadraticAlgebra.im_one]
    · refine ⟨k, 1, ?_⟩
      ext
      · simp; ring
      · simp
    · refine ⟨1, 0, ?_⟩
      ext
      · simp [QuadraticAlgebra.re_one]
      · simp [QuadraticAlgebra.im_one]
    · refine ⟨-k, 1, ?_⟩
      ext
      · simp; ring
      · simp
  · have hd2 : d % 2 = 1 := by
      rw [hk] at hdisc
      have : (d : ℤ) = 4 * (A * C - k ^ 2 - k) - 1 := by linear_combination hdisc
      generalize A * C - k ^ 2 - k = t at this
      omega
    unfold quadraticOrder
    rw [hd2, hk]
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro x (rfl | rfl) <;>
      rw [SetLike.mem_coe, Submodule.mem_span_pair]
    · refine ⟨1, 0, ?_⟩
      ext
      · simp [QuadraticAlgebra.re_one]
      · simp [QuadraticAlgebra.im_one]
    · refine ⟨k + 1, 1, ?_⟩
      ext
      · simp [QuadraticAlgebra.re_one]; ring
      · simp [QuadraticAlgebra.im_one]
    · refine ⟨1, 0, ?_⟩
      ext
      · simp [QuadraticAlgebra.re_one]
      · simp [QuadraticAlgebra.im_one]
    · refine ⟨-(k + 1), 1, ?_⟩
      ext
      · simp [QuadraticAlgebra.re_one]; ring
      · simp [QuadraticAlgebra.im_one]

theorem lattice_mul_conj {d : ℕ} (A B C : ℤ)
    (hdisc : B ^ 2 - 4 * A * C = -(d : ℤ)) (hcop : IsCoprime A B) :
    Submodule.span ℤ {(⟨(A : ℚ), 0⟩ : QuadraticField d), ⟨-(B : ℚ) / 2, 1 / 2⟩} *
      conjSub (Submodule.span ℤ {(⟨(A : ℚ), 0⟩ : QuadraticField d), ⟨-(B : ℚ) / 2, 1 / 2⟩}) =
    (⟨(A : ℚ), 0⟩ : QuadraticField d) • quadraticOrder d := by
  set θ : QuadraticField d := ⟨-(B : ℚ) / 2, 1 / 2⟩
  set θc : QuadraticField d := ⟨-(B : ℚ) / 2, -(1 / 2)⟩
  have hcA : conjHom d ⟨(A : ℚ), 0⟩ = ⟨(A : ℚ), 0⟩ := by ext <;> simp [conjHom]
  have hcθ : conjHom d θ = θc := by ext <;> simp [conjHom, θ, θc]
  rw [conjSub_span_pair, hcA, hcθ, quadraticOrder_eq_span_of_disc A B C hdisc]
  have hd : (d : ℚ) = 4 * A * C - B ^ 2 := by
    have : ((B ^ 2 - 4 * A * C : ℤ) : ℚ) = (-(d : ℤ) : ℚ) := by exact_mod_cast hdisc
    push_cast at this
    linarith
  have hθmul : θ * θc = (A * C : ℤ) • (1 : QuadraticField d) := by
    ext
    · simp [θ, θc, zsmul_eq_mul, hd]; ring
    · simp [θ, θc, zsmul_eq_mul]; ring
  have hθadd : θ + θc = (-B) • (1 : QuadraticField d) := by
    ext
    · simp [θ, θc, zsmul_eq_mul]
    · simp [θ, θc, zsmul_eq_mul]
  apply le_antisymm
  · rw [Submodule.span_mul_span, Submodule.span_le]
    rintro x ⟨y, hy, z, hz, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_smul_pointwise_iff_exists]
    dsimp only
    rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
    · refine ⟨A • (1 : QuadraticField d),
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)), ?_⟩
      ext <;> simp [smul_eq_mul, zsmul_eq_mul]
    · refine ⟨(-B) • (1 : QuadraticField d) + (-1 : ℤ) • θ,
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))), ?_⟩
      ext
      · simp [θ, θc, smul_eq_mul, zsmul_eq_mul]
        exact Or.inl (by ring)
      · simp [θ, θc, smul_eq_mul, zsmul_eq_mul]
    · refine ⟨θ, Submodule.subset_span (Set.mem_insert_of_mem _ rfl), ?_⟩
      simp only [smul_eq_mul]; ring
    · refine ⟨C • (1 : QuadraticField d),
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)), ?_⟩
      rw [hθmul]
      ext <;> simp [smul_eq_mul, zsmul_eq_mul]
  · rw [Submodule.smul_span, Set.smul_set_insert, Set.smul_set_singleton, Submodule.span_le]
    have hp1 : (⟨(A : ℚ), 0⟩ : QuadraticField d) ∈
        Submodule.span ℤ {(⟨(A : ℚ), 0⟩ : QuadraticField d), θ} :=
      Submodule.subset_span (Set.mem_insert _ _)
    have hq1 : θ ∈ Submodule.span ℤ {(⟨(A : ℚ), 0⟩ : QuadraticField d), θ} :=
      Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    have hp2 : (⟨(A : ℚ), 0⟩ : QuadraticField d) ∈
        Submodule.span ℤ {(⟨(A : ℚ), 0⟩ : QuadraticField d), θc} :=
      Submodule.subset_span (Set.mem_insert _ _)
    have hq2 : θc ∈ Submodule.span ℤ {(⟨(A : ℚ), 0⟩ : QuadraticField d), θc} :=
      Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    rintro x (rfl | rfl)
    · obtain ⟨u, v, huv⟩ := hcop
      have huvQ : (u : ℚ) * A + v * B = 1 := by exact_mod_cast huv
      have e : (⟨(A : ℚ), 0⟩ : QuadraticField d) • (1 : QuadraticField d) =
          u • ((⟨(A : ℚ), 0⟩ : QuadraticField d) * ⟨(A : ℚ), 0⟩) +
            (-v) • (θ * ⟨(A : ℚ), 0⟩ + ⟨(A : ℚ), 0⟩ * θc) := by
        ext
        · simp [θ, θc, smul_eq_mul, zsmul_eq_mul]
          linear_combination (-(A : ℚ)) * huvQ
        · simp [θ, θc, smul_eq_mul, zsmul_eq_mul]; ring
      rw [SetLike.mem_coe, e]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ u (Submodule.mul_mem_mul hp1 hp2))
        (Submodule.smul_mem _ (-v) (Submodule.add_mem _
          (Submodule.mul_mem_mul hq1 hp2) (Submodule.mul_mem_mul hp1 hq2)))
    · have e : (⟨(A : ℚ), 0⟩ : QuadraticField d) • θ = θ * ⟨(A : ℚ), 0⟩ := by
        simp only [smul_eq_mul]; ring
      rw [SetLike.mem_coe, e]
      exact Submodule.mul_mem_mul hq1 hp2

theorem smul_quadraticOrder_eq_imp {d : ℕ} {r s : ℚ} (hr : 0 < r) (hs : 0 < s)
    (heq : (⟨r, 0⟩ : QuadraticField d) • quadraticOrder d = (⟨s, 0⟩ : QuadraticField d) • quadraticOrder d) :
    r = s := by
  have him : ∀ (t : ℚ) (z : QuadraticField d),
      z ∈ (⟨t, 0⟩ : QuadraticField d) • quadraticOrder d → ∃ n : ℤ, z.im = t * (n : ℚ) / 2 := by
    intro t z hz
    obtain ⟨w, hw, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hz
    obtain ⟨m, n, rfl⟩ := Submodule.mem_span_pair.1 hw
    refine ⟨n, ?_⟩
    simp [smul_eq_mul, zsmul_eq_mul]; ring
  have hw_mem : (⟨((d % 2 : ℕ) : ℚ) / 2, 1 / 2⟩ : QuadraticField d) ∈ quadraticOrder d :=
    Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
  have hr_mem : (⟨r, 0⟩ : QuadraticField d) • (⟨((d % 2 : ℕ) : ℚ) / 2, 1 / 2⟩ : QuadraticField d) ∈
      (⟨s, 0⟩ : QuadraticField d) • quadraticOrder d := by
    rw [← heq]; exact Submodule.smul_mem_pointwise_smul _ _ _ hw_mem
  have hs_mem : (⟨s, 0⟩ : QuadraticField d) • (⟨((d % 2 : ℕ) : ℚ) / 2, 1 / 2⟩ : QuadraticField d) ∈
      (⟨r, 0⟩ : QuadraticField d) • quadraticOrder d := by
    rw [heq]; exact Submodule.smul_mem_pointwise_smul _ _ _ hw_mem
  obtain ⟨n1, hn1⟩ := him s _ hr_mem
  obtain ⟨n2, hn2⟩ := him r _ hs_mem
  simp [smul_eq_mul] at hn1 hn2
  have h1 : r = s * (n1 : ℚ) := by linarith
  have h2 : s = r * (n2 : ℚ) := by linarith
  have hprod : (n1 * n2 : ℚ) = 1 := by
    have : r * ((n1 : ℚ) * (n2 : ℚ) - 1) = 0 := by linear_combination -h1 - (n1 : ℚ) * h2
    rcases mul_eq_zero.1 this with h0 | h0
    · linarith
    · linarith
  have hprodZ : n1 * n2 = 1 := by exact_mod_cast hprod
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hprodZ with rfl | rfl
  · linarith
  · nlinarith

theorem smul_mul_smul_sub' {d : ℕ} (u v : QuadraticField d)
    (I J : Submodule ℤ (QuadraticField d)) :
    (u • I) * (v • J) = (u * v) • (I * J) := by
  apply le_antisymm
  · rw [Submodule.mul_le]
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    obtain ⟨b, hb, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hy
    rw [Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨a * b, Submodule.mul_mem_mul ha hb, ?_⟩
    simp only [smul_eq_mul]; ring
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hx
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      have : (u * v) • (a * b) = (u • a) * (v • b) := by simp only [smul_eq_mul]; ring
      rw [this]
      exact Submodule.mul_mem_mul
        (Submodule.smul_mem_pointwise_smul _ _ _ ha)
        (Submodule.smul_mem_pointwise_smul _ _ _ hb)
    · intro y₁ y₂ hy₁ hy₂
      rw [smul_add]
      exact Submodule.add_mem _ hy₁ hy₂

theorem sameClass_pow_four_imp_eq_or_rep {d : ℕ} (f g : ReducedForm d)
    (hcopf : IsCoprime f.1.a f.1.b) (hcopg : IsCoprime g.1.a g.1.b)
    (hsim : SameClass (formIdeal f ^ 4) (formIdeal g ^ 4)) :
    f = g ∨ ∃ (x : ℤ) (n : ℕ), 1 ≤ n ∧
      x ^ 2 + (d : ℤ) * (n : ℤ) ^ 2 = 4 * f.1.a ^ 4 * g.1.a ^ 4 := by
  obtain ⟨u, hu⟩ := hsim
  obtain ⟨b4f, c4f, hdivf, hdiscf, hcop4f, hpowf⟩ := formIdeal_pow_four_eq f hcopf
  obtain ⟨b4g, c4g, hdivg, hdiscg, hcop4g, hpowg⟩ := formIdeal_pow_four_eq g hcopg
  -- Step 1: norm u = a_f^4 / a_g^4
  have hnorm : QuadraticAlgebra.norm (u : QuadraticField d) * (g.1.a : ℚ) ^ 4 = (f.1.a : ℚ) ^ 4 := by
    have h1 : formIdeal f ^ 4 * conjSub (formIdeal f ^ 4) =
        (⟨((f.1.a ^ 4 : ℤ) : ℚ), 0⟩ : QuadraticField d) • quadraticOrder d := by
      rw [hpowf]
      exact lattice_mul_conj (f.1.a ^ 4) b4f c4f hdiscf hcop4f
    have h2 : formIdeal g ^ 4 * conjSub (formIdeal g ^ 4) =
        (⟨((g.1.a ^ 4 : ℤ) : ℚ), 0⟩ : QuadraticField d) • quadraticOrder d := by
      rw [hpowg]
      exact lattice_mul_conj (g.1.a ^ 4) b4g c4g hdiscg hcop4g
    have h3 : formIdeal f ^ 4 * conjSub (formIdeal f ^ 4) =
        (⟨QuadraticAlgebra.norm (u : QuadraticField d) * ((g.1.a ^ 4 : ℤ) : ℚ), 0⟩ : QuadraticField d) •
          quadraticOrder d := by
      rw [hu, conjSub_smul, smul_mul_smul_sub', h2, mul_conjHom_eq_norm, smul_smul]
      congr 1
      ext <;> simp
    have haf : (0 : ℚ) < ((f.1.a ^ 4 : ℤ) : ℚ) := by
      have : (0 : ℤ) < f.1.a ^ 4 := pow_pos f.2.1 4
      exact_mod_cast this
    have hag : (0 : ℚ) < ((g.1.a ^ 4 : ℤ) : ℚ) := by
      have : (0 : ℤ) < g.1.a ^ 4 := pow_pos g.2.1 4
      exact_mod_cast this
    have hpos2 : 0 < QuadraticAlgebra.norm (u : QuadraticField d) * ((g.1.a ^ 4 : ℤ) : ℚ) :=
      mul_pos (norm_pos_of_unit u) hag
    have heq := smul_quadraticOrder_eq_imp haf hpos2 (h1.symm.trans h3)
    push_cast at heq
    linarith
  -- Step 2: split on u.im = 0 vs u.im ≠ 0
  by_cases him : (u : QuadraticField d).im = 0
  · left
    have hu_eq : (u : QuadraticField d) = ⟨(u : QuadraticField d).re, 0⟩ := by
      ext
      · rfl
      · exact him
    have hLf_im : ∀ z ∈ formIdeal f ^ 4, ∃ n : ℤ, z.im = (n : ℚ) / 2 := by
      intro z hz
      rw [hpowf] at hz
      obtain ⟨m, n, rfl⟩ := Submodule.mem_span_pair.1 hz
      exact ⟨n, by simp [zsmul_eq_mul]; ring⟩
    have hLg_im : ∀ z ∈ formIdeal g ^ 4, ∃ n : ℤ, z.im = (n : ℚ) / 2 := by
      intro z hz
      rw [hpowg] at hz
      obtain ⟨m, n, rfl⟩ := Submodule.mem_span_pair.1 hz
      exact ⟨n, by simp [zsmul_eq_mul]; ring⟩
    have hθf_mem : (⟨-(b4f : ℚ) / 2, 1 / 2⟩ : QuadraticField d) ∈ formIdeal f ^ 4 := by
      rw [hpowf]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    have hθg_mem : (⟨-(b4g : ℚ) / 2, 1 / 2⟩ : QuadraticField d) ∈ formIdeal g ^ 4 := by
      rw [hpowg]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)
    have huθg : (u : QuadraticField d) • (⟨-(b4g : ℚ) / 2, 1 / 2⟩ : QuadraticField d) ∈ formIdeal f ^ 4 := by
      rw [hu]; exact Submodule.smul_mem_pointwise_smul _ _ _ hθg_mem
    obtain ⟨k1, hk1⟩ := hLf_im _ huθg
    have hθf_in : (⟨-(b4f : ℚ) / 2, 1 / 2⟩ : QuadraticField d) ∈ (u : QuadraticField d) • formIdeal g ^ 4 := by
      rwa [← hu]
    obtain ⟨w, hw, hwe⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hθf_in
    obtain ⟨k2, hk2⟩ := hLg_im w hw
    have hk1' : (u : QuadraticField d).re = (k1 : ℚ) := by
      rw [hu_eq] at hk1
      simp [smul_eq_mul] at hk1
      linarith
    have hk2' : (u : QuadraticField d).re * (k2 : ℚ) = 1 := by
      have him_eq := congrArg QuadraticAlgebra.im hwe
      rw [hu_eq] at him_eq
      simp [smul_eq_mul, hk2] at him_eq
      linarith
    have hk12 : (k1 : ℚ) * (k2 : ℚ) = 1 := by rwa [← hk1']
    have hk12Z : k1 * k2 = 1 := by exact_mod_cast hk12
    have hure_sq : (u : QuadraticField d).re ^ 2 = 1 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hk12Z with rfl | rfl <;>
        rw [hk1'] <;> norm_num
    have hnorm1 : QuadraticAlgebra.norm (u : QuadraticField d) = 1 := by
      rw [QuadraticAlgebra.norm_def, him]
      nlinarith
    rw [hnorm1, one_mul] at hnorm
    have ha4_eq : f.1.a ^ 4 = g.1.a ^ 4 := by exact_mod_cast hnorm.symm
    have ha_eq : f.1.a = g.1.a := by
      have hf0 : 0 < f.1.a := f.2.1
      have hg0 : 0 < g.1.a := g.2.1
      have hfac : (f.1.a - g.1.a) * (f.1.a + g.1.a) * (f.1.a ^ 2 + g.1.a ^ 2) = 0 := by
        linear_combination ha4_eq
      rcases mul_eq_zero.1 hfac with h1 | h2
      · rcases mul_eq_zero.1 h1 with h3 | h4 <;> linarith
      · nlinarith
    -- Now θ4f ∈ formIdeal g ^ 4 (since u = ±1)
    have hθf_in_g : (⟨-(b4f : ℚ) / 2, 1 / 2⟩ : QuadraticField d) ∈ formIdeal g ^ 4 := by
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hk12Z with rfl | rfl
      · have hu1 : (u : QuadraticField d) = 1 := by
          ext
          · rw [hk1']; simp [QuadraticAlgebra.re_one]
          · rw [him]; simp [QuadraticAlgebra.im_one]
        rwa [hu1, one_smul] at hθf_in
      · have hun1 : (u : QuadraticField d) = -1 := by
          ext
          · rw [hk1']; simp [QuadraticAlgebra.re_one]
          · rw [him]; simp [QuadraticAlgebra.im_one]
        rw [hun1] at hθf_in
        obtain ⟨z, hz, hze⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hθf_in
        have : (⟨-(b4f : ℚ) / 2, 1 / 2⟩ : QuadraticField d) = -z := by
          rw [← hze]; simp [smul_eq_mul]
        rw [this]
        exact Submodule.neg_mem _ hz
    rw [hpowg] at hθf_in_g
    obtain ⟨m, n, hmn⟩ := Submodule.mem_span_pair.1 hθf_in_g
    have hn1 : n = 1 := by
      have him_eq := congrArg QuadraticAlgebra.im hmn
      simp [zsmul_eq_mul] at him_eq
      exact him_eq
    have hre_eq := congrArg QuadraticAlgebra.re hmn
    rw [hn1] at hre_eq
    simp [zsmul_eq_mul] at hre_eq
    have hb4_diff : (b4g - b4f : ℚ) = 2 * (m : ℚ) * (g.1.a : ℚ) ^ 4 := by linarith
    have hb4_diffZ : b4g - b4f = 2 * m * g.1.a ^ 4 := by exact_mod_cast hb4_diff
    have hdvd_b4 : (2 * f.1.a) ∣ (b4g - b4f) := by
      rw [hb4_diffZ, ← ha_eq]
      exact ⟨m * f.1.a ^ 3, by ring⟩
    have hdvd_b : (2 * f.1.a) ∣ (g.1.b - f.1.b) := by
      have hdivg' : (2 * f.1.a) ∣ (b4g - g.1.b) := by rwa [ha_eq]
      have : g.1.b - f.1.b = (b4f - f.1.b) + (b4g - b4f) - (b4g - g.1.b) := by ring
      rw [this]
      exact dvd_sub (dvd_add hdivf hdvd_b4) hdivg'
    have hbf_lo : -f.1.a < f.1.b := by
      obtain ⟨ha, hb, _, hbd, _, _⟩ := f.2
      have h1 := abs_le.mp hb
      by_contra h; push Not at h
      have hba : f.1.b = -f.1.a := le_antisymm h h1.1
      have : 0 ≤ f.1.b := hbd (Or.inl (by rw [hba, abs_neg, abs_of_pos ha]))
      omega
    have hbg_lo : -f.1.a < g.1.b := by
      obtain ⟨ha, hb, _, hbd, _, _⟩ := g.2
      have h1 := abs_le.mp hb
      rw [← ha_eq] at ha hb hbd h1
      by_contra h; push Not at h
      have hba : g.1.b = -f.1.a := le_antisymm h h1.1
      have : 0 ≤ g.1.b := hbd (Or.inl (by rw [hba, abs_neg, abs_of_pos ha]))
      omega
    have hbf_hi : f.1.b ≤ f.1.a := (abs_le.mp f.2.2.1).2
    have hbg_hi : g.1.b ≤ f.1.a := by rw [ha_eq]; exact (abs_le.mp g.2.2.1).2
    obtain ⟨q, hq⟩ := hdvd_b
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    have hb_eq : f.1.b = g.1.b := by omega
    have hc_eq : f.1.c = g.1.c := by
      have h1 := f.2.2.2.2.2.1
      have h2 := g.2.2.2.2.2.1
      have ha_pos := f.2.1
      rw [← ha_eq, ← hb_eq] at h2
      nlinarith
    apply Subtype.ext
    cases hf : f.1; cases hg : g.1
    rw [hf, hg] at ha_eq hb_eq hc_eq
    dsimp only at ha_eq hb_eq hc_eq
    congr
  · right
    set α : QuadraticField d := (u : QuadraticField d) * ⟨((g.1.a ^ 4 : ℤ) : ℚ), 0⟩
    have hα_mem : α ∈ formIdeal f ^ 4 := by
      rw [hu]
      have hmem : (⟨((g.1.a ^ 4 : ℤ) : ℚ), 0⟩ : QuadraticField d) ∈ formIdeal g ^ 4 := by
        rw [hpowg]; exact Submodule.subset_span (Set.mem_insert _ _)
      exact Submodule.smul_mem_pointwise_smul _ _ _ hmem
    rw [hpowf] at hα_mem
    obtain ⟨m, k, hmk⟩ := Submodule.mem_span_pair.1 hα_mem
    have hk_ne : k ≠ 0 := by
      intro hk0
      have him_eq := congrArg QuadraticAlgebra.im hmk
      rw [hk0] at him_eq
      simp [α, zsmul_eq_mul] at him_eq
      rcases him_eq with h0 | h0
      · exact him h0
      · exact absurd h0 g.2.1.ne'
    have hnorm_α : QuadraticAlgebra.norm α = ((f.1.a : ℚ) ^ 4) * ((g.1.a : ℚ) ^ 4) := by
      simp only [α, map_mul, norm_mk']
      push_cast
      linear_combination ((g.1.a : ℚ) ^ 4) * hnorm
    have hα_re : α.re = (m : ℚ) * (f.1.a : ℚ) ^ 4 - (k : ℚ) * (b4f : ℚ) / 2 := by
      have := congrArg QuadraticAlgebra.re hmk
      simp [zsmul_eq_mul] at this
      linarith
    have hα_im : α.im = (k : ℚ) / 2 := by
      have := congrArg QuadraticAlgebra.im hmk
      simp [zsmul_eq_mul] at this
      linarith
    set x : ℤ := 2 * m * f.1.a ^ 4 - k * b4f
    refine ⟨x, k.natAbs, Int.natAbs_pos.2 hk_ne, ?_⟩
    have hnorm_eq : α.re ^ 2 + (d : ℚ) * α.im ^ 2 = ((f.1.a : ℚ) ^ 4) * ((g.1.a : ℚ) ^ 4) := by
      rw [← hnorm_α, QuadraticAlgebra.norm_def]
      ring
    have hxQ : (x : ℚ) = 2 * α.re := by
      push_cast [x]; linarith
    have hkQ : ((k.natAbs : ℤ) : ℚ) ^ 2 = (k : ℚ) ^ 2 := by
      have : (k.natAbs : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
      exact_mod_cast this
    have hQ : (x : ℚ) ^ 2 + (d : ℚ) * ((k.natAbs : ℤ) : ℚ) ^ 2 =
        4 * (f.1.a : ℚ) ^ 4 * (g.1.a : ℚ) ^ 4 := by
      rw [hxQ, hkQ]
      linear_combination 4 * hnorm_eq + 4 * (d : ℚ) * ((k : ℚ) / 2 + α.im) * (by linarith : (k : ℚ) / 2 - α.im = 0)
    exact_mod_cast hQ

end OMA_mo284091_Sec4


namespace OMA_mo284091_Sec5

/-! ### Section 5A: Divisor bound -/

theorem card_divisors_mul_le (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun d => (d.gcd a, d / d.gcd a)) ?_ ?_
  · intro d hd
    rw [Finset.mem_coe, Nat.mem_divisors] at hd
    rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
    have hg_dvd_d : d.gcd a ∣ d := Nat.gcd_dvd_left d a
    have hg_dvd_a : d.gcd a ∣ a := Nat.gcd_dvd_right d a
    refine ⟨⟨hg_dvd_a, ha⟩, ⟨?_, hb⟩⟩
    have hg_pos : 0 < d.gcd a := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha)
    have hcop : Nat.Coprime (d / d.gcd a) (a / d.gcd a) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hdvd : d / d.gcd a ∣ (a / d.gcd a) * b := by
      have h1 : d.gcd a * (d / d.gcd a) ∣ d.gcd a * ((a / d.gcd a) * b) := by
        rw [Nat.mul_div_cancel' hg_dvd_d, ← mul_assoc, Nat.mul_div_cancel' hg_dvd_a]
        exact hd.1
      exact (mul_dvd_mul_iff_left hg_pos.ne').1 h1
    exact hcop.dvd_of_dvd_mul_left hdvd
  · intro d1 hd1 d2 hd2 heq
    simp only [Prod.mk.injEq] at heq
    have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d1 a)
    have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left d2 a)
    rw [← h1, ← h2, heq.2, heq.1]

theorem card_divisors_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    (a * b).divisors.card = a.divisors.card * b.divisors.card := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  apply le_antisymm (card_divisors_mul_le a b)
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 * p.2) ?_ ?_
  · rintro ⟨u, v⟩ hp
    rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp
    rw [Finset.mem_coe, Nat.mem_divisors]
    exact ⟨mul_dvd_mul hp.1.1 hp.2.1, hab⟩
  · rintro ⟨u1, v1⟩ hp1 ⟨u2, v2⟩ hp2 heq
    rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hp1 hp2
    have hu1 : u1 = (u1 * v1).gcd a := by
      have hcv : Nat.Coprime v1 a := (hcop.coprime_dvd_right hp1.2.1).symm
      rw [Nat.Coprime.gcd_mul_right_cancel u1 hcv, Nat.gcd_eq_left hp1.1.1]
    have hu2 : u2 = (u2 * v2).gcd a := by
      have hcv : Nat.Coprime v2 a := (hcop.coprime_dvd_right hp2.2.1).symm
      rw [Nat.Coprime.gcd_mul_right_cancel u2 hcv, Nat.gcd_eq_left hp2.1.1]
    dsimp only at heq
    have hu : u1 = u2 := by rw [hu1, heq, ← hu2]
    have hu1_pos : 0 < u1 := Nat.pos_of_dvd_of_pos hp1.1.1 (Nat.pos_of_ne_zero ha)
    have hv : v1 = v2 := Nat.eq_of_mul_eq_mul_left hu1_pos (by rwa [← hu] at heq)
    exact Prod.ext hu hv

theorem card_divisors_finset_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, f i).divisors.card ≤ ∏ i ∈ s, (f i).divisors.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    exact (card_divisors_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem nat_succ_le_two_pow (v : ℕ) : v + 1 ≤ 2 ^ v := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ]
    omega

theorem divisor_bound (e : ℕ) : ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℝ) ^ e) ≤ C * (n : ℝ) := by
  have htend : Filter.Tendsto (fun v : ℕ => ((v + 1 : ℕ) : ℝ) ^ e / (2 : ℝ) ^ v)
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt e (by norm_num : (1 : ℝ) < 2)
    have h1 := (h0.comp (Filter.tendsto_add_atTop_nat 1)).const_mul (2 : ℝ)
    simp only [mul_zero] at h1
    refine h1.congr (fun v => ?_)
    simp only [Function.comp_apply, pow_succ]
    ring
  have hev := htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨V, hV⟩ := hev
  set M : ℝ := 1 + ∑ v ∈ Finset.range V, ((v + 1 : ℕ) : ℝ) ^ e / (2 : ℝ) ^ v
  have hM1 : 1 ≤ M := by
    have hnn : 0 ≤ ∑ v ∈ Finset.range V, ((v + 1 : ℕ) : ℝ) ^ e / (2 : ℝ) ^ v :=
      Finset.sum_nonneg (fun _ _ => by positivity)
    linarith
  have hM_bound : ∀ v : ℕ, ((v + 1 : ℕ) : ℝ) ^ e / (2 : ℝ) ^ v ≤ M := by
    intro v
    by_cases hv : v < V
    · have hmem : v ∈ Finset.range V := Finset.mem_range.2 hv
      have hle := Finset.single_le_sum (f := fun k => ((k + 1 : ℕ) : ℝ) ^ e / (2 : ℝ) ^ k)
        (fun _ _ => by positivity) hmem
      linarith
    · have hv' : V ≤ v := by omega
      exact (hV v hv').le.trans hM1
  refine ⟨M ^ (2 ^ e), by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hcard : n.divisors.card ≤ ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
    calc n.divisors.card
        = (∏ p ∈ n.primeFactors, p ^ n.factorization p).divisors.card :=
            congrArg (fun k => k.divisors.card) (Nat.prod_primeFactors_pow_factorization hn0)
      _ ≤ ∏ p ∈ n.primeFactors, (p ^ n.factorization p).divisors.card :=
            card_divisors_finset_prod_le _ _
      _ = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
            apply Finset.prod_congr rfl
            intro p hp
            rw [Nat.divisors_prime_pow (Nat.prime_of_mem_primeFactors hp), Finset.card_map,
              Finset.card_range]
  have hcardR : ((n.divisors.card : ℝ) ^ e) ≤
      ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) ^ e := by
    have h1 : (n.divisors.card : ℝ) ≤ ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcard
    rw [Finset.prod_pow]
    exact pow_le_pow_left₀ (by positivity) h1 e
  have hnR : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
    have hfac := Nat.prod_primeFactors_pow_factorization hn0
    have hR : (n : ℝ) = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) := by
      exact_mod_cast hfac
    rw [hR]
    push_cast
    rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← div_le_iff₀ hn_pos]
  calc ((n.divisors.card : ℝ) ^ e) / (n : ℝ)
      ≤ (∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) ^ e) /
          (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) := by
        rw [← hnR]
        exact div_le_div_of_nonneg_right hcardR hn_pos.le
    _ = ∏ p ∈ n.primeFactors, (((n.factorization p + 1 : ℕ) : ℝ) ^ e / (p : ℝ) ^ n.factorization p) := by
        rw [Finset.prod_div_distrib]
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 2 ^ e then M else 1) := by
        apply Finset.prod_le_prod (fun _ _ => by positivity)
        intro p hp
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        split_ifs with hlt
        · have h2p : (2 : ℝ) ^ n.factorization p ≤ (p : ℝ) ^ n.factorization p :=
            pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp_pr.two_le) _
          have hdiv : ((n.factorization p + 1 : ℕ) : ℝ) ^ e / (p : ℝ) ^ n.factorization p ≤
              ((n.factorization p + 1 : ℕ) : ℝ) ^ e / (2 : ℝ) ^ n.factorization p :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h2p
          exact hdiv.trans (hM_bound _)
        · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
          rw [div_le_one (by positivity)]
          have hp_ge : 2 ^ e ≤ p := by omega
          have hv1 : n.factorization p + 1 ≤ 2 ^ n.factorization p := nat_succ_le_two_pow _
          have hv2 : (n.factorization p + 1) ^ e ≤ p ^ n.factorization p := by
            calc (n.factorization p + 1) ^ e
                ≤ (2 ^ n.factorization p) ^ e := Nat.pow_le_pow_left hv1 e
              _ = (2 ^ e) ^ n.factorization p := by rw [← pow_mul, mul_comm, pow_mul]
              _ ≤ p ^ n.factorization p := Nat.pow_le_pow_left hp_ge _
          exact_mod_cast hv2
    _ = M ^ (n.primeFactors.filter (· < 2 ^ e)).card := by
        simp [Finset.prod_ite]
    _ ≤ M ^ (2 ^ e) := by
        apply pow_le_pow_right₀ hM1
        calc (n.primeFactors.filter (· < 2 ^ e)).card
            ≤ (Finset.range (2 ^ e)).card := by
              apply Finset.card_le_card
              intro p hp
              exact Finset.mem_range.2 (Finset.mem_filter.1 hp).2
          _ = 2 ^ e := Finset.card_range _

/-! ### Section 5B: Counting square roots mod odd a -/

theorem card_sq_zmod_prime_pow_le {p k d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hpd : ¬ p ∣ d) :
    haveI : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
    (Finset.univ.filter (fun x : ZMod (p ^ k) => x ^ 2 + (d : ZMod (p ^ k)) = 0)).card ≤ 2 := by
  have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
  set F := Finset.univ.filter (fun x : ZMod (p ^ k) => x ^ 2 + (d : ZMod (p ^ k)) = 0)
  by_cases hne : F.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    have hx0_eq : x0 ^ 2 + (d : ZMod (p ^ k)) = 0 := (Finset.mem_filter.1 hx0).2
    have hsub : F ⊆ {x0, -x0} := by
      intro x hx
      have hx_eq : x ^ 2 + (d : ZMod (p ^ k)) = 0 := (Finset.mem_filter.1 hx).2
      have hdiff : (x - x0) * (x + x0) = 0 := by linear_combination hx_eq - hx0_eq
      have hdvdZ : ((p ^ k : ℕ) : ℤ) ∣ ((x.val : ℤ) - (x0.val : ℤ)) * ((x.val : ℤ) + (x0.val : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        simpa [ZMod.natCast_zmod_val] using hdiff
      have hnotboth : ¬ ((p : ℤ) ∣ ((x.val : ℤ) - (x0.val : ℤ)) ∧ (p : ℤ) ∣ ((x.val : ℤ) + (x0.val : ℤ))) := by
        rintro ⟨h1, h2⟩
        have hsum : (p : ℤ) ∣ 2 * (x0.val : ℤ) := by
          have : 2 * (x0.val : ℤ) = ((x.val : ℤ) + (x0.val : ℤ)) - ((x.val : ℤ) - (x0.val : ℤ)) := by ring
          rw [this]; exact dvd_sub h2 h1
        have hsumN : p ∣ 2 * x0.val := by exact_mod_cast hsum
        have hpx0 : p ∣ x0.val := by
          rcases hp.dvd_mul.1 hsumN with h2p | h
          · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h2p) hp2
          · exact h
        have hpk_d : p ^ k ∣ x0.val ^ 2 + d := by
          rw [← ZMod.natCast_eq_zero_iff]
          push_cast
          simpa [ZMod.natCast_zmod_val] using hx0_eq
        have hp_d : p ∣ x0.val ^ 2 + d := dvd_trans (dvd_pow_self p (by omega)) hpk_d
        have hp_x2 : p ∣ x0.val ^ 2 := dvd_trans hpx0 (dvd_pow_self _ (by norm_num))
        exact hpd ((Nat.dvd_add_right hp_x2).1 hp_d)
      by_cases h1 : (p : ℤ) ∣ ((x.val : ℤ) - (x0.val : ℤ))
      · have h2 : ¬ (p : ℤ) ∣ ((x.val : ℤ) + (x0.val : ℤ)) := fun h => hnotboth ⟨h1, h⟩
        have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) ((x.val : ℤ) + (x0.val : ℤ)) := by
          have hcop1 : IsCoprime (p : ℤ) ((x.val : ℤ) + (x0.val : ℤ)) :=
            (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).coprime_iff_not_dvd.2 h2
          simpa using hcop1.pow_left (m := k)
        have hdvd1 : ((p ^ k : ℕ) : ℤ) ∣ ((x.val : ℤ) - (x0.val : ℤ)) :=
          hcop.dvd_of_dvd_mul_right hdvdZ
        have hxeq : x = x0 := by
          have hz : (((x.val : ℤ) - (x0.val : ℤ) : ℤ) : ZMod (p ^ k)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd1
          push_cast at hz
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, sub_eq_zero] at hz
          exact hz
        simp [hxeq]
      · have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) ((x.val : ℤ) - (x0.val : ℤ)) := by
          have hcop1 : IsCoprime (p : ℤ) ((x.val : ℤ) - (x0.val : ℤ)) :=
            (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).coprime_iff_not_dvd.2 h1
          simpa using hcop1.pow_left (m := k)
        have hdvd2 : ((p ^ k : ℕ) : ℤ) ∣ ((x.val : ℤ) + (x0.val : ℤ)) :=
          hcop.dvd_of_dvd_mul_left hdvdZ
        have hxeq : x = -x0 := by
          have hz : (((x.val : ℤ) + (x0.val : ℤ) : ℤ) : ZMod (p ^ k)) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd2
          push_cast at hz
          rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hz
          exact eq_neg_of_add_eq_zero_left hz
        simp [hxeq]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
    exact Nat.zero_le 2

theorem card_sq_zmod_odd_le_divisors (a d : ℕ) (hodd : Odd a) (hcop : Nat.Coprime a d) :
    haveI : NeZero a := ⟨by obtain ⟨k, rfl⟩ := hodd; omega⟩
    (Finset.univ.filter (fun x : ZMod a => x ^ 2 + (d : ZMod a) = 0)).card ≤ a.divisors.card := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    have ha_pos : 0 < a := by obtain ⟨k, rfl⟩ := hodd; omega
    have : NeZero a := ⟨ha_pos.ne'⟩
    by_cases ha1 : a = 1
    · subst ha1
      calc (Finset.univ.filter (fun x : ZMod 1 => x ^ 2 + (d : ZMod 1) = 0)).card
          ≤ (Finset.univ : Finset (ZMod 1)).card := Finset.card_filter_le _ _
        _ = 1 := by simp
        _ = (1 : ℕ).divisors.card := by simp
    · set p := a.minFac
      have hp : p.Prime := Nat.minFac_prime ha1
      have hpa : p ∣ a := Nat.minFac_dvd a
      have hp2 : p ≠ 2 := by
        rintro h2
        rw [h2] at hpa
        obtain ⟨k, rfl⟩ := hodd
        omega
      set k := a.factorization p
      have hk : 1 ≤ k := (hp.dvd_iff_one_le_factorization ha_pos.ne').1 hpa
      set m := a / p ^ k
      have hpk_dvd : p ^ k ∣ a := Nat.ordProj_dvd a p
      have ha_eq : p ^ k * m = a := Nat.mul_div_cancel' hpk_dvd
      have hcop_pm : Nat.Coprime (p ^ k) m := by
        have h1 : Nat.Coprime (p ^ k) (a / p ^ k) := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hg
          obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hg
          have hqp : q = p :=
            (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow (dvd_trans hqg (Nat.gcd_dvd_left _ _)))
          subst hqp
          have hqm : p ∣ m := dvd_trans hqg (Nat.gcd_dvd_right _ _)
          have : p ^ (k + 1) ∣ a := by
            rw [← ha_eq, pow_succ]
            exact mul_dvd_mul_left _ hqm
          have := (hp.pow_dvd_iff_le_factorization ha_pos.ne').1 this
          omega
        exact h1
      have hm_lt : m < a := by
        have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd ha_pos hpk_dvd) (pow_pos hp.pos k)
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt hm_pos
          _ = a := ha_eq
      have hm_odd : Odd m := by
        rcases Nat.even_or_odd m with ⟨r, hr⟩ | ho
        · exfalso
          have h2a : 2 ∣ a := by rw [← ha_eq, hr]; exact ⟨p ^ k * r, by ring⟩
          obtain ⟨j, rfl⟩ := hodd
          omega
        · exact ho
      have hcop_md : Nat.Coprime m d := hcop.coprime_dvd_left (by rw [← ha_eq]; exact dvd_mul_left m _)
      have hpd : ¬ p ∣ d := by
        intro hpd
        have : p ∣ a.gcd d := Nat.dvd_gcd hpa hpd
        rw [hcop.gcd_eq_one] at this
        exact hp.not_dvd_one this
      have : NeZero (p ^ k) := ⟨(pow_pos hp.pos k).ne'⟩
      have : NeZero m := ⟨by obtain ⟨r, hr⟩ := hm_odd; omega⟩
      have : NeZero (p ^ k * m) := ⟨(by rw [ha_eq]; exact ha_pos.ne')⟩
      have hsplit_aux : ∀ (N : ℕ) [NeZero N], p ^ k * m = N →
          (Finset.univ.filter (fun x : ZMod N => x ^ 2 + (d : ZMod N) = 0)).card =
          (Finset.univ.filter (fun x : ZMod (p ^ k) => x ^ 2 + (d : ZMod (p ^ k)) = 0)).card *
          (Finset.univ.filter (fun y : ZMod m => y ^ 2 + (d : ZMod m) = 0)).card := by
        rintro _ _ rfl
        let e := ZMod.chineseRemainder hcop_pm
        rw [← Finset.card_product]
        refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
        · intro x hx
          have h0 : x ^ 2 + (d : ZMod (p ^ k * m)) = 0 := (Finset.mem_filter.1 hx).2
          have he0 : e (x ^ 2 + (d : ZMod (p ^ k * m))) = 0 := by rw [h0, map_zero]
          rw [map_add, map_pow, map_natCast] at he0
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨Finset.mem_univ _, congrArg Prod.fst he0⟩, ⟨Finset.mem_univ _, congrArg Prod.snd he0⟩⟩
        · intro x _ y _ hxy
          exact e.injective hxy
        · rintro ⟨x1, x2⟩ hmem
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hmem
          refine ⟨e.symm (x1, x2), ?_, e.apply_symm_apply _⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, e.injective ?_⟩
          rw [map_add, map_pow, map_natCast, map_zero, e.apply_symm_apply]
          exact Prod.ext hmem.1.2 hmem.2.2
      have hsplit := hsplit_aux a ha_eq
      have hcard_a : a.divisors.card = (k + 1) * m.divisors.card := by
        rw [← ha_eq, card_divisors_mul_of_coprime hcop_pm, Nat.divisors_prime_pow hp,
          Finset.card_map, Finset.card_range]
      rw [hsplit, hcard_a]
      have h1 : (Finset.univ.filter (fun x : ZMod (p ^ k) => x ^ 2 + (d : ZMod (p ^ k)) = 0)).card ≤ k + 1 :=
        (card_sq_zmod_prime_pow_le hp hp2 hk hpd).trans (by omega)
      have h2 := ih m hm_lt hm_odd hcop_md
      exact Nat.mul_le_mul h1 h2

theorem card_b_sol_le_divisors (a d : ℕ) (hodd : Odd a) (hcop : Nat.Coprime a d) :
    ((Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter
      (fun b : ℤ => (4 * (a : ℤ)) ∣ (b ^ 2 + (d : ℤ)))).card ≤ a.divisors.card := by
  have ha_pos : 0 < a := by obtain ⟨k, rfl⟩ := hodd; omega
  have : NeZero a := ⟨ha_pos.ne'⟩
  calc ((Finset.Ioc (-(a : ℤ)) (a : ℤ)).filter
          (fun b : ℤ => (4 * (a : ℤ)) ∣ (b ^ 2 + (d : ℤ)))).card
      ≤ (Finset.univ.filter (fun x : ZMod a => x ^ 2 + (d : ZMod a) = 0)).card := by
        refine Finset.card_le_card_of_injOn (fun b : ℤ => (b : ZMod a)) ?_ ?_
        · intro b hb
          rw [Finset.mem_coe, Finset.mem_filter] at hb ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          have hdvd : (a : ℤ) ∣ (b ^ 2 + (d : ℤ)) := dvd_trans ⟨4, by ring⟩ hb.2
          have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ a).2 hdvd
          simpa using hz
        · intro b1 hb1 b2 hb2 heq
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc] at hb1 hb2
          have hdvd_a : (a : ℤ) ∣ (b1 - b2) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            exact sub_eq_zero.2 heq
          have h4_1 : (4 : ℤ) ∣ (b1 ^ 2 + (d : ℤ)) := dvd_trans ⟨(a : ℤ), by ring⟩ hb1.2
          have h4_2 : (4 : ℤ) ∣ (b2 ^ 2 + (d : ℤ)) := dvd_trans ⟨(a : ℤ), by ring⟩ hb2.2
          have h2_diff : (2 : ℤ) ∣ (b1 - b2) := by
            have h4d : (4 : ℤ) ∣ (b1 ^ 2 - b2 ^ 2) := by
              have : b1 ^ 2 - b2 ^ 2 = (b1 ^ 2 + d) - (b2 ^ 2 + d) := by ring
              rw [this]; exact dvd_sub h4_1 h4_2
            obtain ⟨q, hq⟩ := h4d
            rcases Int.even_or_odd' (b1 - b2) with ⟨r, hr | hr⟩
            · exact ⟨r, hr⟩
            · exfalso
              have hb1 : b1 = b2 + 2 * r + 1 := by omega
              rw [hb1] at hq
              have h2d : (2 : ℤ) ∣ 4 * q := ⟨2 * q, by ring⟩
              rw [← hq] at h2d
              have hev : (b2 + 2 * r + 1) ^ 2 - b2 ^ 2 = 2 * (2 * b2 * r + b2 + 2 * r ^ 2 + 2 * r) + 1 := by ring
              rw [hev] at h2d
              obtain ⟨t, ht⟩ := h2d
              omega
          have hcop2a : IsCoprime (2 : ℤ) (a : ℤ) := by
            obtain ⟨k, rfl⟩ := hodd
            exact ⟨-k, 1, by push_cast; ring⟩
          have hdvd_2a : (2 * (a : ℤ)) ∣ (b1 - b2) := hcop2a.mul_dvd h2_diff hdvd_a
          obtain ⟨q, hq⟩ := hdvd_2a
          have hq0 : q = 0 := by nlinarith
          rw [hq0, mul_zero] at hq
          omega
    _ ≤ a.divisors.card := card_sq_zmod_odd_le_divisors a d hodd hcop

/-! ### Section 5C: Congruence count R(n, M) <= tau(n) * gcd(n, M) -/

theorem card_quad_cong_prime_pow_le {p k M : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hM : 1 ≤ M) :
    haveI : NeZero (p ^ (2 * k)) := ⟨(pow_pos hp.pos (2 * k)).ne'⟩
    (Finset.univ.filter (fun s : ZMod (p ^ (2 * k)) =>
      s * ((M : ZMod (p ^ (2 * k))) - s) = 0)).card ≤ (k + 1) * Nat.gcd (p ^ k) M := by
  have : NeZero (p ^ (2 * k)) := ⟨(pow_pos hp.pos (2 * k)).ne'⟩
  set v := M.factorization p
  set r := min k v
  have hrk : r ≤ k := min_le_left k v
  have hrv : r ≤ v := min_le_right k v
  have hgcd : Nat.gcd (p ^ k) M = p ^ r := by
    have hM0 : M ≠ 0 := by omega
    have hpk0 : p ^ k ≠ 0 := (pow_pos hp.pos k).ne'
    have h1 : (Nat.gcd (p ^ k) M).factorization = (p ^ k).factorization ⊓ M.factorization :=
      Nat.factorization_gcd hpk0 hM0
    apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hpk0) (pow_pos hp.pos r).ne'
    intro q
    rw [h1, Finsupp.inf_apply, hp.factorization_pow, hp.factorization_pow]
    by_cases hqp : q = p
    · subst hqp; simp [r, v]
    · simp [Finsupp.single_eq_of_ne hqp]
  rw [hgcd]
  set F := Finset.univ.filter (fun s : ZMod (p ^ (2 * k)) =>
    s * ((M : ZMod (p ^ (2 * k))) - s) = 0)
  set A := Finset.univ.filter (fun s : ZMod (p ^ (2 * k)) =>
    ((p ^ (2 * k - r) : ℕ) : ℤ) ∣ (s.val : ℤ))
  set B := Finset.univ.filter (fun s : ZMod (p ^ (2 * k)) =>
    ((p ^ (2 * k - r) : ℕ) : ℤ) ∣ ((M : ℤ) - (s.val : ℤ)))
  have hsub : F ⊆ A ∪ B := by
    intro s hs
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have hmul0 : s * ((M : ZMod (p ^ (2 * k))) - s) = 0 := (Finset.mem_filter.1 hs).2
    have hdvdZ : ((p ^ (2 * k) : ℕ) : ℤ) ∣ (s.val : ℤ) * ((M : ℤ) - (s.val : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      simpa [ZMod.natCast_zmod_val] using hmul0
    have hdvdN : p ^ (2 * k) ∣ s.val * ((M : ℤ) - (s.val : ℤ)).natAbs := by
      have h1 : ((p ^ (2 * k) : ℕ) : ℤ) ∣ (((s.val * ((M : ℤ) - (s.val : ℤ)).natAbs : ℕ) : ℤ)) := by
        rw [Nat.cast_mul]
        exact (Int.dvd_natAbs.2 hdvdZ).trans (by
          rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul])
      exact_mod_cast h1
    by_cases hs0 : s.val = 0
    · left; exact ⟨Finset.mem_univ _, by simp [hs0]⟩
    by_cases hms0 : ((M : ℤ) - (s.val : ℤ)) = 0
    · right; exact ⟨Finset.mem_univ _, by rw [hms0]; exact dvd_zero _⟩
    set a := s.val
    set b := ((M : ℤ) - (s.val : ℤ)).natAbs
    have ha0 : a ≠ 0 := hs0
    have hb0 : b ≠ 0 := Int.natAbs_ne_zero.2 hms0
    have hfac_sum : 2 * k ≤ a.factorization p + b.factorization p := by
      have hle := (hp.pow_dvd_iff_le_factorization (mul_ne_zero ha0 hb0)).1 hdvdN
      rwa [Nat.factorization_mul ha0 hb0, Finsupp.add_apply] at hle
    have hM0 : M ≠ 0 := by omega
    have hmin_le : min (a.factorization p) (b.factorization p) ≤ v := by
      set j := min (a.factorization p) (b.factorization p)
      have hpa : p ^ j ∣ a := (hp.pow_dvd_iff_le_factorization ha0).2 (min_le_left _ _)
      have hpb : p ^ j ∣ b := (hp.pow_dvd_iff_le_factorization hb0).2 (min_le_right _ _)
      have hpaZ : ((p ^ j : ℕ) : ℤ) ∣ (a : ℤ) := by exact_mod_cast hpa
      have hpbZ : ((p ^ j : ℕ) : ℤ) ∣ ((M : ℤ) - (a : ℤ)) := by
        have h1 : ((p ^ j : ℕ) : ℤ) ∣ (b : ℤ) := by exact_mod_cast hpb
        exact Int.dvd_natAbs.1 h1
      have hpMZ : ((p ^ j : ℕ) : ℤ) ∣ (M : ℤ) := by
        have : (M : ℤ) = (a : ℤ) + ((M : ℤ) - (a : ℤ)) := by ring
        rw [this]; exact dvd_add hpaZ hpbZ
      have hpM : p ^ j ∣ M := by exact_mod_cast hpMZ
      exact (hp.pow_dvd_iff_le_factorization hM0).1 hpM
    have hor : 2 * k - r ≤ a.factorization p ∨ 2 * k - r ≤ b.factorization p := by
      omega
    rcases hor with ha_ge | hb_ge
    · left
      refine ⟨Finset.mem_univ _, ?_⟩
      have : p ^ (2 * k - r) ∣ a := (hp.pow_dvd_iff_le_factorization ha0).2 ha_ge
      exact_mod_cast this
    · right
      refine ⟨Finset.mem_univ _, ?_⟩
      have h1 : ((p ^ (2 * k - r) : ℕ) : ℤ) ∣ (b : ℤ) := by
        exact_mod_cast (hp.pow_dvd_iff_le_factorization hb0).2 hb_ge
      exact Int.dvd_natAbs.1 h1
  -- Bound card A ≤ p^r and card B ≤ p^r
  have hpow_mul : p ^ (2 * k - r) * p ^ r = p ^ (2 * k) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have hA : A.card ≤ p ^ r := by
    rw [← Finset.card_range (p ^ r)]
    refine Finset.card_le_card_of_injOn (fun s : ZMod (p ^ (2 * k)) => s.val / p ^ (2 * k - r)) ?_ ?_
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_range]
      have hlt : s.val < p ^ (2 * k) := ZMod.val_lt s
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
      calc s.val < p ^ (2 * k) := hlt
        _ = p ^ (2 * k - r) * p ^ r := hpow_mul.symm
        _ = p ^ r * p ^ (2 * k - r) := mul_comm _ _
    · intro s1 hs1 s2 hs2 heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_filter] at hs1 hs2
      have h1 : p ^ (2 * k - r) ∣ s1.val := by exact_mod_cast hs1.2
      have h2 : p ^ (2 * k - r) ∣ s2.val := by exact_mod_cast hs2.2
      apply ZMod.val_injective
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
  have hB : B.card ≤ p ^ r := by
    rw [← Finset.card_range (p ^ r)]
    refine Finset.card_le_card_of_injOn (fun s : ZMod (p ^ (2 * k)) => s.val / p ^ (2 * k - r)) ?_ ?_
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_range]
      have hlt : s.val < p ^ (2 * k) := ZMod.val_lt s
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
      calc s.val < p ^ (2 * k) := hlt
        _ = p ^ (2 * k - r) * p ^ r := hpow_mul.symm
        _ = p ^ r * p ^ (2 * k - r) := mul_comm _ _
    · intro s1 hs1 s2 hs2 heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_filter] at hs1 hs2
      have hdiff : ((p ^ (2 * k - r) : ℕ) : ℤ) ∣ ((s1.val : ℤ) - (s2.val : ℤ)) := by
        have : (s1.val : ℤ) - (s2.val : ℤ) = ((M : ℤ) - s2.val) - ((M : ℤ) - s1.val) := by ring
        rw [this]; exact dvd_sub hs2.2 hs1.2
      have hmod : s1.val % p ^ (2 * k - r) = s2.val % p ^ (2 * k - r) := by
        have hme : (s1.val : ℤ) ≡ (s2.val : ℤ) [ZMOD (p ^ (2 * k - r) : ℕ)] := by
          apply Int.modEq_iff_dvd.2
          have hneg : (s2.val : ℤ) - (s1.val : ℤ) = -((s1.val : ℤ) - (s2.val : ℤ)) := by ring
          rw [hneg]
          exact dvd_neg.2 hdiff
        exact Int.natCast_modEq_iff.1 hme
      apply ZMod.val_injective
      rw [← Nat.div_add_mod s1.val (p ^ (2 * k - r)), ← Nat.div_add_mod s2.val (p ^ (2 * k - r)),
        heq, hmod]
  calc F.card ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ ≤ p ^ r + p ^ r := Nat.add_le_add hA hB
    _ = 2 * p ^ r := (two_mul _).symm
    _ ≤ (k + 1) * p ^ r := Nat.mul_le_mul_right _ (by omega)

theorem card_quad_cong_le (n M : ℕ) (hn : 1 ≤ n) (hM : 1 ≤ M) :
    haveI : NeZero (n ^ 2) := ⟨(pow_pos (by omega : 0 < n) 2).ne'⟩
    (Finset.univ.filter (fun s : ZMod (n ^ 2) => s * ((M : ZMod (n ^ 2)) - s) = 0)).card
      ≤ n.divisors.card * Nat.gcd n M := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn_pos : 0 < n := by omega
    have : NeZero (n ^ 2) := ⟨(pow_pos hn_pos 2).ne'⟩
    by_cases hn1 : n = 1
    · subst hn1
      calc (Finset.univ.filter (fun s : ZMod (1 ^ 2) => s * ((M : ZMod (1 ^ 2)) - s) = 0)).card
          ≤ (Finset.univ : Finset (ZMod (1 ^ 2))).card := Finset.card_filter_le _ _
        _ = 1 := by simp
        _ ≤ (1 : ℕ).divisors.card * Nat.gcd 1 M := by simp
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpn : p ∣ n := Nat.minFac_dvd n
      set k := n.factorization p
      have hk : 1 ≤ k := (hp.dvd_iff_one_le_factorization hn_pos.ne').1 hpn
      set m := n / p ^ k
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hn_eq : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
      have hcop_pm : Nat.Coprime (p ^ k) m := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hg
        obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hg
        have hqp : q = p :=
          (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow (dvd_trans hqg (Nat.gcd_dvd_left _ _)))
        subst hqp
        have hqm : p ∣ m := dvd_trans hqg (Nat.gcd_dvd_right _ _)
        have : p ^ (k + 1) ∣ n := by
          rw [← hn_eq, pow_succ]
          exact mul_dvd_mul_left _ hqm
        have := (hp.pow_dvd_iff_le_factorization hn_pos.ne').1 this
        omega
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn_pos hpk_dvd) (pow_pos hp.pos k)
      have hm_lt : m < n := by
        have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt hm_pos
          _ = n := hn_eq
      have hcop_sq : Nat.Coprime (p ^ (2 * k)) (m ^ 2) := by
        have : p ^ (2 * k) = (p ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
        rw [this]
        exact (hcop_pm.pow_left 2).pow_right 2
      have hsq_eq : p ^ (2 * k) * m ^ 2 = n ^ 2 := by
        calc p ^ (2 * k) * m ^ 2 = (p ^ k) ^ 2 * m ^ 2 := by rw [← pow_mul, mul_comm 2 k]
          _ = (p ^ k * m) ^ 2 := (mul_pow _ _ 2).symm
          _ = n ^ 2 := by rw [hn_eq]
      have : NeZero (p ^ (2 * k)) := ⟨(pow_pos hp.pos (2 * k)).ne'⟩
      have : NeZero (m ^ 2) := ⟨(pow_pos hm_pos 2).ne'⟩
      have hsplit_aux : ∀ (N : ℕ) [NeZero N], p ^ (2 * k) * m ^ 2 = N →
          (Finset.univ.filter (fun s : ZMod N => s * ((M : ZMod N) - s) = 0)).card =
          (Finset.univ.filter (fun s : ZMod (p ^ (2 * k)) => s * ((M : ZMod (p ^ (2 * k))) - s) = 0)).card *
          (Finset.univ.filter (fun s : ZMod (m ^ 2) => s * ((M : ZMod (m ^ 2)) - s) = 0)).card := by
        rintro _ _ rfl
        let e := ZMod.chineseRemainder hcop_sq
        rw [← Finset.card_product]
        refine Finset.card_bij (fun s _ => e s) ?_ ?_ ?_
        · intro s hs
          have h0 : s * ((M : ZMod (p ^ (2 * k) * m ^ 2)) - s) = 0 := (Finset.mem_filter.1 hs).2
          have he0 : e (s * ((M : ZMod (p ^ (2 * k) * m ^ 2)) - s)) = 0 := by rw [h0, map_zero]
          rw [map_mul, map_sub, map_natCast] at he0
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter]
          exact ⟨⟨Finset.mem_univ _, congrArg Prod.fst he0⟩, ⟨Finset.mem_univ _, congrArg Prod.snd he0⟩⟩
        · intro s1 _ s2 _ h
          exact e.injective h
        · rintro ⟨s1, s2⟩ hmem
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hmem
          refine ⟨e.symm (s1, s2), ?_, e.apply_symm_apply _⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, e.injective ?_⟩
          rw [map_mul, map_sub, map_natCast, map_zero, e.apply_symm_apply]
          exact Prod.ext hmem.1.2 hmem.2.2
      have hsplit := hsplit_aux (n ^ 2) hsq_eq
      have hcard_n : n.divisors.card = (k + 1) * m.divisors.card := by
        rw [← hn_eq, card_divisors_mul_of_coprime hcop_pm, Nat.divisors_prime_pow hp,
          Finset.card_map, Finset.card_range]
      have hgcd_n : Nat.gcd n M = Nat.gcd (p ^ k) M * Nat.gcd m M := by
        rw [← hn_eq, Nat.gcd_comm _ M, hcop_pm.gcd_mul M, Nat.gcd_comm M _, Nat.gcd_comm M _]
      rw [hsplit, hcard_n, hgcd_n]
      have h1 := card_quad_cong_prime_pow_le hp hk hM
      have h2 := ih m hm_lt hm_pos
      calc (Finset.univ.filter (fun s : ZMod (p ^ (2 * k)) => s * ((M : ZMod (p ^ (2 * k))) - s) = 0)).card *
            (Finset.univ.filter (fun s : ZMod (m ^ 2) => s * ((M : ZMod (m ^ 2)) - s) = 0)).card
          ≤ ((k + 1) * Nat.gcd (p ^ k) M) * (m.divisors.card * Nat.gcd m M) := Nat.mul_le_mul h1 h2
        _ = (k + 1) * m.divisors.card * (Nat.gcd (p ^ k) M * Nat.gcd m M) := by ring

/-! ### Section 5D: Elementary sum of Euler totient over odd numbers -/

theorem sum_odd_eq_sq (H : ℕ) : ∑ j ∈ Finset.range H, (2 * j + 1) = H ^ 2 := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ, ih]
    ring

theorem sum_odd_inv_sq_le (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / 2 := by
  have hterm : ∀ j ∈ Finset.Icc 1 N,
      (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2 ≤
        (1 / 2 : ℝ) * (1 / ((2 * j - 1 : ℕ) : ℝ) - 1 / ((2 * j + 1 : ℕ) : ℝ)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
    have h2j1 : (2 * j - 1 : ℕ) + 2 = 2 * j + 1 := by omega
    have h2j1R : ((2 * j - 1 : ℕ) : ℝ) + 2 = ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast h2j1
    have hp1 : (0 : ℝ) < ((2 * j - 1 : ℕ) : ℝ) := by
      have : 0 < 2 * j - 1 := by omega
      exact_mod_cast this
    have hp2 : (0 : ℝ) < ((2 * j + 1 : ℕ) : ℝ) := by positivity
    have hdiff : (1 / 2 : ℝ) * (1 / ((2 * j - 1 : ℕ) : ℝ) - 1 / ((2 * j + 1 : ℕ) : ℝ)) =
        1 / (((2 * j - 1 : ℕ) : ℝ) * ((2 * j + 1 : ℕ) : ℝ)) := by
      field_simp
      linarith
    rw [hdiff]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have htel : ∀ M : ℕ, ∑ j ∈ Finset.Icc 1 M,
      (1 / 2 : ℝ) * (1 / ((2 * j - 1 : ℕ) : ℝ) - 1 / ((2 * j + 1 : ℕ) : ℝ)) =
      (1 / 2 : ℝ) * (1 - 1 / ((2 * M + 1 : ℕ) : ℝ)) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hsplit : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
      rw [hsplit, Finset.sum_insert hnot, ih]
      have hsub : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
      rw [hsub]
      ring
  calc ∑ j ∈ Finset.Icc 1 N, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2
      ≤ ∑ j ∈ Finset.Icc 1 N, (1 / 2 : ℝ) * (1 / ((2 * j - 1 : ℕ) : ℝ) - 1 / ((2 * j + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (1 / 2 : ℝ) * (1 - 1 / ((2 * N + 1 : ℕ) : ℝ)) := htel N
    _ ≤ 1 / 2 := by
        have : (0 : ℝ) ≤ 1 / ((2 * N + 1 : ℕ) : ℝ) := by positivity
        linarith

theorem sum_odd_totient_ge (m : ℕ) (hm : 3000 ≤ m) :
    (m : ℝ) ^ 2 / 10 ≤
      ∑ a ∈ (Finset.Icc 3 m).filter Odd,
        (((Finset.Ico 1 a).filter (fun b => Nat.Coprime a b)).card : ℝ) := by
  -- Count all pairs (a, b) with 1 <= b <= a <= m, Odd a
  set H := (m + 1) / 2
  set AllPairs := ((Finset.Icc 1 m).filter Odd).sigma (fun a => Finset.Icc 1 a)
  set CopPairs := ((Finset.Icc 3 m).filter Odd).sigma (fun a => (Finset.Ico 1 a).filter (fun b => Nat.Coprime a b))
  have hodd_eq : (Finset.Icc 1 m).filter Odd = (Finset.range H).image (fun j => 2 * j + 1) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨ha1, ham⟩, ⟨j, rfl⟩⟩
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
  have hAll_card : AllPairs.card = H ^ 2 := by
    rw [Finset.card_sigma, hodd_eq, Finset.sum_image (fun _ _ _ _ h => by omega)]
    have hcard : ∀ j, (Finset.Icc 1 (2 * j + 1)).card = 2 * j + 1 := fun j => by simp
    simp_rw [hcard]
    exact sum_odd_eq_sq H
  -- Every pair in AllPairs \ CopPairs is either (1, 1) or has g = a.gcd b >= 3 odd
  have hbad : AllPairs.card ≤ CopPairs.card + 1 +
      ∑ j ∈ Finset.Icc 1 m, (((m / (2 * j + 1) + 1) / 2) ^ 2) := by
    set Bad := AllPairs \ CopPairs
    have hcard_le : AllPairs.card ≤ CopPairs.card + Bad.card := by
      have : AllPairs ⊆ CopPairs ∪ Bad := fun x hx => by
        by_cases hc : x ∈ CopPairs
        · exact Finset.mem_union_left _ hc
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, hc⟩)
      exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    suffices hB : Bad.card ≤ 1 + ∑ j ∈ Finset.Icc 1 m, (((m / (2 * j + 1) + 1) / 2) ^ 2) by omega
    -- Partition Bad into {(1, 1)} and fiber over j where g = a.gcd b = 2*j + 1 >= 3
    set Bad1 := Bad.filter (fun p => p.1 = 1)
    set Bad2 := Bad.filter (fun p => p.1 ≠ 1)
    have hsplit : Bad.card = Bad1.card + Bad2.card := (Finset.card_filter_add_card_filter_not (s := Bad) (fun p => p.1 = 1)).symm
    have hB1 : Bad1.card ≤ 1 := by
      have hsub : Bad1 ⊆ {⟨1, 1⟩} := by
        intro ⟨a, b⟩ h
        simp only [Bad1, Bad, AllPairs, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_sigma,
          Finset.mem_Icc, Finset.mem_singleton] at h ⊢
        have ha1 : a = 1 := h.2
        subst ha1
        have hb1 : b = 1 := by omega
        subst hb1
        rfl
      exact (Finset.card_le_card hsub).trans (by simp)
    have hB2 : Bad2.card ≤ ∑ j ∈ Finset.Icc 1 m, (((m / (2 * j + 1) + 1) / 2) ^ 2) := by
      have hfib : Bad2.card = ∑ j ∈ Finset.Icc 1 m,
          (Bad2.filter (fun p => (p.1.gcd p.2) / 2 = j)).card := by
        refine Finset.card_eq_sum_card_fiberwise (f := fun p : Σ _ : ℕ, ℕ => (p.1.gcd p.2) / 2) ?_
        intro ⟨a, b⟩ hp
        simp only [Finset.mem_coe, Bad2, Bad, AllPairs, CopPairs, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_sigma, Finset.mem_Icc] at hp
        obtain ⟨⟨⟨⟨⟨ha1, ham⟩, hodd_a⟩, ⟨hb1, hba⟩⟩, hnotcop⟩, ha_ne1⟩ := hp
        have ha3 : 3 ≤ a := by obtain ⟨r, rfl⟩ := hodd_a; omega
        have hg_ne1 : a.gcd b ≠ 1 := by
          intro h1
          apply hnotcop
          have hblt : b < a := by
            rcases hba.eq_or_lt with rfl | h
            · rw [Nat.gcd_self] at h1; omega
            · exact h
          exact ⟨⟨⟨ha3, ham⟩, hodd_a⟩, Finset.mem_Ico.2 ⟨hb1, hblt⟩, h1⟩
        have hg_odd : Odd (a.gcd b) := by
          rcases Nat.even_or_odd (a.gcd b) with ⟨r, hr⟩ | ho
          · exfalso
            have h2a : 2 ∣ a := dvd_trans ⟨r, by omega⟩ (Nat.gcd_dvd_left a b)
            obtain ⟨t, rfl⟩ := hodd_a; omega
          · exact ho
        have hg_le : a.gcd b ≤ m := (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a b)).trans ham
        obtain ⟨t, ht⟩ := hg_odd
        have hmem : 1 ≤ a.gcd b / 2 ∧ a.gcd b / 2 ≤ m := by omega
        exact Finset.mem_coe.2 (Finset.mem_Icc.2 hmem)
      rw [hfib]
      apply Finset.sum_le_sum
      intro j hj
      set k := 2 * j + 1 with hk
      set Hk := (m / k + 1) / 2
      have hcard_target : (((Finset.Icc 1 (m / k)).filter Odd).sigma (fun a' => Finset.Icc 1 a')).card = Hk ^ 2 := by
        have hodd_k : (Finset.Icc 1 (m / k)).filter Odd = (Finset.range Hk).image (fun i => 2 * i + 1) := by
          ext a'
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro ⟨⟨ha1, ham⟩, ⟨i, rfl⟩⟩; exact ⟨i, by omega, rfl⟩
          · rintro ⟨i, hi, rfl⟩; exact ⟨⟨by omega, by omega⟩, ⟨i, rfl⟩⟩
        rw [Finset.card_sigma, hodd_k, Finset.sum_image (fun _ _ _ _ h => by omega)]
        have hc : ∀ i, (Finset.Icc 1 (2 * i + 1)).card = 2 * i + 1 := fun i => by simp
        simp_rw [hc]
        exact sum_odd_eq_sq Hk
      rw [← hcard_target]
      refine Finset.card_le_card_of_injOn (fun p => ⟨p.1 / k, p.2 / k⟩) ?_ ?_
      · intro ⟨a, b⟩ hp
        rw [Finset.mem_coe, Finset.mem_filter] at hp
        obtain ⟨hp2, hgj⟩ := hp
        replace hgj : a.gcd b / 2 = j := hgj
        simp only [Bad2, Bad, AllPairs, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_sigma,
          Finset.mem_Icc] at hp2
        obtain ⟨⟨⟨⟨⟨ha1, ham⟩, hodd_a⟩, ⟨hb1, hba⟩⟩, _⟩, _⟩ := hp2
        have hg_odd : Odd (a.gcd b) := by
          rcases Nat.even_or_odd (a.gcd b) with ⟨r, hr⟩ | ho
          · exfalso
            have h2a : 2 ∣ a := dvd_trans ⟨r, by omega⟩ (Nat.gcd_dvd_left a b)
            obtain ⟨t, rfl⟩ := hodd_a; omega
          · exact ho
        have hgk : a.gcd b = k := by obtain ⟨t, ht⟩ := hg_odd; omega
        have hka : k ∣ a := hgk ▸ Nat.gcd_dvd_left a b
        have hkb : k ∣ b := hgk ▸ Nat.gcd_dvd_right a b
        have hkpos : 0 < k := by omega
        have hak : 0 < a / k := Nat.div_pos (Nat.le_of_dvd ha1 hka) hkpos
        have hbk : 0 < b / k := Nat.div_pos (Nat.le_of_dvd hb1 hkb) hkpos
        suffices hodd_ak : Odd (a / k) from
          Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_filter.2
            ⟨Finset.mem_Icc.2 ⟨hak, Nat.div_le_div_right ham⟩, hodd_ak⟩,
            Finset.mem_Icc.2 ⟨hbk, Nat.div_le_div_right hba⟩⟩)
        rcases Nat.even_or_odd (a / k) with ⟨r, hr⟩ | ho
        · exfalso
          have h2a : 2 ∣ a := by
            rw [← Nat.mul_div_cancel' hka, hr]
            exact ⟨k * r, by ring⟩
          obtain ⟨t, rfl⟩ := hodd_a; omega
        · exact ho
      · intro ⟨a1, b1⟩ hp1 ⟨a2, b2⟩ hp2 heq
        rw [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
        have hgj1 : a1.gcd b1 / 2 = j := hp1.2
        have hgj2 : a2.gcd b2 / 2 = j := hp2.2
        have hgk1 : a1.gcd b1 = k := by
          have hodd_a : Odd a1 := by
            simp only [Bad2, Bad, AllPairs, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_sigma] at hp1
            exact hp1.1.1.1.1.2
          rcases Nat.even_or_odd (a1.gcd b1) with ⟨r, hr⟩ | ⟨t, ht⟩
          · exfalso
            have h2a : 2 ∣ a1 := dvd_trans ⟨r, by omega⟩ (Nat.gcd_dvd_left a1 b1)
            obtain ⟨s, rfl⟩ := hodd_a; omega
          · omega
        have hgk2 : a2.gcd b2 = k := by
          have hodd_a : Odd a2 := by
            simp only [Bad2, Bad, AllPairs, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_sigma] at hp2
            exact hp2.1.1.1.1.2
          rcases Nat.even_or_odd (a2.gcd b2) with ⟨r, hr⟩ | ⟨t, ht⟩
          · exfalso
            have h2a : 2 ∣ a2 := dvd_trans ⟨r, by omega⟩ (Nat.gcd_dvd_left a2 b2)
            obtain ⟨s, rfl⟩ := hodd_a; omega
          · omega
        have ha_eq : a1 / k = a2 / k := congrArg Sigma.fst heq
        have hb_eq : b1 / k = b2 / k := by
          have := congrArg Sigma.snd heq
          simpa using this
        have hka1 : k ∣ a1 := hgk1 ▸ Nat.gcd_dvd_left a1 b1
        have hka2 : k ∣ a2 := hgk2 ▸ Nat.gcd_dvd_left a2 b2
        have hkb1 : k ∣ b1 := hgk1 ▸ Nat.gcd_dvd_right a1 b1
        have hkb2 : k ∣ b2 := hgk2 ▸ Nat.gcd_dvd_right a2 b2
        have ha : a1 = a2 := by
          calc a1 = k * (a1 / k) := (Nat.mul_div_cancel' hka1).symm
            _ = k * (a2 / k) := by rw [ha_eq]
            _ = a2 := Nat.mul_div_cancel' hka2
        have hb : b1 = b2 := by
          calc b1 = k * (b1 / k) := (Nat.mul_div_cancel' hkb1).symm
            _ = k * (b2 / k) := by rw [hb_eq]
            _ = b2 := Nat.mul_div_cancel' hkb2
        rw [ha, hb]
    omega
  -- Now do real-number arithmetic on hbad!
  have hbadR : (H : ℝ) ^ 2 ≤ (CopPairs.card : ℝ) + 1 +
      ∑ j ∈ Finset.Icc 1 m, ((((m / (2 * j + 1) + 1) / 2 : ℕ) : ℝ) ^ 2) := by
    have : H ^ 2 ≤ CopPairs.card + 1 + ∑ j ∈ Finset.Icc 1 m, (((m / (2 * j + 1) + 1) / 2) ^ 2) := by
      rwa [← hAll_card]
    exact_mod_cast this
  have hCop_eq : (CopPairs.card : ℝ) =
      ∑ a ∈ (Finset.Icc 3 m).filter Odd,
        (((Finset.Ico 1 a).filter (fun b => Nat.Coprime a b)).card : ℝ) := by
    rw [Finset.card_sigma]
    push_cast
    rfl
  rw [← hCop_eq]
  -- Bound each term ((m/(2j+1) + 1)/2)^2 <= m^2/(4(2j+1)^2) + m/(2(2j+1)) + 1/4
  have hterm_sq : ∀ j ∈ Finset.Icc 1 m,
      ((((m / (2 * j + 1) + 1) / 2 : ℕ) : ℝ) ^ 2) ≤
        (m : ℝ) ^ 2 / (4 * ((2 * j + 1 : ℕ) : ℝ) ^ 2) +
        (m : ℝ) / (2 * ((2 * j + 1 : ℕ) : ℝ)) + 1 / 4 := by
    intro j _
    have h1 : (((m / (2 * j + 1) + 1) / 2 : ℕ) : ℝ) ≤
        (m : ℝ) / (2 * ((2 * j + 1 : ℕ) : ℝ)) + 1 / 2 := by
      have hd1 : (2 * ((m / (2 * j + 1) + 1) / 2) : ℕ) ≤ m / (2 * j + 1) + 1 := Nat.mul_div_le _ 2
      have hd2 : ((m / (2 * j + 1) : ℕ) : ℝ) ≤ (m : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self m (2 * j + 1)
      have hd1R : 2 * (((m / (2 * j + 1) + 1) / 2 : ℕ) : ℝ) ≤ ((m / (2 * j + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hd1
      have he : (m : ℝ) / (2 * ((2 * j + 1 : ℕ) : ℝ)) = (m : ℝ) / ((2 * j + 1 : ℕ) : ℝ) / 2 := by
        rw [div_div, mul_comm (2 : ℝ)]
      rw [he]
      linarith
    have hnn : (0 : ℝ) ≤ (((m / (2 * j + 1) + 1) / 2 : ℕ) : ℝ) := by positivity
    have hsq := pow_le_pow_left₀ hnn h1 2
    calc ((((m / (2 * j + 1) + 1) / 2 : ℕ) : ℝ) ^ 2)
        ≤ ((m : ℝ) / (2 * ((2 * j + 1 : ℕ) : ℝ)) + 1 / 2) ^ 2 := hsq
      _ = (m : ℝ) ^ 2 / (4 * ((2 * j + 1 : ℕ) : ℝ) ^ 2) +
          (m : ℝ) / (2 * ((2 * j + 1 : ℕ) : ℝ)) + 1 / 4 := by ring
  -- Bound sum of m / (2 * (2j+1)) over j in Icc 1 m by 50 * m + m^2 / 200
  have hmid : ∑ j ∈ Finset.Icc 1 m, (m : ℝ) / (2 * ((2 * j + 1 : ℕ) : ℝ)) ≤
      50 * (m : ℝ) + (m : ℝ) ^ 2 / 200 := by
    have hsplit : ∑ j ∈ Finset.Icc 1 m, (m : ℝ) / (2 * ((2 * j + 1 : ℕ) : ℝ)) =
        (∑ j ∈ (Finset.Icc 1 m).filter (· ≤ 100), (m : ℝ) / (2 * ((2 * j + 1 : ℕ) : ℝ))) +
        (∑ j ∈ (Finset.Icc 1 m).filter (fun j => ¬ j ≤ 100), (m : ℝ) / (2 * ((2 * j + 1 : ℕ) : ℝ))) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    have h1 : ∑ j ∈ (Finset.Icc 1 m).filter (· ≤ 100), (m : ℝ) / (2 * ((2 * j + 1 : ℕ) : ℝ)) ≤
        50 * (m : ℝ) := by
      calc ∑ j ∈ (Finset.Icc 1 m).filter (· ≤ 100), (m : ℝ) / (2 * ((2 * j + 1 : ℕ) : ℝ))
          ≤ ∑ _j ∈ (Finset.Icc 1 m).filter (· ≤ 100), (m : ℝ) / 2 := by
            apply Finset.sum_le_sum
            intro j _
            have hge1 : (1 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * j + 1)
            exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
        _ = (((Finset.Icc 1 m).filter (· ≤ 100)).card : ℝ) * ((m : ℝ) / 2) := by simp
        _ ≤ 100 * ((m : ℝ) / 2) := by
            have hc : ((Finset.Icc 1 m).filter (· ≤ 100)).card ≤ 100 := by
              calc ((Finset.Icc 1 m).filter (· ≤ 100)).card
                  ≤ (Finset.Icc 1 100).card := Finset.card_le_card (fun x hx => by
                    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢; omega)
                _ = 100 := by simp
            have hcR : (((Finset.Icc 1 m).filter (· ≤ 100)).card : ℝ) ≤ 100 := by exact_mod_cast hc
            exact mul_le_mul_of_nonneg_right hcR (by positivity)
        _ = 50 * (m : ℝ) := by ring
    have h2 : ∑ j ∈ (Finset.Icc 1 m).filter (fun j => ¬ j ≤ 100), (m : ℝ) / (2 * ((2 * j + 1 : ℕ) : ℝ)) ≤
        (m : ℝ) ^ 2 / 200 := by
      calc ∑ j ∈ (Finset.Icc 1 m).filter (fun j => ¬ j ≤ 100), (m : ℝ) / (2 * ((2 * j + 1 : ℕ) : ℝ))
          ≤ ∑ _j ∈ (Finset.Icc 1 m).filter (fun j => ¬ j ≤ 100), (m : ℝ) / 200 := by
            apply Finset.sum_le_sum
            intro j hj
            have hj100 : 100 < j := by
              have := (Finset.mem_filter.1 hj).2; omega
            have hge : (200 : ℝ) ≤ 2 * ((2 * j + 1 : ℕ) : ℝ) := by
              have : 200 ≤ 2 * (2 * j + 1) := by omega
              exact_mod_cast this
            exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hge
        _ = (((Finset.Icc 1 m).filter (fun j => ¬ j ≤ 100)).card : ℝ) * ((m : ℝ) / 200) := by simp
        _ ≤ (m : ℝ) * ((m : ℝ) / 200) := by
            have hc : ((Finset.Icc 1 m).filter (fun j => ¬ j ≤ 100)).card ≤ m := by
              calc ((Finset.Icc 1 m).filter (fun j => ¬ j ≤ 100)).card
                  ≤ (Finset.Icc 1 m).card := Finset.card_filter_le _ _
                _ = m := by simp
            have hcR : (((Finset.Icc 1 m).filter (fun j => ¬ j ≤ 100)).card : ℝ) ≤ (m : ℝ) := by
              exact_mod_cast hc
            nlinarith
        _ = (m : ℝ) ^ 2 / 200 := by ring
    linarith
  have hsum_bd : ∑ j ∈ Finset.Icc 1 m, ((((m / (2 * j + 1) + 1) / 2 : ℕ) : ℝ) ^ 2) ≤
      (m : ℝ) ^ 2 / 8 + 50 * (m : ℝ) + (m : ℝ) ^ 2 / 200 + (m : ℝ) / 4 := by
    calc ∑ j ∈ Finset.Icc 1 m, ((((m / (2 * j + 1) + 1) / 2 : ℕ) : ℝ) ^ 2)
        ≤ ∑ j ∈ Finset.Icc 1 m, ((m : ℝ) ^ 2 / (4 * ((2 * j + 1 : ℕ) : ℝ) ^ 2) +
            (m : ℝ) / (2 * ((2 * j + 1 : ℕ) : ℝ)) + 1 / 4) := Finset.sum_le_sum hterm_sq
      _ = ((m : ℝ) ^ 2 / 4) * (∑ j ∈ Finset.Icc 1 m, (1 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) ^ 2) +
          (∑ j ∈ Finset.Icc 1 m, (m : ℝ) / (2 * ((2 * j + 1 : ℕ) : ℝ))) +
          (∑ _j ∈ Finset.Icc 1 m, (1 / 4 : ℝ)) := by
            simp only [Finset.sum_add_distrib, Finset.mul_sum]
            congr 2
            apply Finset.sum_congr rfl
            intro j _; ring
      _ ≤ ((m : ℝ) ^ 2 / 4) * (1 / 2) + (50 * (m : ℝ) + (m : ℝ) ^ 2 / 200) + (m : ℝ) / 4 := by
            have h1 := sum_odd_inv_sq_le m
            have h3 : ∑ _j ∈ Finset.Icc 1 m, (1 / 4 : ℝ) = (m : ℝ) / 4 := by simp [div_eq_mul_inv]
            rw [h3]
            nlinarith [sq_nonneg (m : ℝ)]
      _ = (m : ℝ) ^ 2 / 8 + 50 * (m : ℝ) + (m : ℝ) ^ 2 / 200 + (m : ℝ) / 4 := by ring
  have hH_ge : (m : ℝ) / 2 ≤ (H : ℝ) := by
    have : m ≤ 2 * H := by omega
    have hR : (m : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast this
    linarith
  have hmR : (3000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hHsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2) hH_ge 2
  have hmsq : 3000 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hmR (by positivity)
  have hhalf : ((m : ℝ) / 2) ^ 2 = (m : ℝ) ^ 2 / 4 := by ring
  rw [hhalf] at hHsq
  linarith

end OMA_mo284091_Sec5

namespace OMA_mo284091_Sec6

open OMA_mo284091 OMA_mo284091_Sec3 OMA_mo284091_Sec4 OMA_mo284091_Sec5

instance instFiniteSmallForm (d X : ℕ) : Finite (SmallForm d X) :=
  @Subtype.finite (ReducedForm d) (OMA_mo284091.instFiniteReducedForm d) _

/-! ### Section 6A: Upper bound on RHS(X) -/

theorem rhs_bound_for_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    {X : ℕ} (hX : 2 ≤ X) :
    (∑ d ∈ Finset.Icc 1 X, (Nat.card (SmallForm d X) : ℝ) / fourTorsionCount d) ≤
      (X : ℝ) * (mOf X : ℝ) * (∏ p ∈ P, (1 - ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2))) +
      (X : ℝ) * ((∏ p ∈ P, p : ℕ) : ℝ) +
      4 * (mOf X : ℝ) ^ 2 * (1 + ((∏ p ∈ P, p : ℕ) : ℝ)) := by
  classical
  set m := mOf X
  set M_P : ℕ := ∏ p ∈ P, p
  have hMP_pos : 0 < M_P := Finset.prod_pos (fun p hp => (hP p hp).1.pos)
  set w : ℕ → ℝ := fun d => (2 : ℝ)⁻¹ ^ (P.filter (· ∣ d)).card
  have hstep1 :
      (∑ d ∈ Finset.Icc 1 X, (Nat.card (SmallForm d X) : ℝ) / fourTorsionCount d) ≤
        2 * ∑ d ∈ Finset.Icc 1 X, (Nat.card (SmallForm d X) : ℝ) * w d := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
    by_cases hmod : d % 4 = 1 ∨ d % 4 = 2
    · haveI : IsEmpty (ReducedForm d) := isEmpty_of_mod d hmod
      haveI : IsEmpty (SmallForm d X) := ⟨fun f => isEmptyElim f.1⟩
      simp
    · have hmod' : d % 4 = 0 ∨ d % 4 = 3 := by omega
      have hd3 : 3 ≤ d := by omega
      have h4_pos : 0 < (fourTorsionCount d : ℝ) := by
        exact_mod_cast one_le_fourTorsionCount d hd3 hmod'
      have htwo : ((2 : ℝ) ^ (P.filter (· ∣ d)).card) ≤ 2 * (fourTorsionCount d : ℝ) := by
        exact_mod_cast two_pow_le_two_mul_fourTorsionCount P hP d hd3 hmod'
      have hinv : (1 : ℝ) / (fourTorsionCount d : ℝ) ≤ 2 * w d := by
        simp only [w, inv_pow]
        rw [div_le_iff₀ h4_pos]
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (P.filter (· ∣ d)).card := by positivity
        have hmul : 1 ≤ 2 * ((2 : ℝ) ^ (P.filter (· ∣ d)).card)⁻¹ * (fourTorsionCount d : ℝ) := by
          rw [mul_assoc, mul_comm ((2 : ℝ) ^ (P.filter (· ∣ d)).card)⁻¹, ← mul_assoc,
            ← div_eq_mul_inv, one_le_div hpos2]
          exact htwo
        linarith
      have hnn : (0 : ℝ) ≤ (Nat.card (SmallForm d X) : ℝ) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hinv hnn
      calc (Nat.card (SmallForm d X) : ℝ) / (fourTorsionCount d : ℝ)
          = (Nat.card (SmallForm d X) : ℝ) * (1 / (fourTorsionCount d : ℝ)) := by ring
        _ ≤ (Nat.card (SmallForm d X) : ℝ) * (2 * w d) := hmul
        _ = 2 * ((Nat.card (SmallForm d X) : ℝ) * w d) := by ring
  -- Reindex into Box over (a, b, c)
  set Box : Finset (Σ a : ℕ, Σ _b : ℤ, ℕ) :=
    (Finset.Icc 1 m).sigma (fun a =>
      (Finset.Ioc (-(a : ℤ)) (a : ℤ)).sigma (fun _ =>
        Finset.Ico a (a + (X / (4 * a) + 1))))
  set W : ℕ → ℤ → ℕ → ℝ := fun a b c =>
    (2 : ℝ)⁻¹ ^ ((P.filter (fun p => ¬ p ∣ a)).filter
      (fun p : ℕ => (p : ℤ) ∣ 4 * (a : ℤ) * (c : ℤ) - b ^ 2)).card
  have hstep2 :
      (∑ d ∈ Finset.Icc 1 X, (Nat.card (SmallForm d X) : ℝ) * w d) ≤
        ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Ioc (-(a : ℤ)) (a : ℤ),
          ∑ c ∈ Finset.Ico a (a + (X / (4 * a) + 1)), W a b c := by
    letI : ∀ d : ℕ, Fintype (SmallForm d X) := fun d => Fintype.ofFinite (SmallForm d X)
    let AllSmall := Σ d : Finset.Icc 1 X, SmallForm d.1 X
    have hsum_all :
        (∑ d ∈ Finset.Icc 1 X, (Nat.card (SmallForm d X) : ℝ) * w d) =
          ∑ p : AllSmall, w p.1.1 := by
      rw [← Finset.sum_coe_sort (Finset.Icc 1 X)]
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro d _
      dsimp only
      rw [Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum_all]
    let φ : AllSmall → (Σ a : ℕ, Σ _b : ℤ, ℕ) := fun p =>
      ⟨p.2.1.1.a.natAbs, ⟨p.2.1.1.b, p.2.1.1.c.natAbs⟩⟩
    have hφ_mem : ∀ p : AllSmall, φ p ∈ Box := by
      intro ⟨⟨d, hd⟩, f⟩
      have hdX : d ≤ X := (Finset.mem_Icc.1 hd).2
      obtain ⟨ha, hb, hac, _, hdisc, _⟩ := f.1.2
      have hbm := b_mem_Ioc f.1
      set a := f.1.1.a.natAbs
      set b := f.1.1.b
      set c := f.1.1.c.natAbs
      have haZ : (a : ℤ) = f.1.1.a := Int.natAbs_of_nonneg ha.le
      have hcZ : (c : ℤ) = f.1.1.c := Int.natAbs_of_nonneg (ha.trans_le hac).le
      have ha1 : 1 ≤ a := by omega
      have ham : a ≤ m := (mOf_le_iff (by omega) a).1 f.2
      have hacN : a ≤ c := by omega
      have hb2 : b ^ 2 ≤ (a : ℤ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by rwa [haZ]) 2
      have h4ac : 4 * (a : ℤ) * (c : ℤ) - b ^ 2 = (d : ℤ) := by
        rw [haZ, hcZ]; linarith
      have hca_lt : c - a ≤ X / (4 * a) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        have hmulZ : ((c - a) * (4 * a) : ℕ) ≤ X := by
          have h1 : (4 * (a : ℤ) * ((c : ℤ) - (a : ℤ))) ≤ (X : ℤ) := by
            have : (a : ℤ) ^ 2 ≥ 1 := by nlinarith
            nlinarith
          have h2 : (((c - a) * (4 * a) : ℕ) : ℤ) = 4 * (a : ℤ) * ((c : ℤ) - (a : ℤ)) := by
            rw [Nat.cast_mul, Nat.cast_sub hacN, Nat.cast_mul, Nat.cast_ofNat]
            ring
          exact_mod_cast (h2.trans_le h1)
        exact hmulZ
      simp only [Box, φ, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_Ico]
      change (1 ≤ a ∧ a ≤ m) ∧ (-(a : ℤ) < b ∧ b ≤ (a : ℤ)) ∧ (a ≤ c ∧ c < a + (X / (4 * a) + 1))
      exact ⟨⟨ha1, ham⟩, ⟨by omega, by omega⟩, ⟨hacN, by omega⟩⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨⟨d1, hd1⟩, ⟨⟨⟨a1, b1, c1⟩, hr1⟩, hs1⟩⟩ ⟨⟨d2, hd2⟩, ⟨⟨⟨a2, b2, c2⟩, hr2⟩, hs2⟩⟩ heq
      dsimp only at hr1 hr2
      simp only [φ, Sigma.mk.inj_iff, heq_eq_eq] at heq
      have ha_abs : a1.natAbs = a2.natAbs := heq.1
      have hb_eq : b1 = b2 := heq.2.1
      have hc_abs : c1.natAbs = c2.natAbs := heq.2.2
      have ha_eq : a1 = a2 := by
        have h1 := hr1.1; have h2 := hr2.1; omega
      have hc_eq : c1 = c2 := by
        have h1 := hr1.1.trans_le hr1.2.2.1; have h2 := hr2.1.trans_le hr2.2.2.1; omega
      have hd_eq : d1 = d2 := by
        have h1 := hr1.2.2.2.2.1; have h2 := hr2.2.2.2.2.1
        rw [ha_eq, hb_eq, hc_eq] at h1
        omega
      subst hd_eq
      subst ha_eq; subst hb_eq; subst hc_eq
      rfl
    have hw_le : ∀ p : AllSmall, w p.1.1 ≤ W (φ p).1 (φ p).2.1 (φ p).2.2 := by
      intro ⟨⟨d, _⟩, f⟩
      obtain ⟨ha, _, hac, _, hdisc, _⟩ := f.1.2
      have haZ : ((f.1.1.a.natAbs : ℕ) : ℤ) = f.1.1.a := Int.natAbs_of_nonneg ha.le
      have hcZ : ((f.1.1.c.natAbs : ℕ) : ℤ) = f.1.1.c := Int.natAbs_of_nonneg (ha.trans_le hac).le
      have h4ac : 4 * ((f.1.1.a.natAbs : ℕ) : ℤ) * ((f.1.1.c.natAbs : ℕ) : ℤ) - f.1.1.b ^ 2 = (d : ℤ) := by
        rw [haZ, hcZ]; linarith
      have hsub : ((P.filter (fun p => ¬ p ∣ f.1.1.a.natAbs)).filter
          (fun p : ℕ => (p : ℤ) ∣ 4 * ((f.1.1.a.natAbs : ℕ) : ℤ) * ((f.1.1.c.natAbs : ℕ) : ℤ) - f.1.1.b ^ 2)) ⊆
          P.filter (· ∣ d) := by
        intro q hq
        simp only [Finset.mem_filter, h4ac] at hq ⊢
        exact ⟨hq.1.1, by exact_mod_cast hq.2⟩
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.card_le_card hsub)
    calc ∑ p : AllSmall, w p.1.1
        ≤ ∑ p : AllSmall, W (φ p).1 (φ p).2.1 (φ p).2.2 := Finset.sum_le_sum (fun p _ => hw_le p)
      _ = ∑ t ∈ Finset.univ.image φ, W t.1 t.2.1 t.2.2 := by
            rw [Finset.sum_image (fun x _ y _ h => hφ_inj h)]
      _ ≤ ∑ t ∈ Box, W t.1 t.2.1 t.2.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun t ht => by
                obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 ht
                exact hφ_mem p)
              (fun _ _ _ => by positivity)
      _ = ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Ioc (-(a : ℤ)) (a : ℤ),
            ∑ c ∈ Finset.Ico a (a + (X / (4 * a) + 1)), W a b c := by
            simp only [Box, Finset.sum_sigma]
  -- Bound the triple sum using inner_c_period_sum and outer_a_period_sum
  have hstep3 :
      (∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Ioc (-(a : ℤ)) (a : ℤ),
        ∑ c ∈ Finset.Ico a (a + (X / (4 * a) + 1)), W a b c) ≤
      ((X : ℝ) / 2) * ((m : ℝ) * (∏ p ∈ P, (1 - ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2))) + (M_P : ℝ)) +
      2 * (m : ℝ) ^ 2 * (1 + (M_P : ℝ)) := by
    have hinner : ∀ a ∈ Finset.Icc 1 m,
        (∑ b ∈ Finset.Ioc (-(a : ℤ)) (a : ℤ),
          ∑ c ∈ Finset.Ico a (a + (X / (4 * a) + 1)), W a b c) ≤
        ((X : ℝ) / 2) * (∏ p ∈ P.filter (fun p => ¬ p ∣ a), (1 - 1 / (2 * (p : ℝ)))) +
        2 * (a : ℝ) * (1 + (M_P : ℝ)) := by
      intro a ha
      have ha1 : 1 ≤ a := (Finset.mem_Icc.1 ha).1
      set Q := P.filter (fun p => ¬ p ∣ a)
      have hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_filter.1 hp).1
      have haQ : ∀ p ∈ Q, ¬ p ∣ a := fun p hp => (Finset.mem_filter.1 hp).2
      set M_a : ℕ := ∏ p ∈ Q, p
      have hMa_pos : 0 < M_a := Finset.prod_pos (fun p hp => (hQ p hp).1.pos)
      have hMa_le : M_a ≤ M_P :=
        Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ P)
          (fun p hp _ => (hP p hp).1.one_le)
      have hprod_le1 : ∏ p ∈ Q, (1 - 1 / (2 * (p : ℝ))) ≤ 1 := by
        apply Finset.prod_le_one
        · intro p hp
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hQ p hp).1.two_le
          have : 1 / (2 * (p : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          linarith
        · intro p hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hQ p hp).1.pos
          have : (0 : ℝ) ≤ 1 / (2 * (p : ℝ)) := by positivity
          linarith
      have hprod_nn : 0 ≤ ∏ p ∈ Q, (1 - 1 / (2 * (p : ℝ))) := by
        apply Finset.prod_nonneg
        intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hQ p hp).1.two_le
        have : 1 / (2 * (p : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      have hb_bd : ∀ b ∈ Finset.Ioc (-(a : ℤ)) (a : ℤ),
          ∑ c ∈ Finset.Ico a (a + (X / (4 * a) + 1)), W a b c ≤
            ((X : ℝ) / (4 * (a : ℝ))) * (∏ p ∈ Q, (1 - 1 / (2 * (p : ℝ)))) + (1 + (M_P : ℝ)) := by
        intro b _
        have hper : ∀ c : ℕ, W a b (c + M_a) = W a b c := by
          intro c
          simp only [W]
          congr 2
          apply Finset.filter_congr
          intro p hp
          have hpM : p ∣ M_a := Finset.dvd_prod_of_mem _ hp
          have hpMZ : (p : ℤ) ∣ (M_a : ℤ) := by exact_mod_cast hpM
          have hdiff : (4 * (a : ℤ) * ((c + M_a : ℕ) : ℤ) - b ^ 2) -
              (4 * (a : ℤ) * (c : ℤ) - b ^ 2) = 4 * (a : ℤ) * (M_a : ℤ) := by
            push_cast; ring
          have hpd : (p : ℤ) ∣ (4 * (a : ℤ) * ((c + M_a : ℕ) : ℤ) - b ^ 2) -
              (4 * (a : ℤ) * (c : ℤ) - b ^ 2) := by
            rw [hdiff]; exact dvd_mul_of_dvd_right hpMZ _
          constructor
          · intro h; simpa using dvd_sub h hpd
          · intro h; simpa using dvd_add h hpd
        have hle := sum_Ico_periodic_le (W a b) M_a hMa_pos
          (fun _ => by positivity)
          (fun _ => pow_le_one₀ (by norm_num) (by norm_num))
          hper a (X / (4 * a) + 1)
        have hsum_per : ∑ r ∈ Finset.range M_a, W a b r =
            (M_a : ℝ) * ∏ p ∈ Q, (1 - 1 / (2 * (p : ℝ))) :=
          inner_c_period_sum Q hQ a haQ b
        rw [hsum_per] at hle
        have hMa0 : (M_a : ℝ) ≠ 0 := by exact_mod_cast hMa_pos.ne'
        have hcancel : (((X / (4 * a) + 1 : ℕ) : ℝ) / (M_a : ℝ)) *
            ((M_a : ℝ) * ∏ p ∈ Q, (1 - 1 / (2 * (p : ℝ)))) =
            ((X / (4 * a) : ℕ) : ℝ) * (∏ p ∈ Q, (1 - 1 / (2 * (p : ℝ)))) +
            ∏ p ∈ Q, (1 - 1 / (2 * (p : ℝ))) := by
          push_cast
          field_simp [hMa0]
        rw [hcancel] at hle
        have hdiv_le : ((X / (4 * a) : ℕ) : ℝ) ≤ (X : ℝ) / (4 * (a : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          have : (X / (4 * a)) * (4 * a) ≤ X := Nat.div_mul_le_self X (4 * a)
          exact_mod_cast this
        have hMaR : (M_a : ℝ) ≤ (M_P : ℝ) := by exact_mod_cast hMa_le
        have hmul1 : ((X / (4 * a) : ℕ) : ℝ) * (∏ p ∈ Q, (1 - 1 / (2 * (p : ℝ)))) ≤
            ((X : ℝ) / (4 * (a : ℝ))) * (∏ p ∈ Q, (1 - 1 / (2 * (p : ℝ)))) :=
          mul_le_mul_of_nonneg_right hdiv_le hprod_nn
        linarith
      have hcard_b : ((Finset.Ioc (-(a : ℤ)) (a : ℤ)).card : ℝ) = 2 * (a : ℝ) := by
        rw [Int.card_Ioc]
        have : ((a : ℤ) - -(a : ℤ)).toNat = 2 * a := by omega
        rw [this]
        push_cast
        ring
      have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      calc ∑ b ∈ Finset.Ioc (-(a : ℤ)) (a : ℤ),
            ∑ c ∈ Finset.Ico a (a + (X / (4 * a) + 1)), W a b c
          ≤ ∑ _b ∈ Finset.Ioc (-(a : ℤ)) (a : ℤ),
              (((X : ℝ) / (4 * (a : ℝ))) * (∏ p ∈ Q, (1 - 1 / (2 * (p : ℝ)))) + (1 + (M_P : ℝ))) :=
            Finset.sum_le_sum hb_bd
        _ = ((Finset.Ioc (-(a : ℤ)) (a : ℤ)).card : ℝ) *
              (((X : ℝ) / (4 * (a : ℝ))) * (∏ p ∈ Q, (1 - 1 / (2 * (p : ℝ)))) + (1 + (M_P : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = 2 * (a : ℝ) *
              (((X : ℝ) / (4 * (a : ℝ))) * (∏ p ∈ Q, (1 - 1 / (2 * (p : ℝ)))) + (1 + (M_P : ℝ))) := by
            rw [hcard_b]
        _ = ((X : ℝ) / 2) * (∏ p ∈ Q, (1 - 1 / (2 * (p : ℝ)))) + 2 * (a : ℝ) * (1 + (M_P : ℝ)) := by
            field_simp [ha0]
            ring
    set fa : ℕ → ℝ := fun a => ∏ p ∈ P.filter (fun p => ¬ p ∣ a), (1 - 1 / (2 * (p : ℝ)))
    have hfa_per : ∀ a : ℕ, fa (a + M_P) = fa a := by
      intro a
      simp only [fa]
      congr 1
      apply Finset.filter_congr
      intro p hp
      have hpM : p ∣ M_P := Finset.dvd_prod_of_mem _ hp
      have hiff : p ∣ a + M_P ↔ p ∣ a := Nat.dvd_add_left hpM
      simp [hiff]
    have hfa_nn : ∀ a : ℕ, 0 ≤ fa a := by
      intro a
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p (Finset.mem_filter.1 hp).1).1.two_le
      have : 1 / (2 * (p : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have hfa_le1 : ∀ a : ℕ, fa a ≤ 1 := by
      intro a
      apply Finset.prod_le_one
      · intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p (Finset.mem_filter.1 hp).1).1.two_le
        have : 1 / (2 * (p : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
      · intro p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hP p (Finset.mem_filter.1 hp).1).1.pos
        have : (0 : ℝ) ≤ 1 / (2 * (p : ℝ)) := by positivity
        linarith
    have hIcc_eq : Finset.Icc 1 m = Finset.Ico 1 (1 + m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have houter : ∑ a ∈ Finset.Icc 1 m, fa a ≤
        (m : ℝ) * (∏ p ∈ P, (1 - ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2))) + (M_P : ℝ) := by
      rw [hIcc_eq]
      have hle := sum_Ico_periodic_le fa M_P hMP_pos hfa_nn hfa_le1 hfa_per 1 m
      have hper_sum := outer_a_period_sum P hP
      change ∑ r ∈ Finset.range M_P, fa r =
        (M_P : ℝ) * ∏ p ∈ P, (1 - ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2)) at hper_sum
      rw [hper_sum] at hle
      have hMP0 : (M_P : ℝ) ≠ 0 := by exact_mod_cast hMP_pos.ne'
      have hcancel : ((m : ℝ) / (M_P : ℝ)) *
          ((M_P : ℝ) * ∏ p ∈ P, (1 - ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2))) =
          (m : ℝ) * ∏ p ∈ P, (1 - ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2)) := by
        field_simp [hMP0]
      linarith
    have herr : ∑ a ∈ Finset.Icc 1 m, 2 * (a : ℝ) * (1 + (M_P : ℝ)) ≤
        2 * (m : ℝ) ^ 2 * (1 + (M_P : ℝ)) := by
      calc ∑ a ∈ Finset.Icc 1 m, 2 * (a : ℝ) * (1 + (M_P : ℝ))
          ≤ ∑ _a ∈ Finset.Icc 1 m, 2 * (m : ℝ) * (1 + (M_P : ℝ)) := by
            apply Finset.sum_le_sum
            intro a ha
            have ham : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.1 ha).2
            nlinarith [show (0 : ℝ) ≤ 1 + (M_P : ℝ) by positivity]
        _ = (m : ℝ) * (2 * (m : ℝ) * (1 + (M_P : ℝ))) := by simp
        _ = 2 * (m : ℝ) ^ 2 * (1 + (M_P : ℝ)) := by ring
    calc ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Ioc (-(a : ℤ)) (a : ℤ),
          ∑ c ∈ Finset.Ico a (a + (X / (4 * a) + 1)), W a b c
        ≤ ∑ a ∈ Finset.Icc 1 m, (((X : ℝ) / 2) * fa a + 2 * (a : ℝ) * (1 + (M_P : ℝ))) :=
          Finset.sum_le_sum hinner
      _ = ((X : ℝ) / 2) * (∑ a ∈ Finset.Icc 1 m, fa a) +
          ∑ a ∈ Finset.Icc 1 m, 2 * (a : ℝ) * (1 + (M_P : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ((X : ℝ) / 2) * ((m : ℝ) * (∏ p ∈ P, (1 - ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2))) + (M_P : ℝ)) +
          2 * (m : ℝ) ^ 2 * (1 + (M_P : ℝ)) := by
          have hXnn : (0 : ℝ) ≤ (X : ℝ) / 2 := by positivity
          nlinarith
  linarith

theorem rhs_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ Finset.Icc 1 X, (Nat.card (SmallForm d X) : ℝ) / fourTorsionCount d) ≤
        ε * (X : ℝ) * (mOf X : ℝ) := by
  obtain ⟨P, hP, hPlt⟩ := exists_odd_primes_prod_lt (ε / 2) (by linarith)
  set M_P : ℕ := ∏ p ∈ P, p
  obtain ⟨M0, hM0⟩ := exists_nat_gt (max (4 * (M_P : ℝ) / ε) (16 * (1 + (M_P : ℝ)) / ε + 2))
  have hev_m : ∀ᶠ X : ℕ in Filter.atTop, M0 ≤ mOf X :=
    tendsto_mOf.eventually (Filter.eventually_ge_atTop M0)
  have hev_X : ∀ᶠ X : ℕ in Filter.atTop, 2 ≤ X := Filter.eventually_ge_atTop 2
  filter_upwards [hev_m, hev_X] with X hm hX
  have hbd := rhs_bound_for_primes P hP hX
  have hmR : (M0 : ℝ) ≤ (mOf X : ℝ) := by exact_mod_cast hm
  have h1 : 4 * (M_P : ℝ) / ε < (M0 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hM0
  have h2 : 16 * (1 + (M_P : ℝ)) / ε + 2 < (M0 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM0
  have hm1 : (1 : ℝ) ≤ (mOf X : ℝ) := by
    have : 0 ≤ 16 * (1 + (M_P : ℝ)) / ε := by positivity
    linarith
  have hMP_bd : (M_P : ℝ) ≤ (ε / 4) * (mOf X : ℝ) := by
    have hlt : 4 * (M_P : ℝ) < ε * (mOf X : ℝ) := by
      have := (div_lt_iff₀ hε).1 (h1.trans_le hmR)
      linarith
    linarith
  have hM2_bd : 4 * (1 + (M_P : ℝ)) ≤ (ε / 4) * (mOf X : ℝ) ^ 2 := by
    have hlt : 16 * (1 + (M_P : ℝ)) < ε * (mOf X : ℝ) := by
      have : 16 * (1 + (M_P : ℝ)) / ε < (mOf X : ℝ) := by linarith
      have := (div_lt_iff₀ hε).1 this
      linarith
    have hsq : (mOf X : ℝ) ≤ (mOf X : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hm4_lt : (mOf X : ℝ) ^ 4 ≤ (X : ℝ) := by
    have : (mOf X) ^ 4 < X := mOf_pow_lt (by omega)
    exact_mod_cast this.le
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hm_nn : (0 : ℝ) ≤ (mOf X : ℝ) := Nat.cast_nonneg _
  have hterm1 : (X : ℝ) * (mOf X : ℝ) * (∏ p ∈ P, (1 - ((p : ℝ) - 1) / (2 * (p : ℝ) ^ 2))) ≤
      (ε / 2) * (X : ℝ) * (mOf X : ℝ) := by
    nlinarith [mul_nonneg hXnn hm_nn]
  have hterm2 : (X : ℝ) * (M_P : ℝ) ≤ (ε / 4) * (X : ℝ) * (mOf X : ℝ) := by
    nlinarith
  have hterm3 : 4 * (mOf X : ℝ) ^ 2 * (1 + (M_P : ℝ)) ≤ (ε / 4) * (X : ℝ) * (mOf X : ℝ) := by
    calc 4 * (mOf X : ℝ) ^ 2 * (1 + (M_P : ℝ))
        = (mOf X : ℝ) ^ 2 * (4 * (1 + (M_P : ℝ))) := by ring
      _ ≤ (mOf X : ℝ) ^ 2 * ((ε / 4) * (mOf X : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hM2_bd (sq_nonneg _)
      _ = (ε / 4) * (mOf X : ℝ) ^ 4 := by ring
      _ ≤ (ε / 4) * (X : ℝ) := by nlinarith
      _ ≤ (ε / 4) * (X : ℝ) * (mOf X : ℝ) := by
          have hnn : (0 : ℝ) ≤ (ε / 4) * (X : ℝ) := by positivity
          nlinarith
  linarith

/-! ### Section 6B: Good forms and N(X) lower bound -/

def IsGoodForm {d X : ℕ} (f : SmallForm d X) : Prop :=
  Odd f.1.1.a.natAbs ∧ Nat.Coprime f.1.1.a.natAbs f.1.1.b.natAbs

noncomputable def goodCount (d X : ℕ) : ℕ :=
  Nat.card {f : SmallForm d X // IsGoodForm f}

noncomputable def collidingCount (d X : ℕ) : ℕ :=
  Nat.card {p : {f : SmallForm d X // IsGoodForm f} × {f : SmallForm d X // IsGoodForm f} //
    p.1 ≠ p.2 ∧ SameClass (formIdeal p.1.1.1 ^ 4) (formIdeal p.2.1.1 ^ 4)}

theorem sameClass_equivalence (d X : ℕ) :
    Equivalence (fun f g : SmallForm d X => SameClass (formIdeal f.1 ^ 4) (formIdeal g.1 ^ 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f
    exact ⟨1, by simp⟩
  · intro f g ⟨u, hu⟩
    refine ⟨u⁻¹, ?_⟩
    rw [hu, smul_smul, Units.inv_mul, one_smul]
  · intro f g h ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u * v, ?_⟩
    rw [hu, hv, Units.val_mul, smul_smul]

theorem goodCount_le_fourthPowerCount_add_colliding (d X : ℕ) :
    goodCount d X ≤ fourthPowerCount d X + collidingCount d X := by
  classical
  let r : SmallForm d X → SmallForm d X → Prop :=
    fun f g => SameClass (formIdeal f.1 ^ 4) (formIdeal g.1 ^ 4)
  have heq_r : Equivalence r := sameClass_equivalence d X
  let G := {f : SmallForm d X // IsGoodForm f}
  letI : Finite G := Subtype.finite
  letI : Fintype G := Fintype.ofFinite G
  letI : Finite (Quot r) := Finite.of_surjective (Quot.mk r) Quot.exists_rep
  letI : Fintype (Quot r) := Fintype.ofFinite (Quot r)
  let C := {p : G × G // p.1 ≠ p.2 ∧ r p.1.1 p.2.1}
  letI : Finite C := Subtype.finite
  letI : Fintype C := Fintype.ofFinite C
  unfold goodCount fourthPowerCount collidingCount
  change Nat.card G ≤ Nat.card (Quot r) + Nat.card C
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  set Bad : Finset G := Finset.univ.filter (fun f : G => ∃ g : G, g ≠ f ∧ r f.1 g.1)
  set Uniq : Finset G := Finset.univ.filter (fun f : G => ¬ ∃ g : G, g ≠ f ∧ r f.1 g.1)
  have hsplit : Fintype.card G = Uniq.card + Bad.card := by
    rw [← Finset.card_univ]
    have h : Bad.card + Uniq.card = (Finset.univ : Finset G).card :=
      Finset.card_filter_add_card_filter_not (fun f : G => ∃ g : G, g ≠ f ∧ r f.1 g.1)
    omega
  have hUniq : Uniq.card ≤ Fintype.card (Quot r) := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun f : G => Quot.mk r f.1) (fun _ _ => Finset.mem_univ _) ?_
    intro f1 hf1 f2 hf2 hq
    rw [Finset.mem_coe, Finset.mem_filter] at hf1
    have hr12 : r f1.1 f2.1 := heq_r.eqvGen_iff.1 (Quot.eq.1 hq)
    by_contra hne
    exact hf1.2 ⟨f2, Ne.symm hne, hr12⟩
  have hBad : Bad.card ≤ Fintype.card C := by
    rw [← Fintype.card_coe Bad]
    refine Fintype.card_le_of_injective
      (fun f : Bad =>
        have hf : ∃ g : G, g ≠ f.1 ∧ r f.1.1 g.1 := (Finset.mem_filter.1 f.2).2
        (⟨(f.1, Classical.choose hf), (Classical.choose_spec hf).1.symm, (Classical.choose_spec hf).2⟩ : C))
      ?_
    intro f1 f2 heq
    apply Subtype.ext
    have h1 := congrArg (fun c : C => c.1.1) heq
    exact h1
  omega

theorem sum_goodCount_ge {X : ℕ} (hX : 2 ≤ X) (hm : 3000 ≤ mOf X) :
    (X : ℝ) * (mOf X : ℝ) / 160 ≤
      ∑ d ∈ Finset.Icc (X / 2) X, (goodCount d X : ℝ) := by
  classical
  set m := mOf X
  set T : Finset (Σ a : ℕ, Σ _b : ℕ, ℕ) :=
    ((Finset.Icc 3 m).filter Odd).sigma (fun a =>
      ((Finset.Ico 1 a).filter (fun b => Nat.Coprime a b)).sigma (fun _ =>
        Finset.Icc (X / (8 * a) + a) (X / (4 * a))))
  letI : ∀ d : ℕ, Fintype {f : SmallForm d X // IsGoodForm f} :=
    fun d => Fintype.ofFinite _
  let AllGood := Σ d : Finset.Icc (X / 2) X, {f : SmallForm d.1 X // IsGoodForm f}
  have hsum_eq : (∑ d ∈ Finset.Icc (X / 2) X, (goodCount d X : ℝ)) = (Fintype.card AllGood : ℝ) := by
    rw [Fintype.card_sigma, Nat.cast_sum, ← Finset.sum_coe_sort (Finset.Icc (X / 2) X)]
    apply Finset.sum_congr rfl
    intro d _
    unfold goodCount
    rw [Nat.card_eq_fintype_card]
  rw [hsum_eq]
  have hT_le : T.card ≤ Fintype.card AllGood := by
    rw [← Fintype.card_coe T]
    refine Fintype.card_le_of_injective
      (fun t : T =>
        let a := t.1.1
        let b := t.1.2.1
        let c := t.1.2.2
        have ht := t.2
        have ha_mem : a ∈ (Finset.Icc 3 m).filter Odd := (Finset.mem_sigma.1 ht).1
        have ha3 : 3 ≤ a := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha_mem).1).1
        have ham : a ≤ m := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha_mem).1).2
        have hodd : Odd a := (Finset.mem_filter.1 ha_mem).2
        have hbc_mem := (Finset.mem_sigma.1 ht).2
        have hb_mem : b ∈ (Finset.Ico 1 a).filter (fun b => Nat.Coprime a b) := (Finset.mem_sigma.1 hbc_mem).1
        have hb1 : 1 ≤ b := (Finset.mem_Ico.1 (Finset.mem_filter.1 hb_mem).1).1
        have hba : b < a := (Finset.mem_Ico.1 (Finset.mem_filter.1 hb_mem).1).2
        have hcop : Nat.Coprime a b := (Finset.mem_filter.1 hb_mem).2
        have hc_mem : c ∈ Finset.Icc (X / (8 * a) + a) (X / (4 * a)) := (Finset.mem_sigma.1 hbc_mem).2
        have hc_lo : X / (8 * a) + a ≤ c := (Finset.mem_Icc.1 hc_mem).1
        have hc_hi : c ≤ X / (4 * a) := (Finset.mem_Icc.1 hc_mem).2
        let d := 4 * a * c - b ^ 2
        have hac : a ≤ c := le_trans (Nat.le_add_left a _) hc_lo
        have hb2_lt : b ^ 2 < 4 * a * c := by
          have hb2 : b ^ 2 < a ^ 2 := by nlinarith
          have ha2 : a ^ 2 ≤ a * c := by rw [sq]; exact Nat.mul_le_mul_left a hac
          have h4 : 4 * a * c = 4 * (a * c) := Nat.mul_assoc 4 a c
          omega
        have hd_le : d ≤ X := by
          have h4ac : 4 * a * c ≤ 4 * a * (X / (4 * a)) := Nat.mul_le_mul_left (4 * a) hc_hi
          have hdiv : 4 * a * (X / (4 * a)) ≤ X := Nat.mul_div_le X (4 * a)
          omega
        have hd_ge : X / 2 ≤ d := by
          have hrem : X < 8 * a * (X / (8 * a)) + 8 * a := by
            have h1 := Nat.div_add_mod X (8 * a)
            have h2 := Nat.mod_lt X (show 0 < 8 * a by omega)
            omega
          have h4ac : 4 * a * (X / (8 * a)) + 4 * a * a ≤ 4 * a * c := by
            have := Nat.mul_le_mul_left (4 * a) hc_lo
            linarith
          have hd_add : d + b ^ 2 = 4 * a * c := Nat.sub_add_cancel hb2_lt.le
          have hb2_le : b ^ 2 ≤ a * a := by nlinarith
          have h2d : X < 2 * d := by nlinarith
          omega
        let rf : ReducedForm d := ⟨⟨(a : ℤ), (b : ℤ), (c : ℤ)⟩, by
          dsimp only
          refine ⟨by exact_mod_cast (show 0 < a by omega),
            by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hba.le,
            by exact_mod_cast hac,
            fun _ => by positivity, ?_, ?_⟩
          · have hdZ : (d : ℤ) = 4 * (a : ℤ) * (c : ℤ) - (b : ℤ) ^ 2 := by
              dsimp only [d]
              rw [Nat.cast_sub hb2_lt.le]
              push_cast
              ring
            linarith
          · have h1 : a.gcd (b.gcd c) ∣ a.gcd b :=
              Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
            rw [hcop.gcd_eq_one] at h1
            simpa using Nat.eq_one_of_dvd_one h1⟩
        let sf : SmallForm d X := ⟨rf, by
          show (a : ℤ).natAbs ^ 4 < X
          rw [Int.natAbs_natCast]
          exact (mOf_le_iff (by omega) a).2 ham⟩
        (⟨⟨d, Finset.mem_Icc.2 ⟨hd_ge, hd_le⟩⟩, ⟨sf, ⟨by simpa [sf, rf], by simpa [sf, rf]⟩⟩⟩ : AllGood))
      ?_
    intro t1 t2 heq
    apply Subtype.ext
    have h1 := congrArg (fun p : AllGood => p.2.1.1.1.a.natAbs) heq
    have h2 := congrArg (fun p : AllGood => p.2.1.1.1.b.natAbs) heq
    have h3 := congrArg (fun p : AllGood => p.2.1.1.1.c.natAbs) heq
    dsimp only at h1 h2 h3
    simp only [Int.natAbs_natCast] at h1 h2 h3
    rcases t1 with ⟨⟨a1, b1, c1⟩, ht1⟩
    rcases t2 with ⟨⟨a2, b2, c2⟩, ht2⟩
    dsimp only at h1 h2 h3
    subst h1; subst h2; subst h3
    rfl
  have hT_ge : (X : ℝ) * (m : ℝ) / 160 ≤ (T.card : ℝ) := by
    have hT_sum : (T.card : ℝ) =
        ∑ a ∈ (Finset.Icc 3 m).filter Odd,
          (((Finset.Ico 1 a).filter (fun b => Nat.Coprime a b)).card : ℝ) *
          (((Finset.Icc (X / (8 * a) + a) (X / (4 * a))).card : ℕ) : ℝ) := by
      simp only [T, Finset.card_sigma, Nat.cast_sum, Finset.sum_const, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_mul]
    rw [hT_sum]
    have hc_ge : ∀ a ∈ (Finset.Icc 3 m).filter Odd,
        (X : ℝ) / (16 * (m : ℝ)) ≤
          ((Finset.Icc (X / (8 * a) + a) (X / (4 * a))).card : ℝ) := by
      intro a ha
      have ha3 : 3 ≤ a := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).1
      have ham : a ≤ m := (Finset.mem_Icc.1 (Finset.mem_filter.1 ha).1).2
      have hm4 : m ^ 4 < X := mOf_pow_lt (by omega)
      have h16a2 : 16 * a ^ 2 < X := by
        have h1 : 16 * a ^ 2 ≤ 16 * m ^ 2 := by nlinarith
        have hm2 : 16 ≤ m ^ 2 := by nlinarith
        have h2 : 16 * m ^ 2 ≤ m ^ 4 := by
          calc 16 * m ^ 2 ≤ m ^ 2 * m ^ 2 := Nat.mul_le_mul_right _ hm2
            _ = m ^ 4 := by ring
        omega
      have h4a_gt : (X : ℝ) / (4 * (a : ℝ)) - 1 < ((X / (4 * a) : ℕ) : ℝ) := by
        have hrem : X < 4 * a * (X / (4 * a)) + 4 * a := by
          have h1 := Nat.div_add_mod X (4 * a)
          have h2 := Nat.mod_lt X (show 0 < 4 * a by omega)
          omega
        have hremR : (X : ℝ) < 4 * (a : ℝ) * ((X / (4 * a) : ℕ) : ℝ) + 4 * (a : ℝ) := by
          exact_mod_cast hrem
        have ha_pos : (0 : ℝ) < 4 * (a : ℝ) := by positivity
        rw [sub_lt_iff_lt_add, div_lt_iff₀ ha_pos]
        linarith
      have h8a_le : ((X / (8 * a) : ℕ) : ℝ) ≤ (X : ℝ) / (8 * (a : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        exact_mod_cast Nat.div_mul_le_self X (8 * a)
      have ha_le_div : (a : ℝ) ≤ (X : ℝ) / (16 * (a : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have : 16 * (a : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast h16a2.le
        nlinarith
      have hsub_pos : (X / (8 * a) + a : ℕ) ≤ X / (4 * a) + 1 := by
        have hR : ((X / (8 * a) + a : ℕ) : ℝ) < ((X / (4 * a) + 1 : ℕ) : ℝ) := by
          push_cast
          have hpos : (0 : ℝ) < (X : ℝ) / (16 * (a : ℝ)) := by positivity
          have : (X : ℝ) / (4 * (a : ℝ)) - (X : ℝ) / (8 * (a : ℝ)) = 2 * ((X : ℝ) / (16 * (a : ℝ))) := by ring
          linarith
        exact_mod_cast hR.le
      rw [Nat.card_Icc, Nat.cast_sub hsub_pos]
      push_cast
      have hdiv_mono : (X : ℝ) / (16 * (m : ℝ)) ≤ (X : ℝ) / (16 * (a : ℝ)) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have : (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast ham
        linarith
      have hmid : (X : ℝ) / (4 * (a : ℝ)) - (X : ℝ) / (8 * (a : ℝ)) = 2 * ((X : ℝ) / (16 * (a : ℝ))) := by ring
      linarith
    calc (X : ℝ) * (m : ℝ) / 160
        = ((X : ℝ) / (16 * (m : ℝ))) * ((m : ℝ) ^ 2 / 10) := by
            have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
            field_simp [hm0]
            ring
      _ ≤ ((X : ℝ) / (16 * (m : ℝ))) *
            ∑ a ∈ (Finset.Icc 3 m).filter Odd,
              (((Finset.Ico 1 a).filter (fun b => Nat.Coprime a b)).card : ℝ) :=
            mul_le_mul_of_nonneg_left (sum_odd_totient_ge m hm) (by positivity)
      _ = ∑ a ∈ (Finset.Icc 3 m).filter Odd,
            (((Finset.Ico 1 a).filter (fun b => Nat.Coprime a b)).card : ℝ) *
            ((X : ℝ) / (16 * (m : ℝ))) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro _ _; ring
      _ ≤ ∑ a ∈ (Finset.Icc 3 m).filter Odd,
            (((Finset.Ico 1 a).filter (fun b => Nat.Coprime a b)).card : ℝ) *
            (((Finset.Icc (X / (8 * a) + a) (X / (4 * a))).card : ℕ) : ℝ) := by
            apply Finset.sum_le_sum
            intro a ha
            exact mul_le_mul_of_nonneg_left (hc_ge a ha) (Nat.cast_nonneg _)
  exact hT_ge.trans (by exact_mod_cast hT_le)

/-! ### Section 6C: Upper bound on E(X) -/

theorem sum_gcd_le (N M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Finset.Icc 1 N, Nat.gcd n M ≤ N * M.divisors.card := by
  have hmaps : ∀ n ∈ Finset.Icc 1 N, Nat.gcd n M ∈ M.divisors := by
    intro n _
    exact Nat.mem_divisors.2 ⟨Nat.gcd_dvd_right n M, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ g ∈ M.divisors, ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.gcd n M = g), Nat.gcd n M
      = ∑ g ∈ M.divisors, ((Finset.Icc 1 N).filter (fun n => Nat.gcd n M = g)).card * g := by
        apply Finset.sum_congr rfl
        intro g _
        have hcon : ∀ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.gcd n M = g), Nat.gcd n M = g :=
          fun _ hn => (Finset.mem_filter.1 hn).2
        rw [Finset.sum_congr rfl hcon, Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ g ∈ M.divisors, (N / g) * g := by
        apply Finset.sum_le_sum
        intro g hg
        have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
        apply Nat.mul_le_mul_right g
        have hcard1 : (Finset.Icc 1 (N / g)).card = N / g := by simp
        rw [← hcard1]
        refine Finset.card_le_card_of_injOn (fun n => n / g) ?_ ?_
        · intro n hn
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
          rw [Finset.mem_coe, Finset.mem_Icc]
          have hgn : g ∣ n := hn.2 ▸ Nat.gcd_dvd_left n M
          exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hgn) hg_pos, Nat.div_le_div_right hn.1.2⟩
        · intro n1 hn1 n2 hn2 heq
          dsimp only at heq
          rw [Finset.mem_coe, Finset.mem_filter] at hn1 hn2
          have h1 : g ∣ n1 := hn1.2 ▸ Nat.gcd_dvd_left n1 M
          have h2 : g ∣ n2 := hn2.2 ▸ Nat.gcd_dvd_left n2 M
          rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    _ ≤ ∑ _g ∈ M.divisors, N := by
        apply Finset.sum_le_sum
        intro g _
        exact Nat.div_mul_le_self N g
    _ = N * M.divisors.card := by simp [mul_comm]

theorem coprime_a_d_of_coprime_a_b {d : ℕ} (f : ReducedForm d)
    (hcop : Nat.Coprime f.1.a.natAbs f.1.b.natAbs) : Nat.Coprime f.1.a.natAbs d := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hg
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpa : p ∣ f.1.a.natAbs := dvd_trans hpg (Nat.gcd_dvd_left _ _)
  have hpd : p ∣ d := dvd_trans hpg (Nat.gcd_dvd_right _ _)
  have hdisc := f.2.2.2.2.2.1
  have hpaZ : (p : ℤ) ∣ f.1.a := Int.dvd_natAbs.1 (by exact_mod_cast hpa)
  have hpdZ : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast hpd
  have hpb2Z : (p : ℤ) ∣ f.1.b ^ 2 := by
    have : f.1.b ^ 2 = 4 * f.1.a * f.1.c - (d : ℤ) := by linarith
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpaZ 4) _) hpdZ
  have hpb2 : p ∣ f.1.b.natAbs ^ 2 := by
    have : (p : ℤ) ∣ ((f.1.b.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_pow, Int.natAbs_sq]; exact hpb2Z
    exact_mod_cast this
  have hpb : p ∣ f.1.b.natAbs := hp.dvd_of_dvd_pow hpb2
  have : p ∣ f.1.a.natAbs.gcd f.1.b.natAbs := Nat.dvd_gcd hpa hpb
  rw [hcop.gcd_eq_one] at this
  exact hp.not_dvd_one this

def collidingBase (X m : ℕ) : Finset (Σ _u : ℕ, Σ _n : ℕ, ℕ) :=
  (Finset.Icc 1 (m ^ 2)).sigma (fun u =>
    (Finset.Icc 1 (3 * u ^ 2 / m ^ 2)).sigma (fun n =>
      (Finset.Icc 0 (2 * u ^ 2)).filter (fun s =>
        2 * u ^ 2 * s ≤ X * n ^ 2 ∧ n ^ 2 ∣ s * (4 * u ^ 2 - s))))

theorem collidingBase_card_le {X : ℕ} (hX : 2 ≤ X) (hm : 2 ≤ mOf X) :
    (collidingBase X (mOf X)).card ≤
      27 * (mOf X) ^ 4 * (Finset.sup (Finset.Icc 1 (4 * (mOf X) ^ 4)) (fun k => k.divisors.card)) ^ 2 := by
  classical
  set m := mOf X
  set Dmax : ℕ := Finset.sup (Finset.Icc 1 (4 * m ^ 4)) (fun k => k.divisors.card)
  have hD_le : ∀ k : ℕ, 1 ≤ k → k ≤ 4 * m ^ 4 → k.divisors.card ≤ Dmax := by
    intro k hk1 hk2
    exact Finset.le_sup (f := fun j => j.divisors.card) (Finset.mem_Icc.2 ⟨hk1, hk2⟩)
  have hm24 : m ^ 2 ≤ m ^ 4 := by
    calc m ^ 2 = m ^ 2 * 1 := (mul_one _).symm
      _ ≤ m ^ 2 * m ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = m ^ 4 := by ring
  have hX_le : X ≤ 16 * m ^ 4 := by
    have h1 : X ≤ (m + 1) ^ 4 := le_mOf_succ_pow (by omega)
    have h2 : m + 1 ≤ 2 * m := by omega
    have h3 : (m + 1) ^ 4 ≤ (2 * m) ^ 4 := Nat.pow_le_pow_left h2 4
    linarith [show (2 * m) ^ 4 = 16 * m ^ 4 by ring]
  simp only [collidingBase, Finset.card_sigma]
  calc ∑ u ∈ Finset.Icc 1 (m ^ 2), ∑ n ∈ Finset.Icc 1 (3 * u ^ 2 / m ^ 2),
        ((Finset.Icc 0 (2 * u ^ 2)).filter
          (fun s => 2 * u ^ 2 * s ≤ X * n ^ 2 ∧ n ^ 2 ∣ s * (4 * u ^ 2 - s))).card
      ≤ ∑ u ∈ Finset.Icc 1 (m ^ 2), 27 * m ^ 2 * Dmax ^ 2 := by
        apply Finset.sum_le_sum
        intro u hu
        have ⟨hu1, hum2⟩ := Finset.mem_Icc.1 hu
        have hu2_le : u ^ 2 ≤ m ^ 4 := by
          calc u ^ 2 ≤ (m ^ 2) ^ 2 := Nat.pow_le_pow_left hum2 2
            _ = m ^ 4 := by ring
        have h3u_le : 3 * u ^ 2 / m ^ 2 ≤ 3 * m ^ 2 := by
          have h1 : 3 * u ^ 2 / m ^ 2 ≤ 3 * m ^ 4 / m ^ 2 :=
            Nat.div_le_div_right (Nat.mul_le_mul_left 3 hu2_le)
          have h2 : 3 * m ^ 4 / m ^ 2 = 3 * m ^ 2 := by
            have : 3 * m ^ 4 = (3 * m ^ 2) * m ^ 2 := by ring
            rw [this, Nat.mul_div_cancel _ (pow_pos (by omega : 0 < m) 2)]
          omega
        have hinner_n : ∀ n ∈ Finset.Icc 1 (3 * u ^ 2 / m ^ 2),
            ((Finset.Icc 0 (2 * u ^ 2)).filter
              (fun s => 2 * u ^ 2 * s ≤ X * n ^ 2 ∧ n ^ 2 ∣ s * (4 * u ^ 2 - s))).card ≤
            (X / (2 * u ^ 2) + 1) * Dmax * Nat.gcd n (4 * u ^ 2) := by
          intro n hn
          have ⟨hn1, hnhi⟩ := Finset.mem_Icc.1 hn
          have hn2_pos : 0 < n ^ 2 := pow_pos (by omega : 0 < n) 2
          haveI : NeZero (n ^ 2) := ⟨hn2_pos.ne'⟩
          set R := Finset.univ.filter (fun r : ZMod (n ^ 2) =>
            r * (((4 * u ^ 2 : ℕ) : ZMod (n ^ 2)) - r) = 0)
          have hinj : ((Finset.Icc 0 (2 * u ^ 2)).filter
              (fun s => 2 * u ^ 2 * s ≤ X * n ^ 2 ∧ n ^ 2 ∣ s * (4 * u ^ 2 - s))).card ≤
              (Finset.Icc 0 (X / (2 * u ^ 2)) ×ˢ R).card := by
            refine Finset.card_le_card_of_injOn (fun s => (s / n ^ 2, (s : ZMod (n ^ 2)))) ?_ ?_
            · intro s hs
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hs
              rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc, Finset.mem_filter]
              refine ⟨⟨Nat.zero_le _, ?_⟩, Finset.mem_univ _, ?_⟩
              · rw [Nat.le_div_iff_mul_le (Nat.mul_pos (by norm_num) (pow_pos hu1 2))]
                have h1 : (s / n ^ 2) * (2 * u ^ 2) * n ^ 2 ≤ X * n ^ 2 := by
                  calc (s / n ^ 2) * (2 * u ^ 2) * n ^ 2
                      = 2 * u ^ 2 * (n ^ 2 * (s / n ^ 2)) := by ring
                    _ ≤ 2 * u ^ 2 * s := Nat.mul_le_mul_left _ (Nat.mul_div_le s (n ^ 2))
                    _ ≤ X * n ^ 2 := hs.2.1
                exact Nat.le_of_mul_le_mul_right h1 hn2_pos
              · have hsub : s ≤ 4 * u ^ 2 := by omega
                have hz : ((s * (4 * u ^ 2 - s) : ℕ) : ZMod (n ^ 2)) = 0 :=
                  (ZMod.natCast_eq_zero_iff _ _).2 hs.2.2
                rw [Nat.cast_mul, Nat.cast_sub hsub] at hz
                exact hz
            · intro s1 _ s2 _ heq
              dsimp only at heq
              simp only [Prod.mk.injEq] at heq
              have hmod : s1 % n ^ 2 = s2 % n ^ 2 := by
                have h1 := congrArg ZMod.val heq.2
                rwa [ZMod.val_natCast, ZMod.val_natCast] at h1
              rw [← Nat.div_add_mod s1 (n ^ 2), ← Nat.div_add_mod s2 (n ^ 2), heq.1, hmod]
          have hR_le : R.card ≤ n.divisors.card * Nat.gcd n (4 * u ^ 2) :=
            card_quad_cong_le n (4 * u ^ 2) hn1 (Nat.mul_pos (by norm_num) (pow_pos hu1 2))
          have hn_le_4m4 : n ≤ 4 * m ^ 4 := by omega
          have hdn : n.divisors.card ≤ Dmax := hD_le n hn1 hn_le_4m4
          calc ((Finset.Icc 0 (2 * u ^ 2)).filter _).card
              ≤ (Finset.Icc 0 (X / (2 * u ^ 2)) ×ˢ R).card := hinj
            _ = (X / (2 * u ^ 2) + 1) * R.card := by simp [Finset.card_product]
            _ ≤ (X / (2 * u ^ 2) + 1) * (n.divisors.card * Nat.gcd n (4 * u ^ 2)) :=
                Nat.mul_le_mul_left _ hR_le
            _ ≤ (X / (2 * u ^ 2) + 1) * (Dmax * Nat.gcd n (4 * u ^ 2)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hdn)
            _ = (X / (2 * u ^ 2) + 1) * Dmax * Nat.gcd n (4 * u ^ 2) := by ring
        calc ∑ n ∈ Finset.Icc 1 (3 * u ^ 2 / m ^ 2),
              ((Finset.Icc 0 (2 * u ^ 2)).filter
                (fun s => 2 * u ^ 2 * s ≤ X * n ^ 2 ∧ n ^ 2 ∣ s * (4 * u ^ 2 - s))).card
            ≤ ∑ n ∈ Finset.Icc 1 (3 * u ^ 2 / m ^ 2),
                (X / (2 * u ^ 2) + 1) * Dmax * Nat.gcd n (4 * u ^ 2) :=
              Finset.sum_le_sum hinner_n
          _ = (X / (2 * u ^ 2) + 1) * Dmax *
                ∑ n ∈ Finset.Icc 1 (3 * u ^ 2 / m ^ 2), Nat.gcd n (4 * u ^ 2) := by
              rw [← Finset.mul_sum]
          _ ≤ (X / (2 * u ^ 2) + 1) * Dmax *
                ((3 * u ^ 2 / m ^ 2) * (4 * u ^ 2).divisors.card) :=
              Nat.mul_le_mul_left _ (sum_gcd_le _ _ (Nat.mul_pos (by norm_num) (pow_pos hu1 2)))
          _ ≤ (X / (2 * u ^ 2) + 1) * Dmax * ((3 * u ^ 2 / m ^ 2) * Dmax) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                (hD_le (4 * u ^ 2) (Nat.mul_pos (by norm_num) (pow_pos hu1 2)) (Nat.mul_le_mul_left 4 hu2_le)))
          _ = ((X / (2 * u ^ 2) + 1) * (3 * u ^ 2 / m ^ 2)) * Dmax ^ 2 := by ring
          _ ≤ (27 * m ^ 2) * Dmax ^ 2 := by
              apply Nat.mul_le_mul_right
              have hprod1 : (X / (2 * u ^ 2)) * (3 * u ^ 2 / m ^ 2) ≤ 24 * m ^ 2 := by
                have hpos : 0 < 2 * u ^ 2 * m ^ 2 :=
                  Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hu1 2)) (pow_pos (by omega : 0 < m) 2)
                apply Nat.le_of_mul_le_mul_left _ hpos
                calc 2 * u ^ 2 * m ^ 2 * ((X / (2 * u ^ 2)) * (3 * u ^ 2 / m ^ 2))
                    = (2 * u ^ 2 * (X / (2 * u ^ 2))) * (m ^ 2 * (3 * u ^ 2 / m ^ 2)) := by ring
                  _ ≤ X * (3 * u ^ 2) :=
                      Nat.mul_le_mul (Nat.mul_div_le X (2 * u ^ 2)) (Nat.mul_div_le (3 * u ^ 2) (m ^ 2))
                  _ ≤ (16 * m ^ 4) * (3 * u ^ 2) := Nat.mul_le_mul_right _ hX_le
                  _ = 2 * u ^ 2 * m ^ 2 * (24 * m ^ 2) := by ring
              calc (X / (2 * u ^ 2) + 1) * (3 * u ^ 2 / m ^ 2)
                  = (X / (2 * u ^ 2)) * (3 * u ^ 2 / m ^ 2) + (3 * u ^ 2 / m ^ 2) := by ring
                _ ≤ 24 * m ^ 2 + 3 * m ^ 2 := Nat.add_le_add hprod1 h3u_le
                _ = 27 * m ^ 2 := by ring
    _ = m ^ 2 * (27 * m ^ 2 * Dmax ^ 2) := by simp
    _ = 27 * m ^ 4 * Dmax ^ 2 := by ring

abbrev CollType (X : ℕ) :=
  Σ d : Finset.Icc (X / 2) X,
    {p : {f : SmallForm d.1 X // IsGoodForm f} × {f : SmallForm d.1 X // IsGoodForm f} //
      p.1 ≠ p.2 ∧ SameClass (formIdeal p.1.1.1 ^ 4) (formIdeal p.2.1.1 ^ 4)}

theorem collType_exists_rep {X : ℕ} (e : CollType X) :
    ∃ (x : ℤ) (n : ℕ), 1 ≤ n ∧
      x ^ 2 + (e.1.1 : ℤ) * (n : ℤ) ^ 2 =
        4 * e.2.1.1.1.1.1.a ^ 4 * e.2.1.2.1.1.1.a ^ 4 := by
  rcases e with ⟨⟨d, _⟩, ⟨⟨f, g⟩, hne, hsim⟩⟩
  have hne_rf : f.1.1 ≠ g.1.1 := by
    intro h
    apply hne
    apply Subtype.ext
    apply Subtype.ext
    exact h
  have hcopf : IsCoprime f.1.1.1.a f.1.1.1.b := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact f.2.2
  have hcopg : IsCoprime g.1.1.1.a g.1.1.1.b := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact g.2.2
  rcases sameClass_pow_four_imp_eq_or_rep f.1.1 g.1.1 hcopf hcopg hsim with heq | hrep
  · exact absurd heq hne_rf
  · exact hrep

noncomputable def collidingMap {X : ℕ} (e : CollType X) : Σ _u : ℕ, Σ _n : ℕ, ℕ :=
  let a1 := e.2.1.1.1.1.1.a.natAbs
  let a2 := e.2.1.2.1.1.1.a.natAbs
  let u := a1 * a2
  let x := Classical.choose (collType_exists_rep e)
  let n := Classical.choose (Classical.choose_spec (collType_exists_rep e))
  ⟨u, ⟨n, 2 * u ^ 2 - x.natAbs⟩⟩

theorem coll_arith_nat (y d n u : ℕ) (h : y ^ 2 + d * n ^ 2 = 4 * u ^ 4) :
    y ≤ 2 * u ^ 2 ∧ (2 * u ^ 2 - y) * (4 * u ^ 2 - (2 * u ^ 2 - y)) = d * n ^ 2 := by
  have hy2 : y ^ 2 ≤ (2 * u ^ 2) ^ 2 := by
    calc y ^ 2 ≤ y ^ 2 + d * n ^ 2 := Nat.le_add_right _ _
      _ = 4 * u ^ 4 := h
      _ = (2 * u ^ 2) ^ 2 := by ring
  have hy : y ≤ 2 * u ^ 2 := (Nat.pow_le_pow_iff_left two_ne_zero).1 hy2
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hy
  have hs : 2 * u ^ 2 - y = t := by omega
  have h4 : 4 * u ^ 2 - t = y + t + y := by omega
  refine ⟨hy, ?_⟩
  rw [hs, h4]
  have h' : y ^ 2 + d * n ^ 2 = (y + t) ^ 2 := by rw [h, ← ht]; ring
  nlinarith [h']

theorem coll_arith (x A B : ℤ) (d n : ℕ) (hn : 1 ≤ n)
    (h : x ^ 2 + (d : ℤ) * (n : ℤ) ^ 2 = 4 * A ^ 4 * B ^ 4) :
    1 ≤ n ∧ x.natAbs ≤ 2 * (A.natAbs * B.natAbs) ^ 2 ∧
      x.natAbs ^ 2 + d * n ^ 2 = 4 * (A.natAbs * B.natAbs) ^ 4 ∧
      (2 * (A.natAbs * B.natAbs) ^ 2 - x.natAbs) *
        (4 * (A.natAbs * B.natAbs) ^ 2 - (2 * (A.natAbs * B.natAbs) ^ 2 - x.natAbs)) =
          d * n ^ 2 := by
  have hx : ((x.natAbs : ℕ) : ℤ) ^ 2 = x ^ 2 := Int.natAbs_sq x
  have hA : ((A.natAbs : ℕ) : ℤ) ^ 2 = A ^ 2 := Int.natAbs_sq A
  have hB : ((B.natAbs : ℕ) : ℤ) ^ 2 = B ^ 2 := Int.natAbs_sq B
  have hZ : ((x.natAbs : ℕ) : ℤ) ^ 2 + (d : ℤ) * (n : ℤ) ^ 2 =
      4 * (((A.natAbs : ℕ) : ℤ) * ((B.natAbs : ℕ) : ℤ)) ^ 4 := by
    linear_combination hx + h - 4 * ((((A.natAbs : ℕ) : ℤ) ^ 2 + A ^ 2) *
      ((B.natAbs : ℕ) : ℤ) ^ 4 * hA + A ^ 4 * (((B.natAbs : ℕ) : ℤ) ^ 2 + B ^ 2) * hB)
  have hN : x.natAbs ^ 2 + d * n ^ 2 = 4 * (A.natAbs * B.natAbs) ^ 4 := by
    have h' : ((x.natAbs ^ 2 + d * n ^ 2 : ℕ) : ℤ) =
        ((4 * (A.natAbs * B.natAbs) ^ 4 : ℕ) : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact hZ
    exact Nat.cast_injective h'
  obtain ⟨hy, hs⟩ := coll_arith_nat x.natAbs d n (A.natAbs * B.natAbs) hN
  exact ⟨hn, hy, hN, hs⟩

theorem collidingMap_spec {X : ℕ} (e : CollType X) :
    ∃ (x : ℤ) (n : ℕ), collidingMap e =
      ⟨e.2.1.1.1.1.1.a.natAbs * e.2.1.2.1.1.1.a.natAbs,
        ⟨n, 2 * (e.2.1.1.1.1.1.a.natAbs * e.2.1.2.1.1.1.a.natAbs) ^ 2 - x.natAbs⟩⟩ ∧
      1 ≤ n ∧ x ^ 2 + (e.1.1 : ℤ) * (n : ℤ) ^ 2 =
        4 * e.2.1.1.1.1.1.a ^ 4 * e.2.1.2.1.1.1.a ^ 4 :=
  ⟨Classical.choose (collType_exists_rep e),
    Classical.choose (Classical.choose_spec (collType_exists_rep e)), rfl,
    Classical.choose_spec (Classical.choose_spec (collType_exists_rep e))⟩

theorem collidingMap_fst {X : ℕ} (e : CollType X) :
    (collidingMap e).1 = e.2.1.1.1.1.1.a.natAbs * e.2.1.2.1.1.1.a.natAbs := by
  obtain ⟨x, n, hmap, -, -⟩ := collidingMap_spec e
  simp only [hmap]

theorem collidingMap_props {X : ℕ} (e : CollType X) :
    let u := e.2.1.1.1.1.1.a.natAbs * e.2.1.2.1.1.1.a.natAbs
    let x := Classical.choose (collType_exists_rep e)
    let n := Classical.choose (Classical.choose_spec (collType_exists_rep e))
    let s := 2 * u ^ 2 - x.natAbs
    1 ≤ n ∧ x.natAbs ≤ 2 * u ^ 2 ∧
      x.natAbs ^ 2 + e.1.1 * n ^ 2 = 4 * u ^ 4 ∧
      s * (4 * u ^ 2 - s) = e.1.1 * n ^ 2 := by
  have hspec := Classical.choose_spec (Classical.choose_spec (collType_exists_rep e))
  exact coll_arith (Classical.choose (collType_exists_rep e)) e.2.1.1.1.1.1.a e.2.1.2.1.1.1.a
    e.1.1 _ hspec.1 hspec.2

theorem base_arith (X m d u n y : ℕ) (hm : 2 ≤ m) (hm4 : m ^ 4 < X) (hd_lo : X / 2 ≤ d)
    (hd_hi : d ≤ X) (hu1 : 1 ≤ u) (hum2 : u ≤ m ^ 2) (hn1 : 1 ≤ n) (hy_le : y ≤ 2 * u ^ 2)
    (hrepN : y ^ 2 + d * n ^ 2 = 4 * u ^ 4)
    (hs_prod : (2 * u ^ 2 - y) * (4 * u ^ 2 - (2 * u ^ 2 - y)) = d * n ^ 2) :
    (⟨u, ⟨n, 2 * u ^ 2 - y⟩⟩ : Σ _u : ℕ, Σ _n : ℕ, ℕ) ∈ collidingBase X m := by
  have hm4_le_2d : m ^ 4 ≤ 2 * d := by omega
  have hn_hi : n ≤ 3 * u ^ 2 / m ^ 2 := by
    rw [Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < m) 2)]
    have h1 : m ^ 4 * n ^ 2 ≤ 2 * (d * n ^ 2) := by
      calc m ^ 4 * n ^ 2 ≤ (2 * d) * n ^ 2 := Nat.mul_le_mul_right _ hm4_le_2d
        _ = 2 * (d * n ^ 2) := by ring
    have h2 : d * n ^ 2 ≤ 4 * u ^ 4 := by rw [← hrepN]; exact Nat.le_add_left _ _
    have hu4 : 0 < u ^ 4 := pow_pos hu1 4
    have hsq : (n * m ^ 2) ^ 2 < (3 * u ^ 2) ^ 2 := by
      calc (n * m ^ 2) ^ 2 = m ^ 4 * n ^ 2 := by ring
        _ ≤ 2 * (d * n ^ 2) := h1
        _ ≤ 2 * (4 * u ^ 4) := Nat.mul_le_mul_left 2 h2
        _ = 8 * u ^ 4 := by ring
        _ < 9 * u ^ 4 := by omega
        _ = (3 * u ^ 2) ^ 2 := by ring
    exact ((Nat.pow_lt_pow_iff_left two_ne_zero).1 hsq).le
  have hs_bd : 2 * u ^ 2 * (2 * u ^ 2 - y) ≤ X * n ^ 2 := by
    have h4s : 2 * u ^ 2 ≤ 4 * u ^ 2 - (2 * u ^ 2 - y) := by omega
    calc 2 * u ^ 2 * (2 * u ^ 2 - y) = (2 * u ^ 2 - y) * (2 * u ^ 2) := mul_comm _ _
      _ ≤ (2 * u ^ 2 - y) * (4 * u ^ 2 - (2 * u ^ 2 - y)) := Nat.mul_le_mul_left _ h4s
      _ = d * n ^ 2 := hs_prod
      _ ≤ X * n ^ 2 := Nat.mul_le_mul_right _ hd_hi
  simp only [collidingBase, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
  exact ⟨⟨hu1, hum2⟩, ⟨hn1, hn_hi⟩, ⟨⟨Nat.zero_le _, Nat.sub_le _ _⟩, hs_bd,
    ⟨d, by rw [hs_prod, mul_comm]⟩⟩⟩

theorem collidingMap_mem_base {X : ℕ} (hX : 2 ≤ X) (hm : 2 ≤ mOf X) (e : CollType X) :
    collidingMap e ∈ collidingBase X (mOf X) := by
  obtain ⟨x, n, hmap, hn1, hrep⟩ := collidingMap_spec e
  obtain ⟨-, hy_le, hrepN, hs_prod⟩ := coll_arith x _ _ _ n hn1 hrep
  have ha1_ge : 1 ≤ e.2.1.1.1.1.1.a.natAbs := Int.natAbs_pos.2 e.2.1.1.1.1.2.1.ne'
  have ha2_ge : 1 ≤ e.2.1.2.1.1.1.a.natAbs := Int.natAbs_pos.2 e.2.1.2.1.1.2.1.ne'
  have ha1_le : e.2.1.1.1.1.1.a.natAbs ≤ mOf X := (mOf_le_iff (by omega) _).1 e.2.1.1.1.2
  have ha2_le : e.2.1.2.1.1.1.a.natAbs ≤ mOf X := (mOf_le_iff (by omega) _).1 e.2.1.2.1.2
  have hum2 : e.2.1.1.1.1.1.a.natAbs * e.2.1.2.1.1.1.a.natAbs ≤ mOf X ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul ha1_le ha2_le
  rw [hmap]
  exact base_arith X (mOf X) e.1.1 _ n x.natAbs hm (mOf_pow_lt (by omega))
    (Finset.mem_Icc.1 e.1.2).1 (Finset.mem_Icc.1 e.1.2).2 (Nat.mul_pos ha1_ge ha2_ge) hum2 hn1
    hy_le hrepN hs_prod

theorem c_eq_aux (a b c c' d : ℤ) (ha : 0 < a) (h1 : b ^ 2 - 4 * a * c = d)
    (h2 : b ^ 2 - 4 * a * c' = d) : c = c' := by
  have h3 : (4 * a) * (c - c') = 0 := by linear_combination h2 - h1
  rcases mul_eq_zero.1 h3 with h | h
  · linarith
  · linarith

set_option maxHeartbeats 1000000 in
theorem colliding_fiber_card_le {X : ℕ} (hm : 2 ≤ mOf X)
    [Fintype (CollType X)] (t : Σ _u : ℕ, Σ _n : ℕ, ℕ) (ht : t ∈ collidingBase X (mOf X)) :
    (Finset.univ.filter (fun e : CollType X => collidingMap e = t)).card ≤
      (Finset.sup (Finset.Icc 1 (4 * (mOf X) ^ 4)) (fun k => k.divisors.card)) ^ 3 := by
  classical
  set m := mOf X
  set Dmax : ℕ := Finset.sup (Finset.Icc 1 (4 * m ^ 4)) (fun k => k.divisors.card)
  have hD_le : ∀ k : ℕ, 1 ≤ k → k ≤ 4 * m ^ 4 → k.divisors.card ≤ Dmax := by
    intro k hk1 hk2
    exact Finset.le_sup (f := fun j => j.divisors.card) (Finset.mem_Icc.2 ⟨hk1, hk2⟩)
  rcases t with ⟨u, ⟨n, s⟩⟩
  simp only [collidingBase, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter] at ht
  obtain ⟨⟨hu1, hum2⟩, ⟨hn1, _⟩, _⟩ := ht
  have hm24 : m ^ 2 ≤ m ^ 4 := by
    calc m ^ 2 = m ^ 2 * 1 := (mul_one _).symm
      _ ≤ m ^ 2 * m ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = m ^ 4 := by ring
  have hu_le_4m4 : u ≤ 4 * m ^ 4 := by omega
  set d0 := s * (4 * u ^ 2 - s) / n ^ 2
  have hrec_d : ∀ e : CollType X, collidingMap e = ⟨u, ⟨n, s⟩⟩ → e.1.1 = d0 := by
    intro e he
    obtain ⟨x, n', hmap, hn1', hrep⟩ := collidingMap_spec e
    obtain ⟨-, -, -, hs_prod⟩ := coll_arith x _ _ _ n' hn1' hrep
    rw [hmap] at he
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at he
    obtain ⟨hu_eq, hn_eq, hs_eq⟩ := he
    rw [hu_eq] at hs_eq
    rw [hu_eq, hn_eq, hs_eq] at hs_prod
    dsimp only [d0]
    rw [hs_prod, Nat.mul_div_cancel _ (pow_pos (by omega : 0 < n) 2)]
  set Target : Finset (Σ a1 : ℕ, ℤ × ℤ) :=
    (u.divisors.filter (fun a1 =>
      Odd a1 ∧ Nat.Coprime a1 d0 ∧ Odd (u / a1) ∧ Nat.Coprime (u / a1) d0)).sigma
      (fun a1 =>
        ((Finset.Ioc (-(a1 : ℤ)) (a1 : ℤ)).filter (fun b => (4 * (a1 : ℤ)) ∣ (b ^ 2 + (d0 : ℤ)))) ×ˢ
        ((Finset.Ioc (-((u / a1 : ℕ) : ℤ)) ((u / a1 : ℕ) : ℤ)).filter
          (fun b => (4 * ((u / a1 : ℕ) : ℤ)) ∣ (b ^ 2 + (d0 : ℤ)))))
  have hcard_le : (Finset.univ.filter (fun e : CollType X => collidingMap e = ⟨u, ⟨n, s⟩⟩)).card ≤ Target.card := by
    refine Finset.card_le_card_of_injOn
      (fun e : CollType X => (⟨e.2.1.1.1.1.1.a.natAbs, (e.2.1.1.1.1.1.b, e.2.1.2.1.1.1.b)⟩ : Σ _ : ℕ, ℤ × ℤ))
      ?_ ?_
    · intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he
      have hd0 : e.1.1 = d0 := hrec_d e he.2
      have hu_eq : e.2.1.1.1.1.1.a.natAbs * e.2.1.2.1.1.1.a.natAbs = u := (collidingMap_fst e).symm.trans (congrArg Sigma.fst he.2)
      set a1 := e.2.1.1.1.1.1.a.natAbs
      set a2 := e.2.1.2.1.1.1.a.natAbs
      have ha1_pos : 0 < a1 := Int.natAbs_pos.2 e.2.1.1.1.1.2.1.ne'
      have ha2_eq : u / a1 = a2 := by rw [← hu_eq, Nat.mul_div_cancel_left _ ha1_pos]
      have ha1_dvd : a1 ∣ u := ⟨a2, hu_eq.symm⟩
      have ha1Z : (a1 : ℤ) = e.2.1.1.1.1.1.a := Int.natAbs_of_nonneg e.2.1.1.1.1.2.1.le
      have ha2Z : (a2 : ℤ) = e.2.1.2.1.1.1.a := Int.natAbs_of_nonneg e.2.1.2.1.1.2.1.le
      have hbm1 : -(a1 : ℤ) < e.2.1.1.1.1.1.b ∧ e.2.1.1.1.1.1.b ≤ (a1 : ℤ) := by
        rw [ha1Z]; exact b_mem_Ioc e.2.1.1.1.1
      have hbm2 : -(a2 : ℤ) < e.2.1.2.1.1.1.b ∧ e.2.1.2.1.1.1.b ≤ (a2 : ℤ) := by
        rw [ha2Z]; exact b_mem_Ioc e.2.1.2.1.1
      have hdvd1 : (4 * (a1 : ℤ)) ∣ (e.2.1.1.1.1.1.b ^ 2 + (d0 : ℤ)) := by
        refine ⟨e.2.1.1.1.1.1.c, ?_⟩
        have := e.2.1.1.1.1.2.2.2.2.2.1
        have hd0Z : ((e.1.1 : ℕ) : ℤ) = (d0 : ℤ) := congrArg (fun k : ℕ => (k : ℤ)) hd0
        rw [ha1Z]; linarith
      have hdvd2 : (4 * (a2 : ℤ)) ∣ (e.2.1.2.1.1.1.b ^ 2 + (d0 : ℤ)) := by
        refine ⟨e.2.1.2.1.1.1.c, ?_⟩
        have := e.2.1.2.1.1.2.2.2.2.2.1
        have hd0Z : ((e.1.1 : ℕ) : ℤ) = (d0 : ℤ) := congrArg (fun k : ℕ => (k : ℤ)) hd0
        rw [ha2Z]; linarith
      rw [Finset.mem_coe]
      simp only [Target, Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors,
        Finset.mem_product, Finset.mem_Ioc]
      rw [show u / e.2.1.1.1.1.1.a.natAbs = a2 from ha2_eq]
      exact ⟨⟨⟨ha1_dvd, by omega⟩, e.2.1.1.2.1,
          hd0 ▸ coprime_a_d_of_coprime_a_b _ e.2.1.1.2.2,
          e.2.1.2.2.1,
          hd0 ▸ coprime_a_d_of_coprime_a_b _ e.2.1.2.2.2⟩,
        ⟨hbm1, hdvd1⟩, ⟨hbm2, hdvd2⟩⟩
    · intro e1 he1 e2 he2 heq
      dsimp only at heq
      rw [Finset.mem_coe, Finset.mem_filter] at he1 he2
      have hd1 : e1.1.1 = d0 := hrec_d e1 he1.2
      have hd2 : e2.1.1 = d0 := hrec_d e2 he2.2
      have hd_eq : e1.1.1 = e2.1.1 := hd1.trans hd2.symm
      have hu1_eq : e1.2.1.1.1.1.1.a.natAbs * e1.2.1.2.1.1.1.a.natAbs = u := (collidingMap_fst e1).symm.trans (congrArg Sigma.fst he1.2)
      have hu2_eq : e2.2.1.1.1.1.1.a.natAbs * e2.2.1.2.1.1.1.a.natAbs = u := (collidingMap_fst e2).symm.trans (congrArg Sigma.fst he2.2)
      simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq] at heq
      have ha1_abs : e1.2.1.1.1.1.1.a.natAbs = e2.2.1.1.1.1.1.a.natAbs := heq.1
      have hb1_eq : e1.2.1.1.1.1.1.b = e2.2.1.1.1.1.1.b := heq.2.1
      have hb2_eq : e1.2.1.2.1.1.1.b = e2.2.1.2.1.1.1.b := heq.2.2
      have ha2_abs : e1.2.1.2.1.1.1.a.natAbs = e2.2.1.2.1.1.1.a.natAbs := by
        have hpos : 0 < e1.2.1.1.1.1.1.a.natAbs := Int.natAbs_pos.2 e1.2.1.1.1.1.2.1.ne'
        apply Nat.eq_of_mul_eq_mul_left hpos
        rw [hu1_eq, ← hu2_eq, ha1_abs]
      rcases e1 with ⟨⟨d1, hd1m⟩, ⟨⟨⟨⟨⟨⟨a11, b11, c11⟩, hr11⟩, hs11⟩, hg11⟩,
        ⟨⟨⟨⟨a12, b12, c12⟩, hr12⟩, hs12⟩, hg12⟩⟩, hp1⟩⟩
      rcases e2 with ⟨⟨d2, hd2m⟩, ⟨⟨⟨⟨⟨⟨a21, b21, c21⟩, hr21⟩, hs21⟩, hg21⟩,
        ⟨⟨⟨⟨a22, b22, c22⟩, hr22⟩, hs22⟩, hg22⟩⟩, hp2⟩⟩
      dsimp only at hd_eq ha1_abs ha2_abs hb1_eq hb2_eq hr11 hr12 hr21 hr22
      subst hd_eq
      have ha1_eq : a11 = a21 := by have := hr11.1; have := hr21.1; omega
      have ha2_eq : a12 = a22 := by have := hr12.1; have := hr22.1; omega
      subst ha1_eq; subst ha2_eq; subst hb1_eq; subst hb2_eq
      have hc1_eq : c11 = c21 := c_eq_aux _ _ _ _ _ hr11.1 hr11.2.2.2.2.1 hr21.2.2.2.2.1
      have hc2_eq : c12 = c22 := c_eq_aux _ _ _ _ _ hr12.1 hr12.2.2.2.2.1 hr22.2.2.2.2.1
      subst hc1_eq; subst hc2_eq
      rfl
  have hTarget_le : Target.card ≤ Dmax ^ 3 := by
    simp only [Target, Finset.card_sigma, Finset.card_product]
    calc ∑ a1 ∈ u.divisors.filter (fun a1 =>
            Odd a1 ∧ Nat.Coprime a1 d0 ∧ Odd (u / a1) ∧ Nat.Coprime (u / a1) d0),
          ((Finset.Ioc (-(a1 : ℤ)) (a1 : ℤ)).filter (fun b => (4 * (a1 : ℤ)) ∣ (b ^ 2 + (d0 : ℤ)))).card *
          ((Finset.Ioc (-((u / a1 : ℕ) : ℤ)) ((u / a1 : ℕ) : ℤ)).filter
            (fun b => (4 * ((u / a1 : ℕ) : ℤ)) ∣ (b ^ 2 + (d0 : ℤ)))).card
        ≤ ∑ _a1 ∈ u.divisors.filter (fun a1 =>
            Odd a1 ∧ Nat.Coprime a1 d0 ∧ Odd (u / a1) ∧ Nat.Coprime (u / a1) d0),
          Dmax * Dmax := by
          apply Finset.sum_le_sum
          intro a1 ha1
          have ⟨hdvd, hodd1, hcop1, hodd2, hcop2⟩ := Finset.mem_filter.1 ha1
          have ha1_pos : 0 < a1 := Nat.pos_of_mem_divisors hdvd
          have ha1_le_u : a1 ≤ u := Nat.le_of_dvd hu1 (Nat.mem_divisors.1 hdvd).1
          have ha2_pos : 0 < u / a1 := Nat.div_pos ha1_le_u ha1_pos
          have ha2_le_u : u / a1 ≤ u := Nat.div_le_self u a1
          have h1 : ((Finset.Ioc (-(a1 : ℤ)) (a1 : ℤ)).filter
              (fun b => (4 * (a1 : ℤ)) ∣ (b ^ 2 + (d0 : ℤ)))).card ≤ Dmax :=
            (card_b_sol_le_divisors a1 d0 hodd1 hcop1).trans (hD_le a1 ha1_pos (ha1_le_u.trans hu_le_4m4))
          have h2 : ((Finset.Ioc (-((u / a1 : ℕ) : ℤ)) ((u / a1 : ℕ) : ℤ)).filter
              (fun b => (4 * ((u / a1 : ℕ) : ℤ)) ∣ (b ^ 2 + (d0 : ℤ)))).card ≤ Dmax :=
            (card_b_sol_le_divisors (u / a1) d0 hodd2 hcop2).trans
              (hD_le (u / a1) ha2_pos (ha2_le_u.trans hu_le_4m4))
          exact Nat.mul_le_mul h1 h2
      _ = (u.divisors.filter (fun a1 =>
            Odd a1 ∧ Nat.Coprime a1 d0 ∧ Odd (u / a1) ∧ Nat.Coprime (u / a1) d0)).card *
            (Dmax * Dmax) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Dmax * (Dmax * Dmax) := by
          apply Nat.mul_le_mul_right
          exact (Finset.card_filter_le _ _).trans (hD_le u hu1 hu_le_4m4)
      _ = Dmax ^ 3 := by ring
  exact hcard_le.trans hTarget_le


theorem sum_collidingCount_le {X : ℕ} (hX : 2 ≤ X) (hm : 2 ≤ mOf X) :
    ∑ d ∈ Finset.Icc (X / 2) X, collidingCount d X ≤
      27 * (mOf X) ^ 4 * (Finset.sup (Finset.Icc 1 (4 * (mOf X) ^ 4)) (fun k => k.divisors.card)) ^ 5 := by
  classical
  set m := mOf X
  set Dmax : ℕ := Finset.sup (Finset.Icc 1 (4 * m ^ 4)) (fun k => k.divisors.card)
  letI : ∀ d : ℕ, Fintype {p : {f : SmallForm d X // IsGoodForm f} × {f : SmallForm d X // IsGoodForm f} //
      p.1 ≠ p.2 ∧ SameClass (formIdeal p.1.1.1 ^ 4) (formIdeal p.2.1.1 ^ 4)} :=
    fun _ => Fintype.ofFinite _
  have hsum_eq : (∑ d ∈ Finset.Icc (X / 2) X, collidingCount d X) = Fintype.card (CollType X) := by
    rw [Fintype.card_sigma, ← Finset.sum_coe_sort (Finset.Icc (X / 2) X)]
    apply Finset.sum_congr rfl
    intro d _
    unfold collidingCount
    rw [Nat.card_eq_fintype_card]
  rw [hsum_eq]
  have hfib_sum : Fintype.card (CollType X) =
      ∑ t ∈ collidingBase X m, (Finset.univ.filter (fun e : CollType X => collidingMap e = t)).card := by
    rw [← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (fun e _ => Finset.mem_coe.2 (collidingMap_mem_base hX hm e))
  rw [hfib_sum]
  calc ∑ t ∈ collidingBase X m, (Finset.univ.filter (fun e : CollType X => collidingMap e = t)).card
      ≤ ∑ _t ∈ collidingBase X m, Dmax ^ 3 :=
        Finset.sum_le_sum (fun t ht => colliding_fiber_card_le hm t ht)
    _ = (collidingBase X m).card * Dmax ^ 3 := by simp
    _ ≤ (27 * m ^ 4 * Dmax ^ 2) * Dmax ^ 3 := Nat.mul_le_mul_right _ (collidingBase_card_le hX hm)
    _ = 27 * m ^ 4 * Dmax ^ 5 := by ring

/-! ### Section 6D: LHS lower bound and final contradiction -/

theorem lhs_eventually_ge :
    ∀ᶠ X : ℕ in Filter.atTop,
      (X : ℝ) * (mOf X : ℝ) / 320 ≤
        ∑ d ∈ Finset.Icc 1 X, (fourthPowerCount d X : ℝ) := by
  obtain ⟨C, hC_pos, hC⟩ := divisor_bound 24
  obtain ⟨M1, hM1⟩ := exists_nat_gt ((27 * 320 : ℝ) ^ 24 * (4 * C) ^ 5)
  set M := max 3000 M1
  have hev_m : ∀ᶠ X : ℕ in Filter.atTop, M ≤ mOf X :=
    tendsto_mOf.eventually (Filter.eventually_ge_atTop M)
  have hev_X : ∀ᶠ X : ℕ in Filter.atTop, 2 ≤ X := Filter.eventually_ge_atTop 2
  filter_upwards [hev_m, hev_X] with X hm hX
  set m := mOf X
  have hm2000 : 3000 ≤ m := le_trans (le_max_left _ _) hm
  have hmM1 : M1 ≤ m := le_trans (le_max_right _ _) hm
  have hm2 : 2 ≤ m := by omega
  set Dmax : ℕ := Finset.sup (Finset.Icc 1 (4 * m ^ 4)) (fun k => k.divisors.card)
  have hD24 : (Dmax : ℝ) ^ 24 ≤ 4 * C * (m : ℝ) ^ 4 := by
    have hne : (Finset.Icc 1 (4 * m ^ 4)).Nonempty :=
      ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by have : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m (by omega); omega⟩⟩
    obtain ⟨k0, hk0_mem, hk0_eq⟩ := Finset.exists_mem_eq_sup _ hne (fun k => k.divisors.card)
    have hk0_1 : 1 ≤ k0 := (Finset.mem_Icc.1 hk0_mem).1
    have hk0_hi : k0 ≤ 4 * m ^ 4 := (Finset.mem_Icc.1 hk0_mem).2
    rw [show Dmax = k0.divisors.card from hk0_eq]
    calc (k0.divisors.card : ℝ) ^ 24
        ≤ C * (k0 : ℝ) := hC k0 hk0_1
      _ ≤ C * (4 * (m : ℝ) ^ 4) := by
          apply mul_le_mul_of_nonneg_left _ hC_pos.le
          exact_mod_cast hk0_hi
      _ = 4 * C * (m : ℝ) ^ 4 := by ring
  set E : ℕ := ∑ d ∈ Finset.Icc (X / 2) X, collidingCount d X
  have hE_le : (E : ℝ) ≤ 27 * (m : ℝ) ^ 4 * (Dmax : ℝ) ^ 5 := by
    exact_mod_cast sum_collidingCount_le hX hm2
  have hE_small : (E : ℝ) ≤ (X : ℝ) * (m : ℝ) / 320 := by
    have hm4_le : (m : ℝ) ^ 4 ≤ (X : ℝ) := by
      exact_mod_cast (mOf_pow_lt (by omega : 1 ≤ X)).le
    have hM1_le : (27 * 320 : ℝ) ^ 24 * (4 * C) ^ 5 ≤ (m : ℝ) ^ 4 := by
      have h1 : (M1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmM1
      have h2 : (m : ℝ) ≤ (m : ℝ) ^ 4 := by
        have : m ≤ m ^ 4 := Nat.le_self_pow (by norm_num) m
        exact_mod_cast this
      linarith
    have hpow24 : (E : ℝ) ^ 24 ≤ ((X : ℝ) * (m : ℝ) / 320) ^ 24 := by
      calc (E : ℝ) ^ 24
          ≤ (27 * (m : ℝ) ^ 4 * (Dmax : ℝ) ^ 5) ^ 24 := pow_le_pow_left₀ (Nat.cast_nonneg E) hE_le 24
        _ = 27 ^ 24 * (m : ℝ) ^ 96 * ((Dmax : ℝ) ^ 24) ^ 5 := by ring
        _ ≤ 27 ^ 24 * (m : ℝ) ^ 96 * (4 * C * (m : ℝ) ^ 4) ^ 5 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_left₀ (by positivity) hD24 5
        _ = (27 ^ 24 * (4 * C) ^ 5) * (m : ℝ) ^ 116 := by ring
        _ = ((27 * 320 : ℝ) ^ 24 * (4 * C) ^ 5) * (m : ℝ) ^ 116 / (320 : ℝ) ^ 24 := by ring
        _ ≤ (m : ℝ) ^ 4 * (m : ℝ) ^ 116 / (320 : ℝ) ^ 24 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hM1_le (by positivity)
        _ = ((m : ℝ) ^ 4 * (m : ℝ) / 320) ^ 24 := by ring
        _ ≤ ((X : ℝ) * (m : ℝ) / 320) ^ 24 := by
            apply pow_le_pow_left₀ (by positivity)
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right hm4_le (Nat.cast_nonneg m)
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow24
  have hN_ge : (X : ℝ) * (m : ℝ) / 160 ≤ ∑ d ∈ Finset.Icc (X / 2) X, (goodCount d X : ℝ) :=
    sum_goodCount_ge hX hm2000
  have hsub_sum :
      (∑ d ∈ Finset.Icc (X / 2) X, (goodCount d X : ℝ)) ≤
        (∑ d ∈ Finset.Icc (X / 2) X, (fourthPowerCount d X : ℝ)) + (E : ℝ) := by
    have hE_cast : (E : ℝ) = ∑ d ∈ Finset.Icc (X / 2) X, (collidingCount d X : ℝ) := by
      simp [E]
    rw [hE_cast, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro d _
    exact_mod_cast goodCount_le_fourthPowerCount_add_colliding d X
  have hIcc_sub : Finset.Icc (X / 2) X ⊆ Finset.Icc 1 X := by
    intro d hd
    simp only [Finset.mem_Icc] at hd ⊢
    omega
  have hLHS_ge_half :
      (∑ d ∈ Finset.Icc (X / 2) X, (fourthPowerCount d X : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 X, (fourthPowerCount d X : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub (fun _ _ _ => Nat.cast_nonneg _)
  linarith

end OMA_mo284091_Sec6

open OMA.S_mo_284091 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284091.main) := by
  intro hmain
  have hlo := hmain.isLittleO.bound (by norm_num : (0 : ℝ) < 1)
  have hle2 : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ Finset.Icc 1 X, (fourthPowerCount d X : ℝ)) ≤
        2 * (∑ d ∈ Finset.Icc 1 X, (Nat.card (SmallForm d X) : ℝ) / fourTorsionCount d) := by
    filter_upwards [hlo] with X hX
    have hnnL : 0 ≤ ∑ d ∈ Finset.Icc 1 X, (fourthPowerCount d X : ℝ) :=
      Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
    have hnnR : 0 ≤ ∑ d ∈ Finset.Icc 1 X, (Nat.card (SmallForm d X) : ℝ) / fourTorsionCount d :=
      Finset.sum_nonneg (fun _ _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hnnR, one_mul] at hX
    have h1 := (abs_le.1 hX).2
    simp only [Pi.sub_apply] at h1
    linarith
  have hrhs := OMA_mo284091_Sec6.rhs_eventually_le (1 / 1000) (by norm_num)
  have hlhs := OMA_mo284091_Sec6.lhs_eventually_ge
  have hpos : ∀ᶠ X : ℕ in Filter.atTop, (0 : ℝ) < (X : ℝ) * (OMA_mo284091.mOf X : ℝ) := by
    have hm1 : ∀ᶠ X : ℕ in Filter.atTop, 1 ≤ OMA_mo284091.mOf X :=
      OMA_mo284091.tendsto_mOf.eventually (Filter.eventually_ge_atTop 1)
    have hX1 : ∀ᶠ X : ℕ in Filter.atTop, 1 ≤ X := Filter.eventually_ge_atTop 1
    filter_upwards [hm1, hX1] with X hm hX
    have hmR : (0 : ℝ) < (OMA_mo284091.mOf X : ℝ) := by exact_mod_cast hm
    have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    exact mul_pos hXR hmR
  have hcomb : ∀ᶠ X : ℕ in Filter.atTop, False := by
    filter_upwards [hle2, hrhs, hlhs, hpos] with X h2 hR hL hp
    nlinarith
  obtain ⟨X, hX⟩ := hcomb.exists
  exact hX

