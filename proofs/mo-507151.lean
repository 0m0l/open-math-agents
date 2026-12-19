import OMAStatements.S_mo_507151

open OMA.S_mo_507151

private lemma phase_ne_zero (M : ℕ) (j : Fin M) : phase M j ≠ 0 := by
  unfold phase
  exact pow_ne_zero _ (Complex.exp_ne_zero _)

private lemma norm_phase (M : ℕ) (j : Fin M) : ‖phase M j‖ = 1 := by
  unfold phase
  rw [norm_pow]
  have hMpos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hMpos)
  have h_exp : 2 * (Real.pi : ℂ) * Complex.I / (M : ℂ)
      = ((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [hMne]
  have hnorm_exp :
      ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (M : ℂ))‖ = 1 := by
    rw [h_exp, Complex.norm_exp]
    have hre : (((2 * Real.pi / (M : ℝ) : ℝ) : ℂ) * Complex.I).re = 0 := by
      simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  rw [hnorm_exp]
  simp

private lemma exists_infinite_fiber_fin {M : ℕ} (f : ℕ → Fin M) {A : Set ℕ}
    (hA : A.Infinite) : ∃ c : Fin M, (A ∩ f ⁻¹' {c}).Infinite := by
  by_contra h
  have hfin : ∀ c : Fin M, (A ∩ f ⁻¹' {c}).Finite := by
    intro c
    by_contra hc
    exact h ⟨c, hc⟩
  have hUnion : (⋃ c : Fin M, A ∩ f ⁻¹' {c}) = A := by
    ext n
    constructor
    · intro hn
      rcases Set.mem_iUnion.mp hn with ⟨c, hc⟩
      exact hc.1
    · intro hn
      exact Set.mem_iUnion.mpr ⟨f n, ⟨hn, rfl⟩⟩
  have hAf : A.Finite := by
    rw [← hUnion]
    exact Set.finite_iUnion hfin
  exact hA hAf

private lemma exists_step {M : ℕ} (k : ℕ → ℕ → Fin M) {A : Set ℕ}
    (hA : A.Infinite) :
    ∃ (v : ℕ) (c : Fin M) (B : Set ℕ),
      v ∈ A ∧ B.Infinite ∧ B ⊆ A ∧ ∀ n, n ∈ B → v < n ∧ k v n = c := by
  obtain ⟨v, hv⟩ := hA.nonempty
  have hA' : (A ∩ Set.Ioi v).Infinite := by
    intro hfin
    have hle : (A ∩ Set.Iic v).Finite :=
      (Set.finite_Iic v).subset (by intro n hn; exact hn.2)
    have hUnion : A = (A ∩ Set.Iic v) ∪ (A ∩ Set.Ioi v) := by
      ext n
      constructor
      · intro hn
        by_cases hnv : n ≤ v
        · exact Or.inl ⟨hn, hnv⟩
        · exact Or.inr ⟨hn, lt_of_not_ge hnv⟩
      · intro hn
        rcases hn with h | h
        · exact h.1
        · exact h.1
    have hAf : A.Finite := by
      rw [hUnion]
      exact hle.union hfin
    exact hA hAf
  obtain ⟨c, hc⟩ := exists_infinite_fiber_fin (fun n => k v n) hA'
  refine ⟨v, c, A ∩ Set.Ioi v ∩ (fun n => k v n) ⁻¹' {c}, hv, hc, ?_, ?_⟩
  · intro n hn
    exact hn.1.1
  · intro n hn
    exact ⟨hn.1.2, by simpa using hn.2⟩

private structure StepData {M : ℕ} (k : ℕ → ℕ → Fin M) (A : Set ℕ) where
  v : ℕ
  c : Fin M
  B : Set ℕ
  hv : v ∈ A
  hB : B.Infinite
  hBsub : B ⊆ A
  hvc : ∀ n, n ∈ B → v < n ∧ k v n = c

private lemma exists_step_data {M : ℕ} (k : ℕ → ℕ → Fin M) {A : Set ℕ}
    (hA : A.Infinite) : ∃ d : StepData k A, True := by
  obtain ⟨v, c, B, hv, hB, hBsub, hvc⟩ := exists_step k hA
  exact ⟨{ v := v, c := c, B := B, hv := hv, hB := hB,
            hBsub := hBsub, hvc := hvc }, trivial⟩

private noncomputable def stepData {M : ℕ} (k : ℕ → ℕ → Fin M) (A : Set ℕ)
    (hA : A.Infinite) : StepData k A :=
  Classical.choose (exists_step_data k hA)

private noncomputable def Aseq {M : ℕ} (k : ℕ → ℕ → Fin M) :
    ℕ → {A : Set ℕ // A.Infinite}
  | 0 => ⟨Set.univ, Set.infinite_univ⟩
  | n + 1 =>
      let prev := Aseq k n
      let d := stepData k prev.1 prev.2
      ⟨d.B, d.hB⟩

private noncomputable def A {M : ℕ} (k : ℕ → ℕ → Fin M) (n : ℕ) : Set ℕ :=
  (Aseq k n).1

private lemma A_infinite {M : ℕ} (k : ℕ → ℕ → Fin M) (n : ℕ) :
    (A k n).Infinite := by
  dsimp [A]
  exact (Aseq k n).2

private noncomputable def stepAt {M : ℕ} (k : ℕ → ℕ → Fin M) (n : ℕ) :
    StepData k (A k n) :=
  stepData k (A k n) (A_infinite k n)

private noncomputable def vAt {M : ℕ} (k : ℕ → ℕ → Fin M) (n : ℕ) : ℕ :=
  (stepAt k n).v

private noncomputable def cAt {M : ℕ} (k : ℕ → ℕ → Fin M) (n : ℕ) : Fin M :=
  (stepAt k n).c

private lemma A_succ {M : ℕ} (k : ℕ → ℕ → Fin M) (n : ℕ) :
    A k (n + 1) = (stepAt k n).B := by
  rfl

private lemma v_mem_A {M : ℕ} (k : ℕ → ℕ → Fin M) (n : ℕ) :
    vAt k n ∈ A k n := by
  dsimp [vAt]
  exact (stepAt k n).hv

private lemma hvc_step {M : ℕ} (k : ℕ → ℕ → Fin M) (n : ℕ) {m : ℕ}
    (hm : m ∈ A k (n + 1)) : vAt k n < m ∧ k (vAt k n) m = cAt k n := by
  rw [A_succ k n] at hm
  exact (stepAt k n).hvc m hm

private lemma A_succ_subset {M : ℕ} (k : ℕ → ℕ → Fin M) (n : ℕ) :
    A k (n + 1) ⊆ A k n := by
  intro m hm
  rw [A_succ k n] at hm
  exact (stepAt k n).hBsub hm

private lemma A_mono {M : ℕ} (k : ℕ → ℕ → Fin M) {i j : ℕ} (hij : i ≤ j) :
    A k j ⊆ A k i := by
  revert hij
  induction j with
  | zero =>
      intro hij
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hij
      subst hi0
      intro x hx
      exact hx
  | succ j ih =>
      intro hij
      by_cases h : i ≤ j
      · exact subset_trans (A_succ_subset k j) (ih h)
      · have hi : i = j + 1 := by omega
        subst hi
        intro x hx
        exact hx

private lemma v_strictMono {M : ℕ} (k : ℕ → ℕ → Fin M) : StrictMono (vAt k) := by
  intro i j hij
  have hjmem : vAt k j ∈ A k j := v_mem_A k j
  have hmem : vAt k j ∈ A k (i + 1) :=
    A_mono k (Nat.succ_le_of_lt hij) hjmem
  exact (hvc_step k i hmem).1

private lemma v_injective {M : ℕ} (k : ℕ → ℕ → Fin M) :
    Function.Injective (vAt k) := by
  intro i j h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hlt : vAt k i < vAt k j := v_strictMono k hij
    omega
  · have hlt : vAt k j < vAt k i := v_strictMono k hji
    omega

private lemma exists_monochromatic_infinite {M : ℕ} (k : ℕ → ℕ → Fin M) :
    ∃ I : Set ℕ, I.Infinite ∧ ∃ d : Fin M,
      ∀ n ∈ I, ∀ m ∈ I, n < m → k n m = d := by
  have hJ_exists : ∃ d : Fin M, ({i : ℕ | cAt k i = d} : Set ℕ).Infinite := by
    obtain ⟨d, hd⟩ :=
      exists_infinite_fiber_fin (cAt k)
        (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)
    refine ⟨d, ?_⟩
    have h_eq : (Set.univ ∩ (cAt k) ⁻¹' {d}) = {i : ℕ | cAt k i = d} := by
      ext i
      simp
    exact h_eq ▸ hd
  obtain ⟨d, hJ⟩ := hJ_exists
  let J : Set ℕ := {i | cAt k i = d}
  have hJ' : J.Infinite := by simpa [J] using hJ
  let I : Set ℕ := vAt k '' J
  have hI : I.Infinite := by
    show (vAt k '' J).Infinite
    have hinj : Set.InjOn (vAt k) J := fun x _ y _ hxy => v_injective k hxy
    exact fun hfin => hJ' (Set.Finite.of_finite_image hfin hinj)
  refine ⟨I, hI, d, ?_⟩
  intro n hn m hm hnm
  have hn' : n ∈ vAt k '' J := by simpa [I] using hn
  have hm' : m ∈ vAt k '' J := by simpa [I] using hm
  rcases hn' with ⟨i, hiJ, rfl⟩
  rcases hm' with ⟨j, hjJ, rfl⟩
  have hci : cAt k i = d := by simpa [J] using hiJ
  have hij : i < j := by
    by_contra h
    have hji : j ≤ i := Nat.le_of_not_lt h
    have hvle : vAt k j ≤ vAt k i := by
      rcases lt_or_eq_of_le hji with hlt | heq
      · exact le_of_lt (v_strictMono k hlt)
      · subst heq
        exact le_rfl
    exact (not_lt_of_ge hvle) hnm
  have hjmem : vAt k j ∈ A k j := v_mem_A k j
  have hmem : vAt k j ∈ A k (i + 1) :=
    A_mono k (Nat.succ_le_of_lt hij) hjmem
  have hk : k (vAt k i) (vAt k j) = cAt k i := (hvc_step k i hmem).2
  rw [hk, hci]

theorem OMA.solution : type_of% @OMA.S_mo_507151.main := by
  intro E _ _ _ hInf ε hε x hnorm hsep M hM k hkmin
  obtain ⟨I, hI, d, hImono⟩ := exists_monochromatic_infinite k
  let c0 : Fin M := ⟨0, by omega⟩
  refine ⟨I, hI, d, (fun _ => c0), ?_, ?_⟩
  · intro n hn m hm hnm
    have hkm : k n m = d := hImono n hn m hm hnm
    rw [hkm]
    show phase M d = phase M d * (phase M c0)⁻¹ * phase M c0
    rw [mul_assoc, inv_mul_cancel₀ (phase_ne_zero M c0), mul_one]
  · intro n hn m hm hne
    refine ⟨?_, ?_, ?_⟩
    · show (phase M c0)⁻¹ * phase M c0 ∈ ({1, -1} : Set ℂ)
      rw [inv_mul_cancel₀ (phase_ne_zero M c0)]
      simp
    · show 1 + ε ≤ ‖phase M c0 • x n - phase M c0 • x m‖
      rw [← smul_sub, norm_smul, norm_phase M c0, one_mul]
      exact (hsep n m hne).1
    · show 1 + ε ≤ ‖phase M c0 • x n + phase M c0 • x m‖
      rw [← smul_add, norm_smul, norm_phase M c0, one_mul]
      exact (hsep n m hne).2
