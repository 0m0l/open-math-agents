import OMAStatements.S_mo_503658

open Polynomial

private lemma eval_reverse_inv {F : Type*} [Field F] (r : F[X]) {a : F} (ha : a ≠ 0) :
    r.reverse.eval a⁻¹ = a⁻¹ ^ r.natDegree * r.eval a := by
  have hdeg : r.reverse.natDegree ≤ r.natDegree := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt hn]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hn
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self _))]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self r.natDegree)]
  rw [Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun i => a⁻¹ ^ r.natDegree * (r.coeff i * a ^ i)) (r.natDegree + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ r.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Polynomial.coeff_reverse, Polynomial.revAt_le hi']
  have hsub : r.natDegree + 1 - 1 - i = r.natDegree - i := by omega
  rw [hsub]
  have hpow : a⁻¹ ^ r.natDegree * a ^ (r.natDegree - i) = a⁻¹ ^ i := by
    have hsplit : r.natDegree = (r.natDegree - i) + i := by omega
    calc a⁻¹ ^ r.natDegree * a ^ (r.natDegree - i)
        = (a⁻¹ ^ (r.natDegree - i) * a⁻¹ ^ i) * a ^ (r.natDegree - i) := by
          rw [← pow_add, ← hsplit]
      _ = (a⁻¹ * a) ^ (r.natDegree - i) * a⁻¹ ^ i := by rw [mul_pow]; ring
      _ = a⁻¹ ^ i := by rw [inv_mul_cancel₀ ha, one_pow, one_mul]
  calc r.coeff (r.natDegree - i) * a⁻¹ ^ i
      = r.coeff (r.natDegree - i) * (a⁻¹ ^ r.natDegree * a ^ (r.natDegree - i)) := by rw [hpow]
    _ = a⁻¹ ^ r.natDegree * (r.coeff (r.natDegree - i) * a ^ (r.natDegree - i)) := by ring

private lemma reverse_rootMultiplicity_inv {F : Type*} [Field F] (p : F[X]) (hp : p ≠ 0)
    {μ : F} (hμ : μ ≠ 0) :
    p.reverse.rootMultiplicity μ⁻¹ = p.rootMultiplicity μ := by
  set m := p.rootMultiplicity μ
  obtain ⟨r, hr⟩ := pow_rootMultiplicity_dvd p μ
  have hr0 : r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr
    exact hp hr
  have hr_eval : r.eval μ ≠ 0 := by
    intro hroot
    have hdvd : (X - C μ) ∣ r := Polynomial.dvd_iff_isRoot.mpr hroot
    obtain ⟨s, hs⟩ := hdvd
    have hdvd_succ : (X - C μ) ^ (m + 1) ∣ p := by
      refine ⟨s, ?_⟩
      rw [hr, hs, pow_succ]
      ring
    have hle := (Polynomial.le_rootMultiplicity_iff hp).mpr hdvd_succ
    omega
  have hrev_mul : p.reverse = ((X - C μ) ^ m).reverse * r.reverse := by
    rw [hr]
    exact Polynomial.reverse_mul_of_domain _ _
  have hrev_lin : (X - C μ).reverse = -C μ * (X - C μ⁻¹) := by
    ext n
    rcases n with _ | _ | n
    · simp [Polynomial.coeff_reverse, mul_inv_cancel₀ hμ]
    · simp [Polynomial.coeff_reverse]
    · simp [Polynomial.coeff_reverse, Polynomial.revAt, Polynomial.coeff_X, Polynomial.coeff_C]
  have hrev_one : (1 : F[X]).reverse = 1 := by
    ext n
    rcases n with _ | n <;> simp [Polynomial.coeff_reverse, Polynomial.revAt]
  have hrev_pow : ((X - C μ) ^ m).reverse = (-C μ) ^ m * (X - C μ⁻¹) ^ m := by
    induction m with
    | zero => simp [hrev_one]
    | succ k ih =>
      rw [pow_succ, Polynomial.reverse_mul_of_domain, ih, hrev_lin, pow_succ, pow_succ]
      ring
  have hp_rev : p.reverse = (X - C μ⁻¹) ^ m * ((-C μ) ^ m * r.reverse) := by
    rw [hrev_mul, hrev_pow]
    ring
  have hq_eval : ((-C μ) ^ m * r.reverse).eval μ⁻¹ ≠ 0 := by
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_C,
      eval_reverse_inv r hμ]
    exact mul_ne_zero (pow_ne_zero m (neg_ne_zero.mpr hμ))
      (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hμ)) hr_eval)
  have hq0 : (-C μ) ^ m * r.reverse ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hq_eval
    exact hq_eval rfl
  have hp_rev0 : p.reverse ≠ 0 := by
    rw [hp_rev]
    exact mul_ne_zero (pow_ne_zero m (X_sub_C_ne_zero μ⁻¹)) hq0
  rw [hp_rev, Polynomial.rootMultiplicity_mul (by rw [← hp_rev]; exact hp_rev0)]
  have h1 : ((X - C μ⁻¹) ^ m).rootMultiplicity μ⁻¹ = m := by
    rw [Polynomial.rootMultiplicity_X_sub_C_pow]
  have h2 : ((-C μ) ^ m * r.reverse).rootMultiplicity μ⁻¹ = 0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr fun h => absurd h hq_eval
  rw [h1, h2, add_zero]

private lemma genEigenspace_eq_eigenspace_of_two {F : Type*} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] (f : Module.End F V) (μ : F)
    (h2 : f.genEigenspace μ 2 = f.eigenspace μ) :
    f.maxGenEigenspace μ = f.eigenspace μ := by
  apply le_antisymm
  · intro v hv
    rw [Module.End.mem_maxGenEigenspace] at hv
    obtain ⟨k, hk⟩ := hv
    have hmem : ∀ k : ℕ, ((f - algebraMap F (Module.End F V) μ) ^ k) v = 0 →
        v ∈ f.eigenspace μ := by
      intro k
      induction k with
      | zero =>
        intro h0
        simp at h0
        rw [h0]
        exact zero_mem _
      | succ k ih =>
        rcases k with _ | k
        · intro h1
          rw [pow_one] at h1
          rw [Module.End.mem_eigenspace_iff]
          simpa [sub_eq_zero] using h1
        · intro hsucc
          have hstep : ((f - algebraMap F (Module.End F V) μ) ^ k) v ∈ f.genEigenspace μ 2 := by
            rw [Module.End.mem_genEigenspace]
            refine ⟨2, le_rfl, ?_⟩
            rw [LinearMap.mem_ker]
            have : ((f - μ • (1 : Module.End F V)) ^ 2) (((f - algebraMap F (Module.End F V) μ) ^ k) v) =
                ((f - algebraMap F (Module.End F V) μ) ^ (k + 2)) v := by
              rw [← Module.End.mul_apply]
              have hEq : f - μ • (1 : Module.End F V) = f - algebraMap F (Module.End F V) μ := rfl
              rw [hEq, ← pow_add, add_comm]
            rw [this]
            exact hsucc
          rw [h2, Module.End.mem_eigenspace_iff] at hstep
          apply ih
          have : ((f - algebraMap F (Module.End F V) μ) ^ (k + 1)) v =
              (f - algebraMap F (Module.End F V) μ) (((f - algebraMap F (Module.End F V) μ) ^ k) v) := by
            rw [pow_succ', Module.End.mul_apply]
          rw [this]
          simp [sub_eq_zero, hstep]
    exact hmem k hk
  · exact Module.End.eigenspace_le_maxGenEigenspace

private lemma ker_pow_stabilizes {F : Type*} [Field F] {V : Type*}
    [AddCommGroup V] [Module F V] [Module.Finite F V] (g : Module.End F V) :
    ∀ k : ℕ, Module.finrank F V ≤ k → LinearMap.ker (g ^ k) = LinearMap.ker (g ^ Module.finrank F V) := by
  have hmono : ∀ a b : ℕ, a ≤ b → LinearMap.ker (g ^ a) ≤ LinearMap.ker (g ^ b) := by
    intro a b hab v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hsplit : b = (b - a) + a := by omega
    rw [hsplit, pow_add, Module.End.mul_apply, hv, map_zero]
  have hstep : ∀ n : ℕ, LinearMap.ker (g ^ n) = LinearMap.ker (g ^ (n + 1)) →
      ∀ m : ℕ, n ≤ m → LinearMap.ker (g ^ m) = LinearMap.ker (g ^ n) := by
    intro n hn m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      apply le_antisymm
      · intro v hv
        rw [LinearMap.mem_ker] at hv
        have hv1 : g v ∈ LinearMap.ker (g ^ (n + d)) := by
          rw [LinearMap.mem_ker]
          have : (g ^ (n + d)) (g v) = (g ^ (n + (d + 1))) v := by
            rw [← Module.End.mul_apply, ← pow_succ, show n + (d + 1) = n + d + 1 by omega]
          rw [this]
          exact hv
        rw [ih (by omega)] at hv1
        have hv2 : v ∈ LinearMap.ker (g ^ (n + 1)) := by
          rw [LinearMap.mem_ker]
          rw [pow_succ, Module.End.mul_apply]
          exact LinearMap.mem_ker.mp hv1
        rwa [← hn] at hv2
      · exact hmono n (n + (d + 1)) (by omega)
  have hex : ∃ n ≤ Module.finrank F V, LinearMap.ker (g ^ n) = LinearMap.ker (g ^ (n + 1)) := by
    by_contra hall
    push Not at hall
    have hlt : ∀ n ≤ Module.finrank F V + 1, n ≤ Module.finrank F (LinearMap.ker (g ^ n)) := by
      intro n hn
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have hle : LinearMap.ker (g ^ n) ≤ LinearMap.ker (g ^ (n + 1)) := hmono n (n + 1) (by omega)
        have hne : LinearMap.ker (g ^ n) ≠ LinearMap.ker (g ^ (n + 1)) := hall n (by omega)
        have hlt_sub : LinearMap.ker (g ^ n) < LinearMap.ker (g ^ (n + 1)) := lt_of_le_of_ne hle hne
        have hfin_lt : Module.finrank F (LinearMap.ker (g ^ n)) <
            Module.finrank F (LinearMap.ker (g ^ (n + 1))) :=
          Submodule.finrank_lt_finrank_of_lt hlt_sub
        have := ih (by omega)
        omega
    have hbig := hlt (Module.finrank F V + 1) le_rfl
    have hle_V : Module.finrank F (LinearMap.ker (g ^ (Module.finrank F V + 1))) ≤ Module.finrank F V :=
      Submodule.finrank_le _
    omega
  obtain ⟨n, hn_le, hn_eq⟩ := hex
  intro k hk
  rw [hstep n hn_eq k (le_trans hn_le hk), hstep n hn_eq (Module.finrank F V) hn_le]

private lemma finrank_maxGenEigenspace_eq {F : Type} [Field F] {V : Type}
    [AddCommGroup V] [Module F V] [Module.Finite F V] (f : Module.End F V) (μ : F) :
    Module.finrank F (f.maxGenEigenspace μ) = f.charpoly.rootMultiplicity μ := by
  let g : Module.End F V := f - μ • 1
  let N := Module.finrank F V
  let W₁ : Submodule F V := LinearMap.ker (g ^ N)
  let W₂ : Submodule F V := LinearMap.range (g ^ N)
  have hW₁_eq : f.maxGenEigenspace μ = W₁ := by
    apply le_antisymm
    · intro v hv
      rw [Module.End.mem_maxGenEigenspace] at hv
      obtain ⟨k, hk⟩ := hv
      have hv_k : v ∈ LinearMap.ker (g ^ max k N) := by
        rw [LinearMap.mem_ker]
        have hsplit : max k N = (max k N - k) + k := by omega
        rw [hsplit, pow_add, Module.End.mul_apply]
        have h0 : (g ^ k) v = 0 := hk
        rw [h0, map_zero]
      rwa [ker_pow_stabilizes g (max k N) (le_max_right k N)] at hv_k
    · intro v hv
      rw [Module.End.mem_maxGenEigenspace]
      exact ⟨N, hv⟩
  have hcompl : IsCompl W₁ W₂ := by
    have hdisj : Disjoint W₁ W₂ := by
      rw [Submodule.disjoint_def]
      rintro v hv1 ⟨w, rfl⟩
      have hw : w ∈ LinearMap.ker (g ^ (2 * N)) := by
        rw [LinearMap.mem_ker, two_mul, pow_add, Module.End.mul_apply]
        exact LinearMap.mem_ker.mp hv1
      rw [ker_pow_stabilizes g (2 * N) (by omega)] at hw
      exact LinearMap.mem_ker.mp hw
    have hcodisj : Codisjoint W₁ W₂ := by
      rw [codisjoint_iff]
      apply Submodule.eq_top_of_finrank_eq
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
      rw [hdisj.eq_bot, finrank_bot, add_zero] at h1
      have h2 := LinearMap.finrank_range_add_finrank_ker (g ^ N)
      change Module.finrank F W₂ + Module.finrank F W₁ = Module.finrank F V at h2
      omega
    exact ⟨hdisj, hcodisj⟩
  have hcomm : ∀ k : ℕ, f * g ^ k = g ^ k * f := by
    have hfg : f * g = g * f := by
      simp only [g, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    intro k
    exact Commute.pow_right hfg k
  have hW₁_inv : ∀ v ∈ W₁, f v ∈ W₁ := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have : (g ^ N) (f v) = f ((g ^ N) v) := by
      rw [← Module.End.mul_apply, ← hcomm N, Module.End.mul_apply]
    rw [this, hv, map_zero]
  have hW₂_inv : ∀ v ∈ W₂, f v ∈ W₂ := by
    rintro _ ⟨w, rfl⟩
    refine ⟨f w, ?_⟩
    rw [← Module.End.mul_apply, ← hcomm N, Module.End.mul_apply]
  let f₁ : Module.End F W₁ := f.restrict hW₁_inv
  let f₂ : Module.End F W₂ := f.restrict hW₂_inv
  -- Charpoly of f = charpoly f₁ * charpoly f₂
  let e : (W₁ × W₂) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl W₁ W₂ hcompl
  have hconj : f = e.conj (f₁.prodMap f₂) := by
    ext v
    obtain ⟨⟨w₁, w₂⟩, rfl⟩ := e.surjective v
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply]
    exact map_add f w₁.1 w₂.1
  have hchar_mul : f.charpoly = f₁.charpoly * f₂.charpoly := by
    rw [hconj, LinearEquiv.charpoly_conj]
    let b₁ := Module.finBasis F W₁
    let b₂ := Module.finBasis F W₂
    let b := b₁.prod b₂
    rw [← LinearMap.charpoly_toMatrix _ b, ← LinearMap.charpoly_toMatrix _ b₁,
      ← LinearMap.charpoly_toMatrix _ b₂]
    have hmat : LinearMap.toMatrix b b (f₁.prodMap f₂) =
        Matrix.fromBlocks (LinearMap.toMatrix b₁ b₁ f₁) 0 0 (LinearMap.toMatrix b₂ b₂ f₂) := by
      ext (i | i) (j | j) <;>
        simp [LinearMap.toMatrix_apply, b, Matrix.fromBlocks]
    rw [hmat, Matrix.charpoly_fromBlocks_zero₁₂]
  -- On W₂, μ is not an eigenvalue of f₂, so f₂.charpoly.eval μ ≠ 0
  have hf₂_eval : f₂.charpoly.eval μ ≠ 0 := by
    intro hroot
    let b₂ := Module.finBasis F W₂
    let M := LinearMap.toMatrix b₂ b₂ f₂
    have hdet : (μ • (1 : Matrix _ _ F) - M).det = 0 := by
      have h1 : M.charpoly.eval μ = (μ • (1 : Matrix _ _ F) - M).det := by
        rw [Matrix.charpoly]
        change (Polynomial.evalRingHom μ) M.charmatrix.det = _
        rw [RingHom.map_det]
        congr 1
        ext i j
        by_cases hij : i = j <;> simp [Matrix.charmatrix, hij]
      rw [← h1, LinearMap.charpoly_toMatrix f₂ b₂]
      exact hroot
    obtain ⟨x, hx0, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    let v : W₂ := b₂.equivFun.symm x
    have hv0 : v ≠ 0 := by
      intro h0
      apply hx0
      have := congrArg b₂.equivFun h0
      rwa [LinearEquiv.apply_symm_apply, map_zero] at this
    have hv_eq : f₂ v = μ • v := by
      apply b₂.equivFun.injective
      have hmul : M.mulVec x = μ • x := by
        have hsub : (μ • (1 : Matrix _ _ F) - M).mulVec x = 0 := hMx
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub
        exact hsub.symm
      rw [map_smul]
      have hv_repr : (b₂.repr v : _ → F) = x := b₂.equivFun.apply_symm_apply x
      have h1 := LinearMap.toMatrix_mulVec_repr b₂ b₂ f₂ v
      ext i
      have hi := congrFun h1 i
      have hmi := congrFun hmul i
      simp only [M, hv_repr] at hi hmi
      change b₂.repr (f₂ v) i = μ * b₂.repr v i
      rw [hv_repr]
      exact hi.symm.trans hmi
    have hgv : g v.1 = 0 := by
      have hv_eq' : f v.1 = μ • v.1 := congrArg Subtype.val hv_eq
      simp [g, hv_eq']
    have hv1 : v.1 ∈ W₁ := by
      rw [LinearMap.mem_ker]
      cases hN : N with
      | zero =>
        have : Subsingleton V := Module.finrank_zero_iff.mp hN
        exact Subsingleton.elim _ _
      | succ k =>
        rw [pow_succ, Module.End.mul_apply, hgv, map_zero]
    have hv_zero : v.1 = 0 := by
      have : v.1 ∈ W₁ ⊓ W₂ := ⟨hv1, v.2⟩
      rw [hcompl.disjoint.eq_bot] at this
      exact this
    exact hv0 (Subtype.ext hv_zero)
  -- On W₁, (f₁ - μ • 1) ^ N = 0, so f₁.charpoly = (X - C μ) ^ finrank F W₁
  have hf₁_nil : (f₁ - μ • (1 : Module.End F W₁)) ^ N = 0 := by
    ext ⟨v, hv⟩
    have hpow_sub : ∀ k : ℕ, (((f₁ - μ • (1 : Module.End F W₁)) ^ k) ⟨v, hv⟩).1 = (g ^ k) v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
        simp [f₁, g, ih]
    rw [hpow_sub N]
    exact LinearMap.mem_ker.mp hv
  have hf₁_char : ∀ (d : ℕ) (U : Type) [AddCommGroup U] [Module F U] [Module.Finite F U]
      (h : Module.End F U), Module.finrank F U = d → (h - μ • (1 : Module.End F U)) ^ N = 0 →
      h.charpoly = (X - C μ) ^ d := by
    intro d
    induction d with
    | zero =>
      intro U _ _ _ h hd _
      have hdeg : h.charpoly.natDegree = 0 := by rw [h.charpoly_natDegree, hd]
      rw [pow_zero]
      exact Polynomial.eq_one_of_monic_natDegree_zero h.charpoly_monic hdeg
    | succ d ih =>
      intro U _ _ _ h hd hnil
      -- Find an eigenvector v ≠ 0 of h with eigenvalue μ
      have hker_ne : LinearMap.ker (h - μ • (1 : Module.End F U)) ≠ ⊥ := by
        intro hbot
        have hinj : Function.Injective (h - μ • (1 : Module.End F U)) := LinearMap.ker_eq_bot.mp hbot
        have hpow_inj : Function.Injective ((h - μ • (1 : Module.End F U)) ^ N) := by
          clear hnil
          induction N with
          | zero => exact Function.injective_id
          | succ k ihk =>
            rw [pow_succ']
            exact hinj.comp ihk
        have hsub : Subsingleton U := by
          refine ⟨fun a b => hpow_inj ?_⟩
          simp [hnil]
        have h0 : Module.finrank F U = 0 := Module.finrank_zero_of_subsingleton
        omega
      obtain ⟨v, hv_ker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hv_eig : h v = μ • v := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
          sub_eq_zero] at hv_ker
        exact hv_ker
      let L : Submodule F U := Submodule.span F {v}
      have hL_inv : ∀ u ∈ L, h u ∈ L := by
        intro u hu
        rw [Submodule.mem_span_singleton] at hu ⊢
        obtain ⟨c, rfl⟩ := hu
        exact ⟨c * μ, by rw [map_smul, hv_eig, smul_smul]⟩
      obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl L
      let eU : (L × Q) ≃ₗ[F] U := Submodule.prodEquivOfIsCompl L Q hQ
      let hL : Module.End F L := h.restrict hL_inv
      let pQ : U →ₗ[F] Q := LinearMap.snd F L Q ∘ₗ eU.symm.toLinearMap
      let hQ_end : Module.End F Q := pQ ∘ₗ h ∘ₗ Q.subtype
      have hQ_dim : Module.finrank F Q = d := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq L Q
        rw [hQ.codisjoint.eq_top, hQ.disjoint.eq_bot, finrank_top, finrank_bot, add_zero] at h1
        have hL_dim : Module.finrank F L = 1 := finrank_span_singleton hv0
        omega
      have heU_l : ∀ l : L, eU (l, 0) = l.1 := fun l => add_zero l.1
      have heU_q : ∀ q : Q, eU (0, q) = q.1 := fun q => zero_add q.1
      have hQ_nil : (hQ_end - μ • 1) ^ N = 0 := by
        have hcomm_pQ : ∀ u : U, pQ ((h - μ • 1) u) = (hQ_end - μ • 1) (pQ u) := by
          intro u
          obtain ⟨⟨l, q⟩, rfl⟩ := eU.surjective u
          have hl : pQ (h l.1) = 0 := by
            have : h l.1 = eU (hL l, 0) := (heU_l (hL l)).symm
            rw [this]
            simp [pQ]
          have hpl : pQ l.1 = 0 := by
            rw [← heU_l l]
            simp [pQ]
          have hpq : pQ q.1 = q := by
            rw [← heU_q q]
            simp [pQ]
          have heU_eq : eU (l, q) = l.1 + q.1 := rfl
          rw [heU_eq]
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
            map_add, map_smul, hl, hpl, hpq, smul_zero, sub_zero, zero_add, hQ_end,
            LinearMap.comp_apply, Submodule.coe_subtype]
        have hpow_pQ : ∀ k (u : U),
            pQ (((h - μ • (1 : Module.End F U)) ^ k) u) =
              ((hQ_end - μ • (1 : Module.End F Q)) ^ k) (pQ u) := by
          intro k
          induction k with
          | zero => intro u; simp
          | succ k ihk =>
            intro u
            rw [pow_succ', Module.End.mul_apply, hcomm_pQ, ihk, pow_succ', Module.End.mul_apply]
        ext q
        have hsurj : pQ q.1 = q := by
          rw [← heU_q q]
          simp [pQ]
        rw [← hsurj, ← hpow_pQ N q.1, hnil]
        simp
      have hchar_split : h.charpoly = hL.charpoly * hQ_end.charpoly := by
        let bL := Module.finBasis F L
        let bQ := Module.finBasis F Q
        let b := (bL.prod bQ).map eU
        rw [← LinearMap.charpoly_toMatrix h b, ← LinearMap.charpoly_toMatrix hL bL,
          ← LinearMap.charpoly_toMatrix hQ_end bQ]
        have hmat : LinearMap.toMatrix b b h =
            Matrix.fromBlocks (LinearMap.toMatrix bL bL hL)
              (LinearMap.toMatrix bQ bL ((LinearMap.fst F L Q ∘ₗ eU.symm.toLinearMap) ∘ₗ h ∘ₗ Q.subtype))
              0 (LinearMap.toMatrix bQ bQ hQ_end) := by
          ext (i | i) (j | j)
          · simp only [LinearMap.toMatrix_apply, b, Module.Basis.map_apply, Matrix.fromBlocks_apply₁₁,
              Module.Basis.map_repr, LinearEquiv.trans_apply, Module.Basis.prod_repr_inl]
            have hb : (bL.prod bQ) (Sum.inl j) = (bL j, 0) := by simp
            have hinv : eU.symm (h (bL j).1) = (hL (bL j), 0) := by
              apply eU.injective
              rw [LinearEquiv.apply_symm_apply, heU_l]
              rfl
            rw [hb, heU_l, hinv]
          · simp only [LinearMap.toMatrix_apply, b, Module.Basis.map_apply, Matrix.fromBlocks_apply₁₂,
              Module.Basis.map_repr, LinearEquiv.trans_apply, Module.Basis.prod_repr_inl,
              LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe, LinearMap.fst_apply]
            have hb : (bL.prod bQ) (Sum.inr j) = (0, bQ j) := by simp
            rw [hb, heU_q]
          · simp only [LinearMap.toMatrix_apply, b, Module.Basis.map_apply, Matrix.fromBlocks_apply₂₁,
              Matrix.zero_apply, Module.Basis.map_repr, LinearEquiv.trans_apply, Module.Basis.prod_repr_inr]
            have hb : (bL.prod bQ) (Sum.inl j) = (bL j, 0) := by simp
            have hinv : eU.symm (h (bL j).1) = (hL (bL j), 0) := by
              apply eU.injective
              rw [LinearEquiv.apply_symm_apply, heU_l]
              rfl
            rw [hb, heU_l, hinv]
            simp
          · simp only [LinearMap.toMatrix_apply, b, Module.Basis.map_apply, Matrix.fromBlocks_apply₂₂,
              Module.Basis.map_repr, LinearEquiv.trans_apply, Module.Basis.prod_repr_inr,
              hQ_end, pQ, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
              LinearMap.snd_apply]
            have hb : (bL.prod bQ) (Sum.inr j) = (0, bQ j) := by simp
            rw [hb, heU_q]
        rw [hmat, Matrix.charpoly_fromBlocks_zero₂₁]
      have hL_char : hL.charpoly = X - C μ := by
        have hL_eq : hL = μ • 1 := by
          ext ⟨u, hu⟩
          rw [Submodule.mem_span_singleton] at hu
          obtain ⟨c, rfl⟩ := hu
          change h (c • v) = μ • (c • v)
          rw [map_smul, hv_eig, smul_comm]
        rw [hL_eq]
        let bL : Module.Basis (Fin 1) F L := Module.finBasisOfFinrankEq F L (finrank_span_singleton hv0)
        rw [← LinearMap.charpoly_toMatrix _ bL]
        have hmat1 : LinearMap.toMatrix bL bL (μ • (1 : Module.End F L)) = Matrix.scalar (Fin 1) μ := by
          ext i j
          fin_cases i; fin_cases j
          simp [LinearMap.toMatrix_apply]
        rw [hmat1, Matrix.charpoly, Matrix.det_fin_one]
        simp [Matrix.charmatrix]
      rw [hchar_split, hL_char, ih Q hQ_end hQ_dim hQ_nil, pow_succ']
  rw [hW₁_eq, hchar_mul, hf₁_char (Module.finrank F W₁) W₁ f₁ rfl hf₁_nil]
  have hprod0 : (X - C μ) ^ Module.finrank F W₁ * f₂.charpoly ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero μ)) f₂.charpoly_monic.ne_zero
  rw [Polynomial.rootMultiplicity_mul hprod0, Polynomial.rootMultiplicity_X_sub_C_pow,
    Polynomial.rootMultiplicity_eq_zero_iff.mpr fun h => absurd h hf₂_eval, add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_503658.main := by
  intro F _ V _ _ _ f μ
  have h1 : Module.finrank F (f.maxGenEigenspace μ) = f.charpoly.rootMultiplicity μ :=
    finrank_maxGenEigenspace_eq f μ
  have h2 : ∀ k : ℕ, Module.finrank F (f.genEigenspace μ k) ≤ f.charpoly.rootMultiplicity μ := by
    intro k
    rw [← h1]
    exact Submodule.finrank_mono ((f.genEigenspace μ).monotone le_top)
  have h3 : Module.finrank F (f.eigenspace μ) = f.charpoly.rootMultiplicity μ ↔
      f.genEigenspace μ 2 = f.eigenspace μ := by
    constructor
    · intro heq
      have hmax : f.eigenspace μ = f.maxGenEigenspace μ :=
        Submodule.eq_of_le_of_finrank_eq Module.End.eigenspace_le_maxGenEigenspace (heq.trans h1.symm)
      apply le_antisymm
      · rw [hmax]
        exact (f.genEigenspace μ).monotone le_top
      · exact (f.genEigenspace μ).monotone (by decide : (1 : ℕ∞) ≤ 2)
    · intro h2eq
      rw [← h1, genEigenspace_eq_eigenspace_of_two f μ h2eq]
  refine ⟨h1, h2, h3, ?_⟩
  intro hμ
  have hrev : f.charpoly.reverse.rootMultiplicity μ⁻¹ = f.charpoly.rootMultiplicity μ :=
    reverse_rootMultiplicity_inv f.charpoly f.charpoly_monic.ne_zero hμ
  refine ⟨hrev, ?_⟩
  intro M _ _ _ ι hι hμ_img P₀ P₂ hP₀ hP₂
  have hrange : LinearMap.range ι ≤ f.eigenspace μ := by
    rintro _ ⟨x, rfl⟩
    rw [Module.End.mem_eigenspace_iff]
    exact hμ_img x
  have hfin : Module.finrank F M ≤ f.charpoly.reverse.rootMultiplicity μ⁻¹ := by
    rw [hrev]
    calc Module.finrank F M
        = Module.finrank F (LinearMap.range ι) :=
          (LinearEquiv.ofInjective ι hι).finrank_eq
      _ ≤ Module.finrank F (f.eigenspace μ) := Submodule.finrank_mono hrange
      _ ≤ f.charpoly.rootMultiplicity μ := h2 1
  refine ⟨hfin, ?_, ?_⟩
  · exact Polynomial.rootMultiplicity_eq_zero_iff.mpr fun h => absurd h hP₀
  · exact Polynomial.rootMultiplicity_eq_zero_iff.mpr fun h => absurd h hP₂
