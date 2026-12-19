import OMAStatements.S_mo_347052

open OMA.S_mo_347052

namespace OMA.P_mo_347052

open scoped Polynomial

section Openness

private noncomputable def dualToPoly {K : Type*} [Field K] {n k : ℕ}
    (φ : Module.Dual K (Ambient K n)) : CoordinatePolynomial K n k :=
  ∑ c : Fin n, MvPolynomial.C (φ (Pi.single c 1)) * MvPolynomial.X (Sum.inr c)

private lemma evalCoordinates_dualToPoly {K : Type*} [Field K] {n k : ℕ}
    (φ : Module.Dual K (Ambient K n)) (x : IncidenceCoordinates K n k) :
    evalCoordinates (dualToPoly φ) x = φ x.2 := by
  unfold dualToPoly evalCoordinates
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, Sum.elim_inr]
  have hx : x.2 = ∑ c : Fin n, x.2 c • Pi.single c (1 : K) := by
    ext i
    simp [Pi.single_apply]
  conv_rhs => rw [hx]
  simp [map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun c _ => mul_comm _ _

private lemma zariskiOpen_of_subspaces {K : Type*} [Field K] {n k : ℕ}
    (X : Set (IncidenceCoordinates K n k)) (U₁ U₂ : Submodule K (Ambient K n)) :
    ZariskiOpenIn {x ∈ X | x.2 ∉ U₁ ∧ x.2 ∉ U₂} X := by
  refine ⟨{f | ∃ φ₁ ∈ U₁.dualAnnihilator, ∃ φ₂ ∈ U₂.dualAnnihilator,
    f = dualToPoly φ₁ * dualToPoly φ₂}, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx, hU₁, hU₂⟩
    have h1 : ∃ φ₁ ∈ U₁.dualAnnihilator, φ₁ x.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hU₁ ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U₁ x.2).mp h)
    have h2 : ∃ φ₂ ∈ U₂.dualAnnihilator, φ₂ x.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hU₂ ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U₂ x.2).mp h)
    rcases h1 with ⟨φ₁, hφ₁, hne₁⟩
    rcases h2 with ⟨φ₂, hφ₂, hne₂⟩
    refine ⟨hx, dualToPoly φ₁ * dualToPoly φ₂, ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, ?_⟩
    unfold evalCoordinates
    rw [map_mul]
    change evalCoordinates (dualToPoly φ₁) x * evalCoordinates (dualToPoly φ₂) x ≠ 0
    rw [evalCoordinates_dualToPoly, evalCoordinates_dualToPoly]
    exact mul_ne_zero hne₁ hne₂
  · rintro ⟨hx, f, ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩, hne⟩
    unfold evalCoordinates at hne
    rw [map_mul] at hne
    change evalCoordinates (dualToPoly φ₁) x * evalCoordinates (dualToPoly φ₂) x ≠ 0 at hne
    rw [evalCoordinates_dualToPoly, evalCoordinates_dualToPoly] at hne
    refine ⟨hx, ?_, ?_⟩
    · intro hx1
      have : φ₁ x.2 = 0 := (Submodule.mem_dualAnnihilator φ₁).mp hφ₁ x.2 hx1
      simp [this] at hne
    · intro hx2
      have : φ₂ x.2 = 0 := (Submodule.mem_dualAnnihilator φ₂).mp hφ₂ x.2 hx2
      simp [this] at hne

end Openness

section PolyHelpers

private lemma cofinite_poly_eval_zero {K : Type*} [Field K] [Infinite K]
    (P : K[X]) (S : Set K) (hS : Sᶜ.Finite) (hP : ∀ t ∈ S, P.eval t = 0) :
    P.eval 0 = 0 := by
  have hInf : S.Infinite := by
    intro hfin
    have : (Set.univ : Set K).Finite := by
      rw [← Set.union_compl_self S]
      exact hfin.union hS
    exact Set.infinite_univ.not_finite this
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hInf.mono fun t ht => hP t ht)
  simp [hP0]

private lemma evalCoordinates_polyCurve {K : Type*} [Field K] {n k : ℕ}
    (f : CoordinatePolynomial K n k)
    (B : Fin k → Fin n → K[X]) (v : Fin n → K[X]) (t : K) :
    let P : K[X] := MvPolynomial.eval₂ Polynomial.C
      (Sum.elim (fun rc : Fin k × Fin n => B rc.1 rc.2) v) f
    P.eval t = evalCoordinates f (fun r c => (B r c).eval t, fun c => (v c).eval t) := by
  intro P
  have h1 : P.eval t = (Polynomial.evalRingHom t) (MvPolynomial.eval₂ Polynomial.C
      (Sum.elim (fun rc : Fin k × Fin n => B rc.1 rc.2) v) f) := rfl
  rw [h1, MvPolynomial.hom_eval₂]
  unfold evalCoordinates MvPolynomial.eval
  congr 1
  · ext a; simp
  · ext x
    rcases x with rc | c <;> simp

private lemma polyCurve_linearIndependent {K : Type*} [Field K] {n k : ℕ}
    (w : Fin k → Fin n → K[X])
    (hw0 : LinearIndependent K (fun r c => (w r c).eval 0)) :
    ({t : K | LinearIndependent K (fun r c => (w r c).eval t)})ᶜ.Finite := by
  let f : (Fin k → K) →ₗ[K] Ambient K n :=
    Fintype.linearCombination K (fun r c => (w r c).eval 0)
  have hf_ker : LinearMap.ker f = ⊥ := Fintype.linearIndependent_iff.mp hw0 |> fun h =>
    LinearMap.ker_eq_bot'.mpr fun c hc => funext fun r =>
      h c (by simpa [f, Fintype.linearCombination_apply] using hc) r
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective hf_ker
  let φ : Fin k → Module.Dual K (Ambient K n) := fun s => (LinearMap.proj s).comp g
  have hφ : ∀ r s, φ s (fun c => (w r c).eval 0) = if r = s then (1 : K) else 0 := by
    intro r s
    have hgr : g (f (Pi.single r (1 : K))) = Pi.single r (1 : K) := by
      simpa using LinearMap.congr_fun hg (Pi.single r (1 : K))
    have hfr : f (Pi.single r (1 : K)) = fun c => (w r c).eval 0 := by
      simp [f, Fintype.linearCombination_apply]
    rw [hfr] at hgr
    simp [φ, hgr, Pi.single_apply, eq_comm]
  let M : Matrix (Fin k) (Fin k) K[X] :=
    Matrix.of fun r s => ∑ c : Fin n, Polynomial.C (φ s (Pi.single c 1)) * w r c
  have hMeval : ∀ t r s, (M r s).eval t = φ s (fun c => (w r c).eval t) := by
    intro t r s
    have hvec : (fun c => (w r c).eval t) = ∑ c : Fin n, (w r c).eval t • Pi.single c (1 : K) := by
      ext i; simp [Pi.single_apply]
    conv_rhs => rw [hvec]
    simp [M, Polynomial.eval_finsetSum, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hdet0 : M.det.eval 0 = 1 := by
    change (Polynomial.evalRingHom 0) M.det = 1
    rw [RingHom.map_det]
    have hM0 : (Polynomial.evalRingHom 0).mapMatrix M = 1 := by
      ext r s
      simp [hMeval, hφ, Matrix.one_apply]
    rw [hM0, Matrix.det_one]
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hdet0
    exact zero_ne_one hdet0
  have hfin : {t : K | M.det.eval t = 0}.Finite := by
    classical
    have : {t : K | M.det.eval t = 0} = (M.det.roots.toFinset : Set K) := by
      ext t
      simp [Polynomial.mem_roots hdet_ne, Polynomial.IsRoot]
    rw [this]
    exact Finset.finite_toSet _
  refine hfin.subset ?_
  intro t ht
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at ht ⊢
  by_contra hdet_t
  apply ht
  have hMt_det : (M.map (Polynomial.eval t)).det ≠ 0 := by
    have : (M.map (Polynomial.eval t)).det = M.det.eval t := by
      have hm : M.map (Polynomial.eval t) = (Polynomial.evalRingHom t).mapMatrix M := rfl
      rw [hm]
      exact (RingHom.map_det (Polynomial.evalRingHom t) M).symm
    rw [this]
    exact hdet_t
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  let A : Matrix (Fin k) (Fin k) K := M.map (Polynomial.eval t)
  have hc_vec : ∀ s : Fin k, ∑ x : Fin k, c x * A x s = 0 := by
    intro s
    have hsum : (∑ x : Fin k, c x * A x s) =
        φ s (∑ x : Fin k, c x • fun y => (w x y).eval t) := by
      simp [A, hMeval, map_sum, map_smul, smul_eq_mul]
    rw [hsum, hc, map_zero]
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hMt_det
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
  have hinv_sum : ∀ x y : Fin k, ∑ s : Fin k, A x s * A⁻¹ s y = if x = y then 1 else 0 := by
    intro x y
    have hxy := congrFun (congrFun hmul x) y
    simpa [Matrix.mul_apply, Matrix.one_apply] using hxy
  have h0 : ∑ s : Fin k, (∑ x : Fin k, c x * A x s) * A⁻¹ s r = 0 := by
    simp [hc_vec]
  have h1 : (∑ s : Fin k, (∑ x : Fin k, c x * A x s) * A⁻¹ s r) = c r := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hinv_sum, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [h1] at h0
  exact h0

private lemma poly_nonzero_cofinite {K : Type*} [Field K]
    (P : K[X]) (hP0 : P.eval 0 ≠ 0) :
    {t : K | P.eval t ≠ 0}ᶜ.Finite := by
  have hP : P ≠ 0 := by
    intro h
    rw [h, Polynomial.eval_zero] at hP0
    exact hP0 rfl
  classical
  have : {t : K | P.eval t ≠ 0}ᶜ = (P.roots.toFinset : Set K) := by
    ext t
    simp [Polynomial.mem_roots hP, Polynomial.IsRoot]
  rw [this]
  exact Finset.finite_toSet _

end PolyHelpers

section AdaptedBasis

private lemma mem_span_image_fin_iff {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {k : ℕ} (v : Fin k → M) (S : Set (Fin k)) (x : M) :
    x ∈ Submodule.span K (v '' S) ↔
      ∃ c : Fin k → K, (∀ r, c r ≠ 0 → r ∈ S) ∧ ∑ r : Fin k, c r • v r = x := by
  classical
  constructor
  · intro hx
    rw [Submodule.mem_span_image_iff_exists_fun] at hx
    rcases hx with ⟨t, ht, f, hf⟩
    refine ⟨fun r => if hr : r ∈ t then f ⟨r, hr⟩ else 0, fun r hr => ?_, ?_⟩
    · by_cases hrt : r ∈ t
      · exact ht hrt
      · simp [hrt] at hr
    · have h1 : ∑ r : Fin k, (if hr : r ∈ t then f ⟨r, hr⟩ else 0) • v r =
          ∑ r ∈ t, (if hr : r ∈ t then f ⟨r, hr⟩ else 0) • v r := by
        refine (Finset.sum_subset (Finset.subset_univ t) fun r _ hrt => ?_).symm
        simp [hrt]
      rw [h1, ← Finset.sum_coe_sort t (fun r => (if hr : r ∈ t then f ⟨r, hr⟩ else 0) • v r)]
      rw [← hf]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [dif_pos r.2]
  · rintro ⟨c, hc, rfl⟩
    refine Submodule.sum_mem _ fun r _ => ?_
    by_cases hcr : c r = 0
    · simp [hcr]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hc r hcr, rfl⟩)

private lemma exists_adapted_basis_aux {K : Type*} [Field K] {n : ℕ} :
    ∀ (k : ℕ) (L : Type*) [AddCommGroup L] [Module K L] [FiniteDimensional K L]
      (_hk : Module.finrank K L = k)
      (F G : ℕ → Submodule K L)
      (_hFmono : Monotone F) (_hF0 : F 0 = ⊥) (_hFn : F n = ⊤)
      (_hGmono : Monotone G) (_hG0 : G 0 = ⊥) (_hGn : G n = ⊤),
    ∃ (u : Fin k → L) (d m : Fin k → ℕ),
      LinearIndependent K u ∧
      (∀ r, 1 ≤ d r ∧ d r ≤ n ∧ u r ∈ F (d r) ∧ u r ∉ F (d r - 1)) ∧
      (∀ r, 1 ≤ m r ∧ m r ≤ n ∧ u r ∈ G (m r) ∧ u r ∉ G (m r - 1)) ∧
      (∀ x, F x ≤ Submodule.span K (u '' {r | d r ≤ x})) ∧
      (∀ y, G y ≤ Submodule.span K (u '' {r | m r ≤ y})) := by
  intro k
  induction k with
  | zero =>
    intro L _ _ _ hk F G hFmono hF0 hFn hGmono hG0 hGn
    have hLsub : Subsingleton L := Module.finrank_zero_iff.mp hk
    refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, linearIndependent_empty_type,
      fun r => r.elim0, fun r => r.elim0, ?_, ?_⟩
    · intro x z _
      rw [Subsingleton.elim z 0]
      exact Submodule.zero_mem _
    · intro y z _
      rw [Subsingleton.elim z 0]
      exact Submodule.zero_mem _
  | succ k ih =>
    intro L _ _ _ hk F G hFmono hF0 hFn hGmono hG0 hGn
    have hLnt : Nontrivial L := (Module.finrank_pos_iff (R := K) (M := L)).mp (by omega)
    have hFn_ne : F n ≠ ⊥ := by
      rw [hFn]
      exact top_ne_bot
    classical
    have hexF : ∃ d, F d ≠ ⊥ := ⟨n, hFn_ne⟩
    let d₀ : ℕ := Nat.find hexF
    have hd₀_ne : F d₀ ≠ ⊥ := Nat.find_spec hexF
    have hd₀_le : d₀ ≤ n := Nat.find_min' hexF hFn_ne
    have hd₀_pos : 1 ≤ d₀ := by
      by_contra h0
      have hd0 : d₀ = 0 := by omega
      apply hd₀_ne
      rw [hd0, hF0]
    have hd₀_prev : F (d₀ - 1) = ⊥ := by
      by_contra hne
      exact Nat.find_min hexF (by omega : d₀ - 1 < d₀) hne
    have hGn_ne : F d₀ ⊓ G n ≠ ⊥ := by
      rw [hGn, inf_top_eq]
      exact hd₀_ne
    have hexG : ∃ m, F d₀ ⊓ G m ≠ ⊥ := ⟨n, hGn_ne⟩
    let m₀ : ℕ := Nat.find hexG
    have hm₀_ne : F d₀ ⊓ G m₀ ≠ ⊥ := Nat.find_spec hexG
    have hm₀_le : m₀ ≤ n := Nat.find_min' hexG hGn_ne
    have hm₀_pos : 1 ≤ m₀ := by
      by_contra h0
      have hm0 : m₀ = 0 := by omega
      apply hm₀_ne
      rw [hm0, hG0, inf_bot_eq]
    have hm₀_prev : F d₀ ⊓ G (m₀ - 1) = ⊥ := by
      by_contra hne
      exact Nat.find_min hexG (by omega : m₀ - 1 < m₀) hne
    obtain ⟨u₀, hu₀_mem, hu₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm₀_ne
    rcases hu₀_mem with ⟨hu₀F, hu₀G⟩
    have hu₀F_not : u₀ ∉ F (d₀ - 1) := by
      intro hmem
      rw [hd₀_prev] at hmem
      exact hu₀_ne hmem
    have hu₀G_not : u₀ ∉ G (m₀ - 1) := by
      intro hmem
      have : u₀ ∈ F d₀ ⊓ G (m₀ - 1) := ⟨hu₀F, hmem⟩
      rw [hm₀_prev] at this
      exact hu₀_ne this
    let U : Submodule K L := Submodule.span K {u₀}
    let Q := L ⧸ U
    let π : L →ₗ[K] Q := U.mkQ
    have hQdim : Module.finrank K Q = k := by
      have hUdim : Module.finrank K U = 1 := finrank_span_singleton hu₀_ne
      have hadd := Submodule.finrank_quotient_add_finrank U
      change Module.finrank K Q + Module.finrank K U = Module.finrank K L at hadd
      omega
    let F' : ℕ → Submodule K Q := fun x => (F x).map π
    let G' : ℕ → Submodule K Q := fun y => (G y).map π
    have hF'mono : Monotone F' := fun a b hab => Submodule.map_mono (hFmono hab)
    have hF'0 : F' 0 = ⊥ := by simp [F', hF0]
    have hF'n : F' n = ⊤ := by
      simp only [F', hFn, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective U)
    have hG'mono : Monotone G' := fun a b hab => Submodule.map_mono (hGmono hab)
    have hG'0 : G' 0 = ⊥ := by simp [G', hG0]
    have hG'n : G' n = ⊤ := by
      simp only [G', hGn, Submodule.map_top]
      exact LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective U)
    obtain ⟨u', d', m', hu'_ind, hd'prop, hm'prop, hF'span, hG'span⟩ :=
      ih Q hQdim F' G' hF'mono hF'0 hF'n hG'mono hG'0 hG'n
    have h_lift : ∀ r : Fin k, ∃ z : L,
        π z = u' r ∧ z ∈ F (d' r) ∧ z ∉ F (d' r - 1) ∧ z ∈ G (m' r) ∧ z ∉ G (m' r - 1) := by
      intro r
      rcases hd'prop r with ⟨hd'1, hd'n, hu'F, hu'F_not⟩
      rcases hm'prop r with ⟨hm'1, hm'n, hu'G, hu'G_not⟩
      have hd'ge : d₀ ≤ d' r := by
        by_contra hlt
        have hle : d' r ≤ d₀ - 1 := by omega
        have hFbot : F (d' r) = ⊥ := le_bot_iff.mp ((hFmono hle).trans hd₀_prev.le)
        have hu'0 : u' r = 0 := by simpa [F', hFbot] using hu'F
        apply hu'F_not
        rw [hu'0]
        exact Submodule.zero_mem _
      rcases Submodule.mem_map.mp hu'F with ⟨x₁, hx₁F, hx₁π⟩
      rcases Submodule.mem_map.mp hu'G with ⟨x₂, hx₂G, hx₂π⟩
      have hker : x₁ - x₂ ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, hx₁π, hx₂π, sub_self]
      rw [Submodule.ker_mkQ, Submodule.mem_span_singleton] at hker
      rcases hker with ⟨c, hc⟩
      let z := x₁ - c • u₀
      have hz_eq : z = x₂ := by
        dsimp [z]
        rw [hc]
        abel
      have hπz : π z = u' r := by
        have hπc : π (c • u₀) = 0 := by
          rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
          exact Submodule.smul_mem U c (Submodule.subset_span (Set.mem_singleton u₀))
        simp [z, map_sub, hx₁π, hπc]
      refine ⟨z, hπz, Submodule.sub_mem _ hx₁F (Submodule.smul_mem _ c (hFmono hd'ge hu₀F)), ?_,
        by rw [hz_eq]; exact hx₂G, ?_⟩
      · intro hz_prev
        exact hu'F_not (by rw [← hπz]; exact Submodule.mem_map_of_mem hz_prev)
      · intro hz_prev
        exact hu'G_not (by rw [← hπz]; exact Submodule.mem_map_of_mem hz_prev)
    choose u_lift hu_lift_π hu_lift_F hu_lift_Fnot hu_lift_G hu_lift_Gnot using h_lift
    let u : Fin (k + 1) → L := Fin.cons u₀ u_lift
    let d : Fin (k + 1) → ℕ := Fin.cons d₀ d'
    let m : Fin (k + 1) → ℕ := Fin.cons m₀ m'
    refine ⟨u, d, m, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc s
      have hπ0 : ∑ r : Fin k, c r.succ • u' r = 0 := by
        have := congrArg π hc
        simp only [Fin.sum_univ_succ, map_add, map_smul, u, Fin.cons_zero, Fin.cons_succ] at this
        have hπu₀ : π u₀ = 0 := by
          rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
          exact Submodule.subset_span (Set.mem_singleton u₀)
        simpa [hπu₀, hu_lift_π] using this
      have hc_succ : ∀ r : Fin k, c r.succ = 0 := Fintype.linearIndependent_iff.mp hu'_ind _ hπ0
      have hc0 : c 0 = 0 := by
        rw [Fin.sum_univ_succ] at hc
        have : c 0 • u₀ = 0 := by simpa [u, hc_succ] using hc
        rcases smul_eq_zero.mp this with h | h
        · exact h
        · exact absurd h hu₀_ne
      cases s using Fin.cases with
      | zero => exact hc0
      | succ r => exact hc_succ r
    · intro s
      cases s using Fin.cases with
      | zero => exact ⟨hd₀_pos, hd₀_le, hu₀F, hu₀F_not⟩
      | succ r => exact ⟨(hd'prop r).1, (hd'prop r).2.1, hu_lift_F r, hu_lift_Fnot r⟩
    · intro s
      cases s using Fin.cases with
      | zero => exact ⟨hm₀_pos, hm₀_le, hu₀G, hu₀G_not⟩
      | succ r => exact ⟨(hm'prop r).1, (hm'prop r).2.1, hu_lift_G r, hu_lift_Gnot r⟩
    · intro x z hz
      by_cases hx0 : x < d₀
      · have hFx : F x = ⊥ := le_bot_iff.mp ((hFmono (by omega : x ≤ d₀ - 1)).trans hd₀_prev.le)
        rw [hFx] at hz
        simp only [Submodule.mem_bot] at hz
        rw [hz]
        exact Submodule.zero_mem _
      · have hxge : d₀ ≤ x := by omega
        have hπz : π z ∈ F' x := Submodule.mem_map_of_mem hz
        have hspan := hF'span x hπz
        rw [mem_span_image_fin_iff] at hspan
        rcases hspan with ⟨a, ha_supp, ha⟩
        let z₀ : L := ∑ r : Fin k, a r • u_lift r
        have hz₀_mem : z₀ ∈ Submodule.span K (u '' {s | d s ≤ x}) := by
          refine Submodule.sum_mem _ fun r _ => ?_
          by_cases har : a r = 0
          · simp [har]
          · exact Submodule.smul_mem _ (a r) (Submodule.subset_span ⟨r.succ, ha_supp r har, rfl⟩)
        have hker : z - z₀ ∈ LinearMap.ker π := by
          rw [LinearMap.mem_ker, map_sub, ← ha]
          simp [z₀, map_sum, map_smul, hu_lift_π]
        rw [Submodule.ker_mkQ, Submodule.mem_span_singleton] at hker
        rcases hker with ⟨c, hc⟩
        have hcu₀_mem : c • u₀ ∈ Submodule.span K (u '' {s | d s ≤ x}) :=
          Submodule.smul_mem _ c (Submodule.subset_span ⟨0, hxge, rfl⟩)
        have hzeq : z = z₀ + c • u₀ := by rw [hc]; abel
        rw [hzeq]
        exact Submodule.add_mem _ hz₀_mem hcu₀_mem
    · intro y z hz
      have hπz : π z ∈ G' y := Submodule.mem_map_of_mem hz
      have hspan := hG'span y hπz
      rw [mem_span_image_fin_iff] at hspan
      rcases hspan with ⟨a, ha_supp, ha⟩
      let z₀ : L := ∑ r : Fin k, a r • u_lift r
      have hz₀_mem : z₀ ∈ Submodule.span K (u '' {s | m s ≤ y}) := by
        refine Submodule.sum_mem _ fun r _ => ?_
        by_cases har : a r = 0
        · simp [har]
        · exact Submodule.smul_mem _ (a r) (Submodule.subset_span ⟨r.succ, ha_supp r har, rfl⟩)
      have hz₀_G : z₀ ∈ G y := by
        refine Submodule.sum_mem _ fun r _ => ?_
        by_cases har : a r = 0
        · simp [har]
        · exact Submodule.smul_mem _ (a r) (hGmono (ha_supp r har) (hu_lift_G r))
      have hker : z - z₀ ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, ← ha]
        simp [z₀, map_sum, map_smul, hu_lift_π]
      rw [Submodule.ker_mkQ, Submodule.mem_span_singleton] at hker
      rcases hker with ⟨c, hc⟩
      have hzeq : z = z₀ + c • u₀ := by rw [hc]; abel
      by_cases hy0 : y < m₀
      · have hc0 : c = 0 := by
          by_contra hcne
          have hmem : u₀ ∈ G y := by
            have : c • u₀ ∈ G y := by rw [hc]; exact Submodule.sub_mem _ hz hz₀_G
            have hinv := Submodule.smul_mem (G y) c⁻¹ this
            rw [smul_smul, inv_mul_cancel₀ hcne, one_smul] at hinv
            exact hinv
          exact hu₀G_not (hGmono (by omega : y ≤ m₀ - 1) hmem)
        rw [hzeq, hc0, zero_smul, add_zero]
        exact hz₀_mem
      · have hyge : m₀ ≤ y := by omega
        have hcu₀_mem : c • u₀ ∈ Submodule.span K (u '' {s | m s ≤ y}) :=
          Submodule.smul_mem _ c (Submodule.subset_span ⟨0, hyge, rfl⟩)
        rw [hzeq]
        exact Submodule.add_mem _ hz₀_mem hcu₀_mem

private lemma flag_indices_injective {K : Type*} [Field K] {n k : ℕ}
    (F : CompleteFlag K n) (L : Submodule K (Ambient K n))
    (u : Fin k → Ambient K n) (hu_ind : LinearIndependent K u) (hu_L : ∀ r, u r ∈ L)
    (d : Fin k → ℕ) (hd_prop : ∀ r, 1 ≤ d r ∧ d r ≤ n ∧ u r ∈ F.space (d r) ∧ u r ∉ F.space (d r - 1))
    (hFspan : ∀ x, L ⊓ F.space x ≤ Submodule.span K (u '' {r | d r ≤ x})) :
    Function.Injective d := by
  intro r₁ r₂ heq
  by_contra hne
  let δ := d r₁
  have hδ1 : 1 ≤ δ := (hd_prop r₁).1
  have hδn : δ ≤ n := (hd_prop r₁).2.1
  let P : Submodule K (F.space δ) := (F.space (δ - 1)).comap (F.space δ).subtype
  have hP_le : F.space (δ - 1) ≤ F.space δ := F.nested (by omega)
  have hQdim : Module.finrank K (F.space δ ⧸ P) = 1 := by
    have hPdim : Module.finrank K P = δ - 1 := by
      have heqP : P ≃ₗ[K] F.space (δ - 1) :=
        { toFun := fun ⟨⟨v, _⟩, hvm⟩ => ⟨v, hvm⟩
          invFun := fun ⟨v, hv⟩ => ⟨⟨v, hP_le hv⟩, hv⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      rw [LinearEquiv.finrank_eq heqP, F.dimension (δ - 1) (by omega)]
    have hadd := Submodule.finrank_quotient_add_finrank P
    rw [F.dimension δ hδn, hPdim] at hadd
    omega
  let q₁ : F.space δ ⧸ P := P.mkQ ⟨u r₁, (hd_prop r₁).2.2.1⟩
  let q₂ : F.space δ ⧸ P := P.mkQ ⟨u r₂, by simpa [δ, heq] using (hd_prop r₂).2.2.1⟩
  have hdep : ¬ LinearIndependent K (fun b : Fin 2 => if b = 0 then q₁ else q₂) := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, hQdim] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  rcases hdep with ⟨c, hc0, s, hcs⟩
  let a := c 0
  let b := c 1
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    fin_cases s
    · exact Or.inl hcs
    · exact Or.inr hcs
  have hmem_prev : a • u r₁ + b • u r₂ ∈ F.space (δ - 1) := by
    have hq : a • q₁ + b • q₂ = 0 := by simpa [a, b, Fin.sum_univ_two] using hc0
    have hker : a • (⟨u r₁, (hd_prop r₁).2.2.1⟩ : F.space δ) +
        b • ⟨u r₂, by simpa [δ, heq] using (hd_prop r₂).2.2.1⟩ ∈ P := by
      rw [← Submodule.ker_mkQ P, LinearMap.mem_ker, map_add, map_smul, map_smul]
      exact hq
    exact hker
  have hmem_L : a • u r₁ + b • u r₂ ∈ L :=
    Submodule.add_mem _ (Submodule.smul_mem _ a (hu_L r₁)) (Submodule.smul_mem _ b (hu_L r₂))
  have hspan := hFspan (δ - 1) ⟨hmem_L, hmem_prev⟩
  rw [mem_span_image_fin_iff] at hspan
  rcases hspan with ⟨f, hf_supp, hf⟩
  classical
  let g : Fin k → K := fun r =>
    (if r = r₁ then a else 0) + (if r = r₂ then b else 0) - f r
  have hg0 : ∑ r : Fin k, g r • u r = 0 := by
    simp only [g, add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hf, sub_self]
  have hg_zero := Fintype.linearIndependent_iff.mp hu_ind g hg0
  have hr₁_not : f r₁ = 0 := by
    by_contra hne0
    have hle : d r₁ ≤ δ - 1 := hf_supp r₁ hne0
    dsimp [δ] at hle
    omega
  have hr₂_not : f r₂ = 0 := by
    by_contra hne0
    have hle : d r₂ ≤ δ - 1 := hf_supp r₂ hne0
    rw [← heq] at hle
    dsimp [δ] at hle
    omega
  rcases hab with ha | hb
  · exact ha (by simpa [g, hne, hr₁_not] using hg_zero r₁)
  · exact hb (by simpa [g, Ne.symm hne, hr₂_not] using hg_zero r₂)

private lemma exists_adapted_basis {K : Type*} [Field K] {n k : ℕ}
    (V W : CompleteFlag K n) (L : Submodule K (Ambient K n))
    (hL : Module.finrank K L = k) :
    ∃ (u : Fin k → Ambient K n) (d m : Fin k → ℕ),
      LinearIndependent K u ∧
      Submodule.span K (Set.range u) = L ∧
      StrictMono d ∧
      Function.Injective m ∧
      (∀ r, 1 ≤ d r ∧ d r ≤ n ∧ u r ∈ V.space (d r) ∧ u r ∉ V.space (d r - 1)) ∧
      (∀ r, 1 ≤ m r ∧ m r ≤ n ∧ u r ∈ W.space (m r) ∧ u r ∉ W.space (m r - 1)) ∧
      (∀ x, L ⊓ V.space x ≤ Submodule.span K (u '' {r | d r ≤ x})) ∧
      (∀ y, L ⊓ W.space y ≤ Submodule.span K (u '' {r | m r ≤ y})) := by
  let F : ℕ → Submodule K L := fun x => (V.space x).comap L.subtype
  let G : ℕ → Submodule K L := fun y => (W.space y).comap L.subtype
  have hFmono : Monotone F := fun _ _ h => Submodule.comap_mono (V.nested h)
  have hGmono : Monotone G := fun _ _ h => Submodule.comap_mono (W.nested h)
  have hV0 : V.space 0 = ⊥ := by
    have hsub : Subsingleton ↥(V.space 0) :=
      Module.finrank_zero_iff.mp (V.dimension 0 (Nat.zero_le n))
    exact Submodule.ext fun z =>
      ⟨fun hz => congrArg Subtype.val (@Subsingleton.elim ↥(V.space 0) hsub ⟨z, hz⟩ 0),
       fun hz => by rw [hz]; exact Submodule.zero_mem _⟩
  have hVn : V.space n = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [V.dimension n le_rfl, Module.finrank_fin_fun]
  have hW0 : W.space 0 = ⊥ := by
    have hsub : Subsingleton ↥(W.space 0) :=
      Module.finrank_zero_iff.mp (W.dimension 0 (Nat.zero_le n))
    exact Submodule.ext fun z =>
      ⟨fun hz => congrArg Subtype.val (@Subsingleton.elim ↥(W.space 0) hsub ⟨z, hz⟩ 0),
       fun hz => by rw [hz]; exact Submodule.zero_mem _⟩
  have hWn : W.space n = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [W.dimension n le_rfl, Module.finrank_fin_fun]
  obtain ⟨uL, d₀, m₀, huL_ind, hd₀_prop, hm₀_prop, hFspan, hGspan⟩ :=
    exists_adapted_basis_aux (n := n) k L hL F G hFmono (by simp [F, hV0]) (by simp [F, hVn])
      hGmono (by simp [G, hW0]) (by simp [G, hWn])
  let u₀ : Fin k → Ambient K n := fun r => (uL r).1
  have hu₀_ind : LinearIndependent K u₀ := huL_ind.map' L.subtype L.ker_subtype
  have hu₀_span : Submodule.span K (Set.range u₀) = L := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩; exact (uL r).2
    · rw [finrank_span_eq_card hu₀_ind, Fintype.card_fin, hL]
  have hFspan' : ∀ x, L ⊓ V.space x ≤ Submodule.span K (u₀ '' {r | d₀ r ≤ x}) := by
    intro x z ⟨hzL, hzV⟩
    have himg := Submodule.mem_map_of_mem (f := L.subtype) (hFspan x (show (⟨z, hzL⟩ : L) ∈ F x from hzV))
    rw [Submodule.map_span] at himg
    change L.subtype ⟨z, hzL⟩ ∈ Submodule.span K (u₀ '' {r | d₀ r ≤ x})
    convert himg using 2; ext w; simp [u₀]
  have hGspan' : ∀ y, L ⊓ W.space y ≤ Submodule.span K (u₀ '' {r | m₀ r ≤ y}) := by
    intro y z ⟨hzL, hzW⟩
    have himg := Submodule.mem_map_of_mem (f := L.subtype) (hGspan y (show (⟨z, hzL⟩ : L) ∈ G y from hzW))
    rw [Submodule.map_span] at himg
    change L.subtype ⟨z, hzL⟩ ∈ Submodule.span K (u₀ '' {r | m₀ r ≤ y})
    convert himg using 2; ext w; simp [u₀]
  have hd₀_inj : Function.Injective d₀ :=
    flag_indices_injective V L u₀ hu₀_ind (fun r => (uL r).2) d₀ hd₀_prop hFspan'
  have hm₀_inj : Function.Injective m₀ :=
    flag_indices_injective W L u₀ hu₀_ind (fun r => (uL r).2) m₀ hm₀_prop hGspan'
  classical
  let S := Finset.univ.image d₀
  have hScard : S.card = k := by rw [Finset.card_image_of_injective _ hd₀_inj, Finset.card_fin]
  let iso : Fin k ≃o S := S.orderIsoOfFin hScard
  have h_ex : ∀ j : Fin k, ∃ r : Fin k, d₀ r = (iso j).1 := by
    intro j
    have hj_mem : (iso j).1 ∈ S := (iso j).2
    rw [Finset.mem_image] at hj_mem
    rcases hj_mem with ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  choose e he using h_ex
  have he_inj : Function.Injective e := fun j₁ j₂ h =>
    iso.injective (Subtype.ext (by rw [← he j₁, ← he j₂, h]))
  let equiv : Fin k ≃ Fin k :=
    Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨he_inj, rfl⟩)
  refine ⟨u₀ ∘ equiv, d₀ ∘ equiv, m₀ ∘ equiv,
    hu₀_ind.comp equiv equiv.injective,
    by rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]; exact hu₀_span,
    fun j₁ j₂ hj => by change d₀ (e j₁) < d₀ (e j₂); rw [he j₁, he j₂]; exact iso.strictMono hj,
    hm₀_inj.comp equiv.injective,
    fun r => hd₀_prop (equiv r),
    fun r => hm₀_prop (equiv r),
    ?_, ?_⟩
  · intro x z hz
    convert hFspan' x hz using 2; ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
    exact ⟨fun ⟨r, hr, h⟩ => ⟨equiv r, hr, h⟩, fun ⟨r, hr, h⟩ => ⟨equiv.symm r, by simpa using hr, by simp [h]⟩⟩
  · intro y z hz
    convert hGspan' y hz using 2; ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
    exact ⟨fun ⟨r, hr, h⟩ => ⟨equiv r, hr, h⟩, fun ⟨r, hr, h⟩ => ⟨equiv.symm r, by simpa using hr, by simp [h]⟩⟩

end AdaptedBasis

section CurveHelpers

private lemma pivot_strictMono {n k : ℕ} (a : SchubertIndex n k) :
    StrictMono (pivot a) := by
  intro j₁ j₂ hj
  unfold pivot
  have h1 := a.bounded j₁
  have h2 := a.bounded j₂
  have hanti : a.part j₂ ≤ a.part j₁ := a.decreasing hj.le
  have : j₁.val < j₂.val := hj
  omega

private lemma coeff_mem_of_span_image {K : Type*} [Field K] {n k : ℕ}
    (u : Fin k → Ambient K n) (hu_ind : LinearIndependent K u)
    (c : Fin k → K) (v : Ambient K n) (hc : v = ∑ s, c s • u s)
    (S : Set (Fin k)) (hv : v ∈ Submodule.span K (u '' S)) :
    ∀ s, c s ≠ 0 → s ∈ S := by
  intro s hcs
  rw [mem_span_image_fin_iff] at hv
  rcases hv with ⟨f, hf_supp, hf⟩
  let g : Fin k → K := fun r => c r - f r
  have hg0 : ∑ r : Fin k, g r • u r = 0 := by
    simp only [g, sub_smul, Finset.sum_sub_distrib]
    rw [← hc, hf, sub_self]
  have hzs := Fintype.linearIndependent_iff.mp hu_ind g hg0 s
  have hcs_eq : c s = f s := sub_eq_zero.mp hzs
  exact hf_supp s (by rwa [← hcs_eq])

private lemma finrank_inf_le_filter_card {K : Type*} [Field K] {n k : ℕ}
    (L U : Submodule K (Ambient K n)) (u : Fin k → Ambient K n)
    (idx : Fin k → ℕ) (z : ℕ)
    (hspan : L ⊓ U ≤ Submodule.span K (u '' {s | idx s ≤ z})) :
    Module.finrank K ↥(L ⊓ U) ≤ (Finset.univ.filter fun s => idx s ≤ z).card := by
  classical
  have hle := Submodule.finrank_mono hspan
  let S : Finset (Ambient K n) := (Finset.univ.filter fun s => idx s ≤ z).image u
  have himg : u '' {s | idx s ≤ z} = (S : Set (Ambient K n)) := by
    ext w; simp [S]
  rw [himg] at hle
  have hcard : Module.finrank K ↥(Submodule.span K (S : Set (Ambient K n))) ≤ S.card :=
    finrank_span_finset_le_card S
  exact hle.trans (hcard.trans Finset.card_image_le)

private lemma finrank_inf_ge_of_subset {K : Type*} [Field K] {n k : ℕ}
    (F : CompleteFlag K n) (w : Fin k → Ambient K n) (hw_ind : LinearIndependent K w)
    (S : Finset (Fin k)) (d : ℕ) (h_mem : ∀ s ∈ S, w s ∈ F.space d) :
    S.card ≤ Module.finrank K ↥(Submodule.span K (Set.range w) ⊓ F.space d) := by
  have hsub : Submodule.span K (w '' (S : Set (Fin k))) ≤
      Submodule.span K (Set.range w) ⊓ F.space d := by
    rw [Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨Submodule.subset_span (Set.mem_range_self s), h_mem s hs⟩
  have hcard_eq : Module.finrank K ↥(Submodule.span K (w '' (S : Set (Fin k)))) = S.card := by
    have hli : LinearIndependent K (fun s : {s : Fin k // s ∈ S} => w s.1) :=
      hw_ind.comp Subtype.val Subtype.val_injective
    have hsp : Submodule.span K (w '' (S : Set (Fin k))) =
        Submodule.span K (Set.range fun s : {s : Fin k // s ∈ S} => w s.1) := by
      congr 1; ext v; simp
    rw [hsp, finrank_span_eq_card hli, Fintype.card_subtype]
    simp
  have hle := Submodule.finrank_mono hsub
  rwa [hcard_eq] at hle

private lemma card_filter_le_self {k : ℕ} (j : Fin k) :
    (Finset.univ.filter fun s : Fin k => s ≤ j).card = j.val + 1 := by
  have : (Finset.univ.filter fun s : Fin k => s ≤ j).card = (Finset.range (j.val + 1)).card := by
    refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_filter] at hs; exact Finset.mem_range.mpr (Nat.lt_succ_of_le hs.2)
    · intro s₁ _ s₂ _ h; exact Fin.ext h
    · intro y hy; rw [Finset.mem_range] at hy
      exact ⟨⟨y, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]; omega, rfl⟩
  rw [this, Finset.card_range]

private lemma split_transverse {K : Type*} [Field K] {n : ℕ}
    (V W : CompleteFlag K n) (hVW : Transverse V W)
    (m : ℕ) (hm : m ≤ n) (v : Ambient K n) :
    ∃ wL wR : Ambient K n, v = wL + wR ∧ wL ∈ V.space (n - m) ∧ wR ∈ W.space m := by
  have hcompl : V.space (n - m) ⊔ W.space m = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (V.space (n - m)) (W.space m)
    have hbot := hVW (n - m) (by omega)
    have hsub : n - (n - m) = m := by omega
    rw [hsub] at hbot
    rw [hbot, finrank_bot, add_zero, V.dimension (n - m) (by omega),
      W.dimension m hm] at hadd
    rw [Module.finrank_fin_fun]
    omega
  have hmem : v ∈ V.space (n - m) ⊔ W.space m := by rw [hcompl]; trivial
  rw [Submodule.mem_sup] at hmem
  rcases hmem with ⟨wL, hwL, wR, hwR, heq⟩
  exact ⟨wL, wR, heq.symm, hwL, hwR⟩

end CurveHelpers

section CurveConstruction

private lemma curve_out_of_V {K : Type*} [Field K] {n k : ℕ}
    (hkn : k ≤ n) (V W : CompleteFlag K n) (hVW : Transverse V W)
    (a b : SchubertIndex n k) (i : ℕ) (hi : 0 < i) (hik : i < k)
    (x : IncidenceCoordinates K n k)
    (hx : x ∈ incidence V W a b (pivot a ⟨i - 1, by omega⟩) (pivot b ⟨k - i - 1, by omega⟩))
    (hxV : x.2 ∈ V.space (pivot a ⟨i - 1, by omega⟩ - 1)) :
    ∃ (Bpoly : Fin k → Fin n → K[X]) (vpoly : Fin n → K[X]),
      (∀ r c, (Bpoly r c).eval 0 = x.1 r c) ∧
      (∀ c, (vpoly c).eval 0 = x.2 c) ∧
      ({t : K |
        let x' : IncidenceCoordinates K n k :=
          (fun r c => (Bpoly r c).eval t, fun c => (vpoly c).eval t)
        x' ∈ incidence V W a b (pivot a ⟨i - 1, by omega⟩) (pivot b ⟨k - i - 1, by omega⟩) ∧
        x'.2 ∉ V.space (pivot a ⟨i - 1, by omega⟩ - 1)}ᶜ.Finite) := by
  let p := pivot a ⟨i - 1, by omega⟩
  let q := pivot b ⟨k - i - 1, by omega⟩
  change x ∈ incidence V W a b p q at hx
  change x.2 ∈ V.space (p - 1) at hxV
  rcases hx with ⟨hx_ind, hx_a, hx_b, hx_ne, hx_mem, hx_Vp, hx_Wq⟩
  let L := Submodule.span K (Set.range x.1)
  change L ∈ schubertCycle V a at hx_a
  change L ∈ schubertCycle W b at hx_b
  change x.2 ∈ L at hx_mem
  have hp_ge : i ≤ p := by have := a.bounded ⟨i - 1, by omega⟩; dsimp [p, pivot]; omega
  have hp_le : p + 1 ≤ n := by have := a.bounded ⟨i - 1, by omega⟩; dsimp [p, pivot]; omega
  have hq_ge : k - i ≤ q := by have := b.bounded ⟨k - i - 1, by omega⟩; dsimp [q, pivot]; omega
  have hq_le : q + 1 ≤ n := by have := b.bounded ⟨k - i - 1, by omega⟩; dsimp [q, pivot]; omega
  have hpq : n + 2 ≤ p + q := by
    by_contra hle
    have hq_le' : q ≤ n - (p - 1) := by omega
    have hbot : V.space (p - 1) ⊓ W.space q = ⊥ := by
      rw [← le_bot_iff]
      calc V.space (p - 1) ⊓ W.space q
        _ ≤ V.space (p - 1) ⊓ W.space (n - (p - 1)) := inf_le_inf_left _ (W.nested hq_le')
        _ = ⊥ := hVW (p - 1) (by omega)
    have hx_in : x.2 ∈ V.space (p - 1) ⊓ W.space q := ⟨hxV, hx_Wq⟩
    rw [hbot] at hx_in
    exact hx_ne hx_in
  have hex_e : ∃ e : Ambient K n, e ∈ V.space p ∧ e ∈ W.space (n - p + 1) ∧ e ≠ 0 := by
    have hdim : 1 ≤ Module.finrank K ↥(V.space p ⊓ W.space (n - p + 1)) := by
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq (V.space p) (W.space (n - p + 1))
      rw [V.dimension p (by omega), W.dimension (n - p + 1) (by omega)] at hadd
      have hsup : Module.finrank K ↥(V.space p ⊔ W.space (n - p + 1)) ≤ n := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le (V.space p ⊔ W.space (n - p + 1))
      omega
    have hne : V.space p ⊓ W.space (n - p + 1) ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hdim; omega
    obtain ⟨e, ⟨heV, heW⟩, he_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨e, heV, heW, he_ne⟩
  rcases hex_e with ⟨e, heVp, heWnp, he_ne⟩
  have he_not_Vp1 : e ∉ V.space (p - 1) := by
    intro heV1
    have hbot := hVW (p - 1) (by omega)
    have hnp_eq : n - (p - 1) = n - p + 1 := by omega
    have he_in : e ∈ V.space (p - 1) ⊓ W.space (n - (p - 1)) :=
      ⟨heV1, hnp_eq ▸ heWnp⟩
    rw [hbot] at he_in
    exact he_ne he_in
  have he_Wq : e ∈ W.space q := W.nested (by omega : n - p + 1 ≤ q) heWnp
  obtain ⟨u, d, m, hu_ind, hu_span, hd_strict, hm_inj, hd_prop, hm_prop, hFspan, hGspan⟩ :=
    exists_adapted_basis V W L hx_a.1
  have hx1_in_u : ∀ r, ∃ A_row : Fin k → K, x.1 r = ∑ s, A_row s • u s := fun r => by
    have hrL : x.1 r ∈ L := Submodule.subset_span (Set.mem_range_self r)
    rw [← hu_span, Submodule.mem_span_range_iff_exists_fun] at hrL
    rcases hrL with ⟨row, hrow⟩; exact ⟨row, hrow.symm⟩
  choose A hA using hx1_in_u
  have hu_in_x1 : ∀ s, ∃ B_row : Fin k → K, u s = ∑ r, B_row r • x.1 r := fun s => by
    have hsL : u s ∈ L := by rw [← hu_span]; exact Submodule.subset_span (Set.mem_range_self s)
    rw [Submodule.mem_span_range_iff_exists_fun] at hsL
    rcases hsL with ⟨row, hrow⟩; exact ⟨row, hrow.symm⟩
  choose Ainv hAinv using hu_in_x1
  have h_span_transfer : ∀ (w : Fin k → Ambient K n),
      LinearIndependent K w →
      let b : Fin k → Ambient K n := fun r => ∑ s, A r s • w s
      LinearIndependent K b ∧ Submodule.span K (Set.range b) = Submodule.span K (Set.range w) := by
    intro w hw b
    have hAAinv : ∀ s₁ s₂, ∑ r, Ainv s₁ r * A r s₂ = if s₁ = s₂ then 1 else 0 := by
      intro s₁ s₂
      have heq : u s₁ = ∑ s', (∑ r, Ainv s₁ r * A r s') • u s' := by
        calc u s₁ = ∑ r, Ainv s₁ r • x.1 r := hAinv s₁
          _ = ∑ r, Ainv s₁ r • ∑ s', A r s' • u s' := by simp only [hA]
          _ = ∑ s', (∑ r, Ainv s₁ r * A r s') • u s' := by
            simp only [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s' _ => by rw [Finset.sum_smul]
      have h0 : ∑ s', ((∑ r, Ainv s₁ r * A r s') - (if s₁ = s' then 1 else 0)) • u s' = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [← heq, sub_self]
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hu_ind _ h0 s₂)
    have hw_in_b : ∀ s, w s = ∑ r, Ainv s r • b r := fun s => by
      symm
      calc ∑ r, Ainv s r • b r
        _ = ∑ r, Ainv s r • ∑ s', A r s' • w s' := rfl
        _ = ∑ s', (∑ r, Ainv s r * A r s') • w s' := by
          simp only [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s' _ => by rw [Finset.sum_smul]
        _ = ∑ s', (if s = s' then (1 : K) else 0) • w s' :=
          Finset.sum_congr rfl fun s' _ => by rw [hAAinv s s']
        _ = w s := by simp
    refine ⟨?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc s
      have h0 : ∑ s', (∑ r, c r * A r s') • w s' = 0 := by
        calc ∑ s', (∑ r, c r * A r s') • w s'
          _ = ∑ r, c r • ∑ s', A r s' • w s' := by
            simp only [Finset.sum_smul, smul_smul, Finset.smul_sum]; rw [Finset.sum_comm]
          _ = ∑ r, c r • b r := rfl
          _ = 0 := hc
      have hsum := Fintype.linearIndependent_iff.mp hw _ h0
      have hAAinv2 : ∀ r₁ r₂, ∑ s', A r₁ s' * Ainv s' r₂ = if r₁ = r₂ then 1 else 0 := by
        intro r₁ r₂
        have heq : x.1 r₁ = ∑ r', (∑ s', A r₁ s' * Ainv s' r') • x.1 r' := by
          calc x.1 r₁ = ∑ s', A r₁ s' • u s' := hA r₁
            _ = ∑ s', A r₁ s' • ∑ r', Ainv s' r' • x.1 r' := by simp only [hAinv]
            _ = ∑ r', (∑ s', A r₁ s' * Ainv s' r') • x.1 r' := by
              simp only [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun r' _ => by rw [Finset.sum_smul]
        have h0' : ∑ r', ((∑ s', A r₁ s' * Ainv s' r') - (if r₁ = r' then 1 else 0)) • x.1 r' = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [← heq, sub_self]
        exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hx_ind _ h0' r₂)
      calc c s = ∑ r, c r * (if r = s then 1 else 0) := by simp
        _ = ∑ r, c r * ∑ s', A r s' * Ainv s' s :=
          Finset.sum_congr rfl fun r _ => by rw [hAAinv2 r s]
        _ = ∑ s', (∑ r, c r * A r s') * Ainv s' s := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
        _ = 0 := by simp [hsum]
    · apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨r, rfl⟩
        exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self s))
      · rw [Submodule.span_le]; rintro _ ⟨s, rfl⟩; rw [hw_in_b s]
        exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self r))
  obtain ⟨c, hc⟩ := (by
    have hx2L : x.2 ∈ L := hx_mem
    rw [← hu_span, Submodule.mem_span_range_iff_exists_fun] at hx2L
    rcases hx2L with ⟨c, hc⟩
    exact ⟨c, hc.symm⟩ : ∃ c : Fin k → K, x.2 = ∑ s, c s • u s)
  have hc_V : ∀ s, c s ≠ 0 → d s ≤ p - 1 :=
    coeff_mem_of_span_image u hu_ind c x.2 hc {s | d s ≤ p - 1} (hFspan (p - 1) ⟨hx_mem, hxV⟩)
  have hc_W : ∀ s, c s ≠ 0 → m s ≤ q :=
    coeff_mem_of_span_image u hu_ind c x.2 hc {s | m s ≤ q} (hGspan q ⟨hx_mem, hx_Wq⟩)
  have hex_r0 : ∃ r₀ : Fin k, c r₀ ≠ 0 := by
    by_contra h0; push Not at h0; apply hx_ne; rw [hc]; simp [h0]
  have hd_card_le : ∀ z, Module.finrank K ↥(L ⊓ V.space z) ≤ (Finset.univ.filter fun s => d s ≤ z).card :=
    fun z => finrank_inf_le_filter_card L (V.space z) u d z (hFspan z)
  have hm_card_le : ∀ z, Module.finrank K ↥(L ⊓ W.space z) ≤ (Finset.univ.filter fun s => m s ≤ z).card :=
    fun z => finrank_inf_le_filter_card L (W.space z) u m z (hGspan z)
  have hd_le_pivot : ∀ j : Fin k, d j ≤ pivot a j := by
    intro j; by_contra hgt
    have hcard : (Finset.univ.filter fun s => d s ≤ pivot a j).card ≤ j.val := by
      have hsub : Finset.univ.filter (fun s : Fin k => d s ≤ pivot a j) ⊆
          Finset.univ.filter (fun s : Fin k => s.val < j.val) := by
        intro s hs; rw [Finset.mem_filter] at hs ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have : d j ≤ d s := hd_strict.monotone (Nat.le_of_not_lt hge)
        omega
      calc (Finset.univ.filter fun s => d s ≤ pivot a j).card
        _ ≤ (Finset.univ.filter fun s : Fin k => s.val < j.val).card := Finset.card_le_card hsub
        _ = j.val := by
          have : (Finset.univ.filter fun s : Fin k => s.val < j.val).card = (Finset.range j.val).card := by
            refine Finset.card_bij (fun s _ => s.val) ?_ ?_ ?_
            · intro s hs; rw [Finset.mem_filter] at hs; exact Finset.mem_range.mpr hs.2
            · intro s₁ _ s₂ _ h; exact Fin.ext h
            · intro y hy; rw [Finset.mem_range] at hy
              exact ⟨⟨y, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hy, rfl⟩
          rw [this, Finset.card_range]
    have hrank := hx_a.2 j; have hle := hd_card_le (pivot a j); omega
  by_cases hcase0 : ∃ r₁ : Fin k, d r₁ = p ∧ m r₁ ≤ q
  · rcases hcase0 with ⟨r₁, hdr₁, hmr₁⟩
    let Bpoly : Fin k → Fin n → K[X] := fun r c => Polynomial.C (x.1 r c)
    let vpoly : Fin n → K[X] := fun c => Polynomial.C (x.2 c) + Polynomial.X * Polynomial.C (u r₁ c)
    refine ⟨Bpoly, vpoly, fun r c => by simp [Bpoly], fun c => by simp [vpoly], ?_⟩
    have hfin : ({t : K | t ≠ 0})ᶜ.Finite := by
      have : ({t : K | t ≠ 0} : Set K)ᶜ = {(0 : K)} := by ext t; simp
      rw [this]; exact Set.finite_singleton 0
    refine hfin.subset ?_
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at ht ⊢
    by_contra ht0; apply ht
    have hB_eq : (fun r c => (Bpoly r c).eval t) = x.1 := by ext r c; simp [Bpoly]
    have hv_eq : (fun c => (vpoly c).eval t) = x.2 + t • u r₁ := by ext c; simp [vpoly]; ring
    rw [hB_eq, hv_eq]
    have hu_r1_L : u r₁ ∈ L := by rw [← hu_span]; exact Submodule.subset_span (Set.mem_range_self r₁)
    have hu_r1_Vp : u r₁ ∈ V.space p := by rw [← hdr₁]; exact (hd_prop r₁).2.2.1
    have hu_r1_Wq : u r₁ ∈ W.space q := W.nested hmr₁ (hm_prop r₁).2.2.1
    have hv_not : x.2 + t • u r₁ ∉ V.space (p - 1) := by
      intro hmem
      have htu : t • u r₁ ∈ V.space (p - 1) := by simpa using Submodule.sub_mem _ hmem hxV
      have hu_in := Submodule.smul_mem (V.space (p - 1)) t⁻¹ htu
      rw [smul_smul, inv_mul_cancel₀ ht0, one_smul] at hu_in
      rw [← hdr₁] at hu_in; exact (hd_prop r₁).2.2.2 hu_in
    refine ⟨⟨hx_ind, hx_a, hx_b, fun h0 => hv_not (by dsimp at h0; rw [h0]; exact Submodule.zero_mem _),
      Submodule.add_mem _ hx_mem (Submodule.smul_mem _ t hu_r1_L),
      Submodule.add_mem _ hx_Vp (Submodule.smul_mem _ t hu_r1_Vp),
      Submodule.add_mem _ hx_Wq (Submodule.smul_mem _ t hu_r1_Wq)⟩, hv_not⟩
  · let i_idx : Fin k := ⟨i - 1, by omega⟩
    have hdi_le : d i_idx ≤ p := hd_le_pivot i_idx
    have build_from_u : ∀ (upoly : Fin k → Fin n → K[X]) (vpoly : Fin n → K[X]),
        (∀ s c, (upoly s c).eval 0 = u s c) → (∀ c, (vpoly c).eval 0 = x.2 c) →
        ({t : K |
          LinearIndependent K (fun s c => (upoly s c).eval t) ∧
          Submodule.span K (Set.range fun s c => (upoly s c).eval t) ∈ schubertCycle V a ∧
          Submodule.span K (Set.range fun s c => (upoly s c).eval t) ∈ schubertCycle W b ∧
          (fun c => (vpoly c).eval t) ∈ Submodule.span K (Set.range fun s c => (upoly s c).eval t) ∧
          (fun c => (vpoly c).eval t) ∈ V.space p ∧
          (fun c => (vpoly c).eval t) ∈ W.space q ∧
          (fun c => (vpoly c).eval t) ∉ V.space (p - 1)}ᶜ.Finite) →
        ∃ (Bpoly : Fin k → Fin n → K[X]) (vpoly' : Fin n → K[X]),
          (∀ r c, (Bpoly r c).eval 0 = x.1 r c) ∧ (∀ c, (vpoly' c).eval 0 = x.2 c) ∧
          ({t : K |
            let x' : IncidenceCoordinates K n k :=
              (fun r c => (Bpoly r c).eval t, fun c => (vpoly' c).eval t)
            x' ∈ incidence V W a b p q ∧ x'.2 ∉ V.space (p - 1)}ᶜ.Finite) := by
      intro upoly vpoly hu0 hv0 hfin_u
      let Bpoly : Fin k → Fin n → K[X] := fun r c => ∑ s, Polynomial.C (A r s) * upoly s c
      refine ⟨Bpoly, vpoly, ?_, hv0, ?_⟩
      · intro r c; simpa [Bpoly, Polynomial.eval_finsetSum, hu0] using (congrFun (hA r) c).symm
      · refine hfin_u.subset fun t ht => ?_
        simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at ht ⊢
        intro ⟨hu_t_ind, hLt_a, hLt_b, hvt_L, hvt_Vp, hvt_Wq, hvt_not⟩
        apply ht
        have hB_t : (fun r c => (Bpoly r c).eval t) =
            (fun r => ∑ s, A r s • (fun c => (upoly s c).eval t)) := by
          ext r c; simp [Bpoly, Polynomial.eval_finsetSum]
        rw [hB_t]
        have htr := h_span_transfer (fun s c => (upoly s c).eval t) hu_t_ind
        refine ⟨⟨htr.1, by simpa [htr.2] using hLt_a, by simpa [htr.2] using hLt_b,
          fun h0 => hvt_not (by dsimp at h0; rw [h0]; exact Submodule.zero_mem _),
          by simpa [htr.2] using hvt_L, hvt_Vp, hvt_Wq⟩, hvt_not⟩
    by_cases hdi_eq : d i_idx = p
    · -- Case 1: d i_idx = p
      have hmi_gt : q < m i_idx := by by_contra hle; exact hcase0 ⟨i_idx, hdi_eq, by omega⟩
      rcases hex_r0 with ⟨r₀, hcr₀⟩
      have hdr₀ : d r₀ ≤ p - 1 := hc_V r₀ hcr₀
      have hmr₀ : m r₀ ≤ q := hc_W r₀ hcr₀
      have hr₀_ne : r₀ ≠ i_idx := fun heq => by rw [heq, hdi_eq] at hdr₀; omega
      obtain ⟨wL, wR, hwi_eq, hwL_V, hwR_W⟩ :=
        split_transverse V W hVW (m r₀) (hm_prop r₀).2.1 (u i_idx)
      have h_nm_lt : n - m r₀ < d r₀ := by
        by_contra hle
        have hbot := hVW (n - m r₀) (by omega)
        have hsub : n - (n - m r₀) = m r₀ := by omega
        rw [hsub] at hbot
        have hu_in : u r₀ ∈ V.space (n - m r₀) ⊓ W.space (m r₀) :=
          ⟨V.nested (by omega) (hd_prop r₀).2.2.1, (hm_prop r₀).2.2.1⟩
        rw [hbot] at hu_in
        exact (hd_prop r₀).2.2.2 (by rw [show u r₀ = 0 from hu_in]; exact Submodule.zero_mem _)
      have hwL_Vdr0 : wL ∈ V.space (d r₀) := V.nested (by omega : n - m r₀ ≤ d r₀) hwL_V
      have hwL_Vp1 : wL ∈ V.space (p - 1) := V.nested (by omega : n - m r₀ ≤ p - 1) hwL_V
      have hwR_Vp : wR ∈ V.space p := by
        rw [show wR = u i_idx - wL by rw [hwi_eq]; abel]
        exact Submodule.sub_mem _ (by rw [← hdi_eq]; exact (hd_prop i_idx).2.2.1)
          (V.nested (by omega : p - 1 ≤ p) hwL_Vp1)
      have hwR_not_Vp1 : wR ∉ V.space (p - 1) := fun hmem =>
        (hd_prop i_idx).2.2.2 (by rw [hdi_eq, hwi_eq]; exact Submodule.add_mem _ hwL_Vp1 hmem)
      let upoly : Fin k → Fin n → K[X] := fun s c =>
        if s = r₀ then Polynomial.C (u r₀ c) + Polynomial.X * Polynomial.C (wL c)
        else Polynomial.C (u s c)
      let vpoly : Fin n → K[X] := fun col =>
        Polynomial.C (x.2 col) - Polynomial.X * Polynomial.C (c r₀ * wR col)
      let wWpoly : Fin k → Fin n → K[X] := fun s c =>
        if s = r₀ then Polynomial.C (u r₀ c) - Polynomial.X * Polynomial.C (wR c)
        else Polynomial.C (u s c)
      refine build_from_u upoly vpoly (fun s col => by
        dsimp [upoly]
        by_cases h1 : s = r₀
        · rw [if_pos h1, h1]; simp
        · rw [if_neg h1]; simp) (fun col => by simp [vpoly]) ?_
      have hfin1 := polyCurve_linearIndependent upoly (by
        convert hu_ind using 1; ext s col; dsimp [upoly]
        by_cases h1 : s = r₀
        · rw [if_pos h1, h1]; simp
        · rw [if_neg h1]; simp)
      have hfin2 := polyCurve_linearIndependent wWpoly (by
        convert hu_ind using 1; ext s col; dsimp [wWpoly]
        by_cases h1 : s = r₀
        · rw [if_pos h1, h1]; simp
        · rw [if_neg h1]; simp)
      have hfin3 : ({t : K | t ≠ 0})ᶜ.Finite := by
        have : ({t : K | t ≠ 0} : Set K)ᶜ = {(0 : K)} := by ext t; simp
        rw [this]; exact Set.finite_singleton 0
      refine (hfin1.union (hfin2.union hfin3)).subset ?_
      intro t ht
      simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq] at ht ⊢
      by_contra hbad; push Not at hbad; rcases hbad with ⟨hu_t, hwW_t, ht0⟩; apply ht
      let u_t : Fin k → Ambient K n := fun s c => (upoly s c).eval t
      let wW_t : Fin k → Ambient K n := fun s c => (wWpoly s c).eval t
      let v_t : Ambient K n := fun c => (vpoly c).eval t
      have hu_t_eq : ∀ s, u_t s = if s = r₀ then u r₀ + t • wL else u s :=
        fun s => by ext col; dsimp [u_t, upoly]; split_ifs <;> simp <;> ring
      have hwW_t_eq : ∀ s, wW_t s = if s = r₀ then u r₀ - t • wR else u s :=
        fun s => by ext col; dsimp [wW_t, wWpoly]; split_ifs <;> simp <;> ring
      have hv_t_eq : v_t = x.2 - (t * c r₀) • wR := by ext col; simp [v_t, vpoly]; ring
      have h_span_eq : Submodule.span K (Set.range wW_t) = Submodule.span K (Set.range u_t) := by
        have hu_mem : ∀ s, u_t s ∈ Submodule.span K (Set.range u_t) := fun s => Submodule.subset_span (Set.mem_range_self s)
        have hwW_mem : ∀ s, wW_t s ∈ Submodule.span K (Set.range wW_t) := fun s => Submodule.subset_span (Set.mem_range_self s)
        apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨s, rfl⟩; rw [hwW_t_eq s]
          split_ifs with hs
          · rw [show u r₀ - t • wR = (u r₀ + t • wL) - t • u i_idx by rw [hwi_eq]; ext col; simp; ring]
            have h1 := hu_mem r₀; rw [hu_t_eq r₀, if_pos rfl] at h1
            have h2 := hu_mem i_idx; rw [hu_t_eq i_idx, if_neg hr₀_ne.symm] at h2
            exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ t h2)
          · have h1 := hu_mem s; rw [hu_t_eq s, if_neg hs] at h1; exact h1
        · rw [Submodule.span_le]; rintro _ ⟨s, rfl⟩; rw [hu_t_eq s]
          split_ifs with hs
          · rw [show u r₀ + t • wL = (u r₀ - t • wR) + t • u i_idx by rw [hwi_eq]; ext col; simp]
            have h1 := hwW_mem r₀; rw [hwW_t_eq r₀, if_pos rfl] at h1
            have h2 := hwW_mem i_idx; rw [hwW_t_eq i_idx, if_neg hr₀_ne.symm] at h2
            exact Submodule.add_mem _ h1 (Submodule.smul_mem _ t h2)
          · have h1 := hwW_mem s; rw [hwW_t_eq s, if_neg hs] at h1; exact h1
      refine ⟨hu_t, ⟨by rw [finrank_span_eq_card hu_t, Fintype.card_fin], fun j => ?_⟩,
        ⟨by rw [finrank_span_eq_card hu_t, Fintype.card_fin], fun j => ?_⟩, ?_, ?_, ?_, ?_⟩
      · refine (hx_a.2 j).trans ((hd_card_le (pivot a j)).trans (finrank_inf_ge_of_subset V u_t hu_t _ (pivot a j) fun s hs => ?_))
        rw [Finset.mem_filter] at hs
        rw [hu_t_eq s]
        split_ifs with hsr
        · rw [hsr] at hs
          exact Submodule.add_mem _ (V.nested hs.2 (hd_prop r₀).2.2.1)
            (Submodule.smul_mem _ t (V.nested hs.2 hwL_Vdr0))
        · exact V.nested hs.2 (hd_prop s).2.2.1
      · change j.val + 1 ≤ Module.finrank K ↥(Submodule.span K (Set.range u_t) ⊓ W.space (pivot b j))
        rw [← h_span_eq]
        refine (hx_b.2 j).trans ((hm_card_le (pivot b j)).trans (finrank_inf_ge_of_subset W wW_t hwW_t _ (pivot b j) fun s hs => ?_))
        rw [Finset.mem_filter] at hs
        rw [hwW_t_eq s]
        split_ifs with hsr
        · rw [hsr] at hs
          exact Submodule.sub_mem _ (W.nested hs.2 (hm_prop r₀).2.2.1)
            (Submodule.smul_mem _ t (W.nested hs.2 hwR_W))
        · exact W.nested hs.2 (hm_prop s).2.2.1
      · change v_t ∈ Submodule.span K (Set.range u_t)
        rw [hv_t_eq]
        have h1 : x.2 - (t * c r₀) • wR =
            (∑ s ∈ Finset.univ.erase r₀, c s • u_t s) + c r₀ • (u_t r₀ - t • u_t i_idx) := by
          have hsum : x.2 = (∑ s ∈ Finset.univ.erase r₀, c s • u s) + c r₀ • u r₀ := by
            rw [hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀), add_comm]
          have h_er : ∑ s ∈ Finset.univ.erase r₀, c s • u_t s =
              ∑ s ∈ Finset.univ.erase r₀, c s • u s :=
            Finset.sum_congr rfl fun s hs => by rw [hu_t_eq s, if_neg (Finset.mem_erase.mp hs).1]
          have h_diff : u_t r₀ - t • u_t i_idx = u r₀ - t • wR := by
            rw [hu_t_eq r₀, if_pos rfl, hu_t_eq i_idx, if_neg hr₀_ne.symm, hwi_eq]; ext col; simp; ring
          rw [h_er, h_diff, hsum]; ext col; simp; ring
        rw [h1]
        exact Submodule.add_mem _ (Submodule.sum_mem _ fun s _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self s)))
          (Submodule.smul_mem _ _ (Submodule.sub_mem _
            (Submodule.subset_span (Set.mem_range_self r₀))
            (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i_idx)))))
      · change v_t ∈ V.space p; rw [hv_t_eq]; exact Submodule.sub_mem _ hx_Vp (Submodule.smul_mem _ _ hwR_Vp)
      · change v_t ∈ W.space q; rw [hv_t_eq]; exact Submodule.sub_mem _ hx_Wq (Submodule.smul_mem _ _ (W.nested hmr₀ hwR_W))
      · change v_t ∉ V.space (p - 1); rw [hv_t_eq]; intro hmem
        have htu : (t * c r₀) • wR ∈ V.space (p - 1) := by simpa using Submodule.sub_mem _ hxV hmem
        have hne : t * c r₀ ≠ 0 := mul_ne_zero ht0 hcr₀
        have hwR_mem := Submodule.smul_mem (V.space (p - 1)) (t * c r₀)⁻¹ htu
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at hwR_mem
        exact hwR_not_Vp1 hwR_mem
    · -- Case 2: d i_idx ≤ p - 1
      have hdi_le_p1 : d i_idx ≤ p - 1 := by omega
      have h_np1_le_m : ∀ s : Fin k, d s ≤ p - 1 → n - p + 1 ≤ m s := by
        intro s hds; by_contra hlt
        have hbot := hVW (d s) (hd_prop s).2.1
        have hu_in : u s ∈ V.space (d s) ⊓ W.space (n - d s) :=
          ⟨(hd_prop s).2.2.1, W.nested (by omega) (hm_prop s).2.2.1⟩
        rw [hbot] at hu_in
        exact (hd_prop s).2.2.2 (by rw [show u s = 0 from hu_in]; exact Submodule.zero_mem _)
      by_cases hmi_le : m i_idx ≤ q
      · -- Subcase 2a: m i_idx ≤ q
        have he_Wmi : e ∈ W.space (m i_idx) := W.nested (h_np1_le_m i_idx hdi_le_p1) heWnp
        let upoly : Fin k → Fin n → K[X] := fun s c =>
          if s = i_idx then Polynomial.C (u i_idx c) + Polynomial.X * Polynomial.C (e c)
          else Polynomial.C (u s c)
        classical
        let vpoly : Fin n → K[X] :=
          if c i_idx ≠ 0 then
            fun col => Polynomial.C (x.2 col) + Polynomial.X * Polynomial.C (c i_idx * e col)
          else
            fun col => Polynomial.C (x.2 col) + Polynomial.X * Polynomial.C (u i_idx col) +
              Polynomial.X ^ 2 * Polynomial.C (e col)
        refine build_from_u upoly vpoly (fun s col => by
          dsimp [upoly]
          by_cases h1 : s = i_idx
          · rw [if_pos h1, h1]; simp
          · rw [if_neg h1]; simp)
          (fun col => by dsimp [vpoly]; split_ifs <;> simp) ?_
        have hfin1 := polyCurve_linearIndependent upoly (by
          convert hu_ind using 1; ext s col; dsimp [upoly]
          by_cases h1 : s = i_idx
          · rw [if_pos h1, h1]; simp
          · rw [if_neg h1]; simp)
        have hfin2 : ({t : K | t ≠ 0})ᶜ.Finite := by
          have : ({t : K | t ≠ 0} : Set K)ᶜ = {(0 : K)} := by ext t; simp
          rw [this]; exact Set.finite_singleton 0
        refine (hfin1.union hfin2).subset ?_
        intro t ht
        simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq] at ht ⊢
        by_contra hbad; push Not at hbad; rcases hbad with ⟨hu_t, ht0⟩; apply ht
        let u_t : Fin k → Ambient K n := fun s col => (upoly s col).eval t
        let v_t : Ambient K n := fun col => (vpoly col).eval t
        have hu_t_eq : ∀ s, u_t s = if s = i_idx then u i_idx + t • e else u s :=
          fun s => by ext col; dsimp [u_t, upoly]; split_ifs <;> simp <;> ring
        refine ⟨hu_t, ⟨by rw [finrank_span_eq_card hu_t, Fintype.card_fin], fun j => ?_⟩,
          ⟨by rw [finrank_span_eq_card hu_t, Fintype.card_fin], fun j => ?_⟩, ?_, ?_, ?_, ?_⟩
        · by_cases hj : j.val < i - 1
          · have hge := finrank_inf_ge_of_subset V u_t hu_t (Finset.univ.filter fun s : Fin k => s ≤ j) (pivot a j) fun s hs => by
              rw [Finset.mem_filter] at hs
              have hs_ne : s ≠ i_idx := fun heq => by
                rw [heq] at hs; exact absurd (Fin.le_iff_val_le_val.mp hs.2) (by dsimp [i_idx]; omega)
              rw [hu_t_eq s, if_neg hs_ne]
              exact V.nested ((hd_strict.monotone hs.2).trans (hd_le_pivot j)) (hd_prop s).2.2.1
            rwa [card_filter_le_self j] at hge
          · have hp_le_piv : p ≤ pivot a j :=
              (pivot_strictMono a).monotone (Fin.le_iff_val_le_val.mpr (by dsimp [i_idx]; omega))
            refine (hx_a.2 j).trans ((hd_card_le (pivot a j)).trans (finrank_inf_ge_of_subset V u_t hu_t _ (pivot a j) fun s hs => ?_))
            rw [Finset.mem_filter] at hs; rw [hu_t_eq s]
            split_ifs with hsi
            · rw [hsi] at hs
              exact Submodule.add_mem _ (V.nested hs.2 (hd_prop i_idx).2.2.1) (Submodule.smul_mem _ t (V.nested hp_le_piv heVp))
            · exact V.nested hs.2 (hd_prop s).2.2.1
        · refine (hx_b.2 j).trans ((hm_card_le (pivot b j)).trans (finrank_inf_ge_of_subset W u_t hu_t _ (pivot b j) fun s hs => ?_))
          rw [Finset.mem_filter] at hs; rw [hu_t_eq s]
          split_ifs with hsi
          · rw [hsi] at hs
            exact Submodule.add_mem _ (W.nested hs.2 (hm_prop i_idx).2.2.1)
              (Submodule.smul_mem _ t (W.nested hs.2 he_Wmi))
          · exact W.nested hs.2 (hm_prop s).2.2.1
        · change v_t ∈ Submodule.span K (Set.range u_t)
          by_cases hci : c i_idx ≠ 0
          · have hv_t_eq : v_t = x.2 + (t * c i_idx) • e := by
              ext col; dsimp [v_t, vpoly]; rw [if_pos hci]; simp; ring
            have hv_eq : v_t = (∑ s ∈ Finset.univ.erase i_idx, c s • u_t s) + c i_idx • u_t i_idx := by
              have hsum : x.2 = (∑ s ∈ Finset.univ.erase i_idx, c s • u s) + c i_idx • u i_idx := by
                rw [hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ i_idx), add_comm]
              have h_er : ∑ s ∈ Finset.univ.erase i_idx, c s • u_t s =
                  ∑ s ∈ Finset.univ.erase i_idx, c s • u s :=
                Finset.sum_congr rfl fun s hs => by rw [hu_t_eq s, if_neg (Finset.mem_erase.mp hs).1]
              rw [hv_t_eq, h_er, hu_t_eq i_idx, if_pos rfl, hsum]
              ext col; simp; ring
            rw [hv_eq]
            exact Submodule.add_mem _ (Submodule.sum_mem _ fun s _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self s)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i_idx)))
          · push Not at hci
            have hv_t_eq : v_t = x.2 + t • u i_idx + t ^ 2 • e := by
              ext col; dsimp [v_t, vpoly]; rw [if_neg (by simp [hci])]; simp; ring
            have hv_eq : v_t = (∑ s ∈ Finset.univ.erase i_idx, c s • u_t s) + t • u_t i_idx := by
              have hsum : x.2 = ∑ s ∈ Finset.univ.erase i_idx, c s • u s := by
                rw [hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ i_idx), hci, zero_smul, zero_add]
              have h_er : ∑ s ∈ Finset.univ.erase i_idx, c s • u_t s =
                  ∑ s ∈ Finset.univ.erase i_idx, c s • u s :=
                Finset.sum_congr rfl fun s hs => by rw [hu_t_eq s, if_neg (Finset.mem_erase.mp hs).1]
              rw [hv_t_eq, h_er, hu_t_eq i_idx, if_pos rfl, hsum]
              ext col; simp; ring
            rw [hv_eq]
            exact Submodule.add_mem _ (Submodule.sum_mem _ fun s _ =>
              Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self s)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i_idx)))
        · change v_t ∈ V.space p
          by_cases hci : c i_idx ≠ 0
          · have hv_t_eq : v_t = x.2 + (t * c i_idx) • e := by
              ext col; dsimp [v_t, vpoly]; rw [if_pos hci]; simp; ring
            rw [hv_t_eq]
            exact Submodule.add_mem _ hx_Vp (Submodule.smul_mem _ _ heVp)
          · push Not at hci
            have hv_t_eq : v_t = x.2 + t • u i_idx + t ^ 2 • e := by
              ext col; dsimp [v_t, vpoly]; rw [if_neg (by simp [hci])]; simp; ring
            rw [hv_t_eq]
            exact Submodule.add_mem _ (Submodule.add_mem _ hx_Vp
              (Submodule.smul_mem _ _ (V.nested (by omega : d i_idx ≤ p) (hd_prop i_idx).2.2.1)))
              (Submodule.smul_mem _ _ heVp)
        · change v_t ∈ W.space q
          by_cases hci : c i_idx ≠ 0
          · have hv_t_eq : v_t = x.2 + (t * c i_idx) • e := by
              ext col; dsimp [v_t, vpoly]; rw [if_pos hci]; simp; ring
            rw [hv_t_eq]
            exact Submodule.add_mem _ hx_Wq (Submodule.smul_mem _ _ he_Wq)
          · push Not at hci
            have hv_t_eq : v_t = x.2 + t • u i_idx + t ^ 2 • e := by
              ext col; dsimp [v_t, vpoly]; rw [if_neg (by simp [hci])]; simp; ring
            rw [hv_t_eq]
            exact Submodule.add_mem _ (Submodule.add_mem _ hx_Wq
              (Submodule.smul_mem _ _ (W.nested hmi_le (hm_prop i_idx).2.2.1)))
              (Submodule.smul_mem _ _ he_Wq)
        · change v_t ∉ V.space (p - 1)
          by_cases hci : c i_idx ≠ 0
          · have hv_t_eq : v_t = x.2 + (t * c i_idx) • e := by
              ext col; dsimp [v_t, vpoly]; rw [if_pos hci]; simp; ring
            rw [hv_t_eq]
            intro hmem
            have htu : (t * c i_idx) • e ∈ V.space (p - 1) := by simpa using Submodule.sub_mem _ hmem hxV
            have hne : t * c i_idx ≠ 0 := mul_ne_zero ht0 hci
            have he_mem := Submodule.smul_mem (V.space (p - 1)) (t * c i_idx)⁻¹ htu
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at he_mem
            exact he_not_Vp1 he_mem
          · push Not at hci
            have hv_t_eq : v_t = (x.2 + t • u i_idx) + t ^ 2 • e := by
              ext col; dsimp [v_t, vpoly]; rw [if_neg (by simp [hci])]; simp; ring
            rw [hv_t_eq]
            intro hmem
            have hbase : x.2 + t • u i_idx ∈ V.space (p - 1) :=
              Submodule.add_mem _ hxV (Submodule.smul_mem _ t (V.nested hdi_le_p1 (hd_prop i_idx).2.2.1))
            have htu : t ^ 2 • e ∈ V.space (p - 1) := by simpa using Submodule.sub_mem _ hmem hbase
            have hne : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
            have he_mem := Submodule.smul_mem (V.space (p - 1)) (t ^ 2)⁻¹ htu
            rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at he_mem
            exact he_not_Vp1 he_mem
      · -- Subcase 2b: m i_idx > q
        have hmi_gt : q < m i_idx := by omega
        rcases hex_r0 with ⟨r₀, hcr₀⟩
        have hdr₀ : d r₀ ≤ p - 1 := hc_V r₀ hcr₀
        have hmr₀ : m r₀ ≤ q := hc_W r₀ hcr₀
        have hr₀_ne : r₀ ≠ i_idx := fun heq => by rw [heq] at hmr₀; omega
        have hci0 : c i_idx = 0 := by by_contra hne; have := hc_W i_idx hne; omega
        obtain ⟨wL, wR, hwi_eq, hwL_V, hwR_W⟩ :=
          split_transverse V W hVW (m r₀) (hm_prop r₀).2.1 (u i_idx)
        have h_nm_lt : n - m r₀ < d r₀ := by
          by_contra hle
          have hbot := hVW (n - m r₀) (by omega)
          have hsub : n - (n - m r₀) = m r₀ := by omega
          rw [hsub] at hbot
          have hu_in : u r₀ ∈ V.space (n - m r₀) ⊓ W.space (m r₀) :=
            ⟨V.nested (by omega) (hd_prop r₀).2.2.1, (hm_prop r₀).2.2.1⟩
          rw [hbot] at hu_in
          exact (hd_prop r₀).2.2.2 (by rw [show u r₀ = 0 from hu_in]; exact Submodule.zero_mem _)
        have hwL_Vdr0 : wL ∈ V.space (d r₀) := V.nested (by omega : n - m r₀ ≤ d r₀) hwL_V
        have hwL_Vp1 : wL ∈ V.space (p - 1) := V.nested (by omega : n - m r₀ ≤ p - 1) hwL_V
        have hwR_Vp1 : wR ∈ V.space (p - 1) := by
          rw [show wR = u i_idx - wL by rw [hwi_eq]; abel]
          exact Submodule.sub_mem _ (V.nested hdi_le_p1 (hd_prop i_idx).2.2.1) hwL_Vp1
        have he_Wmr0 : e ∈ W.space (m r₀) := W.nested (h_np1_le_m r₀ hdr₀) heWnp
        have he_Wmi : e ∈ W.space (m i_idx) := W.nested (by omega : n - p + 1 ≤ m i_idx) heWnp
        let upoly : Fin k → Fin n → K[X] := fun s col =>
          if s = r₀ then Polynomial.C (u r₀ col) + Polynomial.X * Polynomial.C (wL col)
          else if s = i_idx then Polynomial.C (u i_idx col) + Polynomial.X * Polynomial.C (e col)
          else Polynomial.C (u s col)
        let vpoly : Fin n → K[X] := fun col =>
          Polynomial.C (x.2 col) - Polynomial.X * Polynomial.C (c r₀ * wR col) -
            Polynomial.X ^ 2 * Polynomial.C (c r₀ * e col)
        let wWpoly : Fin k → Fin n → K[X] := fun s col =>
          if s = r₀ then
            Polynomial.C (u r₀ col) - Polynomial.X * Polynomial.C (wR col) -
              Polynomial.X ^ 2 * Polynomial.C (e col)
          else if s = i_idx then Polynomial.C (u i_idx col) + Polynomial.X * Polynomial.C (e col)
          else Polynomial.C (u s col)
        refine build_from_u upoly vpoly (fun s col => by
          dsimp [upoly]
          by_cases h1 : s = r₀
          · rw [if_pos h1, h1]; simp
          · rw [if_neg h1]
            by_cases h2 : s = i_idx
            · rw [if_pos h2, h2]; simp
            · rw [if_neg h2]; simp) (fun col => by simp [vpoly]) ?_
        have hfin1 := polyCurve_linearIndependent upoly (by
          convert hu_ind using 1; ext s col; dsimp [upoly]
          by_cases h1 : s = r₀
          · rw [if_pos h1, h1]; simp
          · rw [if_neg h1]
            by_cases h2 : s = i_idx
            · rw [if_pos h2, h2]; simp
            · rw [if_neg h2]; simp)
        have hfin2 := polyCurve_linearIndependent wWpoly (by
          convert hu_ind using 1; ext s col; dsimp [wWpoly]
          by_cases h1 : s = r₀
          · rw [if_pos h1, h1]; simp
          · rw [if_neg h1]
            by_cases h2 : s = i_idx
            · rw [if_pos h2, h2]; simp
            · rw [if_neg h2]; simp)
        have hfin3 : ({t : K | t ≠ 0})ᶜ.Finite := by
          have : ({t : K | t ≠ 0} : Set K)ᶜ = {(0 : K)} := by ext t; simp
          rw [this]; exact Set.finite_singleton 0
        refine (hfin1.union (hfin2.union hfin3)).subset ?_
        intro t ht
        simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq] at ht ⊢
        by_contra hbad; push Not at hbad; rcases hbad with ⟨hu_t, hwW_t, ht0⟩; apply ht
        let u_t : Fin k → Ambient K n := fun s col => (upoly s col).eval t
        let wW_t : Fin k → Ambient K n := fun s col => (wWpoly s col).eval t
        let v_t : Ambient K n := fun col => (vpoly col).eval t
        have hu_t_eq : ∀ s, u_t s =
            if s = r₀ then u r₀ + t • wL
            else if s = i_idx then u i_idx + t • e
            else u s :=
          fun s => by ext col; dsimp [u_t, upoly]; split_ifs <;> simp <;> ring
        have hwW_t_eq : ∀ s, wW_t s =
            if s = r₀ then u r₀ - t • wR - t ^ 2 • e
            else if s = i_idx then u i_idx + t • e
            else u s :=
          fun s => by ext col; dsimp [wW_t, wWpoly]; split_ifs <;> simp <;> ring
        have hv_t_eq : v_t = x.2 - (t * c r₀) • wR - (t ^ 2 * c r₀) • e := by
          ext col; simp [v_t, vpoly]; ring
        have h_span_eq : Submodule.span K (Set.range wW_t) = Submodule.span K (Set.range u_t) := by
          have hu_mem : ∀ s, u_t s ∈ Submodule.span K (Set.range u_t) := fun s => Submodule.subset_span (Set.mem_range_self s)
          have hwW_mem : ∀ s, wW_t s ∈ Submodule.span K (Set.range wW_t) := fun s => Submodule.subset_span (Set.mem_range_self s)
          apply le_antisymm
          · rw [Submodule.span_le]; rintro _ ⟨s, rfl⟩; rw [hwW_t_eq s]
            split_ifs with hs1 hs2
            · rw [show u r₀ - t • wR - t ^ 2 • e = (u r₀ + t • wL) - t • (u i_idx + t • e) by
                rw [hwi_eq]; ext col; simp; ring]
              have h1 := hu_mem r₀; rw [hu_t_eq r₀, if_pos rfl] at h1
              have h2 := hu_mem i_idx; rw [hu_t_eq i_idx, if_neg hr₀_ne.symm, if_pos rfl] at h2
              exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ t h2)
            · have h1 := hu_mem i_idx; rw [hu_t_eq i_idx, if_neg hr₀_ne.symm, if_pos rfl] at h1
              exact h1
            · have h1 := hu_mem s; rw [hu_t_eq s, if_neg hs1, if_neg hs2] at h1; exact h1
          · rw [Submodule.span_le]; rintro _ ⟨s, rfl⟩; rw [hu_t_eq s]
            split_ifs with hs1 hs2
            · rw [show u r₀ + t • wL = (u r₀ - t • wR - t ^ 2 • e) + t • (u i_idx + t • e) by
                rw [hwi_eq]; ext col; simp; ring]
              have h1 := hwW_mem r₀; rw [hwW_t_eq r₀, if_pos rfl] at h1
              have h2 := hwW_mem i_idx; rw [hwW_t_eq i_idx, if_neg hr₀_ne.symm, if_pos rfl] at h2
              exact Submodule.add_mem _ h1 (Submodule.smul_mem _ t h2)
            · have h1 := hwW_mem i_idx; rw [hwW_t_eq i_idx, if_neg hr₀_ne.symm, if_pos rfl] at h1
              exact h1
            · have h1 := hwW_mem s; rw [hwW_t_eq s, if_neg hs1, if_neg hs2] at h1; exact h1
        refine ⟨hu_t, ⟨by rw [finrank_span_eq_card hu_t, Fintype.card_fin], fun j => ?_⟩,
          ⟨by rw [finrank_span_eq_card hu_t, Fintype.card_fin], fun j => ?_⟩, ?_, ?_, ?_, ?_⟩
        · by_cases hj : j.val < i - 1
          · have hge := finrank_inf_ge_of_subset V u_t hu_t (Finset.univ.filter fun s : Fin k => s ≤ j) (pivot a j) fun s hs => by
              rw [Finset.mem_filter] at hs
              have hs_ne : s ≠ i_idx := fun heq => by
                rw [heq] at hs; exact absurd (Fin.le_iff_val_le_val.mp hs.2) (by dsimp [i_idx]; omega)
              rw [hu_t_eq s]
              split_ifs with hsr
              · rw [hsr] at hs
                exact Submodule.add_mem _
                  (V.nested ((hd_strict.monotone hs.2).trans (hd_le_pivot j)) (hd_prop r₀).2.2.1)
                  (Submodule.smul_mem _ t
                    (V.nested ((hd_strict.monotone hs.2).trans (hd_le_pivot j)) hwL_Vdr0))
              · exact V.nested ((hd_strict.monotone hs.2).trans (hd_le_pivot j)) (hd_prop s).2.2.1
            rwa [card_filter_le_self j] at hge
          · have hp_le_piv : p ≤ pivot a j :=
              (pivot_strictMono a).monotone (Fin.le_iff_val_le_val.mpr (by dsimp [i_idx]; omega))
            refine (hx_a.2 j).trans ((hd_card_le (pivot a j)).trans (finrank_inf_ge_of_subset V u_t hu_t _ (pivot a j) fun s hs => ?_))
            rw [Finset.mem_filter] at hs; rw [hu_t_eq s]
            split_ifs with hsr hsi
            · rw [hsr] at hs
              exact Submodule.add_mem _ (V.nested hs.2 (hd_prop r₀).2.2.1)
                (Submodule.smul_mem _ t (V.nested hs.2 hwL_Vdr0))
            · rw [hsi] at hs
              exact Submodule.add_mem _ (V.nested hs.2 (hd_prop i_idx).2.2.1)
                (Submodule.smul_mem _ t (V.nested hp_le_piv heVp))
            · exact V.nested hs.2 (hd_prop s).2.2.1
        · change j.val + 1 ≤ Module.finrank K ↥(Submodule.span K (Set.range u_t) ⊓ W.space (pivot b j))
          rw [← h_span_eq]
          refine (hx_b.2 j).trans ((hm_card_le (pivot b j)).trans (finrank_inf_ge_of_subset W wW_t hwW_t _ (pivot b j) fun s hs => ?_))
          rw [Finset.mem_filter] at hs; rw [hwW_t_eq s]
          split_ifs with hsr hsi
          · rw [hsr] at hs
            exact Submodule.sub_mem _
              (Submodule.sub_mem _ (W.nested hs.2 (hm_prop r₀).2.2.1)
                (Submodule.smul_mem _ t (W.nested hs.2 hwR_W)))
              (Submodule.smul_mem _ (t ^ 2) (W.nested hs.2 he_Wmr0))
          · rw [hsi] at hs
            exact Submodule.add_mem _ (W.nested hs.2 (hm_prop i_idx).2.2.1)
              (Submodule.smul_mem _ t (W.nested hs.2 he_Wmi))
          · exact W.nested hs.2 (hm_prop s).2.2.1
        · change v_t ∈ Submodule.span K (Set.range u_t)
          have hv_eq : v_t = (∑ s ∈ (Finset.univ.erase r₀).erase i_idx, c s • u_t s) +
              c r₀ • (u_t r₀ - t • u_t i_idx) := by
            have hsum : x.2 = (∑ s ∈ (Finset.univ.erase r₀).erase i_idx, c s • u s) + c r₀ • u r₀ := by
              rw [hc, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr₀_ne.symm, Finset.mem_univ i_idx⟩),
                hci0, zero_smul, zero_add, add_comm]
            have h_er : ∑ s ∈ (Finset.univ.erase r₀).erase i_idx, c s • u_t s =
                ∑ s ∈ (Finset.univ.erase r₀).erase i_idx, c s • u s := by
              refine Finset.sum_congr rfl fun s hs => ?_
              have hne1 : s ≠ i_idx := (Finset.mem_erase.mp hs).1
              have hne2 : s ≠ r₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
              rw [hu_t_eq s, if_neg hne2, if_neg hne1]
            have h_diff : u_t r₀ - t • u_t i_idx = u r₀ - t • wR - t ^ 2 • e := by
              rw [hu_t_eq r₀, if_pos rfl, hu_t_eq i_idx, if_neg hr₀_ne.symm, if_pos rfl, hwi_eq]
              ext col; simp; ring
            rw [hv_t_eq, h_er, h_diff, hsum]
            ext col; simp; ring
          rw [hv_eq]
          exact Submodule.add_mem _ (Submodule.sum_mem _ fun s _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self s)))
            (Submodule.smul_mem _ _ (Submodule.sub_mem _
              (Submodule.subset_span (Set.mem_range_self r₀))
              (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i_idx)))))
        · change v_t ∈ V.space p; rw [hv_t_eq]
          exact Submodule.sub_mem _ (Submodule.sub_mem _ hx_Vp
            (Submodule.smul_mem _ _ (V.nested (by omega : p - 1 ≤ p) hwR_Vp1)))
            (Submodule.smul_mem _ _ heVp)
        · change v_t ∈ W.space q; rw [hv_t_eq]
          exact Submodule.sub_mem _ (Submodule.sub_mem _ hx_Wq
            (Submodule.smul_mem _ _ (W.nested hmr₀ hwR_W)))
            (Submodule.smul_mem _ _ he_Wq)
        · change v_t ∉ V.space (p - 1); rw [hv_t_eq]; intro hmem
          have hbase : x.2 - (t * c r₀) • wR ∈ V.space (p - 1) :=
            Submodule.sub_mem _ hxV (Submodule.smul_mem _ _ hwR_Vp1)
          have htu : (t ^ 2 * c r₀) • e ∈ V.space (p - 1) := by
            simpa using Submodule.sub_mem _ hbase hmem
          have hne : t ^ 2 * c r₀ ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht0) hcr₀
          have he_mem := Submodule.smul_mem (V.space (p - 1)) (t ^ 2 * c r₀)⁻¹ htu
          rw [smul_smul, inv_mul_cancel₀ hne, one_smul] at he_mem
          exact he_not_Vp1 he_mem

end CurveConstruction

section Density

private lemma transverse_symm {K : Type*} [Field K] {n : ℕ} {V W : CompleteFlag K n}
    (hVW : Transverse V W) : Transverse W V := by
  intro d hd
  have := hVW (n - d) (by omega)
  have hsub : n - (n - d) = d := by omega
  rw [hsub, inf_comm] at this
  exact this

private lemma incidence_symm {K : Type*} [Field K] {n k : ℕ}
    (V W : CompleteFlag K n) (a b : SchubertIndex n k) (p q : ℕ) :
    incidence W V b a q p = incidence V W a b p q := by
  ext x
  simp only [incidence, Set.mem_ofPred_eq]
  tauto

private lemma zariskiDense_aux {K : Type*} [Field K] [CharZero K]
    {n k : ℕ} (hkn : k ≤ n) (V W : CompleteFlag K n) (hVW : Transverse V W)
    (a b : SchubertIndex n k) (i : ℕ) (hi : 0 < i) (hik : i < k) :
    let p := pivot a ⟨i - 1, by omega⟩
    let q := pivot b ⟨k - i - 1, by omega⟩
    ZariskiDenseIn (restrictedIncidence V W a b p q) (incidence V W a b p q) := by
  intro p q f hf x hx
  have h_notV : ∀ y ∈ incidence V W a b p q, y.2 ∉ V.space (p - 1) → evalCoordinates f y = 0 := by
    intro y hy hyV
    by_cases hyW : y.2 ∈ W.space (q - 1)
    · have hy' : y ∈ incidence W V b a q p := by
        rw [incidence_symm]
        exact hy
      have hp' : q = pivot b ⟨(k - i) - 1, by omega⟩ := rfl
      have hq' : p = pivot a ⟨k - (k - i) - 1, by omega⟩ := by
        have hidx : (⟨i - 1, by omega⟩ : Fin k) = ⟨k - (k - i) - 1, by omega⟩ := by
          ext; dsimp; omega
        dsimp [p]
        rw [hidx]
      obtain ⟨Bpoly, vpoly, hB0, hv0, hfin_curve⟩ :=
        curve_out_of_V hkn W V (transverse_symm hVW) b a (k - i) (by omega) (by omega) y
          (by simpa [← hp', ← hq'] using hy') (by simpa [← hp'] using hyW)
      have hV_dual : ∃ φ ∈ (V.space (p - 1)).dualAnnihilator, φ y.2 ≠ 0 := by
        by_contra h
        push Not at h
        exact hyV ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (V.space (p - 1)) y.2).mp h)
      rcases hV_dual with ⟨φ, hφ_ann, hφ_ne⟩
      let Qφ : K[X] := ∑ c : Fin n, Polynomial.C (φ (Pi.single c 1)) * vpoly c
      have hQφ0 : Qφ.eval 0 ≠ 0 := by
        have hvec : y.2 = ∑ c : Fin n, y.2 c • Pi.single c (1 : K) := by
          ext col; simp [Pi.single_apply]
        have heval : Qφ.eval 0 = φ y.2 := by
          conv_rhs => rw [hvec]
          simp [Qφ, Polynomial.eval_finsetSum, hv0, map_sum, map_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun c _ => mul_comm _ _
        rw [heval]
        exact hφ_ne
      have hfin_φ : {t : K | Qφ.eval t ≠ 0}ᶜ.Finite := poly_nonzero_cofinite Qφ hQφ0
      let Pf : K[X] := MvPolynomial.eval₂ Polynomial.C
        (Sum.elim (fun rc : Fin k × Fin n => Bpoly rc.1 rc.2) vpoly) f
      have hfin_all : ({t : K | Pf.eval t = 0})ᶜ.Finite := by
        refine (hfin_curve.union hfin_φ).subset ?_
        intro t ht
        simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq] at ht ⊢
        by_contra hgood
        push Not at hgood
        rcases hgood with ⟨⟨ht_inc, ht_notW⟩, ht_φ⟩
        apply ht
        let xt : IncidenceCoordinates K n k :=
          (fun r c => (Bpoly r c).eval t, fun c => (vpoly c).eval t)
        have hxt_inc : xt ∈ incidence V W a b p q := by
          rw [← incidence_symm V W a b p q]
          simpa [← hp', ← hq'] using ht_inc
        have hxt_notV : xt.2 ∉ V.space (p - 1) := by
          intro hmem
          apply ht_φ
          have hvec : xt.2 = ∑ c : Fin n, xt.2 c • Pi.single c (1 : K) := by
            ext col; simp [Pi.single_apply]
          have heval : Qφ.eval t = φ xt.2 := by
            conv_rhs => rw [hvec]
            simp [Qφ, xt, Polynomial.eval_finsetSum, map_sum, map_smul, smul_eq_mul]
            refine Finset.sum_congr rfl fun c _ => mul_comm _ _
          rw [heval]
          exact (Submodule.mem_dualAnnihilator φ).mp hφ_ann xt.2 hmem
        have hxt_rest : xt ∈ restrictedIncidence V W a b p q :=
          ⟨hxt_inc, hxt_notV, by simpa [← hp'] using ht_notW⟩
        have hev := evalCoordinates_polyCurve f Bpoly vpoly t
        change Pf.eval t = evalCoordinates f xt at hev
        rw [hev]
        exact hf xt hxt_rest
      have hPf0 := cofinite_poly_eval_zero Pf {t : K | Pf.eval t = 0} hfin_all (fun _ ht => ht)
      have hev0 := evalCoordinates_polyCurve f Bpoly vpoly 0
      change Pf.eval 0 = evalCoordinates f (fun r c => (Bpoly r c).eval 0, fun c => (vpoly c).eval 0) at hev0
      have hxy : (fun r c => (Bpoly r c).eval 0, fun c => (vpoly c).eval 0) = y := by
        ext <;> simp [hB0, hv0]
      rw [hxy] at hev0
      rw [← hev0, hPf0]
    · exact hf y ⟨hy, hyV, hyW⟩
  by_cases hxV : x.2 ∈ V.space (p - 1)
  · obtain ⟨Bpoly, vpoly, hB0, hv0, hfin_curve⟩ :=
      curve_out_of_V hkn V W hVW a b i hi hik x hx hxV
    let Pf : K[X] := MvPolynomial.eval₂ Polynomial.C
      (Sum.elim (fun rc : Fin k × Fin n => Bpoly rc.1 rc.2) vpoly) f
    have hfin_all : ({t : K | Pf.eval t = 0})ᶜ.Finite := by
      refine hfin_curve.subset ?_
      intro t ht
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at ht ⊢
      by_contra hgood
      rcases hgood with ⟨ht_inc, ht_notV⟩
      apply ht
      let xt : IncidenceCoordinates K n k :=
        (fun r c => (Bpoly r c).eval t, fun c => (vpoly c).eval t)
      have hev := evalCoordinates_polyCurve f Bpoly vpoly t
      change Pf.eval t = evalCoordinates f xt at hev
      rw [hev]
      exact h_notV xt ht_inc ht_notV
    have hPf0 := cofinite_poly_eval_zero Pf {t : K | Pf.eval t = 0} hfin_all (fun _ ht => ht)
    have hev0 := evalCoordinates_polyCurve f Bpoly vpoly 0
    change Pf.eval 0 = evalCoordinates f (fun r c => (Bpoly r c).eval 0, fun c => (vpoly c).eval 0) at hev0
    have hxx : (fun r c => (Bpoly r c).eval 0, fun c => (vpoly c).eval 0) = x := by
      ext <;> simp [hB0, hv0]
    rw [hxx] at hev0
    rw [← hev0, hPf0]
  · exact h_notV x hx hxV

end Density

end OMA.P_mo_347052

theorem OMA.solution : type_of% @OMA.S_mo_347052.main := by
  intro K _ _ _ n k hkn V W hVW a b i hi hik p q
  refine ⟨?_, OMA.P_mo_347052.zariskiDense_aux hkn V W hVW a b i hi hik⟩
  exact OMA.P_mo_347052.zariskiOpen_of_subspaces (incidence V W a b p q)
    (V.space (p - 1)) (W.space (q - 1))
