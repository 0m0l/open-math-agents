/-
Proof of MathOverflow 454430 (https://mathoverflow.net/questions/454430)
Credit: @Andyi955
-/
import OMAStatements.S_mo_454430

namespace OMA.P_mo_454430

open OMA.S_mo_454430

/-! ### Section A: Similarity, Polar Duality, and Basic Orbit Lemmas -/

lemma isSimilar_refl {n : ℕ} (P : Set (E n)) : IsSimilar P P :=
  ⟨1, one_pos, LinearIsometryEquiv.refl ℝ (E n), 0, by simp⟩

lemma isSimilar_symm {n : ℕ} {P Q : Set (E n)} (h : IsSimilar P Q) : IsSimilar Q P := by
  rcases h with ⟨c, hc, U, t, rfl⟩
  refine ⟨c⁻¹, inv_pos.mpr hc, U.symm, -(c⁻¹ • U.symm t), ?_⟩
  ext x
  simp only [Set.mem_image]
  constructor
  · intro hx
    refine ⟨c • U x + t, ⟨x, hx, rfl⟩, ?_⟩
    simp [smul_add, smul_smul, inv_mul_cancel₀ hc.ne']
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    have hinv : c⁻¹ • U.symm (c • U z + t) + -(c⁻¹ • U.symm t) = z := by
      simp [smul_add, smul_smul, inv_mul_cancel₀ hc.ne']
    rw [hinv]
    exact hz

lemma isSimilar_trans {n : ℕ} {P Q R : Set (E n)}
    (h1 : IsSimilar P Q) (h2 : IsSimilar Q R) : IsSimilar P R := by
  rcases h1 with ⟨c1, hc1, U1, t1, rfl⟩
  rcases h2 with ⟨c2, hc2, U2, t2, rfl⟩
  refine ⟨c2 * c1, mul_pos hc2 hc1, U1.trans U2, c2 • U2 t1 + t2, ?_⟩
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨z, hz, ?_⟩
    simp [map_add, map_smul, smul_add, mul_smul, add_assoc]
  · rintro ⟨z, hz, rfl⟩
    refine ⟨c1 • U1 z + t1, ⟨z, hz, rfl⟩, ?_⟩
    simp [map_add, map_smul, smul_add, mul_smul, add_assoc]

lemma isSimilar_of_vertices {n : ℕ} {V W : Set (E n)} {c : ℝ} (hc : 0 < c)
    (U : O n) (t : E n) (h : W = (fun x => c • U x + t) '' V) :
    IsSimilar (convexHull ℝ V) (convexHull ℝ W) := by
  let f : E n →ᵃ[ℝ] E n := (c • U.toLinearMap).toAffineMap + AffineMap.const ℝ (E n) t
  refine ⟨c, hc, U, t, ?_⟩
  rw [h]
  change convexHull ℝ (f '' V) = f '' convexHull ℝ V
  exact (AffineMap.image_convexHull f V).symm

lemma polarDual_scale_orth {n : ℕ} (P : Set (E n)) {c : ℝ} (hc : 0 < c) (U : O n) :
    polarDual ((fun x => c • U x) '' P) = (fun y => c⁻¹ • U y) '' polarDual P := by
  ext y
  simp only [polarDual, Set.mem_image]
  constructor
  · intro hy
    refine ⟨c • U.symm y, ?_, ?_⟩
    · intro x hx
      have h1 : inner ℝ (c • U x) y ≤ 1 := hy (c • U x) ⟨x, hx, rfl⟩
      rw [inner_smul_left, RCLike.conj_to_real] at h1
      have h2 : inner ℝ x (c • U.symm y) = c * inner ℝ (U x) y := by
        rw [inner_smul_right]
        have := U.inner_map_map x (U.symm y)
        simp only [LinearIsometryEquiv.apply_symm_apply] at this
        rw [← this]
      linarith
    · simp [smul_smul, inv_mul_cancel₀ hc.ne']
  · rintro ⟨z, hz, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    have h1 : inner ℝ x z ≤ 1 := hz x hx
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, U.inner_map_map]
    have : c * (c⁻¹ * inner ℝ x z) = inner ℝ x z := by
      rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    linarith

lemma isSimilar_polarDual_of_centered {n : ℕ} {P Q : Set (E n)} {c : ℝ} (hc : 0 < c)
    (U : O n) (h : Q = (fun x => c • U x) '' P) :
    IsSimilar (polarDual P) (polarDual Q) := by
  refine ⟨c⁻¹, inv_pos.mpr hc, U, 0, ?_⟩
  rw [h, polarDual_scale_orth P hc U]
  simp

lemma polarDual_crossPolytope (n : ℕ) : polarDual (crossPolytope n) = hypercube n := by
  ext y
  constructor
  · intro hy i
    have h1 : inner ℝ (stdBasis i) y ≤ 1 :=
      hy (stdBasis i) (subset_convexHull ℝ _ ⟨i, Or.inl rfl⟩)
    have h2 : inner ℝ (-stdBasis i) y ≤ 1 :=
      hy (-stdBasis i) (subset_convexHull ℝ _ ⟨i, Or.inr rfl⟩)
    have hi : inner ℝ (stdBasis i) y = y i := by
      rw [stdBasis, ← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_inner]
    rw [inner_neg_left, hi] at h2
    rw [hi] at h1
    exact abs_le.mpr ⟨by linarith, h1⟩
  · intro hy x hx
    have hconv : Convex ℝ {x : E n | inner ℝ x y ≤ 1} := by
      intro a ha b hb u v hu hv huv
      have ha' : inner ℝ a y ≤ 1 := ha
      have hb' : inner ℝ b y ≤ 1 := hb
      show inner ℝ (u • a + v • b) y ≤ 1
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real]
      nlinarith
    have hsub : crossPolytopeVertices n ⊆ {x : E n | inner ℝ x y ≤ 1} := by
      rintro v ⟨i, rfl | rfl⟩
      · show inner ℝ (stdBasis i) y ≤ 1
        have hi : inner ℝ (stdBasis i) y = y i := by
          rw [stdBasis, ← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_inner]
        rw [hi]
        exact (abs_le.mp (hy i)).2
      · show inner ℝ (-stdBasis i) y ≤ 1
        rw [inner_neg_left]
        have hi : inner ℝ (stdBasis i) y = y i := by
          rw [stdBasis, ← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_inner]
        rw [hi]
        linarith [(abs_le.mp (hy i)).1]
    exact convexHull_min hsub hconv hx

lemma stdBasis_apply {n : ℕ} (i j : Fin n) :
    stdBasis i j = if j = i then 1 else 0 := by
  simp [stdBasis]

lemma stdBasis_ne_zero {n : ℕ} (i : Fin n) : stdBasis i ≠ 0 := by
  intro h
  have := congr_fun (congr_arg WithLp.ofLp h) i
  simp [stdBasis] at this

/-! ### Section B: Cross-Polytope, Hypercube, and Regular Simplex (all n >= 3) -/

private lemma nat_le_choose_of_pos_lt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    n ≤ n.choose k := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj
      · simp
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkn) with hjm | hjm
        · rw [hjm]
          simp [Nat.choose_succ_self_right]
        · rw [Nat.choose_succ_succ]
          have h1 : 1 ≤ m.choose j := Nat.choose_pos (by omega)
          have h2 : m ≤ m.choose (j + 1) := ih (by omega) hjm
          have h3 : m.choose j.succ = m.choose (j + 1) := rfl
          omega

private lemma cross_stab_arith {n k : ℕ} (hn : 1 ≤ n) (hkn : k < n) :
    2 ^ k * (Nat.factorial k * Nat.factorial (n - k)) ≤
      2 ^ (n - 1) * Nat.factorial (n - 1) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.sub_zero]
    have hfac : Nat.factorial n = n * Nat.factorial (n - 1) := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    rw [hfac]
    have hpow : n ≤ 2 ^ (n - 1) := by
      cases n with
      | zero => omega
      | succ m =>
        simp only [Nat.add_sub_cancel]
        exact Nat.succ_le_of_lt Nat.lt_two_pow_self
    exact Nat.mul_le_mul_right _ hpow
  · have hch : n ≤ n.choose k := nat_le_choose_of_pos_lt hk hkn
    have hmul : Nat.factorial k * Nat.factorial (n - k) * n.choose k = Nat.factorial n := by
      have h0 := Nat.choose_mul_factorial_mul_factorial (le_of_lt hkn)
      linarith [show Nat.factorial k * Nat.factorial (n - k) * n.choose k =
        n.choose k * Nat.factorial k * Nat.factorial (n - k) by ring]
    have hfac : Nat.factorial n = n * Nat.factorial (n - 1) := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hle : Nat.factorial k * Nat.factorial (n - k) ≤ Nat.factorial (n - 1) := by
      have h1 : Nat.factorial k * Nat.factorial (n - k) * n ≤
          n * Nat.factorial (n - 1) := by
        calc Nat.factorial k * Nat.factorial (n - k) * n
            ≤ Nat.factorial k * Nat.factorial (n - k) * n.choose k :=
              Nat.mul_le_mul_left _ hch
          _ = n * Nat.factorial (n - 1) := by rw [hmul, hfac]
      rw [mul_comm] at h1
      exact Nat.le_of_mul_le_mul_left h1 (by omega)
    have hpow : 2 ^ k ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_le_mul hpow hle

noncomputable def signedPermEquiv {n : ℕ} (s : Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    E n ≃ₗ[ℝ] E n where
  toFun x := WithLp.toLp 2 (fun i => (if s i then (-1 : ℝ) else 1) * x (σ⁻¹ i))
  invFun x := WithLp.toLp 2 (fun i => (if s (σ i) then (-1 : ℝ) else 1) * x (σ i))
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]
  left_inv x := by
    ext i
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    cases s (σ i) <;> simp
  right_inv x := by
    ext i
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    cases s i <;> simp

noncomputable def signedPerm {n : ℕ} (s : Fin n → Bool) (σ : Equiv.Perm (Fin n)) : O n :=
  LinearIsometryEquiv.ofBounds (signedPermEquiv s σ)
    (fun x => by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have h1 : ∀ i : Fin n,
          ‖(if s i then (-1 : ℝ) else 1) * x (σ⁻¹ i)‖ ^ 2 = ‖x (σ⁻¹ i)‖ ^ 2 := by
        intro i; cases s i <;> simp
      change ∑ i : Fin n, ‖(if s i then (-1 : ℝ) else 1) * x (σ⁻¹ i)‖ ^ 2 ≤ _
      simp_rw [h1]
      exact le_of_eq (Equiv.sum_comp σ⁻¹ (fun j => ‖x j‖ ^ 2)))
    (fun x => by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have h1 : ∀ i : Fin n,
          ‖(if s (σ i) then (-1 : ℝ) else 1) * x (σ i)‖ ^ 2 = ‖x (σ i)‖ ^ 2 := by
        intro i; cases s (σ i) <;> simp
      change ∑ i : Fin n, ‖(if s (σ i) then (-1 : ℝ) else 1) * x (σ i)‖ ^ 2 ≤ _
      simp_rw [h1]
      exact le_of_eq (Equiv.sum_comp σ (fun j => ‖x j‖ ^ 2)))

lemma signedPerm_apply {n : ℕ} (s : Fin n → Bool) (σ : Equiv.Perm (Fin n)) (x : E n) (i : Fin n) :
    signedPerm s σ x i = (if s i then (-1 : ℝ) else 1) * x (σ⁻¹ i) := rfl

lemma signedPerm_stdBasis {n : ℕ} (s : Fin n → Bool) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    signedPerm s σ (stdBasis j) = (if s (σ j) then (-1 : ℝ) else 1) • stdBasis (σ j) := by
  ext i
  rw [signedPerm_apply, PiLp.smul_apply, smul_eq_mul, stdBasis_apply, stdBasis_apply]
  by_cases h : i = σ j
  · subst h
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply, ↓reduceIte, mul_one]
  · have h' : σ.symm i ≠ j := by
      intro heq; apply h; rw [← heq, Equiv.apply_symm_apply]
    simp only [Equiv.Perm.inv_def, if_neg h, if_neg h', mul_zero]

lemma signedPerm_injective {n : ℕ} :
    Function.Injective (fun p : (Fin n → Bool) × Equiv.Perm (Fin n) => signedPerm p.1 p.2) := by
  rintro ⟨s1, σ1⟩ ⟨s2, σ2⟩ h
  have hstd : ∀ j, signedPerm s1 σ1 (stdBasis j) = signedPerm s2 σ2 (stdBasis j) :=
    fun j => congr_fun (congr_arg DFunLike.coe h) (stdBasis j)
  have hσ : σ1 = σ2 := by
    ext j
    have hj := congr_fun (congr_arg WithLp.ofLp (hstd j)) (σ1 j)
    rw [signedPerm_stdBasis, signedPerm_stdBasis] at hj
    simp only [PiLp.smul_apply, smul_eq_mul, stdBasis_apply, ↓reduceIte, mul_one] at hj
    by_contra hne
    have hne' : σ1 j ≠ σ2 j := fun heq => hne (congr_arg Fin.val heq)
    rw [if_neg hne', mul_zero] at hj
    cases hs : s1 (σ1 j) <;> rw [hs] at hj <;> norm_num at hj
  subst hσ
  have hs : s1 = s2 := by
    ext i
    have hj := congr_fun (congr_arg WithLp.ofLp (hstd (σ1⁻¹ i))) i
    rw [signedPerm_stdBasis, signedPerm_stdBasis] at hj
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply, PiLp.smul_apply, smul_eq_mul,
      stdBasis_apply, ↓reduceIte, mul_one] at hj
    cases h1 : s1 i <;> cases h2 : s2 i <;> simp [h1, h2] at hj ⊢ <;> norm_num at hj
  simp [hs]

noncomputable def groupBn (n : ℕ) : Subgroup (O n) where
  carrier := Set.range (fun p : (Fin n → Bool) × Equiv.Perm (Fin n) => signedPerm p.1 p.2)
  one_mem' := ⟨(fun _ => false, 1), by ext x i; simp [signedPerm_apply, Equiv.Perm.inv_def, Equiv.Perm.one_def]⟩
  mul_mem' := by
    rintro _ _ ⟨⟨s1, σ1⟩, rfl⟩ ⟨⟨s2, σ2⟩, rfl⟩
    refine ⟨(fun i => xor (s1 i) (s2 (σ1⁻¹ i)), σ1 * σ2), ?_⟩
    ext x i
    change signedPerm (fun i => xor (s1 i) (s2 (σ1⁻¹ i))) (σ1 * σ2) x i =
      signedPerm s1 σ1 (signedPerm s2 σ2 x) i
    simp only [signedPerm_apply, mul_inv_rev, Equiv.Perm.mul_apply]
    cases s1 i <;> cases s2 (σ1⁻¹ i) <;> simp
  inv_mem' := by
    rintro _ ⟨⟨s, σ⟩, rfl⟩
    refine ⟨(fun i => s (σ i), σ⁻¹), ?_⟩
    ext x i
    change signedPerm (fun i => s (σ i)) σ⁻¹ x i = (signedPerm s σ).symm x i
    have hinv : signedPerm (fun i => s (σ i)) σ⁻¹ x = (signedPerm s σ).symm x := by
      apply (signedPerm s σ).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      ext j
      simp only [signedPerm_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      cases s j <;> simp
    exact congr_fun (congr_arg WithLp.ofLp hinv) i

lemma groupBn_finite (n : ℕ) : (groupBn n : Set (O n)).Finite :=
  Set.finite_range _

lemma groupBn_irreducible (n : ℕ) : IsIrreducible (groupBn n) := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]
    have hex : ∃ w ∈ W, w ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hbot (eq_bot_iff.mpr hall)
    rcases hex with ⟨w, hw, hw0⟩
    have hcoord : ∃ i : Fin n, w i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hw0 (by ext i; exact hall i)
    rcases hcoord with ⟨i, hi⟩
    let flipI : O n := signedPerm (fun j => decide (j = i)) 1
    have hflip : flipI ∈ groupBn n := ⟨(fun j => decide (j = i), 1), rfl⟩
    have hdiff : w - flipI w ∈ W := W.sub_mem hw (hW flipI hflip w hw)
    have hdiff_eq : w - flipI w = (2 * w i) • stdBasis i := by
      ext j
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, flipI, signedPerm_apply,
        inv_one, Equiv.Perm.coe_one, id_eq, stdBasis_apply]
      by_cases hji : j = i
      · subst hji; simp; ring
      · simp [hji]
    rw [hdiff_eq] at hdiff
    have hei : stdBasis i ∈ W := by
      have h2 : (2 * w i) ≠ 0 := mul_ne_zero two_ne_zero hi
      have := W.smul_mem (2 * w i)⁻¹ hdiff
      rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
    have hall_e : ∀ j : Fin n, stdBasis j ∈ W := by
      intro j
      let sw : O n := signedPerm (fun _ => false) (Equiv.swap i j)
      have hsw : sw ∈ groupBn n := ⟨(fun _ => false, Equiv.swap i j), rfl⟩
      have := hW sw hsw (stdBasis i) hei
      rw [signedPerm_stdBasis] at this
      simpa using this
    intro x _
    have hx : x = ∑ j : Fin n, x j • stdBasis j := by
      ext k
      simp [stdBasis_apply]
    rw [hx]
    exact W.sum_mem (fun j _ => W.smul_mem (x j) (hall_e j))

lemma groupBn_orbit_e0 {n : ℕ} (hn : 0 < n) :
    {y : E n | ∃ g ∈ groupBn n, g (stdBasis ⟨0, hn⟩) = y} = crossPolytopeVertices n := by
  ext y
  simp only [crossPolytopeVertices]
  constructor
  · rintro ⟨_, ⟨⟨s, σ⟩, rfl⟩, rfl⟩
    rw [signedPerm_stdBasis]
    refine ⟨σ ⟨0, hn⟩, ?_⟩
    cases hs : s (σ ⟨0, hn⟩)
    · left; simp [hs]
    · right; simp [hs]
  · rintro ⟨i, rfl | rfl⟩
    · refine ⟨signedPerm (fun _ => false) (Equiv.swap ⟨0, hn⟩ i),
        ⟨(fun _ => false, Equiv.swap ⟨0, hn⟩ i), rfl⟩, ?_⟩
      rw [signedPerm_stdBasis]
      simp
    · refine ⟨signedPerm (fun _ => true) (Equiv.swap ⟨0, hn⟩ i),
        ⟨(fun _ => true, Equiv.swap ⟨0, hn⟩ i), rfl⟩, ?_⟩
      rw [signedPerm_stdBasis]
      simp

lemma groupBn_hasMaxStab {n : ℕ} (hn : 1 ≤ n) :
    HasMaxStab (groupBn n) (stdBasis ⟨0, hn⟩) := by
  classical
  let e0 : E n := stdBasis ⟨0, hn⟩
  refine ⟨stdBasis_ne_zero ⟨0, hn⟩, ?_⟩
  have hcard_e0 : (pointStab (groupBn n) e0).ncard = 2 ^ (n - 1) * Nat.factorial (n - 1) := by
    let P0 : Finset ((Fin n → Bool) × Equiv.Perm (Fin n)) :=
      Finset.univ.filter (fun p => p.1 ⟨0, hn⟩ = false ∧ p.2 ⟨0, hn⟩ = ⟨0, hn⟩)
    have hset : pointStab (groupBn n) e0 =
        (fun p : (Fin n → Bool) × Equiv.Perm (Fin n) => signedPerm p.1 p.2) '' (P0 : Set _) := by
      ext g
      simp only [pointStab, Set.mem_image, Finset.mem_coe, P0,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨s, σ⟩, rfl⟩, hfix⟩
        have hσ0 : σ ⟨0, hn⟩ = ⟨0, hn⟩ := by
          by_contra hne
          have h0 := congr_fun (congr_arg WithLp.ofLp hfix) (σ ⟨0, hn⟩)
          rw [signedPerm_stdBasis] at h0
          simp only [e0, PiLp.smul_apply, smul_eq_mul, stdBasis_apply, ↓reduceIte,
            mul_one, if_neg hne] at h0
          cases hs : s (σ ⟨0, hn⟩) <;> simp [hs] at h0
        have hs0 : s ⟨0, hn⟩ = false := by
          have h0 := congr_fun (congr_arg WithLp.ofLp hfix) ⟨0, hn⟩
          rw [signedPerm_stdBasis, hσ0] at h0
          simp only [e0, PiLp.smul_apply, smul_eq_mul, stdBasis_apply, ↓reduceIte, mul_one] at h0
          cases hs : s ⟨0, hn⟩
          · rfl
          · simp [hs] at h0; norm_num at h0
        exact ⟨(s, σ), ⟨hs0, hσ0⟩, rfl⟩
      · rintro ⟨⟨s, σ⟩, ⟨hs, hσ⟩, rfl⟩
        refine ⟨⟨(s, σ), rfl⟩, ?_⟩
        rw [signedPerm_stdBasis, hσ, hs]
        simp [e0]
    rw [hset, Set.ncard_image_of_injective _ signedPerm_injective, Set.ncard_coe_finset]
    let S0 : Finset (Fin n → Bool) := Finset.univ.filter (fun s => s ⟨0, hn⟩ = false)
    let Perm0 : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun σ => σ ⟨0, hn⟩ = ⟨0, hn⟩)
    have hP0 : P0 = S0 ×ˢ Perm0 := by
      ext ⟨s, σ⟩; simp [P0, S0, Perm0]
    rw [hP0, Finset.card_product]
    have hS0 : S0.card = 2 ^ (n - 1) := by
      let e : {s : Fin n → Bool // s ⟨0, hn⟩ = false} ≃ ({i : Fin n // i ≠ ⟨0, hn⟩} → Bool) :=
        { toFun := fun s i => s.1 i.1
          invFun := fun f => ⟨fun j => if h : j = ⟨0, hn⟩ then false else f ⟨j, h⟩, by simp⟩
          left_inv := fun ⟨s, hs⟩ => by
            ext j; by_cases h : j = ⟨0, hn⟩ <;> simp [h, hs]
          right_inv := fun f => by ext ⟨j, hj⟩; simp [hj] }
      have hcard : S0.card = Fintype.card {s : Fin n → Bool // s ⟨0, hn⟩ = false} := by
        rw [Fintype.card_subtype]
      rw [hcard, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    have hPerm0 : Perm0.card = Nat.factorial (n - 1) := by
      let e : {σ : Equiv.Perm (Fin n) // σ ⟨0, hn⟩ = ⟨0, hn⟩} ≃
          Equiv.Perm {i : Fin n // i ≠ ⟨0, hn⟩} :=
        { toFun := fun ⟨σ, hσ⟩ =>
            { toFun := fun ⟨i, hi⟩ => ⟨σ i, fun heq => hi (σ.injective (heq.trans hσ.symm))⟩
              invFun := fun ⟨i, hi⟩ => ⟨σ⁻¹ i, fun heq => hi (by
                have h1 := congr_arg σ heq
                simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
                exact h1.trans hσ)⟩
              left_inv := fun ⟨i, _⟩ => by ext; simp
              right_inv := fun ⟨i, _⟩ => by ext; simp }
          invFun := fun τ =>
            ⟨{ toFun := fun i => if h : i = ⟨0, hn⟩ then ⟨0, hn⟩ else (τ ⟨i, h⟩).1
               invFun := fun i => if h : i = ⟨0, hn⟩ then ⟨0, hn⟩ else (τ⁻¹ ⟨i, h⟩).1
               left_inv := fun i => by
                 by_cases h : i = ⟨0, hn⟩
                 · simp [h]
                 · have h2 : (τ ⟨i, h⟩).1 ≠ ⟨0, hn⟩ := (τ ⟨i, h⟩).2
                   simp [h, h2, Equiv.Perm.inv_def]
               right_inv := fun i => by
                 by_cases h : i = ⟨0, hn⟩
                 · simp [h]
                 · have h2 : (τ.symm ⟨i, h⟩).1 ≠ ⟨0, hn⟩ := (τ.symm ⟨i, h⟩).2
                   simp [h, h2, Equiv.Perm.inv_def] }, by simp⟩
          left_inv := fun ⟨σ, hσ⟩ => by
            ext i; by_cases h : i = ⟨0, hn⟩ <;> simp [h, hσ]
          right_inv := fun τ => by
            ext ⟨i, hi⟩; simp [hi] }
      have hcard : Perm0.card = Fintype.card {σ : Equiv.Perm (Fin n) // σ ⟨0, hn⟩ = ⟨0, hn⟩} := by
        rw [Fintype.card_subtype]
      rw [hcard, Fintype.card_congr e, Fintype.card_perm,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    rw [hS0, hPerm0]
  rw [hcard_e0]
  intro y hy
  let Z : Finset (Fin n) := Finset.univ.filter (fun i => y i = 0)
  have hZlt : Z.card < n := by
    have hex : ∃ i : Fin n, i ∉ Z := by
      by_contra hall
      push Not at hall
      apply hy
      ext i
      have hi := hall i
      simp [Z] at hi
      exact hi
    rcases hex with ⟨i, hi⟩
    have hss : Z ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => hi (h ▸ Finset.mem_univ i))
    have := Finset.card_lt_card hss
    simpa using this
  let Py : Finset ((Fin n → Bool) × Equiv.Perm (Fin n)) :=
    Finset.univ.filter (fun p => signedPerm p.1 p.2 y = y)
  have hsety : pointStab (groupBn n) y =
      (fun p : (Fin n → Bool) × Equiv.Perm (Fin n) => signedPerm p.1 p.2) '' (Py : Set _) := by
    ext g
    simp only [pointStab, Set.mem_image, Finset.mem_coe, Py,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨⟨s, σ⟩, rfl⟩, hfix⟩
      exact ⟨(s, σ), hfix, rfl⟩
    · rintro ⟨⟨s, σ⟩, hfix, rfl⟩
      exact ⟨⟨(s, σ), rfl⟩, hfix⟩
  rw [hsety, Set.ncard_image_of_injective _ signedPerm_injective, Set.ncard_coe_finset]
  let f : {p : (Fin n → Bool) × Equiv.Perm (Fin n) // p ∈ Py} →
      ({i : Fin n // i ∈ Z} → Bool) ×
      Equiv.Perm {i : Fin n // i ∈ Z} ×
      Equiv.Perm {i : Fin n // i ∉ Z} := fun ⟨⟨s, σ⟩, hp⟩ =>
    have hfix : signedPerm s σ y = y := by simpa [Py] using hp
    have hZpres : ∀ i, i ∈ Z ↔ σ i ∈ Z := by
      intro i
      have h1 := congr_fun (congr_arg WithLp.ofLp hfix) (σ i)
      rw [signedPerm_apply] at h1
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h1
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
      cases hs : s (σ i) <;> simp [hs] at h1 <;> constructor <;> intro h <;> linarith
    have hZpres_inv : ∀ i, i ∈ Z ↔ σ⁻¹ i ∈ Z := by
      intro i
      have := hZpres (σ⁻¹ i)
      simpa using this.symm
    ( fun ⟨i, _⟩ => s i,
      { toFun := fun ⟨i, hi⟩ => ⟨σ i, (hZpres i).mp hi⟩
        invFun := fun ⟨i, hi⟩ => ⟨σ⁻¹ i, (hZpres_inv i).mp hi⟩
        left_inv := fun ⟨i, _⟩ => by ext; simp
        right_inv := fun ⟨i, _⟩ => by ext; simp },
      { toFun := fun ⟨i, hi⟩ => ⟨σ i, fun h => hi ((hZpres i).mpr h)⟩
        invFun := fun ⟨i, hi⟩ => ⟨σ⁻¹ i, fun h => hi ((hZpres_inv i).mpr h)⟩
        left_inv := fun ⟨i, _⟩ => by ext; simp
        right_inv := fun ⟨i, _⟩ => by ext; simp } )
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨s1, σ1⟩, hp1⟩ ⟨⟨s2, σ2⟩, hp2⟩ heq
    have hfix1 : signedPerm s1 σ1 y = y := by simpa [Py] using hp1
    have hfix2 : signedPerm s2 σ2 y = y := by simpa [Py] using hp2
    have h1 := congr_arg Prod.fst heq
    have h2 := congr_arg (fun x => x.2.1) heq
    have h3 := congr_arg (fun x => x.2.2) heq
    have hσ : σ1 = σ2 := by
      ext i
      by_cases hi : i ∈ Z
      · exact congr_arg Fin.val (congr_arg (fun τ => (τ ⟨i, hi⟩).1) h2)
      · exact congr_arg Fin.val (congr_arg (fun τ => (τ ⟨i, hi⟩).1) h3)
    subst hσ
    have hs : s1 = s2 := by
      ext i
      by_cases hi : i ∈ Z
      · exact congr_fun h1 ⟨i, hi⟩
      · have hyi : y i ≠ 0 := by simpa [Z] using hi
        have he1 := congr_fun (congr_arg WithLp.ofLp hfix1) i
        have he2 := congr_fun (congr_arg WithLp.ofLp hfix2) i
        rw [signedPerm_apply] at he1 he2
        cases hs1 : s1 i <;> cases hs2 : s2 i <;> simp [hs1] at he1 <;> simp [hs2] at he2 <;>
          try rfl
        · exfalso; apply hyi; linarith
        · exfalso; apply hyi; linarith
    ext <;> simp [hs]
  have hle_card : Py.card ≤ 2 ^ Z.card * (Nat.factorial Z.card * Nat.factorial (n - Z.card)) := by
    have h2 := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_perm,
      Fintype.card_coe] at h2
    have hcompl : Fintype.card {i : Fin n // i ∉ Z} = n - Z.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    rw [hcompl] at h2
    exact h2
  exact le_trans hle_card (cross_stab_arith hn hZlt)

lemma recover_cross_and_cube {n : ℕ} (hn : 3 ≤ n) :
    ∃ (Γ : Subgroup (O n)) (x : E n),
      (Γ : Set (O n)).Finite ∧ IsIrreducible Γ ∧ HasMaxStab Γ x ∧
      orbitHull Γ x = crossPolytope n ∧ polarDual (orbitHull Γ x) = hypercube n := by
  refine ⟨groupBn n, stdBasis ⟨0, by omega⟩, groupBn_finite n, groupBn_irreducible n,
    groupBn_hasMaxStab (by omega), ?_, ?_⟩
  · rw [orbitHull, groupBn_orbit_e0 (by omega), crossPolytope]
  · rw [orbitHull, groupBn_orbit_e0 (by omega), ← crossPolytope, polarDual_crossPolytope]

/-! ### Section B2: Regular n-Simplex (all n >= 3) -/

private lemma simplex_stab_arith {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    Nat.factorial m * Nat.factorial (n + 1 - m) ≤ Nat.factorial n := by
  have hch : n + 1 ≤ (n + 1).choose m := nat_le_choose_of_pos_lt hm1 (by omega)
  have hmul : Nat.factorial m * Nat.factorial (n + 1 - m) * (n + 1).choose m =
      Nat.factorial (n + 1) := by
    have h0 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ n + 1)
    linarith [show Nat.factorial m * Nat.factorial (n + 1 - m) * (n + 1).choose m =
      (n + 1).choose m * Nat.factorial m * Nat.factorial (n + 1 - m) by ring]
  have h1 : Nat.factorial m * Nat.factorial (n + 1 - m) * (n + 1) ≤
      (n + 1) * Nat.factorial n := by
    calc Nat.factorial m * Nat.factorial (n + 1 - m) * (n + 1)
        ≤ Nat.factorial m * Nat.factorial (n + 1 - m) * (n + 1).choose m :=
          Nat.mul_le_mul_left _ hch
      _ = (n + 1) * Nat.factorial n := by rw [hmul, Nat.factorial_succ]
  rw [mul_comm] at h1
  exact Nat.le_of_mul_le_mul_left h1 (Nat.succ_pos n)

noncomputable def simplexEmbed (n : ℕ) (x : E n) : E (n + 1) :=
  let r : ℝ := (Real.sqrt ((n : ℝ) + 1))⁻¹
  let β : ℝ := (r - 1) / (n : ℝ)
  let S : ℝ := ∑ i : Fin n, x i
  WithLp.toLp 2 (Fin.snoc (fun i : Fin n => x i + β * S) (-r * S))

lemma simplexEmbed_sum {n : ℕ} (hn : 1 ≤ n) (x : E n) :
    ∑ k : Fin (n + 1), simplexEmbed n x k = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [simplexEmbed, Fin.sum_univ_castSucc, WithLp.ofLp_toLp, Fin.snoc_castSucc,
    Fin.snoc_last, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hn0]
  ring

lemma simplexEmbed_norm_sq {n : ℕ} (hn : 1 ≤ n) (x : E n) :
    ‖simplexEmbed n x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsq : (Real.sqrt ((n : ℝ) + 1)) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt hnp.le
  have hr2 : ((Real.sqrt ((n : ℝ) + 1))⁻¹) ^ 2 = ((n : ℝ) + 1)⁻¹ := by
    rw [inv_pow, hsq]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [simplexEmbed, Fin.sum_univ_castSucc, WithLp.ofLp_toLp, Fin.snoc_castSucc,
    Fin.snoc_last, Real.norm_eq_abs, sq_abs]
  set r : ℝ := (Real.sqrt ((n : ℝ) + 1))⁻¹
  set β : ℝ := (r - 1) / (n : ℝ)
  set S : ℝ := ∑ i : Fin n, x i
  have hexp : ∑ i : Fin n, (x i + β * S) ^ 2 =
      (∑ i : Fin n, x i ^ 2) + 2 * β * S ^ 2 + (n : ℝ) * β ^ 2 * S ^ 2 := by
    have : ∀ i : Fin n, (x i + β * S) ^ 2 = x i ^ 2 + (2 * β * S) * x i + β ^ 2 * S ^ 2 :=
      fun i => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hexp]
  have hcoeff : 2 * β + (n : ℝ) * β ^ 2 + r ^ 2 = 0 := by
    have hnb : (n : ℝ) * β = r - 1 := mul_div_cancel₀ _ hn0
    have h0 : 2 * ((n : ℝ) * β) + ((n : ℝ) * β) ^ 2 + (n : ℝ) * r ^ 2 = 0 := by
      rw [hnb]
      have h1 : 2 * (r - 1) + (r - 1) ^ 2 + (n : ℝ) * r ^ 2 = ((n : ℝ) + 1) * r ^ 2 - 1 := by ring
      rw [h1, hr2, mul_inv_cancel₀ hnp.ne', sub_self]
    have h2 : (n : ℝ) * (2 * β + (n : ℝ) * β ^ 2 + r ^ 2) = 0 := by
      calc (n : ℝ) * (2 * β + (n : ℝ) * β ^ 2 + r ^ 2)
          = 2 * ((n : ℝ) * β) + ((n : ℝ) * β) ^ 2 + (n : ℝ) * r ^ 2 := by ring
        _ = 0 := h0
    exact (mul_eq_zero.mp h2).resolve_left hn0
  calc (∑ i : Fin n, x i ^ 2) + 2 * β * S ^ 2 + (n : ℝ) * β ^ 2 * S ^ 2 + (-r * S) ^ 2
      = (∑ i : Fin n, x i ^ 2) + (2 * β + (n : ℝ) * β ^ 2 + r ^ 2) * S ^ 2 := by ring
    _ = ∑ i : Fin n, x i ^ 2 := by rw [hcoeff, zero_mul, add_zero]

noncomputable def simplexProj (n : ℕ) (w : E (n + 1)) : E n :=
  let r : ℝ := (Real.sqrt ((n : ℝ) + 1))⁻¹
  let β : ℝ := (r - 1) / (n : ℝ)
  WithLp.toLp 2 (fun i : Fin n => w i.castSucc + (β / r) * w (Fin.last n))

noncomputable def simplexProjLM (n : ℕ) : E (n + 1) →ₗ[ℝ] E n where
  toFun := simplexProj n
  map_add' u v := by ext i; simp only [simplexProj, PiLp.add_apply, WithLp.ofLp_toLp]; ring
  map_smul' c u := by
    ext i
    simp only [simplexProj, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, WithLp.ofLp_toLp]
    ring

lemma simplexProj_simplexEmbed {n : ℕ} (hn : 1 ≤ n) (x : E n) :
    simplexProj n (simplexEmbed n x) = x := by
  have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hr0 : (Real.sqrt ((n : ℝ) + 1))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hnp).ne'
  ext i
  simp only [simplexProj, simplexEmbed, WithLp.ofLp_toLp, Fin.snoc_castSucc, Fin.snoc_last]
  field_simp [hr0]
  ring

lemma simplexEmbed_simplexProj {n : ℕ} (hn : 1 ≤ n) (w : E (n + 1))
    (hw : ∑ k : Fin (n + 1), w k = 0) :
    simplexEmbed n (simplexProj n w) = w := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hr0 : (Real.sqrt ((n : ℝ) + 1))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hnp).ne'
  have hsum_cast : ∑ i : Fin n, w i.castSucc = -w (Fin.last n) := by
    rw [Fin.sum_univ_castSucc] at hw
    linarith
  set r : ℝ := (Real.sqrt ((n : ℝ) + 1))⁻¹
  set β : ℝ := (r - 1) / (n : ℝ)
  have hS : ∑ i : Fin n, simplexProj n w i = -w (Fin.last n) / r := by
    have hsp : ∀ i : Fin n, simplexProj n w i = w i.castSucc + (β / r) * w (Fin.last n) :=
      fun _ => rfl
    simp_rw [hsp]
    rw [Finset.sum_add_distrib, hsum_cast, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hnb : (n : ℝ) * β = r - 1 := mul_div_cancel₀ _ hn0
    have h1 : -w (Fin.last n) + (n : ℝ) * (β / r * w (Fin.last n)) =
        ((n : ℝ) * β / r - 1) * w (Fin.last n) := by ring
    rw [h1, hnb]
    field_simp [hr0]
    ring
  ext k
  refine Fin.lastCases ?_ ?_ k
  · simp only [simplexEmbed, WithLp.ofLp_toLp, Fin.snoc_last]
    show -r * (∑ i : Fin n, simplexProj n w i) = w (Fin.last n)
    rw [hS]
    field_simp [hr0]
  · intro i
    simp only [simplexEmbed, WithLp.ofLp_toLp, Fin.snoc_castSucc]
    show simplexProj n w i + β * (∑ j : Fin n, simplexProj n w j) = w i.castSucc
    rw [hS]
    show w i.castSucc + (β / r) * w (Fin.last n) + β * (-w (Fin.last n) / r) = w i.castSucc
    field_simp [hr0]
    ring

lemma simplexEmbed_add (n : ℕ) (x y : E n) :
    simplexEmbed n (x + y) = simplexEmbed n x + simplexEmbed n y := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · simp only [simplexEmbed, WithLp.ofLp_toLp, Fin.snoc_last, PiLp.add_apply,
      Finset.sum_add_distrib]; ring
  · intro j
    simp only [simplexEmbed, WithLp.ofLp_toLp, Fin.snoc_castSucc, PiLp.add_apply,
      Finset.sum_add_distrib]; ring

lemma simplexEmbed_smul (n : ℕ) (c : ℝ) (x : E n) :
    simplexEmbed n (c • x) = c • simplexEmbed n x := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · simp only [simplexEmbed, WithLp.ofLp_toLp, Fin.snoc_last, PiLp.smul_apply, smul_eq_mul,
      ← Finset.mul_sum]; ring
  · intro j
    simp only [simplexEmbed, WithLp.ofLp_toLp, Fin.snoc_castSucc, PiLp.smul_apply, smul_eq_mul,
      ← Finset.mul_sum]; ring

lemma simplexEmbed_sub (n : ℕ) (x y : E n) :
    simplexEmbed n (x - y) = simplexEmbed n x - simplexEmbed n y := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y, simplexEmbed_add, simplexEmbed_smul,
    neg_one_smul, ← sub_eq_add_neg]

noncomputable def simplexPermFun (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (x : E n) : E n :=
  simplexProj n (WithLp.toLp 2 (fun k => simplexEmbed n x (σ⁻¹ k)))

lemma simplexEmbed_simplexPermFun {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (n + 1))) (x : E n) :
    simplexEmbed n (simplexPermFun n σ x) = WithLp.toLp 2 (fun k => simplexEmbed n x (σ⁻¹ k)) := by
  apply simplexEmbed_simplexProj hn
  rw [Equiv.sum_comp σ⁻¹ (fun k => simplexEmbed n x k)]
  exact simplexEmbed_sum hn x

noncomputable def simplexPermEquiv {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (n + 1))) :
    E n ≃ₗ[ℝ] E n where
  toFun := simplexPermFun n σ
  invFun := simplexPermFun n σ⁻¹
  map_add' x y := by
    ext i
    simp only [simplexPermFun, simplexProj, simplexEmbed_add, PiLp.add_apply, WithLp.ofLp_toLp]
    ring
  map_smul' c x := by
    ext i
    simp only [simplexPermFun, simplexProj, simplexEmbed_smul, PiLp.smul_apply, smul_eq_mul,
      RingHom.id_apply, WithLp.ofLp_toLp]
    ring
  left_inv x := by
    rw [← simplexProj_simplexEmbed hn (simplexPermFun n σ⁻¹ (simplexPermFun n σ x)),
      simplexEmbed_simplexPermFun hn, simplexEmbed_simplexPermFun hn]
    have : WithLp.toLp 2 (fun k => (WithLp.toLp 2 (fun k' => simplexEmbed n x (σ⁻¹ k'))) (σ k)) =
        simplexEmbed n x := by
      ext k; simp
    simpa only [inv_inv] using (congr_arg (simplexProj n) this).trans (simplexProj_simplexEmbed hn x)
  right_inv x := by
    rw [← simplexProj_simplexEmbed hn (simplexPermFun n σ (simplexPermFun n σ⁻¹ x)),
      simplexEmbed_simplexPermFun hn, simplexEmbed_simplexPermFun hn]
    have : WithLp.toLp 2 (fun k => (WithLp.toLp 2 (fun k' => simplexEmbed n x (σ k'))) (σ⁻¹ k)) =
        simplexEmbed n x := by
      ext k; simp
    simpa only [inv_inv] using (congr_arg (simplexProj n) this).trans (simplexProj_simplexEmbed hn x)

noncomputable def simplexPerm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (n + 1))) : O n :=
  LinearIsometryEquiv.ofBounds (simplexPermEquiv hn σ)
    (fun x => by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← simplexEmbed_norm_sq hn,
        ← simplexEmbed_norm_sq hn]
      change ‖simplexEmbed n (simplexPermFun n σ x)‖ ^ 2 ≤ _
      rw [simplexEmbed_simplexPermFun hn, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact le_of_eq (Equiv.sum_comp σ⁻¹ (fun k => ‖simplexEmbed n x k‖ ^ 2)))
    (fun x => by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← simplexEmbed_norm_sq hn,
        ← simplexEmbed_norm_sq hn]
      change ‖simplexEmbed n (simplexPermFun n σ⁻¹ x)‖ ^ 2 ≤ _
      rw [simplexEmbed_simplexPermFun hn, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [inv_inv]
      exact le_of_eq (Equiv.sum_comp σ (fun k => ‖simplexEmbed n x k‖ ^ 2)))

lemma simplexEmbed_simplexPerm {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin (n + 1))) (x : E n) :
    simplexEmbed n (simplexPerm hn σ x) = WithLp.toLp 2 (fun k => simplexEmbed n x (σ⁻¹ k)) :=
  simplexEmbed_simplexPermFun hn σ x

lemma simplexPerm_mul {n : ℕ} (hn : 1 ≤ n) (σ τ : Equiv.Perm (Fin (n + 1))) :
    simplexPerm hn (σ * τ) = simplexPerm hn σ * simplexPerm hn τ := by
  ext x i
  have h1 : simplexEmbed n (simplexPerm hn (σ * τ) x) =
      simplexEmbed n ((simplexPerm hn σ * simplexPerm hn τ) x) := by
    change simplexEmbed n (simplexPerm hn (σ * τ) x) =
      simplexEmbed n (simplexPerm hn σ (simplexPerm hn τ x))
    rw [simplexEmbed_simplexPerm hn, simplexEmbed_simplexPerm hn, simplexEmbed_simplexPerm hn]
    ext k
    simp only [mul_inv_rev, Equiv.Perm.mul_apply]
  have h2 := congr_arg (simplexProj n) h1
  rw [simplexProj_simplexEmbed hn, simplexProj_simplexEmbed hn] at h2
  exact congr_fun (congr_arg WithLp.ofLp h2) i

lemma simplexPerm_one {n : ℕ} (hn : 1 ≤ n) : simplexPerm hn 1 = 1 := by
  ext x i
  have h1 : simplexEmbed n (simplexPerm hn 1 x) = simplexEmbed n x := by
    rw [simplexEmbed_simplexPerm hn]
    ext k
    simp [Equiv.Perm.inv_def, Equiv.Perm.one_def]
  have h2 := congr_arg (simplexProj n) h1
  rw [simplexProj_simplexEmbed hn, simplexProj_simplexEmbed hn] at h2
  exact congr_fun (congr_arg WithLp.ofLp h2) i

noncomputable def simplexCenterVec (n : ℕ) (k : Fin (n + 1)) : E (n + 1) :=
  WithLp.toLp 2 (fun j : Fin (n + 1) => (if j = k then (1 : ℝ) else 0) - ((n : ℝ) + 1)⁻¹)

lemma simplexCenterVec_sum (n : ℕ) (k : Fin (n + 1)) :
    ∑ j : Fin (n + 1), simplexCenterVec n k j = 0 := by
  have hnp : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [simplexCenterVec, WithLp.ofLp_toLp, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [mul_inv_cancel₀ hnp, sub_self]

lemma simplexPerm_injective {n : ℕ} (hn : 1 ≤ n) : Function.Injective (simplexPerm hn) := by
  intro σ τ h
  ext k
  let w := simplexCenterVec n k
  let x := simplexProj n w
  have hx : simplexEmbed n x = w := simplexEmbed_simplexProj hn w (simplexCenterVec_sum n k)
  have hact := congr_arg (fun f => simplexEmbed n (f x)) h
  rw [simplexEmbed_simplexPerm hn, simplexEmbed_simplexPerm hn, hx] at hact
  have hval := congr_fun (congr_arg WithLp.ofLp hact) (σ k)
  simp only [WithLp.ofLp_toLp, w, simplexCenterVec, Equiv.Perm.inv_def,
    Equiv.symm_apply_apply, ↓reduceIte] at hval
  by_contra hne
  have hne_fin : σ k ≠ τ k := fun heq => hne (congr_arg Fin.val heq)
  have hne' : τ.symm (σ k) ≠ k := fun heq => hne_fin (by
    have h1 := congr_arg τ heq; rw [Equiv.apply_symm_apply] at h1; exact h1)
  rw [if_neg hne'] at hval
  norm_num at hval

noncomputable def groupAn {n : ℕ} (hn : 1 ≤ n) : Subgroup (O n) where
  carrier := Set.range (simplexPerm hn)
  one_mem' := ⟨1, simplexPerm_one hn⟩
  mul_mem' := by
    rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
    exact ⟨σ * τ, simplexPerm_mul hn σ τ⟩
  inv_mem' := by
    rintro _ ⟨σ, rfl⟩
    refine ⟨σ⁻¹, ?_⟩
    apply mul_left_cancel (a := simplexPerm hn σ)
    rw [← simplexPerm_mul hn, mul_inv_cancel, simplexPerm_one hn, mul_inv_cancel]

lemma groupAn_irreducible {n : ℕ} (hn : 1 ≤ n) : IsIrreducible (groupAn hn) := by
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rw [eq_top_iff]
    have hex : ∃ x ∈ W, x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hbot (eq_bot_iff.mpr hall)
    rcases hex with ⟨x, hx, hx0⟩
    let w := simplexEmbed n x
    have hwsum : ∑ k : Fin (n + 1), w k = 0 := simplexEmbed_sum hn x
    have hwnz : w ≠ 0 := by
      intro h0
      apply hx0
      rw [← simplexProj_simplexEmbed hn x]
      change simplexProj n w = 0
      rw [h0]
      ext i; simp [simplexProj]
    have hneq : ∃ a b : Fin (n + 1), w a ≠ w b := by
      by_contra hall
      push Not at hall
      have hconst : ∀ k, w k = w 0 := fun k => hall k 0
      have h0 : ((n : ℝ) + 1) * w 0 = 0 := by
        calc ((n : ℝ) + 1) * w 0
            = ∑ _k : Fin (n + 1), w 0 := by simp [Nat.cast_add]
          _ = ∑ k : Fin (n + 1), w k := Finset.sum_congr rfl (fun k _ => (hconst k).symm)
          _ = 0 := hwsum
      have hw0 : w 0 = 0 := (mul_eq_zero.mp h0).resolve_left (by positivity)
      apply hwnz; ext k; rw [hconst k, hw0]; rfl
    rcases hneq with ⟨a, b, hab⟩
    let e_ab : E (n + 1) := WithLp.toLp 2 (fun k => (if k = a then (1 : ℝ) else 0) -
      (if k = b then 1 else 0))
    have hdiff : x - simplexPerm hn (Equiv.swap a b) x ∈ W :=
      W.sub_mem hx (hW _ ⟨Equiv.swap a b, rfl⟩ x hx)
    have hdiff_emb : simplexEmbed n (x - simplexPerm hn (Equiv.swap a b) x) =
        (w a - w b) • e_ab := by
      rw [simplexEmbed_sub, simplexEmbed_simplexPerm hn]
      ext k
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_ab, Equiv.swap_inv]
      by_cases hka : k = a
      · subst hka
        have hba : k ≠ b := fun h => hab (by rw [h])
        simp [Equiv.swap_apply_left, hba, w]
      · by_cases hkb : k = b
        · subst hkb
          simp only [Equiv.swap_apply_right, if_neg hka, ↓reduceIte, zero_sub, mul_neg, mul_one, w]
          ring
        · simp [Equiv.swap_apply_of_ne_of_ne hka hkb, hka, hkb]
    have hproj_eab : simplexProj n e_ab ∈ W := by
      have h1 : (w a - w b) • simplexProj n e_ab = x - simplexPerm hn (Equiv.swap a b) x := by
        rw [← simplexProj_simplexEmbed hn (x - simplexPerm hn (Equiv.swap a b) x), hdiff_emb]
        ext i; simp only [simplexProj, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp]; ring
      have hne : w a - w b ≠ 0 := sub_ne_zero.mpr hab
      have := W.smul_mem (w a - w b)⁻¹ hdiff
      rw [← h1, smul_smul, inv_mul_cancel₀ hne, one_smul] at this
      exact this
    have hall_pair : ∀ p q : Fin (n + 1),
        simplexProj n (WithLp.toLp 2 (fun k => (if k = p then (1 : ℝ) else 0) -
          (if k = q then 1 else 0))) ∈ W := by
      intro p q
      by_cases hpq : p = q
      · subst hpq
        have : simplexProj n (WithLp.toLp 2 (fun k : Fin (n + 1) =>
            (if k = p then (1 : ℝ) else 0) - (if k = p then 1 else 0))) = 0 := by
          ext i; simp [simplexProj]
        rw [this]; exact W.zero_mem
      · have hab' : a ≠ b := fun h => hab (by rw [h])
        let σ1 := Equiv.swap a p
        let σ := Equiv.swap (σ1 b) q * σ1
        have hσa : σ a = p := by
          have h1 : σ1 a = p := Equiv.swap_apply_left a p
          have h2 : σ1 b ≠ p := fun h => hab' (σ1.injective (h1.trans h.symm))
          simp only [σ, Equiv.Perm.mul_apply, h1]
          exact Equiv.swap_apply_of_ne_of_ne h2.symm hpq
        have hσb : σ b = q := by
          simp only [σ, Equiv.Perm.mul_apply]
          exact Equiv.swap_apply_left _ _
        have hact := hW _ ⟨σ, rfl⟩ _ hproj_eab
        have heq : simplexPerm hn σ (simplexProj n e_ab) =
            simplexProj n (WithLp.toLp 2 (fun k => (if k = p then (1 : ℝ) else 0) -
              (if k = q then 1 else 0))) := by
          rw [← simplexProj_simplexEmbed hn (simplexPerm hn σ (simplexProj n e_ab)),
            simplexEmbed_simplexPerm hn]
          have hsum_e : ∑ k : Fin (n + 1), e_ab k = 0 := by
            simp [e_ab, Finset.sum_sub_distrib]
          rw [simplexEmbed_simplexProj hn e_ab hsum_e]
          congr 1
          ext k
          simp only [e_ab, Equiv.Perm.inv_def]
          have ha_iff : σ.symm k = a ↔ k = p := by
            rw [← hσa]; exact σ.symm_apply_eq
          have hb_iff : σ.symm k = b ↔ k = q := by
            rw [← hσb]; exact σ.symm_apply_eq
          simp [ha_iff, hb_iff]
        rwa [heq] at hact
    intro y _
    let u := simplexEmbed n y
    have husum : ∑ k : Fin (n + 1), u k = 0 := simplexEmbed_sum hn y
    have hu_eq : u = ∑ k : Fin (n + 1), u k •
        WithLp.toLp 2 (fun j : Fin (n + 1) =>
          (if j = k then (1 : ℝ) else 0) - (if j = 0 then 1 else 0)) := by
      ext j
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ k : Fin (n + 1), u k * (if j = k then (1 : ℝ) else 0) = u j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      have h2 : ∑ k : Fin (n + 1), u k * (if j = 0 then (1 : ℝ) else 0) = 0 := by
        rw [← Finset.sum_mul, husum, zero_mul]
      rw [h1, h2, sub_zero]
    have hy_eq : y = ∑ k : Fin (n + 1), u k •
        simplexProj n (WithLp.toLp 2 (fun j : Fin (n + 1) =>
          (if j = k then (1 : ℝ) else 0) - (if j = 0 then 1 else 0))) := by
      calc y = simplexProjLM n u := (simplexProj_simplexEmbed hn y).symm
        _ = simplexProjLM n (∑ k : Fin (n + 1), u k •
              WithLp.toLp 2 (fun j : Fin (n + 1) =>
                (if j = k then (1 : ℝ) else 0) - (if j = 0 then 1 else 0))) := by rw [← hu_eq]
        _ = ∑ k : Fin (n + 1), u k •
              simplexProj n (WithLp.toLp 2 (fun j : Fin (n + 1) =>
                (if j = k then (1 : ℝ) else 0) - (if j = 0 then 1 else 0))) := by
            rw [map_sum]
            refine Finset.sum_congr rfl (fun k _ => ?_)
            rw [map_smul]; rfl
    rw [hy_eq]
    exact W.sum_mem (fun k _ => W.smul_mem (u k) (hall_pair k 0))

lemma groupAn_hasMaxStab {n : ℕ} (hn : 1 ≤ n) :
    HasMaxStab (groupAn hn) (simplexProj n (simplexCenterVec n 0)) := by
  classical
  let x0 := simplexProj n (simplexCenterVec n 0)
  have hx0_emb : simplexEmbed n x0 = simplexCenterVec n 0 :=
    simplexEmbed_simplexProj hn _ (simplexCenterVec_sum n 0)
  have hx0_ne : x0 ≠ 0 := by
    intro h0
    have h1 : simplexEmbed n x0 = 0 := by
      rw [h0]; ext k; refine Fin.lastCases ?_ ?_ k <;> simp [simplexEmbed]
    rw [hx0_emb] at h1
    have h2 := congr_fun (congr_arg WithLp.ofLp h1) 0
    simp only [simplexCenterVec, WithLp.ofLp_toLp, ↓reduceIte, PiLp.zero_apply] at h2
    have hnp : (1 : ℝ) < (n : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hinv : ((n : ℝ) + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hnp
    linarith
  refine ⟨hx0_ne, ?_⟩
  have hcard_x0 : (pointStab (groupAn hn) x0).ncard = Nat.factorial n := by
    let P0 : Finset (Equiv.Perm (Fin (n + 1))) := Finset.univ.filter (fun σ => σ 0 = 0)
    have hset : pointStab (groupAn hn) x0 = simplexPerm hn '' (P0 : Set _) := by
      ext g
      simp only [pointStab, Set.mem_image, Finset.mem_coe, P0,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨σ, rfl⟩, hfix⟩
        refine ⟨σ, ?_, rfl⟩
        have he := congr_arg (simplexEmbed n) hfix
        rw [simplexEmbed_simplexPerm hn, hx0_emb] at he
        have h0 := congr_fun (congr_arg WithLp.ofLp he) (σ 0)
        simp only [WithLp.ofLp_toLp, simplexCenterVec, Equiv.Perm.inv_def,
          Equiv.symm_apply_apply, ↓reduceIte] at h0
        by_contra hne
        rw [if_neg hne] at h0
        norm_num at h0
      · rintro ⟨σ, hσ, rfl⟩
        refine ⟨⟨σ, rfl⟩, ?_⟩
        rw [← simplexProj_simplexEmbed hn (simplexPerm hn σ x0), simplexEmbed_simplexPerm hn]
        conv_rhs => rw [← simplexProj_simplexEmbed hn x0]
        congr 1; ext k
        have hiff : σ.symm k = 0 ↔ k = 0 := by
          rw [Equiv.symm_apply_eq, hσ]
        change simplexEmbed n x0 (σ⁻¹ k) = simplexEmbed n x0 k
        rw [hx0_emb]
        simp only [simplexCenterVec, WithLp.ofLp_toLp, Equiv.Perm.inv_def]
        rw [if_congr hiff rfl rfl]
    rw [hset, Set.ncard_image_of_injective _ (simplexPerm_injective hn), Set.ncard_coe_finset]
    let e : {σ : Equiv.Perm (Fin (n + 1)) // σ 0 = 0} ≃
        Equiv.Perm {i : Fin (n + 1) // i ≠ 0} :=
      { toFun := fun ⟨σ, hσ⟩ =>
          { toFun := fun ⟨i, hi⟩ => ⟨σ i, fun heq => hi (σ.injective (heq.trans hσ.symm))⟩
            invFun := fun ⟨i, hi⟩ => ⟨σ⁻¹ i, fun heq => hi (by
              have h1 := congr_arg σ heq
              simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
              exact h1.trans hσ)⟩
            left_inv := fun ⟨i, _⟩ => by ext; simp
            right_inv := fun ⟨i, _⟩ => by ext; simp }
        invFun := fun τ =>
          ⟨{ toFun := fun i => if h : i = 0 then 0 else (τ ⟨i, h⟩).1
             invFun := fun i => if h : i = 0 then 0 else (τ⁻¹ ⟨i, h⟩).1
             left_inv := fun i => by
               by_cases h : i = 0
               · simp [h]
               · have h2 : (τ ⟨i, h⟩).1 ≠ 0 := (τ ⟨i, h⟩).2
                 simp [h, h2, Equiv.Perm.inv_def]
             right_inv := fun i => by
               by_cases h : i = 0
               · simp [h]
               · have h2 : (τ.symm ⟨i, h⟩).1 ≠ 0 := (τ.symm ⟨i, h⟩).2
                 simp [h, h2, Equiv.Perm.inv_def] }, by simp⟩
        left_inv := fun ⟨σ, hσ⟩ => by ext i; by_cases h : i = 0 <;> simp [h, hσ]
        right_inv := fun τ => by ext ⟨i, hi⟩; simp [hi] }
    have hcard : P0.card = Fintype.card {σ : Equiv.Perm (Fin (n + 1)) // σ 0 = 0} := by
      rw [Fintype.card_subtype]
    rw [hcard, Fintype.card_congr e, Fintype.card_perm, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_unique]
    simp
  rw [hcard_x0]
  intro y hy
  let w := simplexEmbed n y
  have hwsum : ∑ k : Fin (n + 1), w k = 0 := simplexEmbed_sum hn y
  have hwnz : w ≠ 0 := by
    intro h0; apply hy; rw [← simplexProj_simplexEmbed hn y]
    change simplexProj n w = 0; rw [h0]; ext i; simp [simplexProj]
  have hneq : ∃ a : Fin (n + 1), w a ≠ w 0 := by
    by_contra hall; push Not at hall
    have h0 : ((n : ℝ) + 1) * w 0 = 0 := by
      calc ((n : ℝ) + 1) * w 0
          = ∑ _k : Fin (n + 1), w 0 := by simp [Nat.cast_add]
        _ = ∑ k : Fin (n + 1), w k := Finset.sum_congr rfl (fun k _ => (hall k).symm)
        _ = 0 := hwsum
    have hw0 : w 0 = 0 := (mul_eq_zero.mp h0).resolve_left (by positivity)
    apply hwnz; ext k; rw [hall k, hw0]; rfl
  let F0 : Finset (Fin (n + 1)) := Finset.univ.filter (fun k => w k = w 0)
  have hF1 : 1 ≤ F0.card := Finset.card_pos.mpr ⟨0, by simp [F0]⟩
  have hFn : F0.card ≤ n := by
    rcases hneq with ⟨a, ha⟩
    have haF : a ∉ F0 := by simp [F0, ha]
    have hss : F0 ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun h => haF (h ▸ Finset.mem_univ a))
    have := Finset.card_lt_card hss
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  let Py : Finset (Equiv.Perm (Fin (n + 1))) :=
    Finset.univ.filter (fun σ => simplexPerm hn σ y = y)
  have hsety : pointStab (groupAn hn) y = simplexPerm hn '' (Py : Set _) := by
    ext g
    simp only [pointStab, Set.mem_image, Finset.mem_coe, Py,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨σ, rfl⟩, hfix⟩; exact ⟨σ, hfix, rfl⟩
    · rintro ⟨σ, hfix, rfl⟩; exact ⟨⟨σ, rfl⟩, hfix⟩
  rw [hsety, Set.ncard_image_of_injective _ (simplexPerm_injective hn), Set.ncard_coe_finset]
  let f : {σ : Equiv.Perm (Fin (n + 1)) // σ ∈ Py} →
      Equiv.Perm {k : Fin (n + 1) // k ∈ F0} ×
      Equiv.Perm {k : Fin (n + 1) // k ∉ F0} := fun ⟨σ, hσ⟩ =>
    have hfix : ∀ k, w (σ⁻¹ k) = w k := by
      intro k
      have h1 : simplexPerm hn σ y = y := by simpa [Py] using hσ
      have h2 := congr_arg (simplexEmbed n) h1
      rw [simplexEmbed_simplexPerm hn] at h2
      exact congr_fun (congr_arg WithLp.ofLp h2) k
    have hpres : ∀ k, k ∈ F0 ↔ σ k ∈ F0 := by
      intro k
      have := hfix (σ k)
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at this
      simp [F0, this]
    have hpres_inv : ∀ k, k ∈ F0 ↔ σ⁻¹ k ∈ F0 := by
      intro k
      have := hpres (σ⁻¹ k)
      simpa using this.symm
    ( { toFun := fun ⟨k, hk⟩ => ⟨σ k, (hpres k).mp hk⟩
        invFun := fun ⟨k, hk⟩ => ⟨σ⁻¹ k, (hpres_inv k).mp hk⟩
        left_inv := fun ⟨k, _⟩ => by ext; simp
        right_inv := fun ⟨k, _⟩ => by ext; simp },
      { toFun := fun ⟨k, hk⟩ => ⟨σ k, fun h => hk ((hpres k).mpr h)⟩
        invFun := fun ⟨k, hk⟩ => ⟨σ⁻¹ k, fun h => hk ((hpres_inv k).mpr h)⟩
        left_inv := fun ⟨k, _⟩ => by ext; simp
        right_inv := fun ⟨k, _⟩ => by ext; simp } )
  have hf_inj : Function.Injective f := by
    rintro ⟨σ1, h1⟩ ⟨σ2, h2⟩ heq
    ext k
    by_cases hk : k ∈ F0
    · exact congr_arg Fin.val (congr_arg (fun p => (p.1 ⟨k, hk⟩).1) heq)
    · exact congr_arg Fin.val (congr_arg (fun p => (p.2 ⟨k, hk⟩).1) heq)
  have hle : Py.card ≤ Nat.factorial F0.card * Nat.factorial (n + 1 - F0.card) := by
    have h2 := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_coe] at h2
    have hcompl : Fintype.card {k : Fin (n + 1) // k ∉ F0} = n + 1 - F0.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
    rw [hcompl] at h2
    exact h2
  exact le_trans hle (simplex_stab_arith hF1 hFn)

lemma recover_simplex {n : ℕ} (hn : 3 ≤ n) :
    ∃ (Γ : Subgroup (O n)) (x : E n),
      (Γ : Set (O n)).Finite ∧ IsIrreducible Γ ∧ HasMaxStab Γ x ∧
      IsSimilar (orbitHull Γ x) (regularSimplex n) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hs0 : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hnp).ne'
  let x0 := simplexProj n (simplexCenterVec n 0)
  refine ⟨groupAn hn1, x0, Set.finite_range _, groupAn_irreducible hn1, groupAn_hasMaxStab hn1, ?_⟩
  let α : ℝ := (1 - Real.sqrt ((n : ℝ) + 1)) / (n : ℝ)
  let c_vec : E n := WithLp.toLp 2 (fun _ : Fin n => (1 + α) / ((n : ℝ) + 1))
  have hshift : simplexVertices n =
      (fun y => (1 : ℝ) • (LinearIsometryEquiv.refl ℝ (E n)) y + c_vec) ''
      {y : E n | ∃ g ∈ groupAn hn1, g x0 = y} := by
    have horb : {y : E n | ∃ g ∈ groupAn hn1, g x0 = y} =
        Set.range (fun k : Fin (n + 1) => simplexProj n (simplexCenterVec n k)) := by
      ext y
      simp only [Set.mem_range]
      constructor
      · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
        refine ⟨σ 0, ?_⟩
        rw [← simplexProj_simplexEmbed hn1 (simplexPerm hn1 σ x0),
          simplexEmbed_simplexPerm hn1, simplexEmbed_simplexProj hn1 _ (simplexCenterVec_sum n 0)]
        congr 1; ext j
        simp only [WithLp.ofLp_toLp, simplexCenterVec, Equiv.Perm.inv_def]
        have : σ.symm j = 0 ↔ j = σ 0 := σ.symm_apply_eq
        simp [this]
      · rintro ⟨k, rfl⟩
        refine ⟨simplexPerm hn1 (Equiv.swap 0 k), ⟨Equiv.swap 0 k, rfl⟩, ?_⟩
        rw [← simplexProj_simplexEmbed hn1 (simplexPerm hn1 (Equiv.swap 0 k) x0),
          simplexEmbed_simplexPerm hn1, simplexEmbed_simplexProj hn1 _ (simplexCenterVec_sum n 0)]
        congr 1; ext j
        simp only [WithLp.ofLp_toLp, simplexCenterVec, Equiv.Perm.inv_def, Equiv.symm_swap]
        have : Equiv.swap 0 k j = 0 ↔ j = k := by
          rw [Equiv.swap_apply_eq_iff]; simp
        simp [this]
    rw [horb]
    have hβr : (((Real.sqrt ((n : ℝ) + 1))⁻¹ - 1) / (n : ℝ)) / (Real.sqrt ((n : ℝ) + 1))⁻¹ =
        α := by
      simp only [α]
      field_simp [hn0, hs0]
    have hcalc_cast : ∀ i : Fin n,
        simplexProj n (simplexCenterVec n i.castSucc) + c_vec = stdBasis i := by
      intro i
      ext j
      simp only [PiLp.add_apply, simplexProj, simplexCenterVec, c_vec, WithLp.ofLp_toLp,
        stdBasis_apply, Fin.castSucc_inj]
      have hlast : Fin.last n ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
      rw [if_neg hlast, zero_sub, hβr]
      have hsub : -((n : ℝ) + 1)⁻¹ + α * -((n : ℝ) + 1)⁻¹ + (1 + α) / ((n : ℝ) + 1) = 0 := by
        field_simp [hnp.ne']; ring
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]; linarith
      · simp only [if_neg hji, zero_sub]; linarith
    have hcalc_last : simplexProj n (simplexCenterVec n (Fin.last n)) + c_vec =
        WithLp.toLp 2 (fun _ : Fin n => α) := by
      ext j
      simp only [PiLp.add_apply, simplexProj, simplexCenterVec, c_vec, WithLp.ofLp_toLp,
        Fin.castSucc_ne_last, ↓reduceIte, zero_sub]
      rw [hβr]
      field_simp [hnp.ne']
      ring
    ext v
    simp only [simplexVertices, Set.mem_union, Set.mem_range, Set.mem_singleton_iff,
      Set.mem_image, one_smul, LinearIsometryEquiv.coe_refl, id_eq]
    constructor
    · rintro (⟨i, rfl⟩ | rfl)
      · exact ⟨_, ⟨i.castSucc, rfl⟩, hcalc_cast i⟩
      · exact ⟨_, ⟨Fin.last n, rfl⟩, hcalc_last⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      refine Fin.lastCases ?_ ?_ k
      · right; exact hcalc_last
      · intro i; left; exact ⟨i, (hcalc_cast i).symm⟩
  exact isSimilar_of_vertices one_pos (LinearIsometryEquiv.refl ℝ (E n)) c_vec hshift

/-! ### Section C: Uniform Quaternion Lemma, 24-cell, and 600-cell/120-cell -/

noncomputable def quatEquiv : Quaternion ℝ ≃ₗᵢ[ℝ] E 4 :=
  LinearIsometryEquiv.ofBounds
    { toFun := fun q => WithLp.toLp 2 ![q.re, q.imI, q.imJ, q.imK]
      invFun := fun v => ⟨v 0, v 1, v 2, v 3⟩
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun c q => by ext i; fin_cases i <;> simp
      left_inv := fun q => by cases q; rfl
      right_inv := fun v => by ext i; fin_cases i <;> rfl }
    (fun q => by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        sq, ← Quaternion.normSq_eq_norm_mul_self]
      change ∑ i : Fin 4, ‖![q.re, q.imI, q.imJ, q.imK] i‖ ^ 2 ≤ _
      simp only [Quaternion.normSq_def', Fin.sum_univ_four,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      linarith)
    (fun v => by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
        sq, ← Quaternion.normSq_eq_norm_mul_self]
      have h1 : Quaternion.normSq (⟨v 0, v 1, v 2, v 3⟩ : Quaternion ℝ) =
          v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := Quaternion.normSq_def' _
      change Quaternion.normSq (⟨v 0, v 1, v 2, v 3⟩ : Quaternion ℝ) ≤ _
      rw [h1]
      simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
      linarith)

lemma quatEquiv_apply (q : Quaternion ℝ) :
    quatEquiv q = WithLp.toLp 2 ![q.re, q.imI, q.imJ, q.imK] := rfl

lemma quatEquiv_0 (q : Quaternion ℝ) : (quatEquiv q).ofLp 0 = q.re := rfl
lemma quatEquiv_1 (q : Quaternion ℝ) : (quatEquiv q).ofLp 1 = q.imI := rfl
lemma quatEquiv_2 (q : Quaternion ℝ) : (quatEquiv q).ofLp 2 = q.imJ := rfl
lemma quatEquiv_3 (q : Quaternion ℝ) : (quatEquiv q).ofLp 3 = q.imK := rfl

lemma quat_norm_eq_one_iff (q : Quaternion ℝ) : ‖q‖ = 1 ↔ Quaternion.normSq q = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self]
  constructor
  · intro h; rw [h, mul_one]
  · intro h
    have hnn : 0 ≤ ‖q‖ := norm_nonneg q
    nlinarith

lemma quat_mul_star_self {q : Quaternion ℝ} (hq : ‖q‖ = 1) : q * star q = 1 := by
  rw [Quaternion.self_mul_star, (quat_norm_eq_one_iff q).mp hq]
  exact Quaternion.coe_one

lemma quat_star_mul_self {q : Quaternion ℝ} (hq : ‖q‖ = 1) : star q * q = 1 := by
  rw [Quaternion.star_mul_self, (quat_norm_eq_one_iff q).mp hq]
  exact Quaternion.coe_one

noncomputable def quatAct (u v : Quaternion ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : O 4 :=
  quatEquiv.symm.trans <|
    (LinearIsometryEquiv.ofBounds
      { toFun := fun q => u * q * star v
        invFun := fun q => star u * q * v
        map_add' := fun p q => by noncomm_ring
        map_smul' := fun c q => by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        left_inv := fun q => by
          calc star u * (u * q * star v) * v
              = (star u * u) * q * (star v * v) := by simp only [mul_assoc]
            _ = q := by rw [quat_star_mul_self hu, quat_star_mul_self hv, one_mul, mul_one]
        right_inv := fun q => by
          calc u * (star u * q * v) * star v
              = (u * star u) * q * (v * star v) := by simp only [mul_assoc]
            _ = q := by rw [quat_mul_star_self hu, quat_mul_star_self hv, one_mul, mul_one] }
      (fun q => by
        change ‖u * q * star v‖ ≤ ‖q‖
        simp [norm_mul, hu, hv])
      (fun q => by
        change ‖star u * q * v‖ ≤ ‖q‖
        simp [norm_mul, hu, hv])).trans quatEquiv

lemma quatAct_apply (u v : Quaternion ℝ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (q : Quaternion ℝ) :
    quatAct u v hu hv (quatEquiv q) = quatEquiv (u * q * star v) := by
  simp only [quatAct, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  rfl

lemma quat_center_unit {c : Quaternion ℝ} (hc : ‖c‖ = 1)
    (hcomm : ∀ q : Quaternion ℝ, c * q = q * c) : c = 1 ∨ c = -1 := by
  let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
  let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
  have hi := hcomm qi
  have hj := hcomm qj
  have himJ : c.imJ = 0 := by
    have h := congr_arg (fun q : Quaternion ℝ => q.imK) hi
    rw [Quaternion.imK_mul, Quaternion.imK_mul] at h
    dsimp only [qi] at h
    linarith
  have himK : c.imK = 0 := by
    have h := congr_arg (fun q : Quaternion ℝ => q.imJ) hi
    rw [Quaternion.imJ_mul, Quaternion.imJ_mul] at h
    dsimp only [qi] at h
    linarith
  have himI : c.imI = 0 := by
    have h := congr_arg (fun q : Quaternion ℝ => q.imK) hj
    rw [Quaternion.imK_mul, Quaternion.imK_mul] at h
    dsimp only [qj] at h
    linarith
  have hsq := (quat_norm_eq_one_iff c).mp hc
  rw [Quaternion.normSq_def', himI, himJ, himK] at hsq
  have hre : c.re = 1 ∨ c.re = -1 := by
    have : (c.re - 1) * (c.re + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
  rcases hre with h | h
  · left; ext <;> [exact h; exact himI; exact himJ; exact himK]
  · right
    ext
    · simpa [Quaternion.re_neg, Quaternion.re_one] using h
    · simpa [Quaternion.imI_neg, Quaternion.imI_one] using himI
    · simpa [Quaternion.imJ_neg, Quaternion.imJ_one] using himJ
    · simpa [Quaternion.imK_neg, Quaternion.imK_one] using himK

lemma quatAct_eq_iff {u1 v1 u2 v2 : Quaternion ℝ}
    (hu1 : ‖u1‖ = 1) (hv1 : ‖v1‖ = 1) (hu2 : ‖u2‖ = 1) (hv2 : ‖v2‖ = 1) :
    quatAct u1 v1 hu1 hv1 = quatAct u2 v2 hu2 hv2 ↔
      (u1 = u2 ∧ v1 = v2) ∨ (u1 = -u2 ∧ v1 = -v2) := by
  constructor
  · intro h
    have hall : ∀ q : Quaternion ℝ, u1 * q * star v1 = u2 * q * star v2 := by
      intro q
      have := congr_fun (congr_arg DFunLike.coe h) (quatEquiv q)
      rw [quatAct_apply, quatAct_apply] at this
      exact quatEquiv.injective this
    let c := star u2 * u1
    have hc_norm : ‖c‖ = 1 := by simp [c, norm_mul, hu1, hu2]
    have hmul : ∀ q : Quaternion ℝ, c * q = q * (star v2 * v1) := by
      intro q
      calc c * q = star u2 * (u1 * q * star v1) * v1 := by
            simp only [c, mul_assoc, quat_star_mul_self hv1, mul_one]
        _ = star u2 * (u2 * q * star v2) * v1 := by rw [hall q]
        _ = (star u2 * u2) * q * (star v2 * v1) := by simp only [mul_assoc]
        _ = q * (star v2 * v1) := by rw [quat_star_mul_self hu2, one_mul]
    have hc_eq : c = star v2 * v1 := by
      have := hmul 1
      simpa using this
    have hcomm : ∀ q : Quaternion ℝ, c * q = q * c := fun q => by rw [hmul q, ← hc_eq]
    rcases quat_center_unit hc_norm hcomm with hc1 | hcm1
    · left
      constructor
      · calc u1 = (u2 * star u2) * u1 := by rw [quat_mul_star_self hu2, one_mul]
          _ = u2 * c := by simp only [c, mul_assoc]
          _ = u2 := by rw [hc1, mul_one]
      · calc v1 = (v2 * star v2) * v1 := by rw [quat_mul_star_self hv2, one_mul]
          _ = v2 * (star v2 * v1) := by simp only [mul_assoc]
          _ = v2 := by rw [← hc_eq, hc1, mul_one]
    · right
      constructor
      · calc u1 = (u2 * star u2) * u1 := by rw [quat_mul_star_self hu2, one_mul]
          _ = u2 * c := by simp only [c, mul_assoc]
          _ = -u2 := by rw [hcm1, mul_neg_one]
      · calc v1 = (v2 * star v2) * v1 := by rw [quat_mul_star_self hv2, one_mul]
          _ = v2 * (star v2 * v1) := by simp only [mul_assoc]
          _ = -v2 := by rw [← hc_eq, hcm1, mul_neg_one]
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · ext x
      obtain ⟨q, rfl⟩ := quatEquiv.surjective x
      simp [quatAct_apply]

lemma recover_from_quat_group (G : Set (Quaternion ℝ))
    (hfin : G.Finite)
    (hunit : ∀ q ∈ G, ‖q‖ = 1)
    (hone : (1 : Quaternion ℝ) ∈ G)
    (hmul : ∀ p ∈ G, ∀ q ∈ G, p * q ∈ G)
    (hstar : ∀ q ∈ G, star q ∈ G)
    (hneg : ∀ q ∈ G, -q ∈ G)
    (hi : (⟨0, 1, 0, 0⟩ : Quaternion ℝ) ∈ G)
    (hj : (⟨0, 0, 1, 0⟩ : Quaternion ℝ) ∈ G)
    (hk : (⟨0, 0, 0, 1⟩ : Quaternion ℝ) ∈ G) :
    ∃ (Γ : Subgroup (O 4)),
      (Γ : Set (O 4)).Finite ∧ IsIrreducible Γ ∧ HasMaxStab Γ (quatEquiv 1) ∧
      {y : E 4 | ∃ g ∈ Γ, g (quatEquiv 1) = y} = quatEquiv '' G := by
  classical
  let carrier : Set (O 4) :=
    {g : O 4 | ∃ (u : Quaternion ℝ) (hu : u ∈ G) (v : Quaternion ℝ) (hv : v ∈ G),
      g = quatAct u v (hunit u hu) (hunit v hv)}
  let Γ : Subgroup (O 4) :=
    { carrier := carrier
      one_mem' := ⟨1, hone, 1, hone, by
        ext x; obtain ⟨q, rfl⟩ := quatEquiv.surjective x
        simp [quatAct_apply]⟩
      mul_mem' := by
        rintro _ _ ⟨u1, hu1, v1, hv1, rfl⟩ ⟨u2, hu2, v2, hv2, rfl⟩
        refine ⟨u1 * u2, hmul u1 hu1 u2 hu2, v1 * v2, hmul v1 hv1 v2 hv2, ?_⟩
        ext x; obtain ⟨q, rfl⟩ := quatEquiv.surjective x
        have heq : (quatAct u1 v1 (hunit u1 hu1) (hunit v1 hv1) *
            quatAct u2 v2 (hunit u2 hu2) (hunit v2 hv2)) (quatEquiv q) =
            quatAct (u1 * u2) (v1 * v2)
              (hunit _ (hmul u1 hu1 u2 hu2)) (hunit _ (hmul v1 hv1 v2 hv2)) (quatEquiv q) := by
          change quatAct u1 v1 (hunit u1 hu1) (hunit v1 hv1)
              (quatAct u2 v2 (hunit u2 hu2) (hunit v2 hv2) (quatEquiv q)) = _
          simp only [quatAct_apply, star_mul, mul_assoc]
        exact congr_fun (congr_arg WithLp.ofLp heq) _
      inv_mem' := by
        rintro _ ⟨u, hu, v, hv, rfl⟩
        refine ⟨star u, hstar u hu, star v, hstar v hv, ?_⟩
        ext x; obtain ⟨q, rfl⟩ := quatEquiv.surjective x
        have heq : (quatAct u v (hunit u hu) (hunit v hv)).symm (quatEquiv q) =
            quatAct (star u) (star v) (hunit (star u) (hstar u hu))
              (hunit (star v) (hstar v hv)) (quatEquiv q) := by
          apply (quatAct u v (hunit u hu) (hunit v hv)).injective
          rw [LinearIsometryEquiv.apply_symm_apply, quatAct_apply, quatAct_apply]
          congr 1
          calc q = (u * star u) * q * (v * star v) := by
                rw [quat_mul_star_self (hunit u hu), quat_mul_star_self (hunit v hv),
                  one_mul, mul_one]
            _ = u * (star u * q * star (star v)) * star v := by
                simp only [star_star, mul_assoc]
        exact congr_fun (congr_arg WithLp.ofLp heq) _ }
  refine ⟨Γ, ?_, ?_, ?_, ?_⟩
  · have hsub : (Γ : Set (O 4)) ⊆
        (fun p : G × G => quatAct p.1.1 p.2.1 (hunit p.1.1 p.1.2) (hunit p.2.1 p.2.2)) ''
          Set.univ := by
      rintro g ⟨u, hu, v, hv, rfl⟩
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), Set.mem_univ _, rfl⟩
    have : Finite G := hfin.to_subtype
    exact (Set.finite_univ.image _).subset hsub
  · intro W hW
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      rw [eq_top_iff]
      have hex : ∃ x ∈ W, x ≠ 0 := by
        by_contra hall; push Not at hall
        exact hbot (eq_bot_iff.mpr hall)
      rcases hex with ⟨x, hx, hx0⟩
      let q := quatEquiv.symm x
      have hq0 : q ≠ 0 := by
        intro h0; apply hx0
        have := congr_arg quatEquiv h0
        simpa [q] using this
      have hmulW : ∀ u ∈ G, quatEquiv (u * q) ∈ W := by
        intro u hu
        have hg : quatAct u 1 (hunit u hu) (hunit 1 hone) ∈ Γ := ⟨u, hu, 1, hone, rfl⟩
        have hact := hW _ hg x hx
        have hxq : x = quatEquiv q := by simp [q]
        rw [hxq, quatAct_apply] at hact
        simpa using hact
      intro y _
      let p := quatEquiv.symm y
      let r := p * q⁻¹
      let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
      let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
      let qk : Quaternion ℝ := ⟨0, 0, 0, 1⟩
      have hp : p = r.re • (1 * q) + r.imI • (qi * q) +
          r.imJ • (qj * q) + r.imK • (qk * q) := by
        have hr_decomp : r = r.re • (1 : Quaternion ℝ) + r.imI • qi +
            r.imJ • qj + r.imK • qk := by
          ext
          · change r.re = r.re * 1 + r.imI * 0 + r.imJ * 0 + r.imK * 0; ring
          · change r.imI = r.re * 0 + r.imI * 1 + r.imJ * 0 + r.imK * 0; ring
          · change r.imJ = r.re * 0 + r.imI * 0 + r.imJ * 1 + r.imK * 0; ring
          · change r.imK = r.re * 0 + r.imI * 0 + r.imJ * 0 + r.imK * 1; ring
        calc p = (p * q⁻¹) * q := by rw [mul_assoc, inv_mul_cancel₀ hq0, mul_one]
          _ = r * q := rfl
          _ = (r.re • (1 : Quaternion ℝ) + r.imI • qi + r.imJ • qj + r.imK • qk) * q := by
              rw [← hr_decomp]
          _ = r.re • (1 * q) + r.imI • (qi * q) + r.imJ • (qj * q) + r.imK • (qk * q) := by
              simp only [add_mul, Algebra.smul_mul_assoc]
      have hy : y = r.re • quatEquiv (1 * q) + r.imI • quatEquiv (⟨0, 1, 0, 0⟩ * q) +
          r.imJ • quatEquiv (⟨0, 0, 1, 0⟩ * q) + r.imK • quatEquiv (⟨0, 0, 0, 1⟩ * q) := by
        calc y = quatEquiv p := by simp [p]
          _ = quatEquiv (r.re • (1 * q) + r.imI • (⟨0, 1, 0, 0⟩ * q) +
                r.imJ • (⟨0, 0, 1, 0⟩ * q) + r.imK • (⟨0, 0, 0, 1⟩ * q)) := by rw [← hp]
          _ = _ := by simp only [map_add, map_smul]
      rw [hy]
      exact W.add_mem (W.add_mem (W.add_mem
        (W.smul_mem _ (hmulW 1 hone))
        (W.smul_mem _ (hmulW _ hi)))
        (W.smul_mem _ (hmulW _ hj)))
        (W.smul_mem _ (hmulW _ hk))
  · have h1ne : quatEquiv (1 : Quaternion ℝ) ≠ 0 := by
      intro h0
      have := congr_arg quatEquiv.symm h0
      simp at this
    refine ⟨h1ne, ?_⟩
    have hstab_two : ∀ y : E 4, y ≠ 0 →
        2 * (pointStab Γ y).ncard = ({v : Quaternion ℝ | v ∈ G ∧
          quatEquiv.symm y * v * (quatEquiv.symm y)⁻¹ ∈ G}).ncard := by
      intro y hy
      let q := quatEquiv.symm y
      have hq0 : q ≠ 0 := fun h0 => hy (by have := congr_arg quatEquiv h0; simpa [q] using this)
      let S : Set (Quaternion ℝ) := {v : Quaternion ℝ | v ∈ G ∧ q * v * q⁻¹ ∈ G}
      have hSfin : S.Finite := hfin.subset (fun _ hv => hv.1)
      let φ : Quaternion ℝ → O 4 := fun v =>
        if h : v ∈ S then
          quatAct (q * v * q⁻¹) v (hunit _ h.2) (hunit _ h.1)
        else 1
      have hS_im : φ '' S = pointStab Γ y := by
        ext g
        simp only [Set.mem_image, pointStab]
        constructor
        · rintro ⟨v, hv, rfl⟩
          simp only [φ, dif_pos hv]
          refine ⟨⟨q * v * q⁻¹, hv.2, v, hv.1, rfl⟩, ?_⟩
          have hyq : y = quatEquiv q := by simp [q]
          rw [hyq, quatAct_apply]
          congr 1
          calc q * v * q⁻¹ * q * star v
              = q * v * (q⁻¹ * q) * star v := by simp only [mul_assoc]
            _ = q * (v * star v) := by rw [inv_mul_cancel₀ hq0, mul_one, mul_assoc]
            _ = q := by rw [quat_mul_star_self (hunit v hv.1), mul_one]
        · rintro ⟨⟨u, hu, v, hv, rfl⟩, hfix⟩
          have hyq : y = quatEquiv q := by simp [q]
          rw [hyq, quatAct_apply] at hfix
          have hqeq : u * q * star v = q := quatEquiv.injective hfix
          have hu_eq : u = q * v * q⁻¹ := by
            calc u = u * q * (star v * v) * q⁻¹ := by
                  rw [quat_star_mul_self (hunit v hv), mul_one, mul_assoc,
                    mul_inv_cancel₀ hq0, mul_one]
              _ = (u * q * star v) * v * q⁻¹ := by simp only [mul_assoc]
              _ = q * v * q⁻¹ := by rw [hqeq]
          have hvS : v ∈ S := ⟨hv, hu_eq ▸ hu⟩
          refine ⟨v, hvS, ?_⟩
          simp only [φ, dif_pos hvS]
          congr 1
          exact hu_eq.symm
      have hPfin : (pointStab Γ y).Finite := hS_im ▸ hSfin.image φ
      have hfiber : ∀ g ∈ pointStab Γ y, (hSfin.toFinset.filter (fun v => φ v = g)).card = 2 := by
        intro g hg
        rw [← hS_im] at hg
        rcases hg with ⟨v, hv, rfl⟩
        have hnegv : -v ∈ S := ⟨hneg v hv.1, by
          have : q * (-v) * q⁻¹ = -(q * v * q⁻¹) := by noncomm_ring
          rw [this]; exact hneg _ hv.2⟩
        have hne : v ≠ -v := by
          intro heq
          have hv0 : v = 0 := by
            have : (2 : ℝ) • v = 0 := by
              rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq
            exact (smul_eq_zero.mp this).resolve_left two_ne_zero
          have := hunit v hv.1
          rw [hv0, norm_zero] at this
          norm_num at this
        have hset : hSfin.toFinset.filter (fun w => φ w = φ v) = {v, -v} := by
          ext w
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hw, heq⟩
            simp only [φ, dif_pos hw, dif_pos hv] at heq
            rcases (quatAct_eq_iff _ _ _ _).mp heq with ⟨_, hvw⟩ | ⟨_, hvw⟩
            · exact Or.inl hvw
            · exact Or.inr hvw
          · rintro (rfl | rfl)
            · exact ⟨hv, rfl⟩
            · refine ⟨hnegv, ?_⟩
              simp only [φ, dif_pos hnegv, dif_pos hv]
              rw [quatAct_eq_iff]
              right
              exact ⟨by noncomm_ring, rfl⟩
        rw [hset, Finset.card_pair hne]
      have hbi : hSfin.toFinset.card =
          ∑ g ∈ hPfin.toFinset, (hSfin.toFinset.filter (fun v => φ v = g)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext v
          simp only [Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset]
          constructor
          · intro hvS
            exact ⟨φ v, hS_im ▸ ⟨v, hvS, rfl⟩, hvS, rfl⟩
          · rintro ⟨_, _, hvS, _⟩; exact hvS
        · intro g1 _ g2 _ hne
          simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
          intro v hv1 hv2
          exact hne (hv1.2.symm.trans hv2.2)
      have hS_ncard : S.ncard = hSfin.toFinset.card := by
        rw [← Set.ncard_coe_finset]; simp
      have hP_ncard : (pointStab Γ y).ncard = hPfin.toFinset.card := by
        rw [← Set.ncard_coe_finset]; simp
      rw [hS_ncard, hP_ncard, hbi]
      have hsum2 : ∑ g ∈ hPfin.toFinset, (hSfin.toFinset.filter (fun v => φ v = g)).card =
          ∑ _g ∈ hPfin.toFinset, 2 :=
        Finset.sum_congr rfl (fun g hg => hfiber g (hPfin.mem_toFinset.mp hg))
      rw [hsum2, Finset.sum_const, smul_eq_mul, mul_comm]
    intro y hy
    have h1 := hstab_two (quatEquiv 1) h1ne
    have h2 := hstab_two y hy
    have hS1 : {v : Quaternion ℝ | v ∈ G ∧
        quatEquiv.symm (quatEquiv 1) * v * (quatEquiv.symm (quatEquiv 1))⁻¹ ∈ G} = G := by
      ext v; simp
    rw [hS1] at h1
    have hle : ({v : Quaternion ℝ | v ∈ G ∧
        quatEquiv.symm y * v * (quatEquiv.symm y)⁻¹ ∈ G}).ncard ≤ G.ncard :=
      Set.ncard_le_ncard (fun _ hv => hv.1) hfin
    omega
  · ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      rw [quatAct_apply, mul_one]
      exact ⟨u * star v, hmul u hu (star v) (hstar v hv), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      refine ⟨quatAct w 1 (hunit w hw) (hunit 1 hone), ⟨w, hw, 1, hone, rfl⟩, ?_⟩
      simp [quatAct_apply]

/-! #### Exact Q(sqrt 5)/4 arithmetic for 2T (24-cell) and 2I (600-cell, icosahedron) -/

abbrev Q5 := ℤ × ℤ
abbrev Q5Quat := Q5 × Q5 × Q5 × Q5

def q5Add (x y : Q5) : Q5 := (x.1 + y.1, x.2 + y.2)
def q5Sub (x y : Q5) : Q5 := (x.1 - y.1, x.2 - y.2)
def q5Neg (x : Q5) : Q5 := (-x.1, -x.2)
def q5MulRaw (x y : Q5) : Q5 := (x.1 * y.1 + 5 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
def q5Div4 (x : Q5) : Q5 := (x.1 / 4, x.2 / 4)
def q5Div4Exact (x : Q5) : Bool := (x.1 % 4 == 0) && (x.2 % 4 == 0)

def q5QuatMulRaw (p q : Q5Quat) : Q5Quat :=
  let (a1, b1, c1, d1) := p
  let (a2, b2, c2, d2) := q
  ( q5Sub (q5Sub (q5Sub (q5MulRaw a1 a2) (q5MulRaw b1 b2)) (q5MulRaw c1 c2)) (q5MulRaw d1 d2),
    q5Sub (q5Add (q5Add (q5MulRaw a1 b2) (q5MulRaw b1 a2)) (q5MulRaw c1 d2)) (q5MulRaw d1 c2),
    q5Add (q5Sub (q5Add (q5MulRaw a1 c2) (q5MulRaw c1 a2)) (q5MulRaw b1 d2)) (q5MulRaw d1 b2),
    q5Sub (q5Add (q5Add (q5MulRaw a1 d2) (q5MulRaw d1 a2)) (q5MulRaw b1 c2)) (q5MulRaw c1 b2) )

def q5QuatMul (p q : Q5Quat) : Q5Quat :=
  let (r0, r1, r2, r3) := q5QuatMulRaw p q
  (q5Div4 r0, q5Div4 r1, q5Div4 r2, q5Div4 r3)

def q5QuatMulExact (p q : Q5Quat) : Bool :=
  let (r0, r1, r2, r3) := q5QuatMulRaw p q
  q5Div4Exact r0 && q5Div4Exact r1 && q5Div4Exact r2 && q5Div4Exact r3

def q5QuatConj (p : Q5Quat) : Q5Quat := (p.1, q5Neg p.2.1, q5Neg p.2.2.1, q5Neg p.2.2.2)
def q5QuatNeg (p : Q5Quat) : Q5Quat := (q5Neg p.1, q5Neg p.2.1, q5Neg p.2.2.1, q5Neg p.2.2.2)

def q5QuatNorm1 (p : Q5Quat) : Bool :=
  let (a, b, c, d) := p
  q5Add (q5Add (q5Add (q5MulRaw a a) (q5MulRaw b b)) (q5MulRaw c c)) (q5MulRaw d d) == (16, 0)

noncomputable def evalQ5 (x : Q5) : ℝ := ((x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 5) / 4

noncomputable def evalQ5Quat (p : Q5Quat) : Quaternion ℝ :=
  ⟨evalQ5 p.1, evalQ5 p.2.1, evalQ5 p.2.2.1, evalQ5 p.2.2.2⟩

lemma evalQ5_mul_raw (x y : Q5) :
    evalQ5 x * evalQ5 y =
      (((q5MulRaw x y).1 : ℝ) + ((q5MulRaw x y).2 : ℝ) * Real.sqrt 5) / 16 := by
  simp only [evalQ5, q5MulRaw]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  push_cast
  ring_nf
  rw [h5]
  ring

lemma evalQ5_div4 {x : Q5} (h : q5Div4Exact x = true) :
    evalQ5 (q5Div4 x) = ((x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 5) / 16 := by
  simp only [q5Div4Exact, Bool.and_eq_true, beq_iff_eq] at h
  simp only [evalQ5, q5Div4]
  have h1 : (4 : ℤ) * (x.1 / 4) = x.1 := by omega
  have h2 : (4 : ℤ) * (x.2 / 4) = x.2 := by omega
  have h1r : (4 : ℝ) * ((x.1 / 4 : ℤ) : ℝ) = (x.1 : ℝ) := by exact_mod_cast h1
  have h2r : (4 : ℝ) * ((x.2 / 4 : ℤ) : ℝ) = (x.2 : ℝ) := by exact_mod_cast h2
  rw [← h1r, ← h2r]
  ring

lemma evalQ5Quat_mul {p q : Q5Quat} (h : q5QuatMulExact p q = true) :
    evalQ5Quat p * evalQ5Quat q = evalQ5Quat (q5QuatMul p q) := by
  simp only [q5QuatMulExact, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  ext
  · rw [Quaternion.re_mul]
    simp only [evalQ5Quat, q5QuatMul]
    rw [evalQ5_div4 h0, evalQ5_mul_raw, evalQ5_mul_raw, evalQ5_mul_raw, evalQ5_mul_raw]
    simp only [q5QuatMulRaw, q5Sub, q5Add]
    push_cast; ring
  · rw [Quaternion.imI_mul]
    simp only [evalQ5Quat, q5QuatMul]
    rw [evalQ5_div4 h1, evalQ5_mul_raw, evalQ5_mul_raw, evalQ5_mul_raw, evalQ5_mul_raw]
    simp only [q5QuatMulRaw, q5Sub, q5Add]
    push_cast; ring
  · rw [Quaternion.imJ_mul]
    simp only [evalQ5Quat, q5QuatMul]
    rw [evalQ5_div4 h2, evalQ5_mul_raw, evalQ5_mul_raw, evalQ5_mul_raw, evalQ5_mul_raw]
    simp only [q5QuatMulRaw, q5Sub, q5Add]
    push_cast; ring
  · rw [Quaternion.imK_mul]
    simp only [evalQ5Quat, q5QuatMul]
    rw [evalQ5_div4 h3, evalQ5_mul_raw, evalQ5_mul_raw, evalQ5_mul_raw, evalQ5_mul_raw]
    simp only [q5QuatMulRaw, q5Sub, q5Add]
    push_cast; ring

lemma evalQ5Quat_conj (p : Q5Quat) : star (evalQ5Quat p) = evalQ5Quat (q5QuatConj p) := by
  ext
  · rw [Quaternion.re_star]; rfl
  · change -(evalQ5Quat p).imI = _; simp only [evalQ5Quat, q5QuatConj, evalQ5, q5Neg]; push_cast; ring
  · change -(evalQ5Quat p).imJ = _; simp only [evalQ5Quat, q5QuatConj, evalQ5, q5Neg]; push_cast; ring
  · change -(evalQ5Quat p).imK = _; simp only [evalQ5Quat, q5QuatConj, evalQ5, q5Neg]; push_cast; ring

lemma evalQ5Quat_neg (p : Q5Quat) : -(evalQ5Quat p) = evalQ5Quat (q5QuatNeg p) := by
  ext
  · change -(evalQ5Quat p).re = _; simp only [evalQ5Quat, q5QuatNeg, evalQ5, q5Neg]; push_cast; ring
  · change -(evalQ5Quat p).imI = _; simp only [evalQ5Quat, q5QuatNeg, evalQ5, q5Neg]; push_cast; ring
  · change -(evalQ5Quat p).imJ = _; simp only [evalQ5Quat, q5QuatNeg, evalQ5, q5Neg]; push_cast; ring
  · change -(evalQ5Quat p).imK = _; simp only [evalQ5Quat, q5QuatNeg, evalQ5, q5Neg]; push_cast; ring

lemma evalQ5Quat_norm {p : Q5Quat} (h : q5QuatNorm1 p = true) : ‖evalQ5Quat p‖ = 1 := by
  rw [quat_norm_eq_one_iff, Quaternion.normSq_def']
  simp only [q5QuatNorm1, beq_iff_eq] at h
  have h1 := congr_arg Prod.fst h
  have h2 := congr_arg Prod.snd h
  simp only [q5Add, q5MulRaw] at h1 h2
  have h1r : ((p.1.1 * p.1.1 + 5 * p.1.2 * p.1.2 + (p.2.1.1 * p.2.1.1 + 5 * p.2.1.2 * p.2.1.2) +
      (p.2.2.1.1 * p.2.2.1.1 + 5 * p.2.2.1.2 * p.2.2.1.2) +
      (p.2.2.2.1 * p.2.2.2.1 + 5 * p.2.2.2.2 * p.2.2.2.2) : ℤ) : ℝ) = 16 := by exact_mod_cast h1
  have h2r : ((p.1.1 * p.1.2 + p.1.2 * p.1.1 + (p.2.1.1 * p.2.1.2 + p.2.1.2 * p.2.1.1) +
      (p.2.2.1.1 * p.2.2.1.2 + p.2.2.1.2 * p.2.2.1.1) +
      (p.2.2.2.1 * p.2.2.2.2 + p.2.2.2.2 * p.2.2.2.1) : ℤ) : ℝ) = 0 := by exact_mod_cast h2
  push_cast at h1r h2r
  simp only [evalQ5Quat, evalQ5]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 16 : ℝ) * h1r + (Real.sqrt 5 / 16) * h2r +
    ((p.1.2 : ℝ) ^ 2 + (p.2.1.2 : ℝ) ^ 2 + (p.2.2.1.2 : ℝ) ^ 2 + (p.2.2.2.2 : ℝ) ^ 2) / 16 * h5

lemma evalQ5Quat_one : evalQ5Quat ((4, 0), (0, 0), (0, 0), (0, 0)) = 1 := by
  have h1re : (1 : Quaternion ℝ).re = 1 := rfl
  have h1i : (1 : Quaternion ℝ).imI = 0 := rfl
  have h1j : (1 : Quaternion ℝ).imJ = 0 := rfl
  have h1k : (1 : Quaternion ℝ).imK = 0 := rfl
  ext <;> simp [h1re, h1i, h1j, h1k, evalQ5Quat, evalQ5]

/-! #### Instantiation 1: 24-cell via 2T list -/

def hurwitzList : List Q5Quat :=
  [ ((4,0),(0,0),(0,0),(0,0)), ((-4,0),(0,0),(0,0),(0,0)),
    ((0,0),(4,0),(0,0),(0,0)), ((0,0),(-4,0),(0,0),(0,0)),
    ((0,0),(0,0),(4,0),(0,0)), ((0,0),(0,0),(-4,0),(0,0)),
    ((0,0),(0,0),(0,0),(4,0)), ((0,0),(0,0),(0,0),(-4,0)) ] ++
  ([((2 : ℤ), (0 : ℤ)), (-2, 0)].flatMap fun a =>
    [((2 : ℤ), (0 : ℤ)), (-2, 0)].flatMap fun b =>
      [((2 : ℤ), (0 : ℤ)), (-2, 0)].flatMap fun c =>
        [((2 : ℤ), (0 : ℤ)), (-2, 0)].map fun d => (a, b, c, d))

lemma hurwitz_norm1 : ∀ p ∈ hurwitzList, q5QuatNorm1 p = true := by decide
lemma hurwitz_mul_exact : ∀ p ∈ hurwitzList, ∀ q ∈ hurwitzList, q5QuatMulExact p q = true := by decide
lemma hurwitz_mul_mem : ∀ p ∈ hurwitzList, ∀ q ∈ hurwitzList, q5QuatMul p q ∈ hurwitzList := by decide
lemma hurwitz_conj_mem : ∀ p ∈ hurwitzList, q5QuatConj p ∈ hurwitzList := by decide
lemma hurwitz_neg_mem : ∀ p ∈ hurwitzList, q5QuatNeg p ∈ hurwitzList := by decide

lemma hurwitz_image_eq :
    quatEquiv '' (evalQ5Quat '' {p : Q5Quat | p ∈ hurwitzList}) = cell24Vertices := by
  ext v
  simp only [Set.mem_image, cell24Vertices]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    simp only [hurwitzList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_map] at hp
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
      ⟨a, ha, b, hb, c, hc, d, hd, rfl⟩
    · left; refine ⟨0, Or.inl ?_⟩
      rw [quatEquiv_apply]; ext i; fin_cases i <;> simp [evalQ5Quat, evalQ5, stdBasis_apply]
    · left; refine ⟨0, Or.inr ?_⟩
      rw [quatEquiv_apply]; ext i; fin_cases i <;> simp [evalQ5Quat, evalQ5, stdBasis_apply]
    · left; refine ⟨1, Or.inl ?_⟩
      rw [quatEquiv_apply]; ext i; fin_cases i <;> simp [evalQ5Quat, evalQ5, stdBasis_apply]
    · left; refine ⟨1, Or.inr ?_⟩
      rw [quatEquiv_apply]; ext i; fin_cases i <;> simp [evalQ5Quat, evalQ5, stdBasis_apply]
    · left; refine ⟨2, Or.inl ?_⟩
      rw [quatEquiv_apply]; ext i; fin_cases i <;> simp [evalQ5Quat, evalQ5, stdBasis_apply]
    · left; refine ⟨2, Or.inr ?_⟩
      rw [quatEquiv_apply]; ext i; fin_cases i <;> simp [evalQ5Quat, evalQ5, stdBasis_apply]
    · left; refine ⟨3, Or.inl ?_⟩
      rw [quatEquiv_apply]; ext i; fin_cases i <;> simp [evalQ5Quat, evalQ5, stdBasis_apply]
    · left; refine ⟨3, Or.inr ?_⟩
      rw [quatEquiv_apply]; ext i; fin_cases i <;> simp [evalQ5Quat, evalQ5, stdBasis_apply]
    · right
      intro i
      rw [quatEquiv_apply]
      fin_cases i
      · rcases ha with rfl | rfl <;> [left; right] <;>
          simp [evalQ5Quat, evalQ5] <;> norm_num
      · rcases hb with rfl | rfl <;> [left; right] <;>
          simp [evalQ5Quat, evalQ5] <;> norm_num
      · rcases hc with rfl | rfl <;> [left; right] <;>
          simp [evalQ5Quat, evalQ5] <;> norm_num
      · rcases hd with rfl | rfl <;> [left; right] <;>
          simp [evalQ5Quat, evalQ5] <;> norm_num
  · rintro (⟨i, rfl | rfl⟩ | hhalf)
    · fin_cases i
      · refine ⟨evalQ5Quat ((4,0),(0,0),(0,0),(0,0)), ⟨_, by decide, rfl⟩, ?_⟩
        rw [quatEquiv_apply]; ext j; fin_cases j <;> simp [evalQ5Quat, evalQ5, stdBasis_apply]
      · refine ⟨evalQ5Quat ((0,0),(4,0),(0,0),(0,0)), ⟨_, by decide, rfl⟩, ?_⟩
        rw [quatEquiv_apply]; ext j; fin_cases j <;> simp [evalQ5Quat, evalQ5, stdBasis_apply]
      · refine ⟨evalQ5Quat ((0,0),(0,0),(4,0),(0,0)), ⟨_, by decide, rfl⟩, ?_⟩
        rw [quatEquiv_apply]; ext j; fin_cases j <;> simp [evalQ5Quat, evalQ5, stdBasis_apply]
      · refine ⟨evalQ5Quat ((0,0),(0,0),(0,0),(4,0)), ⟨_, by decide, rfl⟩, ?_⟩
        rw [quatEquiv_apply]; ext j; fin_cases j <;> simp [evalQ5Quat, evalQ5, stdBasis_apply]
    · fin_cases i
      · refine ⟨evalQ5Quat ((-4,0),(0,0),(0,0),(0,0)), ⟨_, by decide, rfl⟩, ?_⟩
        rw [quatEquiv_apply]; ext j; fin_cases j <;> simp [evalQ5Quat, evalQ5, stdBasis_apply]
      · refine ⟨evalQ5Quat ((0,0),(-4,0),(0,0),(0,0)), ⟨_, by decide, rfl⟩, ?_⟩
        rw [quatEquiv_apply]; ext j; fin_cases j <;> simp [evalQ5Quat, evalQ5, stdBasis_apply]
      · refine ⟨evalQ5Quat ((0,0),(0,0),(-4,0),(0,0)), ⟨_, by decide, rfl⟩, ?_⟩
        rw [quatEquiv_apply]; ext j; fin_cases j <;> simp [evalQ5Quat, evalQ5, stdBasis_apply]
      · refine ⟨evalQ5Quat ((0,0),(0,0),(0,0),(-4,0)), ⟨_, by decide, rfl⟩, ?_⟩
        rw [quatEquiv_apply]; ext j; fin_cases j <;> simp [evalQ5Quat, evalQ5, stdBasis_apply]
    · classical
      have h0 := hhalf 0; have h1 := hhalf 1; have h2 := hhalf 2; have h3 := hhalf 3
      let pick : ℝ → Q5 := fun x => if x = 1/2 then (2, 0) else (-2, 0)
      have hpick : ∀ x, (x = 1/2 ∨ x = -(1/2)) → evalQ5 (pick x) = x := by
        intro x hx; rcases hx with rfl | rfl <;> simp [pick, evalQ5] <;> norm_num
      have hpmem : ∀ x, pick x ∈ [((2 : ℤ), (0 : ℤ)), (-2, 0)] := by
        intro x; by_cases h : x = 1/2
        · simp [pick, h]
        · rw [show pick x = (-2, 0) from if_neg h]; simp
      refine ⟨evalQ5Quat (pick (v 0), pick (v 1), pick (v 2), pick (v 3)),
        ⟨_, ?_, rfl⟩, ?_⟩
      · simp only [hurwitzList, List.mem_append, List.mem_flatMap, List.mem_map]
        right
        exact ⟨pick (v 0), hpmem _, pick (v 1), hpmem _, pick (v 2), hpmem _,
          pick (v 3), hpmem _, rfl⟩
      · rw [quatEquiv_apply]; ext j; fin_cases j <;>
          simp [evalQ5Quat, hpick _ h0, hpick _ h1, hpick _ h2, hpick _ h3]

lemma recover_cell24 :
    ∃ (Γ : Subgroup (O 4)) (x : E 4),
      (Γ : Set (O 4)).Finite ∧ IsIrreducible Γ ∧ HasMaxStab Γ x ∧
      orbitHull Γ x = cell24 := by
  let G : Set (Quaternion ℝ) := evalQ5Quat '' {p : Q5Quat | p ∈ hurwitzList}
  have hfin : G.Finite := (hurwitzList.finite_toSet).image evalQ5Quat
  have hunit : ∀ q ∈ G, ‖q‖ = 1 := by
    rintro _ ⟨p, hp, rfl⟩; exact evalQ5Quat_norm (hurwitz_norm1 p hp)
  have hone : (1 : Quaternion ℝ) ∈ G := ⟨((4,0),(0,0),(0,0),(0,0)), by decide, evalQ5Quat_one⟩
  have hi : (⟨0, 1, 0, 0⟩ : Quaternion ℝ) ∈ G := by
    refine ⟨((0,0),(4,0),(0,0),(0,0)), by decide, ?_⟩
    ext <;> simp [evalQ5Quat, evalQ5]
  have hj : (⟨0, 0, 1, 0⟩ : Quaternion ℝ) ∈ G := by
    refine ⟨((0,0),(0,0),(4,0),(0,0)), by decide, ?_⟩
    ext <;> simp [evalQ5Quat, evalQ5]
  have hk : (⟨0, 0, 0, 1⟩ : Quaternion ℝ) ∈ G := by
    refine ⟨((0,0),(0,0),(0,0),(4,0)), by decide, ?_⟩
    ext <;> simp [evalQ5Quat, evalQ5]
  have hmul : ∀ p ∈ G, ∀ q ∈ G, p * q ∈ G := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [evalQ5Quat_mul (hurwitz_mul_exact p hp q hq)]
    exact ⟨q5QuatMul p q, hurwitz_mul_mem p hp q hq, rfl⟩
  have hstar : ∀ q ∈ G, star q ∈ G := by
    rintro _ ⟨p, hp, rfl⟩
    rw [evalQ5Quat_conj]
    exact ⟨q5QuatConj p, hurwitz_conj_mem p hp, rfl⟩
  have hneg : ∀ q ∈ G, -q ∈ G := by
    rintro _ ⟨p, hp, rfl⟩
    rw [evalQ5Quat_neg]
    exact ⟨q5QuatNeg p, hurwitz_neg_mem p hp, rfl⟩
  obtain ⟨Γ, hΓfin, hΓirr, hΓmax, hΓorb⟩ :=
    recover_from_quat_group G hfin hunit hone hmul hstar hneg hi hj hk
  refine ⟨Γ, quatEquiv 1, hΓfin, hΓirr, hΓmax, ?_⟩
  rw [orbitHull, hΓorb, hurwitz_image_eq, cell24]

/-! #### Instantiation 2: 600-cell and 120-cell via 2I (120 icosians) -/

def evenPerms4 : List (Fin 4 → Fin 4) :=
  [ ![0,1,2,3], ![0,2,3,1], ![0,3,1,2],
    ![1,0,3,2], ![1,2,0,3], ![1,3,2,0],
    ![2,0,1,3], ![2,1,3,0], ![2,3,0,1],
    ![3,0,2,1], ![3,1,0,2], ![3,2,1,0] ]

def icosianBase : Fin 4 → Q5 := ![(0, 0), (2, 0), (1, 1), (-1, 1)]
def q5Scale (s : ℤ) (x : Q5) : Q5 := (s * x.1, s * x.2)
def icosianG1 : Q5Quat := ((2, 0), (2, 0), (2, 0), (2, 0))
def icosianG2 : Q5Quat := ((1, 1), (-2, 0), (-1, 1), (0, 0))

def mkIco (a1 b1 a2 b2 a3 b3 a4 b4 : ℤ) (p : ℕ) (g : Bool) : Q5Quat × ℕ × Bool :=
  (((a1, b1), (a2, b2), (a3, b3), (a4, b4)), p, g)

def icosianTable : List (Q5Quat × ℕ × Bool) := [
  mkIco 4 0 0 0 0 0 0 0 0 false,
  mkIco 2 0 2 0 2 0 2 0 0 false,
  mkIco 1 1 (-2) 0 (-1) 1 0 0 0 true,
  mkIco (-2) 0 2 0 2 0 2 0 1 false,
  mkIco 2 0 (-1) 1 1 1 0 0 1 true,
  mkIco 2 0 0 0 (-1) 1 1 1 2 false,
  mkIco (-1) 1 (-1) (-1) 2 0 0 0 2 true,
  mkIco (-4) 0 0 0 0 0 0 0 3 false,
  mkIco 1 (-1) 1 1 2 0 0 0 3 true,
  mkIco 1 (-1) 0 0 1 1 2 0 4 false,
  mkIco (-1) 1 0 0 1 1 (-2) 0 4 true,
  mkIco 1 (-1) 2 0 0 0 1 1 5 false,
  mkIco (-1) 1 0 0 1 1 2 0 5 true,
  mkIco (-1) 1 (-2) 0 0 0 1 1 6 false,
  mkIco 1 (-1) (-1) (-1) 2 0 0 0 6 true,
  mkIco (-2) 0 (-2) 0 (-2) 0 (-2) 0 7 false,
  mkIco (-1) (-1) 2 0 1 (-1) 0 0 7 true,
  mkIco (-1) (-1) 0 0 2 0 1 (-1) 8 false,
  mkIco 0 0 1 1 (-1) 1 (-2) 0 8 true,
  mkIco (-1) (-1) 1 (-1) 0 0 2 0 9 false,
  mkIco (-2) 0 (-1) 1 1 1 0 0 9 true,
  mkIco 0 0 (-2) 0 1 1 (-1) 1 10 false,
  mkIco 0 0 1 (-1) 2 0 (-1) (-1) 10 true,
  mkIco 0 0 1 1 (-1) 1 2 0 11 true,
  mkIco (-2) 0 0 0 (-1) 1 1 1 12 false,
  mkIco 0 0 0 0 4 0 0 0 12 true,
  mkIco 0 0 (-1) 1 (-2) 0 1 1 13 false,
  mkIco 0 0 1 (-1) 2 0 1 1 13 true,
  mkIco 0 0 (-1) (-1) 1 (-1) 2 0 14 false,
  mkIco (-1) (-1) (-2) 0 (-1) 1 0 0 14 true,
  mkIco 2 0 (-2) 0 (-2) 0 (-2) 0 15 false,
  mkIco (-2) 0 1 (-1) (-1) (-1) 0 0 15 true,
  mkIco (-2) 0 0 0 1 (-1) (-1) (-1) 16 false,
  mkIco 1 (-1) 1 1 (-2) 0 0 0 16 true,
  mkIco (-2) 0 (-1) (-1) 0 0 1 (-1) 17 false,
  mkIco (-1) (-1) (-1) 1 0 0 (-2) 0 17 true,
  mkIco 1 (-1) 0 0 1 1 (-2) 0 18 false,
  mkIco (-1) 1 2 0 0 0 (-1) (-1) 18 true,
  mkIco (-1) (-1) (-1) 1 0 0 2 0 19 true,
  mkIco (-2) 0 2 0 2 0 (-2) 0 20 true,
  mkIco 1 (-1) (-2) 0 0 0 1 1 21 false,
  mkIco (-2) 0 1 (-1) 1 1 0 0 21 true,
  mkIco 1 (-1) (-2) 0 0 0 (-1) (-1) 22 true,
  mkIco (-1) (-1) 2 0 (-1) 1 0 0 23 false,
  mkIco (-1) 1 1 1 2 0 0 0 23 true,
  mkIco (-1) (-1) 0 0 (-2) 0 (-1) 1 24 false,
  mkIco (-2) 0 (-2) 0 2 0 2 0 25 false,
  mkIco (-1) 1 2 0 0 0 1 1 26 true,
  mkIco (-2) 0 0 0 1 (-1) 1 1 27 false,
  mkIco (-1) 1 0 0 (-1) (-1) 2 0 28 false,
  mkIco 1 (-1) (-1) (-1) (-2) 0 0 0 29 false,
  mkIco (-1) 1 (-1) (-1) (-2) 0 0 0 30 true,
  mkIco (-1) 1 0 0 (-1) (-1) (-2) 0 31 false,
  mkIco 1 (-1) 0 0 (-1) (-1) 2 0 31 true,
  mkIco (-1) 1 (-2) 0 0 0 (-1) (-1) 32 false,
  mkIco 1 (-1) 0 0 (-1) (-1) (-2) 0 32 true,
  mkIco 1 (-1) 2 0 0 0 (-1) (-1) 33 false,
  mkIco (-1) 1 1 1 (-2) 0 0 0 33 true,
  mkIco (-1) (-1) (-2) 0 1 (-1) 0 0 34 true,
  mkIco (-2) 0 2 0 (-2) 0 (-2) 0 35 true,
  mkIco (-2) 0 0 0 (-1) 1 (-1) (-1) 36 true,
  mkIco 2 0 0 0 1 (-1) (-1) (-1) 37 true,
  mkIco (-1) (-1) 0 0 (-2) 0 1 (-1) 38 false,
  mkIco (-2) 0 1 1 0 0 (-1) 1 38 true,
  mkIco (-2) 0 (-2) 0 2 0 (-2) 0 39 false,
  mkIco (-2) 0 (-1) (-1) 0 0 (-1) 1 41 false,
  mkIco 2 0 (-1) (-1) 0 0 1 (-1) 42 false,
  mkIco (-1) (-1) 1 (-1) 0 0 (-2) 0 43 false,
  mkIco (-2) 0 1 1 0 0 1 (-1) 43 true,
  mkIco 2 0 2 0 2 0 (-2) 0 44 true,
  mkIco (-2) 0 2 0 (-2) 0 2 0 45 true,
  mkIco (-2) 0 (-2) 0 (-2) 0 2 0 46 false,
  mkIco (-1) (-1) 0 0 2 0 (-1) 1 46 true,
  mkIco (-2) 0 (-1) 1 (-1) (-1) 0 0 48 false,
  mkIco 2 0 0 0 1 (-1) 1 1 49 true,
  mkIco 2 0 1 (-1) (-1) (-1) 0 0 50 false,
  mkIco 1 1 0 0 (-2) 0 (-1) 1 51 false,
  mkIco 1 1 (-1) 1 0 0 (-2) 0 52 false,
  mkIco 0 0 2 0 (-1) (-1) 1 (-1) 53 false,
  mkIco 0 0 (-1) (-1) 1 (-1) (-2) 0 54 true,
  mkIco 0 0 0 0 (-4) 0 0 0 55 true,
  mkIco 0 0 (-1) 1 (-2) 0 (-1) (-1) 56 true,
  mkIco 1 1 2 0 1 (-1) 0 0 57 true,
  mkIco 0 0 (-2) 0 (-1) (-1) 1 (-1) 58 false,
  mkIco 0 0 0 0 0 0 (-4) 0 59 false,
  mkIco 0 0 (-1) (-1) (-1) 1 (-2) 0 60 false,
  mkIco 1 1 0 0 2 0 1 (-1) 61 false,
  mkIco 0 0 1 (-1) (-2) 0 (-1) (-1) 62 false,
  mkIco 0 0 4 0 0 0 0 0 63 true,
  mkIco 0 0 (-4) 0 0 0 0 0 64 false,
  mkIco 0 0 (-2) 0 (-1) (-1) (-1) 1 65 false,
  mkIco 1 1 1 (-1) 0 0 2 0 66 false,
  mkIco 0 0 1 1 1 (-1) (-2) 0 68 true,
  mkIco 2 0 0 0 (-1) 1 (-1) (-1) 69 true,
  mkIco 0 0 1 1 1 (-1) 2 0 70 true,
  mkIco 0 0 2 0 (-1) (-1) (-1) 1 73 true,
  mkIco 2 0 (-2) 0 (-2) 0 2 0 75 true,
  mkIco 2 0 1 1 0 0 (-1) 1 76 false,
  mkIco 1 1 1 (-1) 0 0 (-2) 0 77 true,
  mkIco 2 0 (-1) 1 (-1) (-1) 0 0 78 true,
  mkIco 1 1 (-2) 0 1 (-1) 0 0 79 false,
  mkIco 2 0 2 0 (-2) 0 (-2) 0 80 false,
  mkIco 1 1 0 0 (-2) 0 1 (-1) 83 false,
  mkIco 2 0 (-2) 0 2 0 (-2) 0 84 false,
  mkIco 2 0 (-1) (-1) 0 0 (-1) 1 85 false,
  mkIco 2 0 1 1 0 0 1 (-1) 88 true,
  mkIco 0 0 1 (-1) (-2) 0 1 1 90 true,
  mkIco 2 0 (-2) 0 2 0 2 0 91 true,
  mkIco 0 0 (-1) 1 2 0 (-1) (-1) 92 false,
  mkIco 2 0 1 (-1) 1 1 0 0 93 false,
  mkIco 2 0 2 0 (-2) 0 2 0 95 true,
  mkIco 1 1 2 0 (-1) 1 0 0 97 true,
  mkIco 1 1 0 0 2 0 (-1) 1 98 false,
  mkIco 1 1 (-1) 1 0 0 2 0 100 false,
  mkIco 0 0 (-1) (-1) (-1) 1 2 0 104 true,
  mkIco 0 0 2 0 1 1 1 (-1) 105 false,
  mkIco 0 0 0 0 0 0 4 0 106 true,
  mkIco 0 0 (-2) 0 1 1 1 (-1) 108 false,
  mkIco 0 0 2 0 1 1 (-1) 1 111 false,
  mkIco 0 0 (-1) 1 2 0 1 1 112 false
]

def icosianList : List Q5Quat := icosianTable.map Prod.fst

def icosianElem (k : Fin 120) : Q5Quat := (icosianTable.getD k.val (((4,0),(0,0),(0,0),(0,0)), 0, false)).1

lemma icosianTable_len : icosianTable.length = 120 := by decide
lemma icosianList_len : icosianList.length = 120 := by decide
lemma icosianList_nodup : icosianList.Nodup := by decide
lemma icosian_norm1 : ∀ p ∈ icosianList, q5QuatNorm1 p = true := by decide
def q5Mem (x : Q5Quat) : List Q5Quat → Bool
  | [] => false
  | y :: ys => if x == y then true else q5Mem x ys

lemma q5Mem_iff (x : Q5Quat) (L : List Q5Quat) : q5Mem x L = true ↔ x ∈ L := by
  induction L with
  | nil => simp [q5Mem]
  | cons y ys ih =>
    simp only [q5Mem, List.mem_cons]
    by_cases h : x = y
    · simp [h]
    · simp [h, ih]

def q5All (P : Q5Quat → Bool) : List Q5Quat → Bool
  | [] => true
  | y :: ys => if P y then q5All P ys else false

lemma q5All_iff (P : Q5Quat → Bool) (L : List Q5Quat) :
    q5All P L = true ↔ ∀ x ∈ L, P x = true := by
  induction L with
  | nil => simp [q5All]
  | cons y ys ih =>
    simp only [q5All, List.mem_cons]
    cases hP : P y
    · simp only [Bool.false_eq_true, ↓reduceIte, false_iff, not_forall]
      exact ⟨y, Or.inl rfl, by simp [hP]⟩
    · simp only [↓reduceIte, ih]
      constructor
      · rintro hall x (rfl | hx)
        · exact hP
        · exact hall x hx
      · intro hall x hx
        exact hall x (Or.inr hx)

lemma icosian_conj_mem : ∀ p ∈ icosianList, q5QuatConj p ∈ icosianList := by
  have h : q5All (fun p => q5Mem (q5QuatConj p) icosianList) icosianList = true := by decide
  intro p hp
  exact (q5Mem_iff _ _).mp ((q5All_iff _ _).mp h p hp)

lemma icosian_neg_mem : ∀ p ∈ icosianList, q5QuatNeg p ∈ icosianList := by
  have h : q5All (fun p => q5Mem (q5QuatNeg p) icosianList) icosianList = true := by decide
  intro p hp
  exact (q5Mem_iff _ _).mp ((q5All_iff _ _).mp h p hp)

lemma icosian_g1_exact : ∀ p ∈ icosianList, q5QuatMulExact icosianG1 p = true := by
  have h : q5All (fun p => q5QuatMulExact icosianG1 p) icosianList = true := by decide
  exact (q5All_iff _ _).mp h

def q5MemFast (x : Q5Quat) (L : List Q5Quat) : Bool :=
  q5Mem x (L.take 30) || q5Mem x ((L.drop 30).take 30) ||
  q5Mem x ((L.drop 60).take 30) || q5Mem x (L.drop 90)

lemma q5MemFast_imp {x : Q5Quat} {L : List Q5Quat} (h : q5MemFast x L = true) : x ∈ L := by
  unfold q5MemFast at h
  simp only [Bool.or_eq_true, q5Mem_iff] at h
  rcases h with ((h | h) | h) | h
  · exact List.mem_of_mem_take h
  · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
  · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
  · exact List.mem_of_mem_drop h

lemma q5All_chunked {P : Q5Quat → Bool} {L : List Q5Quat}
    (h1 : q5All P (L.take 40) = true)
    (h2 : q5All P ((L.drop 40).take 40) = true)
    (h3 : q5All P ((L.drop 80).take 40) = true)
    (h4 : q5All P (L.drop 120) = true) :
    ∀ x ∈ L, P x = true := by
  have hall : ∀ (A B : List Q5Quat), q5All P A = true → q5All P B = true →
      q5All P (A ++ B) = true := by
    intro A B hA hB
    rw [q5All_iff] at hA hB ⊢
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hA x hx
    · exact hB x hx
  have hcat : L = L.take 40 ++ (L.drop 40).take 40 ++ (L.drop 80).take 40 ++ L.drop 120 := by
    conv_lhs => rw [← List.take_append_drop 40 L]
    rw [List.append_assoc, List.append_assoc]
    congr 1
    conv_lhs => rw [← List.take_append_drop 40 (L.drop 40)]
    rw [List.drop_drop]
    congr 1
    conv_lhs => rw [← List.take_append_drop 40 (L.drop 80)]
    rw [List.drop_drop]
  rw [hcat]
  exact (q5All_iff P _).mp (hall _ _ (hall _ _ (hall _ _ h1 h2) h3) h4)

lemma icosian_g1_mem : ∀ p ∈ icosianList, q5QuatMul icosianG1 p ∈ icosianList := by
  have h := q5All_chunked (P := fun p => q5MemFast (q5QuatMul icosianG1 p) icosianList)
    (L := icosianList) (by decide) (by decide) (by decide) (by decide)
  intro p hp; exact q5MemFast_imp (h p hp)

lemma icosian_g2_exact : ∀ p ∈ icosianList, q5QuatMulExact icosianG2 p = true := by
  have h : q5All (fun p => q5QuatMulExact icosianG2 p) icosianList = true := by decide
  exact (q5All_iff _ _).mp h

lemma icosian_g2_mem : ∀ p ∈ icosianList, q5QuatMul icosianG2 p ∈ icosianList := by
  have h := q5All_chunked (P := fun p => q5MemFast (q5QuatMul icosianG2 p) icosianList)
    (L := icosianList) (by decide) (by decide) (by decide) (by decide)
  intro p hp; exact q5MemFast_imp (h p hp)

lemma icosianTable_zero : icosianElem 0 = ((4, 0), (0, 0), (0, 0), (0, 0)) := by decide

lemma icosianTable_step :
    ∀ k : Fin 120, k.val > 0 →
      let entry := icosianTable.getD k.val (((4,0),(0,0),(0,0),(0,0)), 0, false)
      let p := entry.2.1
      let g := if entry.2.2 then icosianG2 else icosianG1
      p < k.val ∧ ∃ hp : p < 120, entry.1 = q5QuatMul g (icosianElem ⟨p, hp⟩) := by
  decide

lemma icosianElem_mem (k : Fin 120) : icosianElem k ∈ icosianList := by
  have hk : k.val < icosianTable.length := by rw [icosianTable_len]; exact k.isLt
  have hget : icosianTable.getD k.val (((4,0),(0,0),(0,0),(0,0)), 0, false) = icosianTable[k.val]'hk := by
    simp [List.getD_eq_getElem?_getD, hk]
  unfold icosianElem
  rw [hget]
  exact List.mem_map.mpr ⟨_, List.getElem_mem hk, rfl⟩

lemma mem_icosianList_iff (q : Q5Quat) : q ∈ icosianList ↔ ∃ k : Fin 120, icosianElem k = q := by
  constructor
  · intro hq
    rcases List.mem_map.mp hq with ⟨x, hx, rfl⟩
    rcases List.getElem_of_mem hx with ⟨i, hi, hxi⟩
    have hi120 : i < 120 := by rw [icosianTable_len] at hi; exact hi
    refine ⟨⟨i, hi120⟩, ?_⟩
    unfold icosianElem
    have hget : icosianTable.getD i (((4,0),(0,0),(0,0),(0,0)), 0, false) = icosianTable[i]'hi := by
      simp [List.getD_eq_getElem?_getD, hi]
    rw [hget, hxi]
  · rintro ⟨k, rfl⟩
    exact icosianElem_mem k

lemma icosian_mul_mem_eval {p q : Q5Quat} (hp : p ∈ icosianList) (hq : q ∈ icosianList) :
    evalQ5Quat p * evalQ5Quat q ∈ evalQ5Quat '' {r : Q5Quat | r ∈ icosianList} := by
  rcases (mem_icosianList_iff p).mp hp with ⟨k, rfl⟩
  have hind : ∀ m : ℕ, ∀ hm : m < 120,
      evalQ5Quat (icosianElem ⟨m, hm⟩) * evalQ5Quat q ∈
        evalQ5Quat '' {r : Q5Quat | r ∈ icosianList} := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · change evalQ5Quat (icosianElem 0) * evalQ5Quat q ∈ _
        rw [icosianTable_zero, evalQ5Quat_one, one_mul]
        exact ⟨q, hq, rfl⟩
      · have hst := icosianTable_step ⟨m, hm⟩ hpos
        rcases hst with ⟨hlt, hp120, heq⟩
        set entry := icosianTable.getD m (((4,0),(0,0),(0,0),(0,0)), 0, false)
        set g := if entry.2.2 then icosianG2 else icosianG1
        have hprev_mem : icosianElem ⟨entry.2.1, hp120⟩ ∈ icosianList := icosianElem_mem _
        have hg_exact : ∀ r ∈ icosianList, q5QuatMulExact g r = true := by
          intro r hr; dsimp only [g]; split_ifs
          · exact icosian_g2_exact r hr
          · exact icosian_g1_exact r hr
        have hg_mem : ∀ r ∈ icosianList, q5QuatMul g r ∈ icosianList := by
          intro r hr; dsimp only [g]; split_ifs
          · exact icosian_g2_mem r hr
          · exact icosian_g1_mem r hr
        have heq' : icosianElem ⟨m, hm⟩ = q5QuatMul g (icosianElem ⟨entry.2.1, hp120⟩) := heq
        rw [heq', ← evalQ5Quat_mul (hg_exact _ hprev_mem), mul_assoc]
        rcases ih entry.2.1 hlt hp120 with ⟨s, hs, hseq⟩
        rw [← hseq, evalQ5Quat_mul (hg_exact s hs)]
        exact ⟨q5QuatMul g s, hg_mem s hs, rfl⟩
  exact hind k.val k.isLt

lemma evalQ5_icosianBase (k : Fin 4) :
    evalQ5 (icosianBase k) = ![0, 1 / 2, goldenRatio / 2, (goldenRatio - 1) / 2] k := by
  fin_cases k <;> simp [icosianBase, evalQ5, goldenRatio] <;> ring

lemma evalQ5_scale (s : ℤ) (x : Q5) :
    evalQ5 (q5Scale s x) = (s : ℝ) * evalQ5 x := by
  simp only [evalQ5, q5Scale]
  push_cast
  ring

lemma evenPerms4_iff (f : Fin 4 → Fin 4) :
    f ∈ evenPerms4 ↔ ∃ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 ∧ ∀ i, f i = σ i := by
  constructor
  · intro hf
    simp only [evenPerms4, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, fun i => by fin_cases i <;> rfl⟩
    · exact ⟨Equiv.swap 1 2 * Equiv.swap 2 3, by decide, fun i => by fin_cases i <;> rfl⟩
    · exact ⟨Equiv.swap 1 3 * Equiv.swap 3 2, by decide, fun i => by fin_cases i <;> rfl⟩
    · exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide, fun i => by fin_cases i <;> rfl⟩
    · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by decide, fun i => by fin_cases i <;> rfl⟩
    · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 3, by decide, fun i => by fin_cases i <;> rfl⟩
    · exact ⟨Equiv.swap 0 2 * Equiv.swap 2 1, by decide, fun i => by fin_cases i <;> rfl⟩
    · exact ⟨Equiv.swap 0 2 * Equiv.swap 2 3, by decide, fun i => by fin_cases i <;> rfl⟩
    · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, fun i => by fin_cases i <;> rfl⟩
    · exact ⟨Equiv.swap 0 3 * Equiv.swap 3 1, by decide, fun i => by fin_cases i <;> rfl⟩
    · exact ⟨Equiv.swap 0 3 * Equiv.swap 3 2, by decide, fun i => by fin_cases i <;> rfl⟩
    · exact ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by decide, fun i => by fin_cases i <;> rfl⟩
  · rintro ⟨σ, hσ, hf⟩
    have hfun : f = (fun i => σ i) := funext hf
    rw [hfun]
    have hall : ∀ τ : Equiv.Perm (Fin 4), Equiv.Perm.sign τ = 1 → (fun i => τ i) ∈ evenPerms4 := by
      decide
    exact hall σ hσ

def icosian96List : List Q5Quat :=
  evenPerms4.flatMap fun σ =>
    [(1 : ℤ), -1].flatMap fun s0 =>
      [(1 : ℤ), -1].flatMap fun s1 =>
        [(1 : ℤ), -1].flatMap fun s2 =>
          [(1 : ℤ), -1].map fun s3 =>
            (q5Scale s0 (icosianBase (σ 0)),
             q5Scale s1 (icosianBase (σ 1)),
             q5Scale s2 (icosianBase (σ 2)),
             q5Scale s3 (icosianBase (σ 3)))

def q5Mem96 (x : Q5Quat) : Bool :=
  q5Mem x (icosian96List.take 48) || q5Mem x ((icosian96List.drop 48).take 48) ||
  q5Mem x ((icosian96List.drop 96).take 48) || q5Mem x (icosian96List.drop 144)

lemma q5Mem96_imp {x : Q5Quat} (h : q5Mem96 x = true) : x ∈ icosian96List := by
  unfold q5Mem96 at h
  simp only [Bool.or_eq_true, q5Mem_iff] at h
  rcases h with ((h | h) | h) | h
  · exact List.mem_of_mem_take h
  · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
  · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
  · exact List.mem_of_mem_drop h

lemma icosianList_sub_union :
    ∀ p ∈ icosianList, p ∈ hurwitzList ∨ p ∈ icosian96List := by
  have h := q5All_chunked (P := fun p => q5Mem p hurwitzList || q5Mem96 p)
    (L := icosianList) (by decide) (by decide) (by decide) (by decide)
  intro p hp
  have h2 := Bool.or_eq_true_iff.mp (h p hp)
  exact h2.imp (q5Mem_iff _ _).mp q5Mem96_imp

lemma hurwitz_sub_icosianList : ∀ p ∈ hurwitzList, p ∈ icosianList := by
  have h : q5All (fun p => q5MemFast p icosianList) hurwitzList = true := by decide
  intro p hp
  exact q5MemFast_imp ((q5All_iff _ _).mp h p hp)

lemma icosian96_sub_icosianList : ∀ p ∈ icosian96List, p ∈ icosianList := by
  have h := q5All_chunked (P := fun p => q5MemFast p icosianList)
    (L := icosian96List) (by decide) (by decide) (by decide) (by decide)
  intro p hp
  exact q5MemFast_imp (h p hp)

lemma icosian_image_eq :
    quatEquiv '' (evalQ5Quat '' {p : Q5Quat | p ∈ icosianList}) = cell600Vertices := by
  ext v
  simp only [Set.mem_image, cell600Vertices, Set.mem_union]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rcases icosianList_sub_union p hp with hp24 | hp96
    · left
      rw [← hurwitz_image_eq]
      exact ⟨evalQ5Quat p, ⟨p, hp24, rfl⟩, rfl⟩
    · right
      simp only [icosian96List, List.mem_flatMap, List.mem_map] at hp96
      rcases hp96 with ⟨f, hf, s0, hs0, s1, hs1, s2, hs2, s3, hs3, rfl⟩
      rcases (evenPerms4_iff f).mp hf with ⟨σ, hσ, hfeq⟩
      refine ⟨σ, ![(s0 : ℝ), (s1 : ℝ), (s2 : ℝ), (s3 : ℝ)], hσ, ?_, ?_⟩
      · intro i
        fin_cases i
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs0
          rcases hs0 with rfl | rfl <;> simp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs1
          rcases hs1 with rfl | rfl <;> simp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
          rcases hs2 with rfl | rfl <;> simp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs3
          rcases hs3 with rfl | rfl <;> simp
      · intro i
        rw [quatEquiv_apply]
        fin_cases i <;>
          simp [evalQ5Quat, evalQ5_scale, evalQ5_icosianBase, hfeq]
  · rintro (hv24 | ⟨σ, s, hσ, hs, hv⟩)
    · rw [← hurwitz_image_eq] at hv24
      rcases hv24 with ⟨q, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨evalQ5Quat p, ⟨p, hurwitz_sub_icosianList p hp, rfl⟩, rfl⟩
    · classical
      let pickS : ℝ → ℤ := fun x => if x = 1 then 1 else -1
      have hpick : ∀ i, ((pickS (s i) : ℤ) : ℝ) = s i := by
        intro i; rcases hs i with h | h
        · simp [pickS, h]
        · rw [h, show pickS (-1) = -1 from if_neg (by norm_num)]; norm_num
      have hpmem : ∀ i, pickS (s i) ∈ [(1 : ℤ), -1] := by
        intro i; by_cases h : s i = 1 <;> simp [pickS, h]
      let p : Q5Quat :=
        (q5Scale (pickS (s 0)) (icosianBase (σ 0)),
         q5Scale (pickS (s 1)) (icosianBase (σ 1)),
         q5Scale (pickS (s 2)) (icosianBase (σ 2)),
         q5Scale (pickS (s 3)) (icosianBase (σ 3)))
      have hp96 : p ∈ icosian96List := by
        simp only [icosian96List, List.mem_flatMap, List.mem_map]
        exact ⟨fun i => σ i, (evenPerms4_iff _).mpr ⟨σ, hσ, fun _ => rfl⟩,
          pickS (s 0), hpmem 0, pickS (s 1), hpmem 1,
          pickS (s 2), hpmem 2, pickS (s 3), hpmem 3, rfl⟩
      refine ⟨evalQ5Quat p, ⟨p, icosian96_sub_icosianList p hp96, rfl⟩, ?_⟩
      rw [quatEquiv_apply]
      ext i
      rw [hv i]
      fin_cases i <;>
        simp [p, evalQ5Quat, evalQ5_scale, evalQ5_icosianBase, hpick]

lemma recover_cell600_and_120 :
    ∃ (Γ : Subgroup (O 4)) (x : E 4),
      (Γ : Set (O 4)).Finite ∧ IsIrreducible Γ ∧ HasMaxStab Γ x ∧
      orbitHull Γ x = cell600 ∧ polarDual (orbitHull Γ x) = cell120 := by
  let G : Set (Quaternion ℝ) := evalQ5Quat '' {p : Q5Quat | p ∈ icosianList}
  have hfin : G.Finite := (icosianList.finite_toSet).image evalQ5Quat
  have hunit : ∀ q ∈ G, ‖q‖ = 1 := by
    rintro _ ⟨p, hp, rfl⟩; exact evalQ5Quat_norm (icosian_norm1 p hp)
  have hone : (1 : Quaternion ℝ) ∈ G := ⟨((4,0),(0,0),(0,0),(0,0)), by decide, evalQ5Quat_one⟩
  have hi : (⟨0, 1, 0, 0⟩ : Quaternion ℝ) ∈ G := by
    refine ⟨((0,0),(4,0),(0,0),(0,0)), by decide, ?_⟩
    ext <;> simp [evalQ5Quat, evalQ5]
  have hj : (⟨0, 0, 1, 0⟩ : Quaternion ℝ) ∈ G := by
    refine ⟨((0,0),(0,0),(4,0),(0,0)), by decide, ?_⟩
    ext <;> simp [evalQ5Quat, evalQ5]
  have hk : (⟨0, 0, 0, 1⟩ : Quaternion ℝ) ∈ G := by
    refine ⟨((0,0),(0,0),(0,0),(4,0)), by decide, ?_⟩
    ext <;> simp [evalQ5Quat, evalQ5]
  have hmul : ∀ p ∈ G, ∀ q ∈ G, p * q ∈ G := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    exact icosian_mul_mem_eval hp hq
  have hstar : ∀ q ∈ G, star q ∈ G := by
    rintro _ ⟨p, hp, rfl⟩
    rw [evalQ5Quat_conj]
    exact ⟨q5QuatConj p, icosian_conj_mem p hp, rfl⟩
  have hneg : ∀ q ∈ G, -q ∈ G := by
    rintro _ ⟨p, hp, rfl⟩
    rw [evalQ5Quat_neg]
    exact ⟨q5QuatNeg p, icosian_neg_mem p hp, rfl⟩
  obtain ⟨Γ, hΓfin, hΓirr, hΓmax, hΓorb⟩ :=
    recover_from_quat_group G hfin hunit hone hmul hstar hneg hi hj hk
  refine ⟨Γ, quatEquiv 1, hΓfin, hΓirr, hΓmax, ?_, ?_⟩
  · rw [orbitHull, hΓorb, icosian_image_eq, cell600]
  · rw [orbitHull, hΓorb, icosian_image_eq, ← cell600, cell120]

/-! ### Section D: SO(3) Rotations, Pole-Counting, and Irreducible Subgroups of O(3) -/

lemma inner_vec3 (a b : E 3) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

lemma norm_sq_vec3 (a : E 3) :
    ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]

noncomputable def cross3 (a b : E 3) : E 3 :=
  vec3 (a 1 * b 2 - a 2 * b 1) (a 2 * b 0 - a 0 * b 2) (a 0 * b 1 - a 1 * b 0)

lemma inner_cross3_left (a b : E 3) : inner ℝ a (cross3 a b) = 0 := by
  rw [inner_vec3]
  simp only [cross3, vec3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

lemma inner_cross3_right (a b : E 3) : inner ℝ b (cross3 a b) = 0 := by
  rw [inner_vec3]
  simp only [cross3, vec3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

lemma norm_sq_cross3 (a b : E 3) :
    ‖cross3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (inner ℝ a b) ^ 2 := by
  rw [norm_sq_vec3, norm_sq_vec3, norm_sq_vec3, inner_vec3]
  simp only [cross3, vec3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Every unit vector p in R^3 extends to a positively oriented orthonormal frame (p, u, w). -/
lemma exists_orthonormal_frame (p : E 3) (hp : ‖p‖ = 1) :
    ∃ u w : E 3, ‖u‖ = 1 ∧ ‖w‖ = 1 ∧
      inner ℝ p u = 0 ∧ inner ℝ p w = 0 ∧ inner ℝ u w = 0 ∧
      w = cross3 p u := by
  have hnotboth : ∃ k : Fin 3, stdBasis k ≠ (inner ℝ p (stdBasis k)) • p := by
    by_contra hall
    push Not at hall
    have h0 := hall 0
    have h1 := hall 1
    have horth : inner ℝ (stdBasis (0 : Fin 3)) (stdBasis (1 : Fin 3)) = 0 := by
      rw [inner_vec3]; simp [stdBasis_apply]
    have h0n : ‖stdBasis (0 : Fin 3)‖ = 1 := by
      rw [← sq_eq_one_iff.mpr (Or.inl rfl)]
      have hsq : ‖stdBasis (0 : Fin 3)‖ ^ 2 = 1 := by rw [norm_sq_vec3]; simp [stdBasis_apply]
      nlinarith [norm_nonneg (stdBasis (0 : Fin 3))]
    have h1n : ‖stdBasis (1 : Fin 3)‖ = 1 := by
      have hsq : ‖stdBasis (1 : Fin 3)‖ ^ 2 = 1 := by rw [norm_sq_vec3]; simp [stdBasis_apply]
      nlinarith [norm_nonneg (stdBasis (1 : Fin 3))]
    have hc0 : |inner ℝ p (stdBasis (0 : Fin 3))| = 1 := by
      have := congr_arg norm h0
      rw [norm_smul, hp, mul_one, Real.norm_eq_abs, h0n] at this
      exact this.symm
    have hc1 : |inner ℝ p (stdBasis (1 : Fin 3))| = 1 := by
      have := congr_arg norm h1
      rw [norm_smul, hp, mul_one, Real.norm_eq_abs, h1n] at this
      exact this.symm
    rw [h0, h1, inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      hp, one_pow, mul_one] at horth
    have habs : |inner ℝ p (stdBasis (0 : Fin 3)) * inner ℝ p (stdBasis (1 : Fin 3))| = 0 := by
      rw [horth, abs_zero]
    rw [abs_mul, hc0, hc1, mul_one] at habs
    norm_num at habs
  rcases hnotboth with ⟨k, hk⟩
  let u0 : E 3 := stdBasis k - (inner ℝ p (stdBasis k)) • p
  have hu0_ne : u0 ≠ 0 := sub_ne_zero.mpr hk
  have hu0_pos : 0 < ‖u0‖ := norm_pos_iff.mpr hu0_ne
  let u : E 3 := ‖u0‖⁻¹ • u0
  let w : E 3 := cross3 p u
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu0_pos), inv_mul_cancel₀ hu0_pos.ne']
  have hpu : inner ℝ p u = 0 := by
    rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
      hp, one_pow, mul_one, sub_self, mul_zero]
  have hpw : inner ℝ p w = 0 := inner_cross3_left p u
  have huw : inner ℝ u w = 0 := inner_cross3_right p u
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [norm_sq_cross3, hp, hu_norm, hpu]; norm_num
    nlinarith [norm_nonneg w]
  exact ⟨u, w, hu_norm, hw_norm, hpu, hpw, huw, rfl⟩

lemma expand_in_frame {p u w : E 3} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hpu : inner ℝ p u = 0) (hpw : inner ℝ p w = 0) (huw : inner ℝ u w = 0) (v : E 3) :
    v = (inner ℝ p v) • p + (inner ℝ u v) • u + (inner ℝ w v) • w := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j : Fin 3 => ![p, u, w] j i)
  have hMtM : M.transpose * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply, M, Matrix.of_apply]
    have hdot : ∀ a b : E 3, a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = inner ℝ a b :=
      fun a b => (inner_vec3 a b).symm
    rw [hdot]
    fin_cases i <;> fin_cases j
    · change inner ℝ p p = 1; rw [real_inner_self_eq_norm_sq, hp]; norm_num
    · change inner ℝ p u = 0; exact hpu
    · change inner ℝ p w = 0; exact hpw
    · change inner ℝ u p = 0; rw [real_inner_comm]; exact hpu
    · change inner ℝ u u = 1; rw [real_inner_self_eq_norm_sq, hu]; norm_num
    · change inner ℝ u w = 0; exact huw
    · change inner ℝ w p = 0; rw [real_inner_comm]; exact hpw
    · change inner ℝ w u = 0; rw [real_inner_comm]; exact huw
    · change inner ℝ w w = 1; rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have hMdet_unit : IsUnit M.det := by
    have h1 := congr_arg Matrix.det hMtM
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    exact isUnit_iff_ne_zero.mpr (by intro h0; rw [h0, mul_zero] at h1; norm_num at h1)
  have hMinv : M.transpose = M⁻¹ := (Matrix.inv_eq_left_inv hMtM).symm
  have hMMt : M * M.transpose = 1 := by
    rw [hMinv]; exact Matrix.mul_nonsing_inv M hMdet_unit
  ext k
  have hk := congr_fun (congr_arg (fun A : Matrix (Fin 3) (Fin 3) ℝ => Matrix.mulVec A v.ofLp) hMMt) k
  rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hk
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply, M,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hk
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_vec3]
  linarith

/-- Matrix of an orthogonal transformation in the standard basis. -/
noncomputable def matO (g : O 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis g.toLinearMap

noncomputable def detO (g : O 3) : ℝ := LinearMap.det g.toLinearMap

lemma detO_eq_matO_det (g : O 3) : detO g = (matO g).det := by
  rw [detO, matO, LinearMap.det_toMatrix]

lemma detO_one : detO 1 = 1 := by
  change LinearMap.det (LinearMap.id : E 3 →ₗ[ℝ] E 3) = 1
  exact LinearMap.det_id

lemma detO_mul (g h : O 3) : detO (g * h) = detO g * detO h := by
  change LinearMap.det (g.toLinearMap.comp h.toLinearMap) = _
  rw [LinearMap.det_comp]; rfl

lemma matO_apply (g : O 3) (i j : Fin 3) : matO g i j = g (stdBasis j) i := by
  simp only [matO, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, stdBasis]
  rfl

lemma matO_transpose_mul_self (g : O 3) : (matO g).transpose * matO g = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
  simp only [Matrix.transpose_apply, matO_apply]
  have h1 : g (stdBasis i) 0 * g (stdBasis j) 0 + g (stdBasis i) 1 * g (stdBasis j) 1 +
      g (stdBasis i) 2 * g (stdBasis j) 2 = inner ℝ (g (stdBasis i)) (g (stdBasis j)) :=
    (inner_vec3 _ _).symm
  rw [h1, g.inner_map_map, inner_vec3]
  fin_cases i <;> fin_cases j <;> simp [stdBasis_apply]

lemma detO_sq (g : O 3) : (detO g) ^ 2 = 1 := by
  rw [detO_eq_matO_det, sq]
  calc (matO g).det * (matO g).det
      = (matO g).transpose.det * (matO g).det := by rw [Matrix.det_transpose]
    _ = ((matO g).transpose * matO g).det := (Matrix.det_mul _ _).symm
    _ = (1 : Matrix (Fin 3) (Fin 3) ℝ).det := by rw [matO_transpose_mul_self]
    _ = 1 := Matrix.det_one

lemma detO_eq_one_or_neg_one (g : O 3) : detO g = 1 ∨ detO g = -1 := by
  have h := detO_sq g
  have : (detO g - 1) * (detO g + 1) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1 <;> [left; right] <;> linarith

lemma detO_inv (g : O 3) : detO g⁻¹ = detO g := by
  have h := detO_mul g g⁻¹
  rw [mul_inv_cancel, detO_one] at h
  rcases detO_eq_one_or_neg_one g with hg | hg <;>
  rcases detO_eq_one_or_neg_one g⁻¹ with hi | hi <;> nlinarith

noncomputable def negO : O 3 := LinearIsometryEquiv.neg ℝ

lemma negO_apply (x : E 3) : negO x = -x := rfl

lemma detO_negO : detO negO = -1 := by
  rw [detO_eq_matO_det]
  have hmat : matO negO = -1 := by
    ext i j
    rw [matO_apply, negO_apply, Matrix.neg_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> simp [stdBasis_apply]
  rw [hmat, Matrix.det_neg, Matrix.det_one, Fintype.card_fin]
  norm_num

/-- Euler's rotation theorem: every element of SO(3) fixes a unit vector. -/
lemma exists_fixed_unit_of_det_one (g : O 3) (hdet : detO g = 1) :
    ∃ p : E 3, ‖p‖ = 1 ∧ g p = p := by
  let M := matO g
  have hMdet : M.det = 1 := by rw [← detO_eq_matO_det, hdet]
  have hMtM : M.transpose * M = 1 := matO_transpose_mul_self g
  have hsub_det : (M - 1).det = 0 := by
    have h1 : (M - 1).det = (M.transpose - 1).det := by
      rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one]
    have h2 : M.transpose - 1 = M.transpose * (1 - M) := by
      rw [mul_sub, mul_one, hMtM]
    have h3 : (1 - M).det = -(M - 1).det := by
      have : (1 : Matrix (Fin 3) (Fin 3) ℝ) - M = -(M - 1) := by abel
      rw [this, Matrix.det_neg, Fintype.card_fin]
      norm_num
    rw [h2, Matrix.det_mul, Matrix.det_transpose, hMdet, one_mul, h3] at h1
    linarith
  have hlin_det : LinearMap.det (g.toLinearMap - LinearMap.id) = 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
    rw [map_sub, LinearMap.toMatrix_id]
    exact hsub_det
  have hker : LinearMap.ker (g.toLinearMap - LinearMap.id) ≠ ⊥ := by
    intro hbot
    let f : E 3 →ₗ[ℝ] E 3 := g.toLinearMap - LinearMap.id
    have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hbot
    have hsurj : Function.Surjective f := LinearMap.injective_iff_surjective.mp hinj
    let e : E 3 ≃ₗ[ℝ] E 3 := LinearEquiv.ofBijective f ⟨hinj, hsurj⟩
    have hne : LinearMap.det f ≠ 0 := by
      change LinearMap.det e.toLinearMap ≠ 0
      have h1 : LinearMap.det (e.toLinearMap.comp e.symm.toLinearMap) = 1 := by simp
      rw [LinearMap.det_comp] at h1
      intro h0; rw [h0, zero_mul] at h1; norm_num at h1
    exact hne hlin_det
  have hex : ∃ v : E 3, v ∈ LinearMap.ker (g.toLinearMap - LinearMap.id) ∧ v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hker (eq_bot_iff.mpr hall)
  rcases hex with ⟨v, hv, hv0⟩
  have hgv : g v = v := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv
    exact hv
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvn), inv_mul_cancel₀ hvn.ne']
  · rw [map_smul, hgv]

/-- Determinant of a 3x3 matrix expressed via cross product of columns. -/
lemma det_three_cols (a b c : E 3) :
    (Matrix.of (fun i j : Fin 3 => ![a, b, c] j i)).det = inner ℝ (cross3 a b) c := by
  rw [Matrix.det_fin_three, inner_vec3]
  simp only [Matrix.of_apply, cross3, vec3, WithLp.ofLp_toLp,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Action of an SO(3) element fixing unit vector p on a positively oriented frame (p, u, w). -/
lemma so3_frame_action {g : O 3} (hdet : detO g = 1)
    {p u w : E 3} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hpu : inner ℝ p u = 0) (hpw : inner ℝ p w = 0) (huw : inner ℝ u w = 0)
    (hwc : w = cross3 p u) (hgp : g p = p) :
    let c := inner ℝ u (g u)
    let s := inner ℝ w (g u)
    c ^ 2 + s ^ 2 = 1 ∧
    g u = c • u + s • w ∧
    g w = (-s) • u + c • w := by
  intro c s
  have hgp_u : inner ℝ p (g u) = 0 := by
    rw [← hgp, g.inner_map_map, hpu]
  have hgp_w : inner ℝ p (g w) = 0 := by
    rw [← hgp, g.inner_map_map, hpw]
  have hgu : g u = c • u + s • w := by
    have h := expand_in_frame hp hu hw hpu hpw huw (g u)
    rw [hgp_u, zero_smul, zero_add] at h
    exact h
  let c' := inner ℝ u (g w)
  let s' := inner ℝ w (g w)
  have hgw : g w = c' • u + s' • w := by
    have h := expand_in_frame hp hu hw hpu hpw huw (g w)
    rw [hgp_w, zero_smul, zero_add] at h
    exact h
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h1 : ‖g u‖ ^ 2 = 1 := by rw [g.norm_map, hu, one_pow]
    rw [← real_inner_self_eq_norm_sq, hgu, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right] at h1
    simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu, hw, huw, hwu] at h1
    nlinarith
  have hcs' : c' ^ 2 + s' ^ 2 = 1 := by
    have h1 : ‖g w‖ ^ 2 = 1 := by rw [g.norm_map, hw, one_pow]
    rw [← real_inner_self_eq_norm_sq, hgw, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right] at h1
    simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu, hw, huw, hwu] at h1
    nlinarith
  have horth : c * c' + s * s' = 0 := by
    have h1 : inner ℝ (g u) (g w) = 0 := by rw [g.inner_map_map, huw]
    rw [hgu, hgw, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right] at h1
    simp only [RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu, hw, huw, hwu] at h1
    nlinarith
  have hdet_eq : c * s' - s * c' = 1 := by
    let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun i j : Fin 3 => ![p, u, w] j i)
    let R : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, 0], ![0, c, c'], ![0, s, s']]
    have hPdet : P.det = 1 := by
      rw [det_three_cols, ← hwc, real_inner_self_eq_norm_sq, hw, one_pow]
    have hMP : matO g * P = P * R := by
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      have hcol : ∀ v : E 3, matO g i 0 * v 0 + matO g i 1 * v 1 + matO g i 2 * v 2 = g v i := by
        intro v
        have hv : v = v 0 • stdBasis 0 + v 1 • stdBasis 1 + v 2 • stdBasis 2 := by
          ext k; fin_cases k <;> simp [stdBasis_apply]
        have hgv := congr_arg (fun x => g x i) hv
        simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          ← matO_apply] at hgv
        linarith
      have hL : matO g i 0 * P 0 j + matO g i 1 * P 1 j + matO g i 2 * P 2 j =
          g (![p, u, w] j) i := hcol (![p, u, w] j)
      rw [hL]
      fin_cases j
      · change g p i = p i * 1 + u i * 0 + w i * 0
        rw [hgp]; ring
      · change g u i = p i * 0 + u i * c + w i * s
        rw [hgu]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      · change g w i = p i * 0 + u i * c' + w i * s'
        rw [hgw]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hdet_mul := congr_arg Matrix.det hMP
    rw [Matrix.det_mul, Matrix.det_mul, hPdet, mul_one, one_mul, ← detO_eq_matO_det, hdet] at hdet_mul
    have hRdet : R.det = c * s' - s * c' := by
      rw [Matrix.det_fin_three]
      simp only [R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    rw [hRdet] at hdet_mul
    linarith
  have hc' : c' = -s := by linear_combination c * horth - s * hdet_eq - c' * hcs
  have hs' : s' = c := by linear_combination s * horth + c * hdet_eq - s' * hcs
  rw [hc', hs'] at hgw
  exact ⟨hcs, hgu, hgw⟩

/-- Every non-identity rotation in SO(3) has exact fixed-point set {p, -p} on S^2. -/
lemma so3_fixed_unit_unique {g : O 3} (hdet : detO g = 1) (hg1 : g ≠ 1)
    {p q : E 3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hgp : g p = p) (hgq : g q = q) :
    q = p ∨ q = -p := by
  obtain ⟨u, w, hu, hw, hpu, hpw, huw, hwc⟩ := exists_orthonormal_frame p hp
  have hact := so3_frame_action hdet hp hu hw hpu hpw huw hwc hgp
  rcases hact with ⟨hcs, hgu, hgw⟩
  set c := inner ℝ u (g u)
  set s := inner ℝ w (g u)
  have hc_ne : c ≠ 1 := by
    intro hc1
    have hs0 : s = 0 := by nlinarith
    apply hg1
    ext x i
    have hx := expand_in_frame hp hu hw hpu hpw huw x
    have hgx : g x = x := by
      conv_lhs => rw [hx]
      rw [map_add, map_add, map_smul, map_smul, map_smul, hgp, hgu, hgw, hc1, hs0]
      simp only [one_smul, zero_smul, add_zero, neg_zero, zero_add]
      exact hx.symm
    exact congr_fun (congr_arg WithLp.ofLp hgx) i
  have hq_exp := expand_in_frame hp hu hw hpu hpw huw q
  set α := inner ℝ p q
  set β := inner ℝ u q
  set γ := inner ℝ w q
  have hgq_exp : g q = α • p + (c * β - s * γ) • u + (s * β + c * γ) • w := by
    conv_lhs => rw [hq_exp]
    rw [map_add, map_add, map_smul, map_smul, map_smul, hgp, hgu, hgw]
    module
  rw [hgq] at hgq_exp
  have hup : inner ℝ u p = 0 := by rw [real_inner_comm]; exact hpu
  have hwp : inner ℝ w p = 0 := by rw [real_inner_comm]; exact hpw
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  have hβ : β = c * β - s * γ := by
    have h := congr_arg (inner ℝ u) hgq_exp
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu,
      hup, huw, one_pow, mul_zero, mul_one, zero_add, add_zero] at h
    exact h
  have hγ : γ = s * β + c * γ := by
    have h := congr_arg (inner ℝ w) hgq_exp
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hw,
      hwp, hwu, one_pow, mul_zero, mul_one, zero_add, add_zero] at h
    exact h
  have hβγ0 : β ^ 2 + γ ^ 2 = 0 := by
    have h1 : (c - 1) * β - s * γ = 0 := by linarith
    have h2 : s * β + (c - 1) * γ = 0 := by linarith
    have h3 : ((c - 1) ^ 2 + s ^ 2) * (β ^ 2 + γ ^ 2) =
        ((c - 1) * β - s * γ) ^ 2 + (s * β + (c - 1) * γ) ^ 2 := by ring
    rw [h1, h2] at h3
    have hpos : 0 < (c - 1) ^ 2 + s ^ 2 := by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hc_ne)]
    nlinarith
  have hβ0 : β = 0 := by nlinarith
  have hγ0 : γ = 0 := by nlinarith
  rw [hβ0, hγ0, zero_smul, add_zero, zero_smul, add_zero] at hq_exp
  have hα : α = 1 ∨ α = -1 := by
    have h1 : ‖α • p‖ = 1 := by rw [← hq_exp, hq]
    rw [norm_smul, hp, mul_one, Real.norm_eq_abs] at h1
    exact abs_eq (by norm_num) |>.mp h1
  rcases hα with h1 | h1
  · left; rw [hq_exp, h1, one_smul]
  · right; rw [hq_exp, h1, neg_one_smul]

/-- For a finite subgroup H <= SO(3) and unit vector p, the stabilizer of p in H
contains a rotation by angle 2*pi / m around p, where m = |Stab_H(p)|. -/
lemma exists_rot_generator {H : Subgroup (O 3)} (hHfin : (H : Set (O 3)).Finite)
    (hHso : ∀ g ∈ H, detO g = 1)
    {p u w : E 3} (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hpu : inner ℝ p u = 0) (hpw : inner ℝ p w = 0) (huw : inner ℝ u w = 0)
    (hwc : w = cross3 p u) :
    let m := (pointStab H p).ncard
    ∃ r ∈ pointStab H p,
      r u = Real.cos (2 * Real.pi / (m : ℝ)) • u + Real.sin (2 * Real.pi / (m : ℝ)) • w ∧
      r w = (-Real.sin (2 * Real.pi / (m : ℝ))) • u + Real.cos (2 * Real.pi / (m : ℝ)) • w := by
  classical
  intro m
  let S : Subgroup (O 3) :=
    { carrier := pointStab H p
      one_mem' := ⟨H.one_mem, rfl⟩
      mul_mem' := by
        rintro a b ⟨haH, hap⟩ ⟨hbH, hbp⟩
        exact ⟨H.mul_mem haH hbH, by change a (b p) = p; rw [hbp, hap]⟩
      inv_mem' := by
        rintro a ⟨haH, hap⟩
        refine ⟨H.inv_mem haH, ?_⟩
        apply a.injective
        change a (a.symm p) = a p
        rw [LinearIsometryEquiv.apply_symm_apply, hap] }
  have hSfin : (S : Set (O 3)).Finite := hHfin.subset (fun _ hg => hg.1)
  have : Fintype S := hSfin.fintype
  have hm_card : Fintype.card S = m := by
    have h1 : Fintype.card S = hSfin.toFinset.card := by
      rw [Set.Finite.card_toFinset]
      rfl
    have h2 : m = hSfin.toFinset.card := by
      change (S : Set (O 3)).ncard = _
      rw [← Set.ncard_coe_finset]; simp
    exact h1.trans h2.symm
  have hm_pos : 0 < m := by
    rw [← hm_card]
    exact Fintype.card_pos_iff.mpr ⟨1⟩
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  let φ : S →* ℂ :=
    { toFun := fun g => ⟨inner ℝ u (g.1 u), inner ℝ w (g.1 u)⟩
      map_one' := by
        apply Complex.ext
        · change inner ℝ u u = 1
          rw [real_inner_self_eq_norm_sq, hu, one_pow]
        · change inner ℝ w u = 0
          exact hwu
      map_mul' := fun g1 g2 => by
        have h1 := so3_frame_action (hHso g1.1 g1.2.1) hp hu hw hpu hpw huw hwc g1.2.2
        have h2 := so3_frame_action (hHso g2.1 g2.2.1) hp hu hw hpu hpw huw hwc g2.2.2
        rcases h1 with ⟨_, h1u, h1w⟩
        rcases h2 with ⟨_, h2u, _⟩
        have hmul_u : (g1.1 * g2.1) u =
            (inner ℝ u (g1.1 u) * inner ℝ u (g2.1 u) - inner ℝ w (g1.1 u) * inner ℝ w (g2.1 u)) • u +
            (inner ℝ w (g1.1 u) * inner ℝ u (g2.1 u) + inner ℝ u (g1.1 u) * inner ℝ w (g2.1 u)) • w := by
          set c1 := inner ℝ u (g1.1 u)
          set s1 := inner ℝ w (g1.1 u)
          set c2 := inner ℝ u (g2.1 u)
          set s2 := inner ℝ w (g2.1 u)
          change g1.1 (g2.1 u) = _
          rw [h2u, map_add, map_smul, map_smul, h1u, h1w]
          module
        apply Complex.ext
        · change inner ℝ u ((g1.1 * g2.1) u) =
            inner ℝ u (g1.1 u) * inner ℝ u (g2.1 u) - inner ℝ w (g1.1 u) * inner ℝ w (g2.1 u)
          conv_lhs => rw [hmul_u, inner_add_right, inner_smul_right, inner_smul_right,
            real_inner_self_eq_norm_sq, hu, huw, one_pow]
          ring
        · change inner ℝ w ((g1.1 * g2.1) u) =
            inner ℝ u (g1.1 u) * inner ℝ w (g2.1 u) + inner ℝ w (g1.1 u) * inner ℝ u (g2.1 u)
          conv_lhs => rw [hmul_u, inner_add_right, inner_smul_right, inner_smul_right,
            real_inner_self_eq_norm_sq, hw, hwu, one_pow]
          ring }
  have hφ_inj : Function.Injective φ := by
    intro g1 g2 h
    have hre : inner ℝ u (g1.1 u) = inner ℝ u (g2.1 u) := congr_arg Complex.re h
    have him : inner ℝ w (g1.1 u) = inner ℝ w (g2.1 u) := congr_arg Complex.im h
    have h1 := so3_frame_action (hHso g1.1 g1.2.1) hp hu hw hpu hpw huw hwc g1.2.2
    have h2 := so3_frame_action (hHso g2.1 g2.2.1) hp hu hw hpu hpw huw hwc g2.2.2
    rcases h1 with ⟨_, h1u, h1w⟩
    rcases h2 with ⟨_, h2u, h2w⟩
    apply Subtype.ext
    ext x i
    have hx := expand_in_frame hp hu hw hpu hpw huw x
    have hgx : g1.1 x = g2.1 x := by
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      rw [map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul,
        map_smul, map_smul, map_smul, g1.2.2, g2.2.2, h1u, h1w, h2u, h2w, hre, him]
    exact congr_fun (congr_arg WithLp.ofLp hgx) i
  let imS : Finset ℂ := Finset.univ.image φ
  have himS_card : imS.card = m := by
    rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_univ, hm_card]
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hζ_prim : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm_pos.ne'
  let roots : Finset ℂ := Finset.univ.image (fun k : Fin m => ζ ^ k.val)
  have hroots_card : roots.card = m := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      ext
      exact hζ_prim.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr a.isLt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr b.isLt)) hab
  have hsub : imS ⊆ roots := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨g, _, rfl⟩
    have hpow : (φ g) ^ m = 1 := by
      rw [← map_pow, ← hm_card, pow_card_eq_one, map_one]
    have hpoly_ne : (Polynomial.X ^ m - Polynomial.C (1 : ℂ)) ≠ 0 :=
      Polynomial.X_pow_sub_C_ne_zero hm_pos (1 : ℂ)
    have hmem_p : φ g ∈ (Polynomial.X ^ m - Polynomial.C (1 : ℂ)).roots := by
      rw [Polynomial.mem_roots hpoly_ne]
      simp [hpow]
    have hroots_sub : ∀ w ∈ roots, w ∈ (Polynomial.X ^ m - Polynomial.C (1 : ℂ)).roots := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
      rw [Polynomial.mem_roots hpoly_ne]
      simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [← pow_mul, mul_comm, pow_mul, hζ_prim.pow_eq_one, one_pow, sub_self]
    have hcard_le : (Polynomial.X ^ m - Polynomial.C (1 : ℂ)).roots.toFinset.card ≤ m := by
      have h1 : (Polynomial.X ^ m - Polynomial.C (1 : ℂ)).roots.toFinset.card ≤
          (Polynomial.X ^ m - Polynomial.C (1 : ℂ)).roots.card := Multiset.toFinset_card_le _
      have h2 : (Polynomial.X ^ m - Polynomial.C (1 : ℂ)).roots.card ≤
          (Polynomial.X ^ m - Polynomial.C (1 : ℂ)).natDegree := Polynomial.card_roots' _
      have h3 : (Polynomial.X ^ m - Polynomial.C (1 : ℂ)).natDegree = m :=
        Polynomial.natDegree_X_pow_sub_C
      omega
    have hroots_eq : roots = (Polynomial.X ^ m - Polynomial.C (1 : ℂ)).roots.toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw; exact Multiset.mem_toFinset.mpr (hroots_sub w hw)
      · rw [hroots_card]; exact hcard_le
    rw [hroots_eq]
    exact Multiset.mem_toFinset.mpr hmem_p
  have himS_eq : imS = roots :=
    Finset.eq_of_subset_of_card_le hsub (by rw [himS_card, hroots_card])
  have hζ_mem : ζ ∈ imS := by
    rw [himS_eq]
    by_cases hm1 : m = 1
    · refine Finset.mem_image.mpr ⟨⟨0, hm_pos⟩, Finset.mem_univ _, ?_⟩
      simp only [pow_zero, ζ, hm1, Nat.cast_one, div_one]
      exact Complex.exp_two_pi_mul_I.symm
    · refine Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, by simp⟩
  rcases Finset.mem_image.mp hζ_mem with ⟨r, _, hr⟩
  have hact := so3_frame_action (hHso r.1 r.2.1) hp hu hw hpu hpw huw hwc r.2.2
  rcases hact with ⟨_, hru, hrw⟩
  have harg : (2 * Real.pi * Complex.I / (m : ℂ)) = ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hζ_exp : ζ = Complex.cos ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) +
      Complex.sin ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I := by
    change Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) = _
    rw [harg, Complex.exp_mul_I]
  have hre_ζ : ζ.re = Real.cos (2 * Real.pi / (m : ℝ)) := by
    rw [hζ_exp, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    ring
  have him_ζ : ζ.im = Real.sin (2 * Real.pi / (m : ℝ)) := by
    rw [hζ_exp, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re]
    ring
  have hc_eq : inner ℝ u (r.1 u) = Real.cos (2 * Real.pi / (m : ℝ)) := by
    have := congr_arg Complex.re hr
    simpa [φ, hre_ζ] using this
  have hs_eq : inner ℝ w (r.1 u) = Real.sin (2 * Real.pi / (m : ℝ)) := by
    have := congr_arg Complex.im hr
    simpa [φ, him_ζ] using this
  rw [hc_eq, hs_eq] at hru hrw
  exact ⟨r.1, r.2, hru, hrw⟩

/-! #### Pole-Counting Formula and Arithmetic Classification of Finite Subgroups of SO(3) -/

def so3Poles (H : Subgroup (O 3)) : Set (E 3) :=
  {p : E 3 | ‖p‖ = 1 ∧ ∃ g ∈ H, g ≠ 1 ∧ g p = p}

def orbitSet (H : Subgroup (O 3)) (p : E 3) : Set (E 3) :=
  {q : E 3 | ∃ g ∈ H, g p = q}

lemma orbit_stabilizer_ncard {n : ℕ} {H : Subgroup (O n)} (hHfin : (H : Set (O n)).Finite)
    (x : E n) :
    ({y : E n | ∃ g ∈ H, g x = y}).ncard * (pointStab H x).ncard = (H : Set (O n)).ncard := by
  classical
  let orb : Set (E n) := {y : E n | ∃ g ∈ H, g x = y}
  have horb_fin : orb.Finite := by
    have : orb = (fun g : O n => g x) '' (H : Set (O n)) := by ext y; simp [orb]
    rw [this]; exact hHfin.image _
  have hSfin : (pointStab H x).Finite := hHfin.subset (fun _ hg => hg.1)
  have hbi : hHfin.toFinset.card =
      ∑ y ∈ horb_fin.toFinset, (hHfin.toFinset.filter (fun g => g x = y)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext g
      simp only [Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset]
      constructor
      · intro hgH; exact ⟨g x, ⟨g, hgH, rfl⟩, hgH, rfl⟩
      · rintro ⟨_, _, hgH, _⟩; exact hgH
    · intro y1 _ y2 _ hne
      simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
      intro g h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hfiber : ∀ y ∈ horb_fin.toFinset,
      (hHfin.toFinset.filter (fun g => g x = y)).card = hSfin.toFinset.card := by
    intro y hy
    rcases horb_fin.mem_toFinset.mp hy with ⟨g0, hg0H, rfl⟩
    refine Finset.card_bij (fun g _ => g0⁻¹ * g) ?_ ?_ ?_
    · intro g hg
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hg
      rw [Set.Finite.mem_toFinset]
      refine ⟨H.mul_mem (H.inv_mem hg0H) hg.1, ?_⟩
      change g0.symm (g x) = x
      rw [hg.2, LinearIsometryEquiv.symm_apply_apply]
    · intro g1 _ g2 _ heq
      exact mul_left_cancel heq
    · intro s hs
      rw [Set.Finite.mem_toFinset] at hs
      refine ⟨g0 * s, ?_, by simp⟩
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨H.mul_mem hg0H hs.1, by change g0 (s x) = g0 x; rw [hs.2]⟩
  have hHcard : (H : Set (O n)).ncard = hHfin.toFinset.card := by
    rw [← Set.ncard_coe_finset]; simp
  have horbcard : orb.ncard = horb_fin.toFinset.card := by
    rw [← Set.ncard_coe_finset]; simp
  have hScard : (pointStab H x).ncard = hSfin.toFinset.card := by
    rw [← Set.ncard_coe_finset]; simp
  rw [hHcard, horbcard, hScard, hbi]
  have hsum : ∑ y ∈ horb_fin.toFinset, (hHfin.toFinset.filter (fun g => g x = y)).card =
      ∑ _y ∈ horb_fin.toFinset, hSfin.toFinset.card :=
    Finset.sum_congr rfl hfiber
  rw [hsum, Finset.sum_const, smul_eq_mul]

lemma pointStab_conj_ncard {n : ℕ} {H : Subgroup (O n)}
    {g : O n} (hnorm : ∀ h ∈ H, g * h * g⁻¹ ∈ H) (hnorm_inv : ∀ h ∈ H, g⁻¹ * h * g ∈ H)
    (x : E n) :
    (pointStab H (g x)).ncard = (pointStab H x).ncard := by
  have hset : pointStab H (g x) = (fun h : O n => g * h * g⁻¹) '' pointStab H x := by
    ext k
    simp only [pointStab, Set.mem_image]
    constructor
    · rintro ⟨hkH, hkg⟩
      refine ⟨g⁻¹ * k * g, ⟨hnorm_inv k hkH, ?_⟩, by simp [mul_assoc]⟩
      change g.symm (k (g x)) = x
      rw [hkg, LinearIsometryEquiv.symm_apply_apply]
    · rintro ⟨h, ⟨hhH, hhx⟩, rfl⟩
      refine ⟨hnorm h hhH, ?_⟩
      change g (h (g.symm (g x))) = g x
      rw [LinearIsometryEquiv.symm_apply_apply, hhx]
  rw [hset]
  apply Set.ncard_image_of_injective
  intro a b hab
  have h1 := mul_right_cancel hab
  exact mul_left_cancel h1

lemma pointStab_neg {n : ℕ} (H : Subgroup (O n)) (x : E n) :
    pointStab H (-x) = pointStab H x := by
  ext g
  simp only [pointStab, map_neg, neg_inj]

lemma pointStab_smul {n : ℕ} (H : Subgroup (O n)) {c : ℝ} (hc : c ≠ 0) (x : E n) :
    pointStab H (c • x) = pointStab H x := by
  ext g
  simp only [pointStab, map_smul, smul_right_inj hc]

lemma so3Poles_finite {H : Subgroup (O 3)} (hHfin : (H : Set (O 3)).Finite)
    (hHso : ∀ g ∈ H, detO g = 1) : (so3Poles H).Finite := by
  classical
  have hfix_fin : ∀ g ∈ H, g ≠ 1 → ({p : E 3 | ‖p‖ = 1 ∧ g p = p}).Finite := by
    intro g hg hg1
    obtain ⟨p0, hp0, hgp0⟩ := exists_fixed_unit_of_det_one g (hHso g hg)
    have hsub : {p : E 3 | ‖p‖ = 1 ∧ g p = p} ⊆ {p0, -p0} := by
      intro q ⟨hq, hgq⟩
      exact so3_fixed_unit_unique (hHso g hg) hg1 hp0 hq hgp0 hgq
    exact ((Set.finite_singleton (-p0)).insert p0).subset hsub
  have hunion : so3Poles H ⊆ ⋃ g ∈ (H : Set (O 3)) \ {1}, {p : E 3 | ‖p‖ = 1 ∧ g p = p} := by
    intro p ⟨hp, g, hgH, hg1, hgp⟩
    exact Set.mem_biUnion ⟨hgH, hg1⟩ ⟨hp, hgp⟩
  exact ((hHfin.sdiff).biUnion (fun g hg => hfix_fin g hg.1 hg.2)).subset hunion

/-- Arithmetic classification of the pole-counting equation for finite subgroups of SO(3). -/
lemma pole_counting_arith {N : ℕ} (hN : 1 ≤ N) (ns : List ℕ)
    (hge2 : ∀ n ∈ ns, 2 ≤ n)
    (hdvd : ∀ n ∈ ns, n ∣ N)
    (heq : 2 * (N - 1) = (ns.map (fun n => N / n * (n - 1))).sum) :
    (ns = [] ∧ N = 1) ∨
    (ns = [N, N] ∧ 2 ≤ N) ∨
    (∃ m, 2 ≤ m ∧ N = 2 * m ∧ ns.Perm [2, 2, m]) ∨
    (N = 12 ∧ ns.Perm [2, 3, 3]) ∨
    (N = 24 ∧ ns.Perm [2, 3, 4]) ∨
    (N = 60 ∧ ns.Perm [2, 3, 5]) := by
  have hterm : ∀ n ∈ ns, N ≤ 2 * (N / n * (n - 1)) := by
    intro n hn
    have hn2 := hge2 n hn
    have hnd := hdvd n hn
    have hmul : N / n * n = N := Nat.div_mul_cancel hnd
    have h1 : n ≤ 2 * (n - 1) := by omega
    calc N = N / n * n := hmul.symm
      _ ≤ N / n * (2 * (n - 1)) := Nat.mul_le_mul_left _ h1
      _ = 2 * (N / n * (n - 1)) := by ring
  have hlen : ns.length ≤ 3 := by
    have hsum_lb : ns.length * N ≤ 2 * (ns.map (fun n => N / n * (n - 1))).sum := by
      clear heq
      induction ns with
      | nil => simp
      | cons a l ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have ha := hterm a (List.mem_cons_self ..)
        have hl := ih (fun n hn => hge2 n (List.mem_cons_of_mem _ hn))
          (fun n hn => hdvd n (List.mem_cons_of_mem _ hn))
          (fun n hn => hterm n (List.mem_cons_of_mem _ hn))
        rw [Nat.add_mul, one_mul]
        omega
    rw [← heq] at hsum_lb
    have hlt : ns.length * N < 4 * N := by omega
    have hlt2 : ns.length < 4 := Nat.lt_of_mul_lt_mul_right hlt
    omega
  match ns with
  | [] =>
    simp only [List.map_nil, List.sum_nil] at heq
    left; exact ⟨rfl, by omega⟩
  | [a] =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at heq
    have ha2 := hge2 a (by simp)
    have had := hdvd a (by simp)
    have hmul : N / a * a = N := Nat.div_mul_cancel had
    have h1 : N / a * (a - 1) = N - N / a := by
      rw [Nat.mul_sub_left_distrib, hmul, mul_one]
    have haN : a ≤ N := Nat.le_of_dvd (by omega) had
    have hqpos : 1 ≤ N / a := Nat.div_pos haN (by omega)
    have hqle : N / a ≤ N := Nat.div_le_self N a
    rw [h1] at heq
    omega
  | [a, b] =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at heq
    have ha2 := hge2 a (by simp); have hb2 := hge2 b (by simp)
    have had := hdvd a (by simp); have hbd := hdvd b (by simp)
    have hma : N / a * a = N := Nat.div_mul_cancel had
    have hmb : N / b * b = N := Nat.div_mul_cancel hbd
    have hqa : 1 ≤ N / a := Nat.div_pos (Nat.le_of_dvd (by omega) had) (by omega)
    have hqb : 1 ≤ N / b := Nat.div_pos (Nat.le_of_dvd (by omega) hbd) (by omega)
    have hqale : N / a ≤ N := Nat.div_le_self N a
    have hqble : N / b ≤ N := Nat.div_le_self N b
    have h1 : N / a * (a - 1) = N - N / a := by rw [Nat.mul_sub_left_distrib, hma, mul_one]
    have h2 : N / b * (b - 1) = N - N / b := by rw [Nat.mul_sub_left_distrib, hmb, mul_one]
    have hqa1 : N / a = 1 := by omega
    have hqb1 : N / b = 1 := by omega
    have haN : a = N := by rw [hqa1, one_mul] at hma; exact hma
    have hbN : b = N := by rw [hqb1, one_mul] at hmb; exact hmb
    right; left
    exact ⟨by rw [haN, hbN], by omega⟩
  | [a, b, c] =>
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at heq
    have ha2 := hge2 a (by simp); have hb2 := hge2 b (by simp); have hc2 := hge2 c (by simp)
    have had := hdvd a (by simp); have hbd := hdvd b (by simp); have hcd := hdvd c (by simp)
    have hma : N / a * a = N := Nat.div_mul_cancel had
    have hmb : N / b * b = N := Nat.div_mul_cancel hbd
    have hmc : N / c * c = N := Nat.div_mul_cancel hcd
    have hqale : N / a ≤ N := Nat.div_le_self N a
    have hqble : N / b ≤ N := Nat.div_le_self N b
    have hqcle : N / c ≤ N := Nat.div_le_self N c
    have h1 : N / a * (a - 1) = N - N / a := by rw [Nat.mul_sub_left_distrib, hma, mul_one]
    have h2 : N / b * (b - 1) = N - N / b := by rw [Nat.mul_sub_left_distrib, hmb, mul_one]
    have h3 : N / c * (c - 1) = N - N / c := by rw [Nat.mul_sub_left_distrib, hmc, mul_one]
    have hsum : N / a + N / b + N / c = N + 2 := by omega
    have hsort : ∀ x y z : ℕ, 2 ≤ x → x ≤ y → y ≤ z →
        x ∣ N → y ∣ N → z ∣ N → N / x + N / y + N / z = N + 2 →
        (N = 2 * z ∧ x = 2 ∧ y = 2) ∨
        (N = 12 ∧ x = 2 ∧ y = 3 ∧ z = 3) ∨
        (N = 24 ∧ x = 2 ∧ y = 3 ∧ z = 4) ∨
        (N = 60 ∧ x = 2 ∧ y = 3 ∧ z = 5) := by
      intro x y z hx2 hxy hyz hxd hyd hzd hs
      set qx := N / x
      set qy := N / y
      set qz := N / z
      have hmx : qx * x = N := Nat.div_mul_cancel hxd
      have hmy : qy * y = N := Nat.div_mul_cancel hyd
      have hmz : qz * z = N := Nat.div_mul_cancel hzd
      have hx_le2 : x = 2 := by
        by_contra hne
        have hx3 : 3 ≤ x := by omega
        have h1' : 3 * qx ≤ N := by rw [← hmx, mul_comm]; exact Nat.mul_le_mul_left qx hx3
        have h2' : 3 * qy ≤ N := by rw [← hmy, mul_comm]; exact Nat.mul_le_mul_left qy (by omega)
        have h3' : 3 * qz ≤ N := by rw [← hmz, mul_comm]; exact Nat.mul_le_mul_left qz (by omega)
        omega
      subst hx_le2
      have h1' : 2 * qx = N := by rw [mul_comm]; exact hmx
      have hy_le3 : y = 2 ∨ y = 3 := by
        by_contra hne
        push Not at hne
        have hy4 : 4 ≤ y := by omega
        have h2' : 4 * qy ≤ N := by rw [← hmy, mul_comm]; exact Nat.mul_le_mul_left qy hy4
        have h3' : 4 * qz ≤ N := by rw [← hmz, mul_comm]; exact Nat.mul_le_mul_left qz (by omega)
        omega
      rcases hy_le3 with rfl | rfl
      · left
        have h2' : 2 * qy = N := by rw [mul_comm]; exact hmy
        have hq : qz = 2 := by omega
        rw [hq] at hmz
        exact ⟨hmz.symm, rfl, rfl⟩
      · have h2' : 3 * qy = N := by rw [mul_comm]; exact hmy
        have hz_le5 : z = 3 ∨ z = 4 ∨ z = 5 := by
          by_contra hne
          push Not at hne
          have hz6 : 6 ≤ z := by omega
          have h3' : 6 * qz ≤ N := by rw [← hmz, mul_comm]; exact Nat.mul_le_mul_left qz hz6
          omega
        rcases hz_le5 with rfl | rfl | rfl
        · right; left
          have h3' : 3 * qz = N := by rw [mul_comm]; exact hmz
          exact ⟨by omega, rfl, rfl, rfl⟩
        · right; right; left
          have h3' : 4 * qz = N := by rw [mul_comm]; exact hmz
          exact ⟨by omega, rfl, rfl, rfl⟩
        · right; right; right
          have h3' : 5 * qz = N := by rw [mul_comm]; exact hmz
          exact ⟨by omega, rfl, rfl, rfl⟩
    have hperm_apply : ∀ x y z : ℕ, [a, b, c].Perm [x, y, z] →
        2 ≤ x → x ≤ y → y ≤ z → x ∣ N → y ∣ N → z ∣ N →
        N / x + N / y + N / z = N + 2 →
        (∃ m, 2 ≤ m ∧ N = 2 * m ∧ [a, b, c].Perm [2, 2, m]) ∨
        (N = 12 ∧ [a, b, c].Perm [2, 3, 3]) ∨
        (N = 24 ∧ [a, b, c].Perm [2, 3, 4]) ∨
        (N = 60 ∧ [a, b, c].Perm [2, 3, 5]) := by
      intro x y z hp hx2 hxy hyz hxd hyd hzd hs
      rcases hsort x y z hx2 hxy hyz hxd hyd hzd hs with
        ⟨hNz, rfl, rfl⟩ | ⟨hN12, rfl, rfl, rfl⟩ | ⟨hN24, rfl, rfl, rfl⟩ | ⟨hN60, rfl, rfl, rfl⟩
      · exact Or.inl ⟨z, by omega, hNz, hp⟩
      · exact Or.inr (Or.inl ⟨hN12, hp⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hN24, hp⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨hN60, hp⟩))
    right; right
    by_cases hab : a ≤ b
    · by_cases hbc : b ≤ c
      · exact hperm_apply a b c List.Perm.rfl ha2 hab hbc had hbd hcd hsum
      · by_cases hac : a ≤ c
        · exact hperm_apply a c b (List.Perm.cons a (List.Perm.swap c b [])) ha2 hac (by omega) had hcd hbd (by omega)
        · have hp : [a, b, c].Perm [c, a, b] :=
            (List.Perm.cons a (List.Perm.swap c b [])).trans (List.Perm.swap c a [b])
          exact hperm_apply c a b hp hc2 (by omega) hab hcd had hbd (by omega)
    · by_cases hac : a ≤ c
      · exact hperm_apply b a c (List.Perm.swap b a [c]) hb2 (by omega) hac hbd had hcd (by omega)
      · by_cases hbc : b ≤ c
        · have hp : [a, b, c].Perm [b, c, a] :=
            (List.Perm.swap b a [c]).trans (List.Perm.cons b (List.Perm.swap c a []))
          exact hperm_apply b c a hp hb2 hbc (by omega) hbd hcd had (by omega)
        · have hp : [a, b, c].Perm [c, b, a] :=
            ((List.Perm.swap b a [c]).trans (List.Perm.cons b (List.Perm.swap c a []))).trans
              (List.Perm.swap c b [a])
          exact hperm_apply c b a hp hc2 (by omega) (by omega) hcd hbd had (by omega)
  | _ :: _ :: _ :: _ :: _ =>
    simp at hlen
    omega

/-- The pole-counting equation for any finite subgroup H <= SO(3). -/
lemma pole_orbit_decomp {H : Subgroup (O 3)} (hHfin : (H : Set (O 3)).Finite)
    (hHso : ∀ g ∈ H, detO g = 1) :
    ∃ (reps : List (E 3)),
      (∀ p ∈ reps, p ∈ so3Poles H) ∧
      (so3Poles H = ⋃ p ∈ reps, orbitSet H p) ∧
      reps.Pairwise (fun p q => Disjoint (orbitSet H p) (orbitSet H q)) ∧
      2 * ((H : Set (O 3)).ncard - 1) =
        (reps.map (fun p => (H : Set (O 3)).ncard / (pointStab H p).ncard *
          ((pointStab H p).ncard - 1))).sum := by
  classical
  have hPfin : (so3Poles H).Finite := so3Poles_finite hHfin hHso
  have hbuild : ∀ (S : Finset (E 3)), (∀ p ∈ S, p ∈ so3Poles H) →
      (∀ p ∈ S, ∀ g ∈ H, g p ∈ S) →
      ∃ reps : List (E 3),
        (∀ p ∈ reps, p ∈ S) ∧
        ((S : Set (E 3)) = ⋃ p ∈ reps, orbitSet H p) ∧
        reps.Pairwise (fun p q => Disjoint (orbitSet H p) (orbitSet H q)) := by
    intro S
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | h k ih =>
      intro hSP hSinv
      by_cases hne : S = ∅
      · subst hne; exact ⟨[], by simp, by simp, List.Pairwise.nil⟩
      · obtain ⟨p, hpS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        let Op : Finset (E 3) := S.filter (fun q => q ∈ orbitSet H p)
        have hOp_eq : (Op : Set (E 3)) = orbitSet H p := by
          ext q
          simp only [Op, Finset.coe_filter]
          constructor
          · exact fun h => h.2
          · rintro ⟨g, hgH, rfl⟩
            exact ⟨hSinv p hpS g hgH, g, hgH, rfl⟩
        have hpOp : p ∈ Op := by
          simp only [Op, Finset.mem_filter]
          exact ⟨hpS, 1, H.one_mem, rfl⟩
        let S' : Finset (E 3) := S \ Op
        have hlt : S'.card < k := by
          rw [← hcard]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset, ?_⟩
          intro heq
          have : p ∈ S' := heq ▸ hpS
          exact (Finset.mem_sdiff.mp this).2 hpOp
        have hS'P : ∀ q ∈ S', q ∈ so3Poles H := fun q hq => hSP q (Finset.mem_sdiff.mp hq).1
        have hS'inv : ∀ q ∈ S', ∀ g ∈ H, g q ∈ S' := by
          intro q hq g hgH
          rw [Finset.mem_sdiff] at hq ⊢
          refine ⟨hSinv q hq.1 g hgH, ?_⟩
          intro hmem
          apply hq.2
          simp only [Op, Finset.mem_filter] at hmem ⊢
          rcases hmem.2 with ⟨h, hhH, hhp⟩
          refine ⟨hq.1, g⁻¹ * h, H.mul_mem (H.inv_mem hgH) hhH, ?_⟩
          change g.symm (h p) = q
          rw [hhp, LinearIsometryEquiv.symm_apply_apply]
        obtain ⟨reps', hreps'S', hreps'cov, hreps'pw⟩ := ih S'.card hlt S' rfl hS'P hS'inv
        refine ⟨p :: reps', ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact hpS
          · exact (Finset.mem_sdiff.mp (hreps'S' q hq')).1
        · ext q
          simp only [Finset.mem_coe, Set.mem_iUnion, List.mem_cons]
          constructor
          · intro hqS
            by_cases hqOp : q ∈ Op
            · exact ⟨p, Or.inl rfl, hOp_eq ▸ hqOp⟩
            · have hqS' : q ∈ (S' : Set (E 3)) := Finset.mem_sdiff.mpr ⟨hqS, hqOp⟩
              rw [hreps'cov] at hqS'
              rcases Set.mem_iUnion₂.mp hqS' with ⟨r, hr, hqr⟩
              exact ⟨r, Or.inr hr, hqr⟩
          · rintro ⟨r, rfl | hr, hqr⟩
            · have : q ∈ (Op : Set (E 3)) := hOp_eq.symm ▸ hqr
              exact (Finset.mem_filter.mp this).1
            · have hqS' : q ∈ (S' : Set (E 3)) := hreps'cov.symm ▸ Set.mem_biUnion hr hqr
              exact (Finset.mem_sdiff.mp hqS').1
        · rw [List.pairwise_cons]
          refine ⟨?_, hreps'pw⟩
          intro q hq'
          rw [Set.disjoint_left]
          intro z hzp hzq
          have hzS' : z ∈ (S' : Set (E 3)) := by
            rw [hreps'cov]
            exact Set.mem_biUnion hq' hzq
          have hzOp : z ∈ (Op : Set (E 3)) := hOp_eq.symm ▸ hzp
          exact (Finset.mem_sdiff.mp hzS').2 hzOp
  have hPinv : ∀ p ∈ hPfin.toFinset, ∀ g ∈ H, g p ∈ hPfin.toFinset := by
    intro p hp g hgH
    rw [Set.Finite.mem_toFinset] at hp ⊢
    rcases hp with ⟨hp1, h, hhH, hh1, hhp⟩
    refine ⟨by rw [g.norm_map, hp1], g * h * g⁻¹,
      H.mul_mem (H.mul_mem hgH hhH) (H.inv_mem hgH), ?_, ?_⟩
    · intro heq; apply hh1
      calc h = g⁻¹ * (g * h * g⁻¹) * g := by simp [mul_assoc]
        _ = g⁻¹ * 1 * g := by rw [heq]
        _ = 1 := by simp
    · change g (h (g.symm (g p))) = g p
      rw [LinearIsometryEquiv.symm_apply_apply, hhp]
  obtain ⟨reps, hrepsP, hreps_cov, hreps_pw⟩ :=
    hbuild hPfin.toFinset (fun p hp => hPfin.mem_toFinset.mp hp) hPinv
  have hrepsP' : ∀ p ∈ reps, p ∈ so3Poles H := fun p hp => hPfin.mem_toFinset.mp (hrepsP p hp)
  have hcov : so3Poles H = ⋃ p ∈ reps, orbitSet H p := by
    rw [← hreps_cov]; simp
  refine ⟨reps, hrepsP', hcov, hreps_pw, ?_⟩
  let Hne : Finset (O 3) := hHfin.toFinset.erase 1
  let Pfs : Finset (E 3) := hPfin.toFinset
  have hHne_card : Hne.card = (H : Set (O 3)).ncard - 1 := by
    have h1 : (1 : O 3) ∈ hHfin.toFinset := hHfin.mem_toFinset.mpr H.one_mem
    rw [Finset.card_erase_of_mem h1]
    have hHc : (H : Set (O 3)).ncard = hHfin.toFinset.card := by
      rw [← Set.ncard_coe_finset]; simp
    rw [hHc]
  have hdouble1 : ∑ g ∈ Hne, (Pfs.filter (fun p => g p = p)).card =
      2 * ((H : Set (O 3)).ncard - 1) := by
    have heach : ∀ g ∈ Hne, (Pfs.filter (fun p => g p = p)).card = 2 := by
      intro g hg
      have hgH : g ∈ H := hHfin.mem_toFinset.mp (Finset.mem_of_mem_erase hg)
      have hg1 : g ≠ 1 := (Finset.mem_erase.mp hg).1
      obtain ⟨p0, hp0, hgp0⟩ := exists_fixed_unit_of_det_one g (hHso g hgH)
      have hne_neg : p0 ≠ -p0 := by
        intro heq
        have : (2 : ℝ) • p0 = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq
        have hp00 : p0 = 0 := (smul_eq_zero.mp this).resolve_left two_ne_zero
        rw [hp00, norm_zero] at hp0; norm_num at hp0
      have hset : Pfs.filter (fun p => g p = p) = {p0, -p0} := by
        ext q
        simp only [Finset.mem_filter, Pfs, Set.Finite.mem_toFinset, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hq1, _⟩, hgq⟩
          exact so3_fixed_unit_unique (hHso g hgH) hg1 hp0 hq1 hgp0 hgq
        · rintro (rfl | rfl)
          · exact ⟨⟨hp0, g, hgH, hg1, hgp0⟩, hgp0⟩
          · exact ⟨⟨by rw [norm_neg, hp0], g, hgH, hg1, by rw [map_neg, hgp0]⟩,
              by rw [map_neg, hgp0]⟩
      rw [hset, Finset.card_pair hne_neg]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm, hHne_card]
  have hdouble2 : ∑ g ∈ Hne, (Pfs.filter (fun p => g p = p)).card =
      ∑ p ∈ Pfs, (Hne.filter (fun g => g p = p)).card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have hstab_each : ∀ p ∈ Pfs, (Hne.filter (fun g => g p = p)).card = (pointStab H p).ncard - 1 := by
    intro p _
    have hSfin : (pointStab H p).Finite := hHfin.subset (fun _ hg => hg.1)
    have h1 : (1 : O 3) ∈ hSfin.toFinset := hSfin.mem_toFinset.mpr ⟨H.one_mem, rfl⟩
    have hfilt : Hne.filter (fun g => g p = p) = hSfin.toFinset.erase 1 := by
      ext g
      simp only [Finset.mem_filter, Hne, Finset.mem_erase, Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨⟨hg1, hgH⟩, hgp⟩; exact ⟨hg1, hgH, hgp⟩
      · rintro ⟨hg1, hgH, hgp⟩; exact ⟨⟨hg1, hgH⟩, hgp⟩
    rw [hfilt, Finset.card_erase_of_mem h1]
    have hSc : (pointStab H p).ncard = hSfin.toFinset.card := by
      rw [← Set.ncard_coe_finset]; simp
    rw [hSc]
  have hsum_P : ∑ p ∈ Pfs, ((pointStab H p).ncard - 1) =
      (reps.map (fun p => (H : Set (O 3)).ncard / (pointStab H p).ncard *
        ((pointStab H p).ncard - 1))).sum := by
    have hsplit : ∀ (L : List (E 3)),
        (∀ p ∈ L, p ∈ so3Poles H) →
        L.Pairwise (fun p q => Disjoint (orbitSet H p) (orbitSet H q)) →
        ∀ (T : Finset (E 3)), (T : Set (E 3)) = ⋃ p ∈ L, orbitSet H p →
        ∑ q ∈ T, ((pointStab H q).ncard - 1) =
          (L.map (fun p => (H : Set (O 3)).ncard / (pointStab H p).ncard *
            ((pointStab H p).ncard - 1))).sum := by
      intro L
      induction L with
      | nil =>
        intro _ _ T hT
        have hTe : T = ∅ := by
          rw [← Finset.coe_eq_empty, hT]; simp
        subst hTe; simp
      | cons p L' ih =>
        intro hLP hLpw T hT
        rw [List.pairwise_cons] at hLpw
        let Op : Finset (E 3) := T.filter (fun q => q ∈ orbitSet H p)
        let T' : Finset (E 3) := T \ Op
        have hOp_eq : (Op : Set (E 3)) = orbitSet H p := by
          ext q
          simp only [Op, Finset.coe_filter]
          constructor
          · exact fun h => h.2
          · intro hq
            refine ⟨?_, hq⟩
            rw [← Finset.mem_coe, hT]
            exact Set.mem_biUnion (List.mem_cons_self ..) hq
        have hT'_eq : (T' : Set (E 3)) = ⋃ r ∈ L', orbitSet H r := by
          ext q
          simp only [T', Finset.coe_sdiff, Set.mem_sdiff, hT, hOp_eq,
            Set.mem_iUnion, List.mem_cons]
          constructor
          · rintro ⟨⟨r, rfl | hr, hqr⟩, hnot⟩
            · exact absurd hqr hnot
            · exact ⟨r, hr, hqr⟩
          · rintro ⟨r, hr, hqr⟩
            refine ⟨⟨r, Or.inr hr, hqr⟩, ?_⟩
            intro hqp
            exact Set.disjoint_left.mp (hLpw.1 r hr) hqp hqr
        have hTunion : T = Op ∪ T' := by
          ext q; simp only [T', Finset.mem_union, Finset.mem_sdiff]
          by_cases hq : q ∈ Op
          · exact ⟨fun _ => Or.inl hq, fun _ => (Finset.mem_filter.mp hq).1⟩
          · exact ⟨fun h => Or.inr ⟨h, hq⟩, fun h => h.elim (fun h1 => absurd h1 hq) And.left⟩
        have hdisj : Disjoint Op T' := Finset.disjoint_sdiff
        rw [hTunion, Finset.sum_union hdisj,
          ih (fun r hr => hLP r (List.mem_cons_of_mem _ hr)) hLpw.2 T' hT'_eq]
        simp only [List.map_cons, List.sum_cons]
        congr 1
        have hconst : ∀ q ∈ Op, (pointStab H q).ncard - 1 = (pointStab H p).ncard - 1 := by
          intro q hq
          have hq' : q ∈ orbitSet H p := hOp_eq ▸ hq
          rcases hq' with ⟨g, hgH, rfl⟩
          congr 1
          exact pointStab_conj_ncard
            (fun h hh => H.mul_mem (H.mul_mem hgH hh) (H.inv_mem hgH))
            (fun h hh => H.mul_mem (H.mul_mem (H.inv_mem hgH) hh) hgH) p
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
        congr 1
        have hOp_ncard : Op.card = (orbitSet H p).ncard := by
          rw [← hOp_eq, Set.ncard_coe_finset]
        rw [hOp_ncard]
        have horb : (orbitSet H p).ncard * (pointStab H p).ncard = (H : Set (O 3)).ncard :=
          orbit_stabilizer_ncard hHfin p
        have hstab_pos : 0 < (pointStab H p).ncard := by
          have hSfin : (pointStab H p).Finite := hHfin.subset (fun _ hg => hg.1)
          exact Set.ncard_pos hSfin |>.mpr ⟨1, H.one_mem, rfl⟩
        exact Nat.eq_div_of_mul_eq_left hstab_pos.ne' horb
    exact hsplit reps hrepsP' hreps_pw Pfs (by rw [← hcov]; simp [Pfs])
  calc 2 * ((H : Set (O 3)).ncard - 1)
      = ∑ g ∈ Hne, (Pfs.filter (fun p => g p = p)).card := hdouble1.symm
    _ = ∑ p ∈ Pfs, (Hne.filter (fun g => g p = p)).card := hdouble2
    _ = ∑ p ∈ Pfs, ((pointStab H p).ncard - 1) := Finset.sum_congr rfl hstab_each
    _ = _ := hsum_P

/-- Helper: a 1D span of a nonzero vector in R^3 is neither ⊥ nor ⊤. -/
lemma span_singleton_ne_bot_ne_top {p : E 3} (hp : p ≠ 0) :
    Submodule.span ℝ ({p} : Set (E 3)) ≠ ⊥ ∧ Submodule.span ℝ ({p} : Set (E 3)) ≠ ⊤ := by
  constructor
  · intro h
    have : p ∈ (⊥ : Submodule ℝ (E 3)) := h ▸ Submodule.subset_span (Set.mem_singleton p)
    exact hp (by simpa using this)
  · intro h
    have hdim := congr_arg (fun V : Submodule ℝ (E 3) => Module.finrank ℝ V) h
    have h1 : Module.finrank ℝ (Submodule.span ℝ ({p} : Set (E 3))) = 1 :=
      finrank_span_singleton hp
    have h3 : Module.finrank ℝ (⊤ : Submodule ℝ (E 3)) = 3 := by
      rw [finrank_top, finrank_euclideanSpace_fin]
    omega

/-- If Γ preserves {p, -p} for some unit vector p, then Γ is NOT irreducible. -/
lemma not_irreducible_of_preserves_line {Γ : Subgroup (O 3)} {p : E 3} (hp : ‖p‖ = 1)
    (hpres : ∀ g ∈ Γ, g p = p ∨ g p = -p) : ¬ IsIrreducible Γ := by
  intro hirr
  have hp0 : p ≠ 0 := by intro h; rw [h, norm_zero] at hp; norm_num at hp
  let W : Submodule ℝ (E 3) := Submodule.span ℝ ({p} : Set (E 3))
  have hWinv : ∀ g ∈ Γ, ∀ v ∈ W, g v ∈ W := by
    intro g hg v hv
    rw [Submodule.mem_span_singleton] at hv ⊢
    rcases hv with ⟨c, rfl⟩
    rw [map_smul]
    rcases hpres g hg with h | h
    · exact ⟨c, by rw [h]⟩
    · exact ⟨-c, by rw [h, smul_neg, neg_smul]⟩
  rcases hirr W hWinv with hbot | htop
  · exact (span_singleton_ne_bot_ne_top hp0).1 hbot
  · exact (span_singleton_ne_bot_ne_top hp0).2 htop

/-- The rotation subgroup Γ⁺ = {g ∈ Γ | detO g = 1}. -/
def rotSubgroup (Γ : Subgroup (O 3)) : Subgroup (O 3) where
  carrier := {g : O 3 | g ∈ Γ ∧ detO g = 1}
  one_mem' := ⟨Γ.one_mem, detO_one⟩
  mul_mem' := by
    rintro a b ⟨ha, hda⟩ ⟨hb, hdb⟩
    exact ⟨Γ.mul_mem ha hb, by rw [detO_mul, hda, hdb, mul_one]⟩
  inv_mem' := by
    rintro a ⟨ha, hda⟩
    exact ⟨Γ.inv_mem ha, by rw [detO_inv, hda]⟩

lemma rotSubgroup_index_le_two {Γ : Subgroup (O 3)} (hΓfin : (Γ : Set (O 3)).Finite) :
    (Γ : Set (O 3)).ncard = (rotSubgroup Γ : Set (O 3)).ncard ∨
    (Γ : Set (O 3)).ncard = 2 * (rotSubgroup Γ : Set (O 3)).ncard := by
  classical
  let H := rotSubgroup Γ
  have hHfin : (H : Set (O 3)).Finite := hΓfin.subset (fun _ hg => hg.1)
  by_cases hall : ∀ g ∈ Γ, detO g = 1
  · left
    congr 1; ext g; exact ⟨fun hg => ⟨hg, hall g hg⟩, fun hg => hg.1⟩
  · right
    push Not at hall
    rcases hall with ⟨g0, hg0, hd0⟩
    have hd0_neg : detO g0 = -1 := (detO_eq_one_or_neg_one g0).resolve_left hd0
    let coset : Set (O 3) := (fun h => g0 * h) '' (H : Set (O 3))
    have hsplit : (Γ : Set (O 3)) = (H : Set (O 3)) ∪ coset := by
      ext g
      simp only [Set.mem_union, coset, Set.mem_image]
      constructor
      · intro hg
        rcases detO_eq_one_or_neg_one g with hd | hd
        · exact Or.inl ⟨hg, hd⟩
        · right
          refine ⟨g0⁻¹ * g, ⟨Γ.mul_mem (Γ.inv_mem hg0) hg, ?_⟩, by simp⟩
          rw [detO_mul, detO_inv, hd0_neg, hd]; norm_num
      · rintro (hgH | ⟨h, hhH, rfl⟩)
        · exact hgH.1
        · exact Γ.mul_mem hg0 hhH.1
    have hdisj : Disjoint (H : Set (O 3)) coset := by
      rw [Set.disjoint_left]
      rintro g hgH ⟨h, hhH, rfl⟩
      have hd1 : detO (g0 * h) = 1 := hgH.2
      rw [detO_mul, hd0_neg, hhH.2] at hd1
      norm_num at hd1
    have hcoset_fin : coset.Finite := hHfin.image _
    have hcoset_card : coset.ncard = (H : Set (O 3)).ncard :=
      Set.ncard_image_of_injective _ (fun _ _ heq => mul_left_cancel heq)
    rw [hsplit, Set.ncard_union_eq hdisj hHfin hcoset_fin, hcoset_card, two_mul]

lemma rotSubgroup_normal {Γ : Subgroup (O 3)} {g h : O 3} (hg : g ∈ Γ) (hh : h ∈ rotSubgroup Γ) :
    g * h * g⁻¹ ∈ rotSubgroup Γ := by
  refine ⟨Γ.mul_mem (Γ.mul_mem hg hh.1) (Γ.inv_mem hg), ?_⟩
  rw [detO_mul, detO_mul, detO_inv, hh.2, mul_one, ← sq, detO_sq]

/-- Helper to reorder 3 pole orbit representatives to match stabilizer sizes [2, 3, k]. -/
private lemma reorder_three_orbits {H : Subgroup (O 3)} {reps : List (E 3)} {k : ℕ}
    (hrepsP : ∀ p ∈ reps, p ∈ so3Poles H)
    (hcov : so3Poles H = ⋃ p ∈ reps, orbitSet H p)
    (hpw : reps.Pairwise (fun p q => Disjoint (orbitSet H p) (orbitSet H q)))
    (hperm : (reps.map (fun p => (pointStab H p).ncard)).Perm [2, 3, k]) :
    ∃ (p1 p2 p3 : E 3),
      p1 ∈ so3Poles H ∧ p2 ∈ so3Poles H ∧ p3 ∈ so3Poles H ∧
      so3Poles H = orbitSet H p1 ∪ orbitSet H p2 ∪ orbitSet H p3 ∧
      Disjoint (orbitSet H p1) (orbitSet H p2) ∧
      Disjoint (orbitSet H p1) (orbitSet H p3) ∧
      Disjoint (orbitSet H p2) (orbitSet H p3) ∧
      (pointStab H p1).ncard = 2 ∧ (pointStab H p2).ncard = 3 ∧
      (pointStab H p3).ncard = k := by
  let f : E 3 → ℕ := fun p => (pointStab H p).ncard
  have hlen3 : reps.length = 3 := by
    have := hperm.length_eq; simpa using this
  rcases List.length_eq_three.mp hlen3 with ⟨a, b, c, hreps_eq⟩
  rw [hreps_eq] at hrepsP hcov hpw
  have hp3 : [f a, f b, f c].Perm [2, 3, k] := by simpa [f, hreps_eq] using hperm
  have hlift2 : ∀ u v : E 3, [f u, f v].Perm [3, k] →
      ∃ y z : E 3, [u, v].Perm [y, z] ∧ f y = 3 ∧ f z = k := by
    intro u v h2
    have hmem : 3 ∈ [f u, f v] := h2.symm.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hu | hv
    · have hu' : f u = 3 := hu.symm
      rw [hu'] at h2
      have hk : [f v].Perm [k] := h2.cons_inv
      exact ⟨u, v, List.Perm.rfl, hu', by simpa using hk.subset (by simp)⟩
    · have hv' : f v = 3 := hv.symm
      have h2' : [f v, f u].Perm [3, k] := (List.Perm.swap _ _ []).trans h2
      rw [hv'] at h2'
      have hk : [f u].Perm [k] := h2'.cons_inv
      exact ⟨v, u, List.Perm.swap v u [], hv', by simpa using hk.subset (by simp)⟩
  have hlift3 : ∃ x y z : E 3, [a, b, c].Perm [x, y, z] ∧ f x = 2 ∧ f y = 3 ∧ f z = k := by
    have hmem : 2 ∈ [f a, f b, f c] := hp3.symm.subset (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with ha | hb | hc
    · have ha' : f a = 2 := ha.symm
      rw [ha'] at hp3
      obtain ⟨y, z, hyz, hy, hz⟩ := hlift2 b c hp3.cons_inv
      exact ⟨a, y, z, List.Perm.cons a hyz, ha', hy, hz⟩
    · have hb' : f b = 2 := hb.symm
      have hp3' : [f b, f a, f c].Perm [2, 3, k] := (List.Perm.swap _ _ _).trans hp3
      rw [hb'] at hp3'
      obtain ⟨y, z, hyz, hy, hz⟩ := hlift2 a c hp3'.cons_inv
      exact ⟨b, y, z, (List.Perm.swap b a [c]).trans (List.Perm.cons b hyz), hb', hy, hz⟩
    · have hc' : f c = 2 := hc.symm
      have hsw : [a, b, c].Perm [c, a, b] :=
        (List.Perm.cons a (List.Perm.swap c b [])).trans (List.Perm.swap c a [b])
      have hp3' : [f c, f a, f b].Perm [2, 3, k] :=
        ((List.Perm.cons _ (List.Perm.swap _ _ [])).trans (List.Perm.swap _ _ _)).symm.trans hp3
      rw [hc'] at hp3'
      obtain ⟨y, z, hyz, hy, hz⟩ := hlift2 a b hp3'.cons_inv
      exact ⟨c, y, z, hsw.trans (List.Perm.cons c hyz), hc', hy, hz⟩
  obtain ⟨x, y, z, hp, hx, hy, hz⟩ := hlift3
  have hpw' : [x, y, z].Pairwise (fun u v => Disjoint (orbitSet H u) (orbitSet H v)) :=
    (hp.pairwise_iff (fun {_ _} h => h.symm)).mp hpw
  rw [List.pairwise_cons] at hpw'
  have hpw2 := hpw'.2
  rw [List.pairwise_cons] at hpw2
  refine ⟨x, y, z, hrepsP x (hp.symm.subset (by simp)), hrepsP y (hp.symm.subset (by simp)),
    hrepsP z (hp.symm.subset (by simp)), ?_,
    hpw'.1 y (by simp), hpw'.1 z (by simp), hpw2.1 z (by simp), hx, hy, hz⟩
  rw [hcov]
  ext q
  simp only [Set.mem_iUnion, Set.mem_union]
  constructor
  · rintro ⟨r, hr, hqr⟩
    have hr' : r ∈ [x, y, z] := hp.subset hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · exact Or.inl (Or.inl hqr)
    · exact Or.inl (Or.inr hqr)
    · exact Or.inr hqr
  · rintro ((hq | hq) | hq)
    · exact ⟨x, hp.symm.subset (by simp), hq⟩
    · exact ⟨y, hp.symm.subset (by simp), hq⟩
    · exact ⟨z, hp.symm.subset (by simp), hq⟩

/-- For an irreducible finite subgroup Γ <= O(3), its rotation subgroup H = Γ⁺
must have pole-orbit stabilizer orders {2,3,3} (|H|=12), {2,3,4} (|H|=24),
or {2,3,5} (|H|=60). -/
lemma irreducible_rotSubgroup_cases {Γ : Subgroup (O 3)}
    (hΓfin : (Γ : Set (O 3)).Finite) (hΓirr : IsIrreducible Γ) :
    let H := rotSubgroup Γ
    ∃ (p1 p2 p3 : E 3),
      p1 ∈ so3Poles H ∧ p2 ∈ so3Poles H ∧ p3 ∈ so3Poles H ∧
      so3Poles H = orbitSet H p1 ∪ orbitSet H p2 ∪ orbitSet H p3 ∧
      Disjoint (orbitSet H p1) (orbitSet H p2) ∧
      Disjoint (orbitSet H p1) (orbitSet H p3) ∧
      Disjoint (orbitSet H p2) (orbitSet H p3) ∧
      ( ((H : Set (O 3)).ncard = 12 ∧ (pointStab H p1).ncard = 2 ∧
          (pointStab H p2).ncard = 3 ∧ (pointStab H p3).ncard = 3) ∨
        ((H : Set (O 3)).ncard = 24 ∧ (pointStab H p1).ncard = 2 ∧
          (pointStab H p2).ncard = 3 ∧ (pointStab H p3).ncard = 4) ∨
        ((H : Set (O 3)).ncard = 60 ∧ (pointStab H p1).ncard = 2 ∧
          (pointStab H p2).ncard = 3 ∧ (pointStab H p3).ncard = 5) ) := by
  classical
  intro H
  have hHfin : (H : Set (O 3)).Finite := hΓfin.subset (fun _ hg => hg.1)
  have hHso : ∀ g ∈ H, detO g = 1 := fun _ hg => hg.2
  have hHpos : 1 ≤ (H : Set (O 3)).ncard :=
    Set.ncard_pos hHfin |>.mpr ⟨1, H.one_mem⟩
  obtain ⟨reps, hrepsP, hcov, hpw, hformula⟩ := pole_orbit_decomp hHfin hHso
  let ns := reps.map (fun p => (pointStab H p).ncard)
  have hge2 : ∀ n ∈ ns, 2 ≤ n := by
    intro n hn
    rcases List.mem_map.mp hn with ⟨p, hp, rfl⟩
    rcases hrepsP p hp with ⟨_, g, hgH, hg1, hgp⟩
    have hSfin : (pointStab H p).Finite := hHfin.subset (fun _ h => h.1)
    have hpair : ({1, g} : Set (O 3)) ⊆ pointStab H p := by
      rintro x (rfl | rfl)
      · exact ⟨H.one_mem, rfl⟩
      · exact ⟨hgH, hgp⟩
    have h2 := Set.ncard_le_ncard hpair hSfin
    rw [Set.ncard_pair (Ne.symm hg1)] at h2
    exact h2
  have hdvd : ∀ n ∈ ns, n ∣ (H : Set (O 3)).ncard := by
    intro n hn
    rcases List.mem_map.mp hn with ⟨p, _, rfl⟩
    exact ⟨(orbitSet H p).ncard, by rw [mul_comm]; exact (orbit_stabilizer_ncard hHfin p).symm⟩
  have hformula' : 2 * ((H : Set (O 3)).ncard - 1) =
      (ns.map (fun n => (H : Set (O 3)).ncard / n * (n - 1))).sum := by
    rw [List.map_map]; exact hformula
  have hconj : ∀ g ∈ Γ, ∀ p : E 3, (pointStab H (g p)).ncard = (pointStab H p).ncard := by
    intro g hg p
    exact pointStab_conj_ncard (fun _ hh => rotSubgroup_normal hg hh)
      (fun _ hh => rotSubgroup_normal (Γ.inv_mem hg) hh) p
  rcases pole_counting_arith hHpos ns hge2 hdvd hformula' with
    ⟨hns0, hH1⟩ | ⟨hns2, hH2⟩ | ⟨m, hm2, hH2m, hperm22m⟩ |
    ⟨hH12, hperm⟩ | ⟨hH24, hperm⟩ | ⟨hH60, hperm⟩
  · -- Case 1: |H| = 1 -> |Γ| <= 2 -> reducible
    exfalso
    have hHtriv : ∀ h ∈ H, h = 1 := by
      intro h hh
      by_contra hne
      have hpair : ({1, h} : Set (O 3)) ⊆ (H : Set (O 3)) := by
        rintro x (rfl | rfl); exact H.one_mem; exact hh
      have h2 := Set.ncard_le_ncard hpair hHfin
      rw [Set.ncard_pair (Ne.symm hne), hH1] at h2
      omega
    by_cases hΓeq : ∀ g ∈ Γ, g = 1
    · apply not_irreducible_of_preserves_line (p := stdBasis 0)
        (by have : ‖stdBasis (0 : Fin 3)‖ ^ 2 = 1 := by rw [norm_sq_vec3]; simp [stdBasis_apply]
            nlinarith [norm_nonneg (stdBasis (0 : Fin 3))])
        (fun g hg => Or.inl (by rw [hΓeq g hg]; rfl))
      exact hΓirr
    · push Not at hΓeq
      rcases hΓeq with ⟨g0, hg0, hg0_ne⟩
      have hd0 : detO g0 = -1 := by
        rcases detO_eq_one_or_neg_one g0 with h | h
        · exact absurd (hHtriv g0 ⟨hg0, h⟩) hg0_ne
        · exact h
      have hdet_ng : detO (negO * g0) = 1 := by rw [detO_mul, detO_negO, hd0]; norm_num
      obtain ⟨p, hp, hfix⟩ := exists_fixed_unit_of_det_one (negO * g0) hdet_ng
      have hg0p : g0 p = -p := by
        have h1 : -(g0 p) = p := hfix
        rw [← neg_neg (g0 p), h1]
      apply not_irreducible_of_preserves_line hp ?_ hΓirr
      intro g hg
      rcases detO_eq_one_or_neg_one g with hd | hd
      · left; rw [hHtriv g ⟨hg, hd⟩]; rfl
      · right
        have hg0g : g0⁻¹ * g ∈ H := ⟨Γ.mul_mem (Γ.inv_mem hg0) hg, by
          rw [detO_mul, detO_inv, hd0, hd]; norm_num⟩
        have hgeq : g = g0 := by
          have := hHtriv _ hg0g
          calc g = g0 * (g0⁻¹ * g) := by simp
            _ = g0 * 1 := by rw [this]
            _ = g0 := mul_one g0
        rw [hgeq, hg0p]
  · -- Case 2: ns = [N, N], N >= 2 -> |poles H| = 2 -> reducible
    exfalso
    have hlen2 : reps.length = 2 := by
      have := congr_arg List.length hns2; simpa [ns] using this
    rcases List.length_eq_two.mp hlen2 with ⟨p, q, hreps_eq⟩
    rw [hreps_eq] at hrepsP hcov
    have hns2' : [(pointStab H p).ncard, (pointStab H q).ncard] =
        [(H : Set (O 3)).ncard, (H : Set (O 3)).ncard] := by
      simpa [ns, hreps_eq] using hns2
    have hpP := hrepsP p (by simp)
    have hst_p : (pointStab H p).ncard = (H : Set (O 3)).ncard := by
      have := congr_arg (fun l => l.head?) hns2'; simpa using this
    have horb_p : (orbitSet H p).ncard = 1 := by
      have h : (orbitSet H p).ncard * (pointStab H p).ncard = (H : Set (O 3)).ncard :=
        orbit_stabilizer_ncard hHfin p
      rw [hst_p] at h
      nlinarith
    have horb_q : (orbitSet H q).ncard = 1 := by
      have hst_q : (pointStab H q).ncard = (H : Set (O 3)).ncard := by
        have := congr_arg (fun l => l.getD 1 0) hns2'; simpa using this
      have h : (orbitSet H q).ncard * (pointStab H q).ncard = (H : Set (O 3)).ncard :=
        orbit_stabilizer_ncard hHfin q
      rw [hst_q] at h
      nlinarith
    have horb_p_eq : orbitSet H p = {p} := by
      have hsub : {p} ⊆ orbitSet H p := Set.singleton_subset_iff.mpr ⟨1, H.one_mem, rfl⟩
      have hfin : (orbitSet H p).Finite := by
        have : orbitSet H p = (fun g : O 3 => g p) '' (H : Set (O 3)) := by ext y; simp [orbitSet]
        rw [this]; exact hHfin.image _
      exact (Set.eq_of_subset_of_ncard_le hsub (by rw [horb_p, Set.ncard_singleton]) hfin).symm
    have horb_q_eq : orbitSet H q = {q} := by
      have hsub : {q} ⊆ orbitSet H q := Set.singleton_subset_iff.mpr ⟨1, H.one_mem, rfl⟩
      have hfin : (orbitSet H q).Finite := by
        have : orbitSet H q = (fun g : O 3 => g q) '' (H : Set (O 3)) := by ext y; simp [orbitSet]
        rw [this]; exact hHfin.image _
      exact (Set.eq_of_subset_of_ncard_le hsub (by rw [horb_q, Set.ncard_singleton]) hfin).symm
    have hneg_mem : -p ∈ so3Poles H := by
      rcases hpP with ⟨hp1, g, hgH, hg1, hgp⟩
      exact ⟨by rw [norm_neg, hp1], g, hgH, hg1, by rw [map_neg, hgp]⟩
    have hneg_ne : -p ≠ p := by
      intro heq
      have h2 : (2 : ℝ) • p = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq.symm
      have hp0 : p = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
      have hp1 : ‖p‖ = 1 := hpP.1
      rw [hp0, norm_zero] at hp1; norm_num at hp1
    have hq_eq : q = -p := by
      rw [hcov] at hneg_mem
      rcases Set.mem_iUnion₂.mp hneg_mem with ⟨r, hr, hnr⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [horb_p_eq] at hnr; exact absurd hnr hneg_ne
      · rw [horb_q_eq] at hnr; exact hnr.symm
    have hP_eq : so3Poles H = {p, -p} := by
      rw [hcov]
      ext x
      simp only [Set.mem_iUnion, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨r, rfl | rfl, hxr⟩
        · left; rw [horb_p_eq] at hxr; exact hxr
        · right; rw [horb_q_eq, hq_eq] at hxr; exact hxr
      · rintro (hx | hx)
        · rw [hx]; exact ⟨p, Or.inl rfl, ⟨1, H.one_mem, rfl⟩⟩
        · rw [hx]; exact ⟨q, Or.inr rfl, by rw [horb_q_eq, hq_eq]; rfl⟩
    apply not_irreducible_of_preserves_line hpP.1 ?_ hΓirr
    intro g hg
    have hgpP : g p ∈ so3Poles H := by
      rcases hpP with ⟨hp1, h, hhH, hh1, hhp⟩
      refine ⟨by rw [g.norm_map, hp1], g * h * g⁻¹, rotSubgroup_normal hg hhH, ?_, ?_⟩
      · intro heq; apply hh1
        calc h = g⁻¹ * (g * h * g⁻¹) * g := by simp [mul_assoc]
          _ = g⁻¹ * 1 * g := by rw [heq]
          _ = 1 := by simp
      · change g (h (g.symm (g p))) = g p
        rw [LinearIsometryEquiv.symm_apply_apply, hhp]
    rw [hP_eq] at hgpP
    exact hgpP
  · -- Case 3: {2, 2, m} (|H| = 2*m, m >= 2) -> reducible
    exfalso
    have hlen3 : reps.length = 3 := by
      have := hperm22m.length_eq; simpa [ns] using this
    rcases List.length_eq_three.mp hlen3 with ⟨a, b, c, rfl⟩
    by_cases hm3 : 3 ≤ m
    · have hex_m : ∃ p ∈ [a, b, c], (pointStab H p).ncard = m := by
        have hm_in : m ∈ ns := hperm22m.symm.subset (by simp)
        rcases List.mem_map.mp hm_in with ⟨p, hp, hst⟩
        exact ⟨p, hp, hst⟩
      rcases hex_m with ⟨p, hp_mem, hst_p⟩
      have hpP := hrepsP p hp_mem
      have horb_p : (orbitSet H p).ncard = 2 := by
        have h : (orbitSet H p).ncard * (pointStab H p).ncard = (H : Set (O 3)).ncard :=
          orbit_stabilizer_ncard hHfin p
        rw [hst_p, hH2m] at h
        nlinarith
      have huniq : ∀ q ∈ so3Poles H, (pointStab H q).ncard = m → q ∈ orbitSet H p := by
        intro q hqP hqst
        rw [hcov] at hqP
        rcases Set.mem_iUnion₂.mp hqP with ⟨r, hr, hqr⟩
        have hr_st : (pointStab H r).ncard = m := by
          rcases hqr with ⟨h, hhH, rfl⟩
          rw [← hqst]
          exact (pointStab_conj_ncard
            (fun k hk => H.mul_mem (H.mul_mem hhH hk) (H.inv_mem hhH))
            (fun k hk => H.mul_mem (H.mul_mem (H.inv_mem hhH) hk) hhH) r).symm
        have hr_eq_p : r = p := by
          have hcnt : ns.count m = 1 := by
            rw [hperm22m.count_eq]
            have hmne2 : (2 == m) = false := beq_false_of_ne (by omega)
            simp [List.count_cons, hmne2]
          by_contra hne
          have hnd : [a, b, c].Nodup := by
            refine hpw.imp ?_
            intro x y hdisj heq; subst heq
            exact Set.disjoint_left.mp hdisj ⟨1, H.one_mem, rfl⟩ ⟨1, H.one_mem, rfl⟩
          have h2le : 2 ≤ ns.count m := by
            have hge : ∀ (L : List (E 3)) (x y : E 3), L.Nodup → x ∈ L → y ∈ L → x ≠ y →
                (pointStab H x).ncard = m → (pointStab H y).ncard = m →
                2 ≤ (L.map (fun t => (pointStab H t).ncard)).count m := by
              intro L
              induction L with
              | nil => intro _ _ _ hx; simp at hx
              | cons z L' ih =>
                intro x y hndL hx hy hxy hxm hym
                rw [List.nodup_cons] at hndL
                simp only [List.mem_cons] at hx hy
                simp only [List.map_cons, List.count_cons]
                rcases hx with rfl | hx'
                · rcases hy with rfl | hy'
                  · exact absurd rfl hxy
                  · have h1 : 1 ≤ (L'.map (fun t => (pointStab H t).ncard)).count m :=
                      List.count_pos_iff.mpr (List.mem_map.mpr ⟨y, hy', hym⟩)
                    simp only [hxm, beq_self_eq_true, ↓reduceIte]
                    omega
                · rcases hy with rfl | hy'
                  · have h1 : 1 ≤ (L'.map (fun t => (pointStab H t).ncard)).count m :=
                      List.count_pos_iff.mpr (List.mem_map.mpr ⟨x, hx', hxm⟩)
                    simp only [hym, beq_self_eq_true, ↓reduceIte]
                    omega
                  · have := ih x y hndL.2 hx' hy' hxy hxm hym
                    omega
            exact hge [a, b, c] p r hnd hp_mem hr (Ne.symm hne) hst_p hr_st
          omega
        subst hr_eq_p
        exact hqr
      have hneg_mem : -p ∈ orbitSet H p := by
        apply huniq (-p)
        · rcases hpP with ⟨hp1, g, hgH, hg1, hgp⟩
          exact ⟨by rw [norm_neg, hp1], g, hgH, hg1, by rw [map_neg, hgp]⟩
        · rw [pointStab_neg]; exact hst_p
      have hneg_ne : p ≠ -p := by
        intro heq
        have h2 : (2 : ℝ) • p = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq
        have hp0 : p = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
        have hp1 : ‖p‖ = 1 := hpP.1
        rw [hp0, norm_zero] at hp1; norm_num at hp1
      have horb_eq : orbitSet H p = {p, -p} := by
        have hsub : {p, -p} ⊆ orbitSet H p := by
          rintro x (rfl | rfl); exact ⟨1, H.one_mem, rfl⟩; exact hneg_mem
        have hfin : (orbitSet H p).Finite := by
          have : orbitSet H p = (fun g : O 3 => g p) '' (H : Set (O 3)) := by ext y; simp [orbitSet]
          rw [this]; exact hHfin.image _
        exact (Set.eq_of_subset_of_ncard_le hsub (by rw [horb_p, Set.ncard_pair hneg_ne]) hfin).symm
      apply not_irreducible_of_preserves_line hpP.1 ?_ hΓirr
      intro g hg
      have hgpP : g p ∈ so3Poles H := by
        rcases hpP with ⟨hp1, h, hhH, hh1, hhp⟩
        refine ⟨by rw [g.norm_map, hp1], g * h * g⁻¹, rotSubgroup_normal hg hhH, ?_, ?_⟩
        · intro heq; apply hh1
          calc h = g⁻¹ * (g * h * g⁻¹) * g := by simp [mul_assoc]
            _ = g⁻¹ * 1 * g := by rw [heq]
            _ = 1 := by simp
        · change g (h (g.symm (g p))) = g p
          rw [LinearIsometryEquiv.symm_apply_apply, hhp]
      have hgp_orb : g p ∈ orbitSet H p := huniq (g p) hgpP (by rw [hconj g hg p, hst_p])
      rw [horb_eq] at hgp_orb
      exact hgp_orb
    · -- m = 2: |H| = 4 (V_4)
      have hm_eq2 : m = 2 := by omega
      subst hm_eq2
      have hH4 : (H : Set (O 3)).ncard = 4 := hH2m
      have hsq1 : ∀ h ∈ H, h * h = 1 := by
        intro h hhH
        by_cases hh1 : h = 1
        · subst hh1; simp
        · obtain ⟨p, hp1, hhp⟩ := exists_fixed_unit_of_det_one h (hHso h hhH)
          have hpP : p ∈ so3Poles H := ⟨hp1, h, hhH, hh1, hhp⟩
          have hpst : (pointStab H p).ncard = 2 := by
            rw [hcov] at hpP
            rcases Set.mem_iUnion₂.mp hpP with ⟨r, hr, ⟨k, hkH, rfl⟩⟩
            rw [pointStab_conj_ncard
              (fun x hx => H.mul_mem (H.mul_mem hkH hx) (H.inv_mem hkH))
              (fun x hx => H.mul_mem (H.mul_mem (H.inv_mem hkH) hx) hkH) r]
            have hmem : (pointStab H r).ncard ∈ [2, 2, 2] :=
              hperm22m.subset (List.mem_map.mpr ⟨r, hr, rfl⟩)
            simp at hmem; exact hmem
          have hSfin : (pointStab H p).Finite := hHfin.subset (fun _ x => x.1)
          have hpair : ({1, h} : Set (O 3)) ⊆ pointStab H p := by
            rintro x (rfl | rfl); exact ⟨H.one_mem, rfl⟩; exact ⟨hhH, hhp⟩
          have hSeq : pointStab H p = {1, h} :=
            (Set.eq_of_subset_of_ncard_le hpair (by rw [hpst, Set.ncard_pair (Ne.symm hh1)]) hSfin).symm
          have hhh_mem : h * h ∈ pointStab H p := ⟨H.mul_mem hhH hhH, by
            change h (h p) = p; rw [hhp, hhp]⟩
          rw [hSeq] at hhh_mem
          rcases hhh_mem with h1 | h2
          · exact h1
          · exact absurd (mul_left_cancel (h2.trans (mul_one h).symm)) hh1
      have hHab : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
        intro x hx y hy
        have hinv : ∀ z ∈ H, z⁻¹ = z := fun z hz =>
          mul_left_cancel (a := z) (by rw [mul_inv_cancel, hsq1 z hz])
        have hxy := hinv (x * y) (H.mul_mem hx hy)
        rw [mul_inv_rev, hinv x hx, hinv y hy] at hxy
        exact hxy.symm
      let Hne : Finset (O 3) := hHfin.toFinset.erase 1
      have hHne_card : Hne.card = 3 := by
        have h1 : (1 : O 3) ∈ hHfin.toFinset := hHfin.mem_toFinset.mpr H.one_mem
        rw [Finset.card_erase_of_mem h1]
        have hHc : (H : Set (O 3)).ncard = hHfin.toFinset.card := by
          rw [← Set.ncard_coe_finset]; simp
        omega
      have hex_comm : ∃ h0 ∈ Hne, ∀ g ∈ Γ, g * h0 * g⁻¹ = h0 := by
        by_cases hall : ∀ g ∈ Γ, detO g = 1
        · obtain ⟨h0, hh0⟩ := Finset.card_pos.mp (by omega : 0 < Hne.card)
          refine ⟨h0, hh0, fun g hg => ?_⟩
          have hh0H : h0 ∈ H := hHfin.mem_toFinset.mp (Finset.mem_of_mem_erase hh0)
          have hgH : g ∈ H := ⟨hg, hall g hg⟩
          rw [hHab g hgH h0 hh0H, mul_assoc, mul_inv_cancel, mul_one]
        · push Not at hall
          rcases hall with ⟨g0, hg0, hd0⟩
          have hd0_neg : detO g0 = -1 := (detO_eq_one_or_neg_one g0).resolve_left hd0
          let conj0 : O 3 → O 3 := fun h => g0 * h * g0⁻¹
          have hconj_mem : ∀ h ∈ Hne, conj0 h ∈ Hne := by
            intro h hh
            have hhH : h ∈ H := hHfin.mem_toFinset.mp (Finset.mem_of_mem_erase hh)
            have hh1 : h ≠ 1 := (Finset.mem_erase.mp hh).1
            rw [Finset.mem_erase, Set.Finite.mem_toFinset]
            refine ⟨?_, rotSubgroup_normal hg0 hhH⟩
            intro heq; apply hh1
            dsimp only [conj0] at heq
            calc h = g0⁻¹ * (g0 * h * g0⁻¹) * g0 := by simp [mul_assoc]
              _ = g0⁻¹ * 1 * g0 := by rw [heq]
              _ = 1 := by simp
          have hconj_inv : ∀ h ∈ Hne, conj0 (conj0 h) = h := by
            intro h hh
            have hhH : h ∈ H := hHfin.mem_toFinset.mp (Finset.mem_of_mem_erase hh)
            have hg02 : g0 * g0 ∈ H := ⟨Γ.mul_mem hg0 hg0, by rw [detO_mul, hd0_neg]; norm_num⟩
            have h1 : conj0 (conj0 h) = (g0 * g0) * h * (g0 * g0)⁻¹ := by
              simp [conj0, mul_assoc, mul_inv_rev]
            rw [h1, hHab _ hg02 h hhH, mul_assoc, mul_inv_cancel, mul_one]
          rcases Finset.card_eq_three.mp hHne_card with ⟨x, y, z, hxy, hxz, hyz, hHne_eq⟩
          have hex_fix : ∃ h0 ∈ Hne, conj0 h0 = h0 := by
            have hx_mem : conj0 x ∈ Hne := hconj_mem x (by rw [hHne_eq]; simp)
            rw [hHne_eq] at hx_mem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
            rcases hx_mem with hxx | hxy' | hxz'
            · exact ⟨x, by rw [hHne_eq]; simp, hxx⟩
            · have hcy : conj0 y = x := by
                have h := hconj_inv x (by rw [hHne_eq]; simp)
                rwa [hxy'] at h
              have hcz_mem : conj0 z ∈ Hne := hconj_mem z (by rw [hHne_eq]; simp)
              rw [hHne_eq] at hcz_mem
              simp only [Finset.mem_insert, Finset.mem_singleton] at hcz_mem
              rcases hcz_mem with hzx | hzy | hzz
              · exfalso
                have h := hconj_inv z (by rw [hHne_eq]; simp)
                rw [hzx, hxy'] at h; exact hyz h
              · exfalso
                have h := hconj_inv z (by rw [hHne_eq]; simp)
                rw [hzy, hcy] at h; exact hxz h
              · exact ⟨z, by rw [hHne_eq]; simp, hzz⟩
            · have hcz : conj0 z = x := by
                have h := hconj_inv x (by rw [hHne_eq]; simp)
                rwa [hxz'] at h
              have hcy_mem : conj0 y ∈ Hne := hconj_mem y (by rw [hHne_eq]; simp)
              rw [hHne_eq] at hcy_mem
              simp only [Finset.mem_insert, Finset.mem_singleton] at hcy_mem
              rcases hcy_mem with hyx | hyy | hyz'
              · exfalso
                have h := hconj_inv y (by rw [hHne_eq]; simp)
                rw [hyx, hxz'] at h; exact hyz h.symm
              · exact ⟨y, by rw [hHne_eq]; simp, hyy⟩
              · exfalso
                have h := hconj_inv y (by rw [hHne_eq]; simp)
                rw [hyz', hcz] at h; exact hxy h
          rcases hex_fix with ⟨h0, hh0, hfix0⟩
          have hh0H : h0 ∈ H := hHfin.mem_toFinset.mp (Finset.mem_of_mem_erase hh0)
          refine ⟨h0, hh0, fun g hg => ?_⟩
          rcases detO_eq_one_or_neg_one g with hd | hd
          · have hgH : g ∈ H := ⟨hg, hd⟩
            rw [hHab g hgH h0 hh0H, mul_assoc, mul_inv_cancel, mul_one]
          · have hg'H : g0⁻¹ * g ∈ H := ⟨Γ.mul_mem (Γ.inv_mem hg0) hg, by
              rw [detO_mul, detO_inv, hd0_neg, hd]; norm_num⟩
            have hgeq : g = g0 * (g0⁻¹ * g) := by simp
            conv_lhs => rw [hgeq]
            rw [mul_inv_rev]
            calc g0 * (g0⁻¹ * g) * h0 * ((g0⁻¹ * g)⁻¹ * g0⁻¹)
                = g0 * ((g0⁻¹ * g) * h0 * (g0⁻¹ * g)⁻¹) * g0⁻¹ := by simp only [mul_assoc]
              _ = g0 * h0 * g0⁻¹ := by
                  rw [hHab _ hg'H h0 hh0H]; simp only [mul_assoc, mul_inv_cancel, mul_one]
              _ = h0 := hfix0
      rcases hex_comm with ⟨h0, hh0, hcomm0⟩
      have hh0H : h0 ∈ H := hHfin.mem_toFinset.mp (Finset.mem_of_mem_erase hh0)
      have hh01 : h0 ≠ 1 := (Finset.mem_erase.mp hh0).1
      obtain ⟨p0, hp0, hfix0⟩ := exists_fixed_unit_of_det_one h0 (hHso h0 hh0H)
      apply not_irreducible_of_preserves_line hp0 ?_ hΓirr
      intro g hg
      have hg_fix : h0 (g p0) = g p0 := by
        have hc := hcomm0 g hg
        have : (g * h0 * g⁻¹) (g p0) = h0 (g p0) := by rw [hc]
        rw [← this]
        change g (h0 (g.symm (g p0))) = g p0
        rw [LinearIsometryEquiv.symm_apply_apply, hfix0]
      exact so3_fixed_unit_unique (hHso h0 hh0H) hh01 hp0 (by rw [g.norm_map, hp0]) hfix0 hg_fix
  · -- Case 4: {2, 3, 3}, |H| = 12
    obtain ⟨p1, p2, p3, hp1, hp2, hp3, hcv, hd12, hd13, hd23, h1, h2, h3⟩ :=
      reorder_three_orbits hrepsP hcov hpw hperm
    exact ⟨p1, p2, p3, hp1, hp2, hp3, hcv, hd12, hd13, hd23, Or.inl ⟨hH12, h1, h2, h3⟩⟩
  · -- Case 5: {2, 3, 4}, |H| = 24
    obtain ⟨p1, p2, p3, hp1, hp2, hp3, hcv, hd12, hd13, hd23, h1, h2, h3⟩ :=
      reorder_three_orbits hrepsP hcov hpw hperm
    exact ⟨p1, p2, p3, hp1, hp2, hp3, hcv, hd12, hd13, hd23, Or.inr (Or.inl ⟨hH24, h1, h2, h3⟩)⟩
  · -- Case 6: {2, 3, 5}, |H| = 60
    obtain ⟨p1, p2, p3, hp1, hp2, hp3, hcv, hd12, hd13, hd23, h1, h2, h3⟩ :=
      reorder_three_orbits hrepsP hcov hpw hperm
    exact ⟨p1, p2, p3, hp1, hp2, hp3, hcv, hd12, hd13, hd23, Or.inr (Or.inr ⟨hH60, h1, h2, h3⟩)⟩

/-! ### Section E: Geometry of Polyhedral Pole Orbits and Recovery of Icosahedron/Dodecahedron -/

lemma ncard_sdiff_of_subset {α : Type*} {s t : Set α} (h : t ⊆ s) (hs : s.Finite) :
    (s \ t).ncard = s.ncard - t.ncard := by
  have hun : s \ t ∪ t = s := Set.sdiff_union_of_subset h
  have hdisj : Disjoint (s \ t) t := disjoint_sdiff_self_left
  have h1 := Set.ncard_union_eq hdisj hs.sdiff (hs.subset h)
  rw [hun] at h1; omega

lemma pow_fix {r : O 3} {p : E 3} (hrp : r p = p) (k : ℕ) : (r ^ k) p = p := by
  induction k with
  | zero => rfl
  | succ m ih => rw [pow_succ']; change r ((r ^ m) p) = p; rw [ih, hrp]

lemma orbitSet_stabilizer_ncard {H : Subgroup (O 3)} (hHfin : (H : Set (O 3)).Finite) (x : E 3) :
    (orbitSet H x).ncard * (pointStab H x).ncard = (H : Set (O 3)).ncard :=
  orbit_stabilizer_ncard hHfin x

/-- Orthogonal transformation mapping an orthonormal frame (p, u, w) to (p', u', w'). -/
noncomputable def frameEquiv {p u w p' u' w' : E 3}
    (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hpu : inner ℝ p u = 0) (hpw : inner ℝ p w = 0) (huw : inner ℝ u w = 0)
    (hp' : ‖p'‖ = 1) (hu' : ‖u'‖ = 1) (hw' : ‖w'‖ = 1)
    (hpu' : inner ℝ p' u' = 0) (hpw' : inner ℝ p' w' = 0) (huw' : inner ℝ u' w' = 0) : O 3 :=
  have hnorm_lin : ∀ (a b c : ℝ) (x y z : E 3),
      ‖x‖ = 1 → ‖y‖ = 1 → ‖z‖ = 1 →
      inner ℝ x y = 0 → inner ℝ x z = 0 → inner ℝ y z = 0 →
      ‖a • x + b • y + c • z‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    intro a b c x y z hx hy hz hxy hxz hyz
    have hyx : inner ℝ y x = 0 := by rw [real_inner_comm]; exact hxy
    have hzx : inner ℝ z x = 0 := by rw [real_inner_comm]; exact hxz
    have hzy : inner ℝ z y = 0 := by rw [real_inner_comm]; exact hyz
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hx, hy, hz, hxy, hxz, hyz, hyx, hzx, hzy]
    ring
  LinearIsometryEquiv.ofBounds
    { toFun := fun v => (inner ℝ p v) • p' + (inner ℝ u v) • u' + (inner ℝ w v) • w'
      invFun := fun v => (inner ℝ p' v) • p + (inner ℝ u' v) • u + (inner ℝ w' v) • w
      map_add' := fun x y => by simp only [inner_add_right, add_smul]; abel
      map_smul' := fun c x => by
        simp only [inner_smul_right, RingHom.id_apply, smul_add, smul_smul]
      left_inv := fun v => by
        have hup' : inner ℝ u' p' = 0 := by rw [real_inner_comm]; exact hpu'
        have hwp' : inner ℝ w' p' = 0 := by rw [real_inner_comm]; exact hpw'
        have hwu' : inner ℝ w' u' = 0 := by rw [real_inner_comm]; exact huw'
        have h1 : inner ℝ p' ((inner ℝ p v) • p' + (inner ℝ u v) • u' + (inner ℝ w v) • w') =
            inner ℝ p v := by
          simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hp',
            hpu', hpw', one_pow]; ring
        have h2 : inner ℝ u' ((inner ℝ p v) • p' + (inner ℝ u v) • u' + (inner ℝ w v) • w') =
            inner ℝ u v := by
          simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu',
            hup', huw', one_pow]; ring
        have h3 : inner ℝ w' ((inner ℝ p v) • p' + (inner ℝ u v) • u' + (inner ℝ w v) • w') =
            inner ℝ w v := by
          simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hw',
            hwp', hwu', one_pow]; ring
        dsimp only
        rw [h1, h2, h3]
        exact (expand_in_frame hp hu hw hpu hpw huw v).symm
      right_inv := fun v => by
        have hup : inner ℝ u p = 0 := by rw [real_inner_comm]; exact hpu
        have hwp : inner ℝ w p = 0 := by rw [real_inner_comm]; exact hpw
        have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
        have h1 : inner ℝ p ((inner ℝ p' v) • p + (inner ℝ u' v) • u + (inner ℝ w' v) • w) =
            inner ℝ p' v := by
          simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hp,
            hpu, hpw, one_pow]; ring
        have h2 : inner ℝ u ((inner ℝ p' v) • p + (inner ℝ u' v) • u + (inner ℝ w' v) • w) =
            inner ℝ u' v := by
          simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu,
            hup, huw, one_pow]; ring
        have h3 : inner ℝ w ((inner ℝ p' v) • p + (inner ℝ u' v) • u + (inner ℝ w' v) • w) =
            inner ℝ w' v := by
          simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hw,
            hwp, hwu, one_pow]; ring
        dsimp only
        rw [h1, h2, h3]
        exact (expand_in_frame hp' hu' hw' hpu' hpw' huw' v).symm }
    (fun v => by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      change ‖(inner ℝ p v) • p' + (inner ℝ u v) • u' + (inner ℝ w v) • w'‖ ^ 2 ≤ ‖v‖ ^ 2
      rw [hnorm_lin _ _ _ p' u' w' hp' hu' hw' hpu' hpw' huw']
      conv_rhs => rw [expand_in_frame hp hu hw hpu hpw huw v]
      rw [hnorm_lin _ _ _ p u w hp hu hw hpu hpw huw])
    (fun v => by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      change ‖(inner ℝ p' v) • p + (inner ℝ u' v) • u + (inner ℝ w' v) • w‖ ^ 2 ≤ ‖v‖ ^ 2
      rw [hnorm_lin _ _ _ p u w hp hu hw hpu hpw huw]
      conv_rhs => rw [expand_in_frame hp' hu' hw' hpu' hpw' huw' v]
      rw [hnorm_lin _ _ _ p' u' w' hp' hu' hw' hpu' hpw' huw'])

lemma frameEquiv_apply {p u w p' u' w' : E 3}
    (hp : ‖p‖ = 1) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hpu : inner ℝ p u = 0) (hpw : inner ℝ p w = 0) (huw : inner ℝ u w = 0)
    (hp' : ‖p'‖ = 1) (hu' : ‖u'‖ = 1) (hw' : ‖w'‖ = 1)
    (hpu' : inner ℝ p' u' = 0) (hpw' : inner ℝ p' w' = 0) (huw' : inner ℝ u' w' = 0)
    (a b c : ℝ) :
    frameEquiv hp hu hw hpu hpw huw hp' hu' hw' hpu' hpw' huw' (a • p + b • u + c • w) =
      a • p' + b • u' + c • w' := by
  have hup : inner ℝ u p = 0 := by rw [real_inner_comm]; exact hpu
  have hwp : inner ℝ w p = 0 := by rw [real_inner_comm]; exact hpw
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  change (inner ℝ p (a • p + b • u + c • w)) • p' +
    (inner ℝ u (a • p + b • u + c • w)) • u' +
    (inner ℝ w (a • p + b • u + c • w)) • w' = a • p' + b • u' + c • w'
  have h1 : inner ℝ p (a • p + b • u + c • w) = a := by
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hp,
      hpu, hpw, one_pow]; ring
  have h2 : inner ℝ u (a • p + b • u + c • w) = b := by
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu,
      hup, huw, one_pow]; ring
  have h3 : inner ℝ w (a • p + b • u + c • w) = c := by
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hw,
      hwp, hwu, one_pow]; ring
  rw [h1, h2, h3]

lemma rot_pow_frame {r : O 3} {p u w : E 3} {θ : ℝ}
    (hrp : r p = p)
    (hru : r u = Real.cos θ • u + Real.sin θ • w)
    (hrw : r w = (-Real.sin θ) • u + Real.cos θ • w) (k : ℕ) :
    (r ^ k) p = p ∧
    (r ^ k) u = Real.cos ((k : ℝ) * θ) • u + Real.sin ((k : ℝ) * θ) • w ∧
    (r ^ k) w = (-Real.sin ((k : ℝ) * θ)) • u + Real.cos ((k : ℝ) * θ) • w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨ihp, ihu, ihw⟩
    rw [pow_succ']
    refine ⟨?_, ?_, ?_⟩
    · change r ((r ^ k) p) = p; rw [ihp, hrp]
    · change r ((r ^ k) u) = _
      rw [ihu, map_add, map_smul, map_smul, hru, hrw]
      have harg : ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ := by push_cast; ring
      rw [harg, Real.cos_add, Real.sin_add]
      module
    · change r ((r ^ k) w) = _
      rw [ihw, map_add, map_smul, map_smul, hru, hrw]
      have harg : ((k + 1 : ℕ) : ℝ) * θ = (k : ℝ) * θ + θ := by push_cast; ring
      rw [harg, Real.cos_add, Real.sin_add]
      module

/-- Build an orthonormal frame (p, u1, w1) aligned with a unit vector q not in {p, -p}. -/
lemma frame_from_two_units {p q : E 3} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hqp : q ≠ p) (hqnp : q ≠ -p) :
    let c := inner ℝ p q
    let ρ := Real.sqrt (1 - c ^ 2)
    0 < ρ ∧ ∃ u w : E 3, ‖u‖ = 1 ∧ ‖w‖ = 1 ∧
      inner ℝ p u = 0 ∧ inner ℝ p w = 0 ∧ inner ℝ u w = 0 ∧
      w = cross3 p u ∧ q = c • p + ρ • u := by
  intro c ρ
  have hqp_c : inner ℝ q p = c := real_inner_comm p q
  have hpq_c : inner ℝ p q = c := rfl
  have hc_lt : c ^ 2 < 1 := by
    have h1 : 0 < ‖q - p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hqp))
    have h2 : 0 < ‖q + p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (by
      intro h; apply hqnp; exact eq_neg_of_add_eq_zero_left h))
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hp, hq, hqp_c, hpq_c] at h1
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hp, hq, hqp_c, hpq_c] at h2
    have hlt1 : c < 1 := by linarith
    have hgt1 : -1 < c := by linarith
    nlinarith
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (by linarith)
  have hρ_sq : ρ ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
  let v := q - c • p
  have hv_sq : ‖v‖ ^ 2 = 1 - c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [v, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hp, hq, hqp_c, hpq_c]
    ring
  have hv_norm : ‖v‖ = ρ := by
    have : ‖v‖ ^ 2 = ρ ^ 2 := by rw [hv_sq, hρ_sq]
    nlinarith [norm_nonneg v]
  let u := ρ⁻¹ • v
  let w := cross3 p u
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ_pos), hv_norm,
      inv_mul_cancel₀ hρ_pos.ne']
  have hpu : inner ℝ p u = 0 := by
    simp only [u, v, inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq, hp]
    change ρ⁻¹ * (c - c * 1 ^ 2) = 0
    ring
  have hpw : inner ℝ p w = 0 := inner_cross3_left p u
  have huw : inner ℝ u w = 0 := inner_cross3_right p u
  have hw : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by rw [norm_sq_cross3, hp, hu, hpu]; norm_num
    nlinarith [norm_nonneg w]
  have hq_eq : q = c • p + ρ • u := by
    simp only [u, v, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul]
    abel
  exact ⟨hρ_pos, u, w, hu, hw, hpu, hpw, huw, rfl, hq_eq⟩

lemma stdBasis3_frame :
    ‖stdBasis (0 : Fin 3)‖ = 1 ∧ ‖stdBasis (1 : Fin 3)‖ = 1 ∧ ‖stdBasis (2 : Fin 3)‖ = 1 ∧
    inner ℝ (stdBasis (0 : Fin 3)) (stdBasis (1 : Fin 3)) = 0 ∧
    inner ℝ (stdBasis (0 : Fin 3)) (stdBasis (2 : Fin 3)) = 0 ∧
    inner ℝ (stdBasis (1 : Fin 3)) (stdBasis (2 : Fin 3)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h : ‖stdBasis (0 : Fin 3)‖ ^ 2 = 1 := by rw [norm_sq_vec3]; simp [stdBasis_apply]
    nlinarith [norm_nonneg (stdBasis (0 : Fin 3))]
  · have h : ‖stdBasis (1 : Fin 3)‖ ^ 2 = 1 := by rw [norm_sq_vec3]; simp [stdBasis_apply]
    nlinarith [norm_nonneg (stdBasis (1 : Fin 3))]
  · have h : ‖stdBasis (2 : Fin 3)‖ ^ 2 = 1 := by rw [norm_sq_vec3]; simp [stdBasis_apply]
    nlinarith [norm_nonneg (stdBasis (2 : Fin 3))]
  · rw [inner_vec3]; simp [stdBasis_apply]
  · rw [inner_vec3]; simp [stdBasis_apply]
  · rw [inner_vec3]; simp [stdBasis_apply]

/-! #### E1: 4-vertex orbit with 3-fold stabilizer => Regular Tetrahedron -/

lemma orbit_tetrahedron_similar {H : Subgroup (O 3)} (hHfin : (H : Set (O 3)).Finite)
    (hHso : ∀ g ∈ H, detO g = 1) {p : E 3} (hp1 : ‖p‖ = 1)
    (horb4 : (orbitSet H p).ncard = 4) (hstab3 : (pointStab H p).ncard = 3) :
    IsSimilar (convexHull ℝ (orbitSet H p)) (regularSimplex 3) := by
  classical
  have horb_fin : (orbitSet H p).Finite := by
    have : orbitSet H p = (fun g : O 3 => g p) '' (H : Set (O 3)) := by ext y; simp [orbitSet]
    rw [this]; exact hHfin.image _
  have hp_mem : p ∈ orbitSet H p := ⟨1, H.one_mem, rfl⟩
  -- First show -p ∉ orbitSet H p (otherwise a 3-cycle acts freely on the remaining 2 points!)
  have hneg_not_mem : -p ∉ orbitSet H p := by
    intro hnp
    have hdiff_card : (orbitSet H p \ {p, -p}).ncard = 2 := by
      have hne : p ≠ -p := by
        intro heq
        have h2 : (2 : ℝ) • p = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq
        have hp0 : p = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
        rw [hp0, norm_zero] at hp1; norm_num at hp1
      have hsub : {p, -p} ⊆ orbitSet H p := by
        rintro x (rfl | rfl); exact hp_mem; exact hnp
      rw [ncard_sdiff_of_subset hsub horb_fin, horb4, Set.ncard_pair hne]
    obtain ⟨q, hq⟩ := (Set.ncard_pos (horb_fin.sdiff)).mp (by omega : 0 < (orbitSet H p \ {p, -p}).ncard)
    have hq_orb : q ∈ orbitSet H p := hq.1
    have hq_norm : ‖q‖ = 1 := by rcases hq_orb with ⟨g, _, rfl⟩; rw [g.norm_map, hp1]
    have hq_ne_p : q ≠ p := fun h => hq.2 (Or.inl h)
    have hq_ne_np : q ≠ -p := fun h => hq.2 (Or.inr h)
    obtain ⟨hρ_pos, u, w, hu, hw, hpu, hpw, huw, hwc, hq_eq⟩ :=
      frame_from_two_units hp1 hq_norm hq_ne_p hq_ne_np
    obtain ⟨r, hr, hru, hrw⟩ := exists_rot_generator hHfin hHso hp1 hu hw hpu hpw huw hwc
    rw [hstab3] at hru hrw
    push_cast at hru hrw
    have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [hcos, hsin] at hru hrw
    have hr_orb : ∀ k : ℕ, (r ^ k) q ∈ orbitSet H p \ {p, -p} := by
      intro k
      have hrkH : r ^ k ∈ H := H.pow_mem hr.1 k
      have hrkp : (r ^ k) p = p := pow_fix hr.2 k
      refine ⟨?_, ?_⟩
      · rcases hq_orb with ⟨g, hgH, rfl⟩
        exact ⟨r ^ k * g, H.mul_mem hrkH hgH, rfl⟩
      · rintro (heq | heq)
        · apply hq_ne_p; apply (r ^ k).injective; rw [heq, hrkp]
        · apply hq_ne_np; apply (r ^ k).injective; rw [heq, map_neg, hrkp]
    -- The 3 points q, r q, r^2 q are pairwise distinct!
    set c := inner ℝ p q
    set ρ := Real.sqrt (1 - c ^ 2)
    have hq1 : r q = c • p + (-(1 / 2) * ρ) • u + (Real.sqrt 3 / 2 * ρ) • w := by
      rw [hq_eq, map_add, map_smul, map_smul, hr.2, hru]; module
    have hq2 : (r ^ 2) q = c • p + (-(1 / 2) * ρ) • u + (-(Real.sqrt 3 / 2) * ρ) • w := by
      rw [pow_two]; change r (r q) = _
      rw [hq1, map_add, map_add, map_smul, map_smul, map_smul, hr.2, hru, hrw]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hc1 : -(1 / 2 : ℝ) * (-(1 / 2)) - Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = -(1 / 2) := by
        nlinarith
      have hc2 : -(1 / 2 : ℝ) * (Real.sqrt 3 / 2) + Real.sqrt 3 / 2 * (-(1 / 2)) = -(Real.sqrt 3 / 2) := by
        ring
      calc c • p + (-(1 / 2 : ℝ) * ρ) • ((-(1 / 2 : ℝ)) • u + (Real.sqrt 3 / 2 : ℝ) • w) +
            (Real.sqrt 3 / 2 * ρ) • ((-(Real.sqrt 3 / 2 : ℝ)) • u + (-(1 / 2 : ℝ)) • w)
          = c • p + ((-(1 / 2 : ℝ) * (-(1 / 2)) - Real.sqrt 3 / 2 * (Real.sqrt 3 / 2)) * ρ) • u +
            ((-(1 / 2 : ℝ) * (Real.sqrt 3 / 2) + Real.sqrt 3 / 2 * (-(1 / 2))) * ρ) • w := by module
        _ = _ := by rw [hc1, hc2]
    have hup : inner ℝ u p = 0 := by rw [real_inner_comm]; exact hpu
    have hwp : inner ℝ w p = 0 := by rw [real_inner_comm]; exact hpw
    have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
    have hd01 : q ≠ r q := by
      intro heq
      have h := congr_arg (inner ℝ u) heq
      rw [hq1, hq_eq] at h
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, hup, huw, one_pow] at h
      linarith
    have hd02 : q ≠ (r ^ 2) q := by
      intro heq
      have h := congr_arg (inner ℝ u) heq
      rw [hq2, hq_eq] at h
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, hup, huw, one_pow] at h
      linarith
    have hd12 : r q ≠ (r ^ 2) q := by
      intro heq
      have h := congr_arg (inner ℝ w) heq
      rw [hq1, hq2] at h
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hw, hwp, hwu, one_pow] at h
      have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      nlinarith
    have hsub3 : ({q, r q, (r ^ 2) q} : Set (E 3)) ⊆ orbitSet H p \ {p, -p} := by
      rintro x (rfl | rfl | rfl)
      · exact hr_orb 0
      · simpa using hr_orb 1
      · exact hr_orb 2
    have h3le := Set.ncard_le_ncard hsub3 (horb_fin.sdiff)
    have hcard3 : ({q, r q, (r ^ 2) q} : Set (E 3)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hd01, hd02]), Set.ncard_pair hd12]
    omega
  -- Pick any q ∈ orbitSet H p \ {p}
  have hdiff1 : (orbitSet H p \ {p}).ncard = 3 := by
    rw [ncard_sdiff_of_subset (Set.singleton_subset_iff.mpr hp_mem) horb_fin, horb4, Set.ncard_singleton]
  obtain ⟨q, hq⟩ := (Set.ncard_pos horb_fin.sdiff).mp (by omega : 0 < (orbitSet H p \ {p}).ncard)
  have hq_orb : q ∈ orbitSet H p := hq.1
  have hq_norm : ‖q‖ = 1 := by rcases hq_orb with ⟨g, _, rfl⟩; rw [g.norm_map, hp1]
  have hq_ne_p : q ≠ p := hq.2
  have hq_ne_np : q ≠ -p := fun h => hneg_not_mem (h ▸ hq_orb)
  obtain ⟨hρ_pos, u, w, hu, hw, hpu, hpw, huw, hwc, hq_eq⟩ :=
    frame_from_two_units hp1 hq_norm hq_ne_p hq_ne_np
  obtain ⟨r, hr, hru, hrw⟩ := exists_rot_generator hHfin hHso hp1 hu hw hpu hpw huw hwc
  rw [hstab3] at hru hrw
  push_cast at hru hrw
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [hcos, hsin] at hru hrw
  set c := inner ℝ p q
  set ρ := Real.sqrt (1 - c ^ 2)
  have hq1 : r q = c • p + (-(1 / 2) * ρ) • u + (Real.sqrt 3 / 2 * ρ) • w := by
    rw [hq_eq, map_add, map_smul, map_smul, hr.2, hru]; module
  have hq2 : (r ^ 2) q = c • p + (-(1 / 2) * ρ) • u + (-(Real.sqrt 3 / 2) * ρ) • w := by
    rw [pow_two]; change r (r q) = _
    rw [hq1, map_add, map_add, map_smul, map_smul, map_smul, hr.2, hru, hrw]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hc1 : -(1 / 2 : ℝ) * (-(1 / 2)) - Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = -(1 / 2) := by
      nlinarith
    have hc2 : -(1 / 2 : ℝ) * (Real.sqrt 3 / 2) + Real.sqrt 3 / 2 * (-(1 / 2)) = -(Real.sqrt 3 / 2) := by
      ring
    calc c • p + (-(1 / 2 : ℝ) * ρ) • ((-(1 / 2 : ℝ)) • u + (Real.sqrt 3 / 2 : ℝ) • w) +
          (Real.sqrt 3 / 2 * ρ) • ((-(Real.sqrt 3 / 2 : ℝ)) • u + (-(1 / 2 : ℝ)) • w)
        = c • p + ((-(1 / 2 : ℝ) * (-(1 / 2)) - Real.sqrt 3 / 2 * (Real.sqrt 3 / 2)) * ρ) • u +
          ((-(1 / 2 : ℝ) * (Real.sqrt 3 / 2) + Real.sqrt 3 / 2 * (-(1 / 2))) * ρ) • w := by module
      _ = _ := by rw [hc1, hc2]
  have hup : inner ℝ u p = 0 := by rw [real_inner_comm]; exact hpu
  have hwp : inner ℝ w p = 0 := by rw [real_inner_comm]; exact hpw
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  have hd01 : q ≠ r q := by
    intro heq; have h := congr_arg (inner ℝ u) heq; rw [hq1, hq_eq] at h
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, hup, huw, one_pow] at h
    linarith
  have hd02 : q ≠ (r ^ 2) q := by
    intro heq; have h := congr_arg (inner ℝ u) heq; rw [hq2, hq_eq] at h
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, hup, huw, one_pow] at h
    linarith
  have hd12 : r q ≠ (r ^ 2) q := by
    intro heq; have h := congr_arg (inner ℝ w) heq; rw [hq1, hq2] at h
    simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hw, hwp, hwu, one_pow] at h
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hp_ne_rq : p ≠ r q := fun h => hq_ne_p (r.injective (by rw [← h, hr.2]))
  have hp_ne_r2q : p ≠ (r ^ 2) q := fun h => hq_ne_p ((r ^ 2).injective (by
    rw [← h, pow_fix hr.2 2]))
  have horb_eq : orbitSet H p = {p, q, r q, (r ^ 2) q} := by
    have hsub : ({p, q, r q, (r ^ 2) q} : Set (E 3)) ⊆ orbitSet H p := by
      rintro x (rfl | rfl | rfl | rfl)
      · exact hp_mem
      · exact hq_orb
      · rcases hq_orb with ⟨g, hgH, rfl⟩; exact ⟨r * g, H.mul_mem hr.1 hgH, rfl⟩
      · rcases hq_orb with ⟨g, hgH, rfl⟩; exact ⟨r ^ 2 * g, H.mul_mem (H.pow_mem hr.1 2) hgH, rfl⟩
    have hcard4 : ({p, q, r q, (r ^ 2) q} : Set (E 3)).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [hq_ne_p.symm, hp_ne_rq, hp_ne_r2q]),
        Set.ncard_insert_of_notMem (by simp [hd01, hd02]), Set.ncard_pair hd12]
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [horb4, hcard4]) horb_fin).symm
  -- The sum of the 4 orbit vectors is H-invariant, hence 0 -> c = -1/3!
  have hc_val : c = -(1 / 3) := by
    let fs : Finset (E 3) := horb_fin.toFinset
    have hfs_eq : fs = {p, q, r q, (r ^ 2) q} := by
      ext x; simp [fs, horb_eq]
    have hsum_eq : ∑ x ∈ fs, x = (1 + 3 * c) • p := by
      rw [hfs_eq]
      rw [Finset.sum_insert (by simp [hq_ne_p.symm, hp_ne_rq, hp_ne_r2q]),
        Finset.sum_insert (by simp [hd01, hd02]),
        Finset.sum_pair hd12]
      rw [hq1, hq2, hq_eq]
      module
    rcases hq_orb with ⟨g, hgH, hgpq⟩
    have hsum_inv : g (∑ x ∈ fs, x) = ∑ x ∈ fs, x := by
      rw [map_sum]
      refine Finset.sum_bij (fun x _ => g x) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx
        rw [Set.Finite.mem_toFinset] at hx ⊢
        rcases hx with ⟨h, hhH, rfl⟩
        exact ⟨g * h, H.mul_mem hgH hhH, rfl⟩
      · intro x1 _ x2 _ heq; exact g.injective heq
      · intro y hy
        rw [Set.Finite.mem_toFinset] at hy
        rcases hy with ⟨h, hhH, rfl⟩
        refine ⟨(g⁻¹ * h) p, ?_, ?_⟩
        · rw [Set.Finite.mem_toFinset]; exact ⟨g⁻¹ * h, H.mul_mem (H.inv_mem hgH) hhH, rfl⟩
        · change g (g.symm (h p)) = h p; exact LinearIsometryEquiv.apply_symm_apply g _
    rw [hsum_eq, map_smul, hgpq] at hsum_inv
    have hdiff0 : (1 + 3 * c) • (q - p) = 0 := by rw [smul_sub, hsum_inv, sub_self]
    have h13 : 1 + 3 * c = 0 := (smul_eq_zero.mp hdiff0).resolve_right (sub_ne_zero.mpr hq_ne_p)
    linarith
  have hρ_val : ρ = 2 * Real.sqrt 2 / 3 := by
    have h1 : ρ ^ 2 = (2 * Real.sqrt 2 / 3) ^ 2 := by
      rw [show ρ ^ 2 = 1 - c ^ 2 from Real.sq_sqrt (by rw [hc_val]; norm_num), hc_val]
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith only [h2]
    have h2pos : 0 < 2 * Real.sqrt 2 / 3 := by positivity
    nlinarith only [h1, hρ_pos, h2pos]
  -- Construct the explicit target orthonormal frame for centered simplexVertices 3!
  let p' : E 3 := vec3 (-(1 / Real.sqrt 3)) (-(1 / Real.sqrt 3)) (-(1 / Real.sqrt 3))
  let u' : E 3 := vec3 (2 / Real.sqrt 6) (-(1 / Real.sqrt 6)) (-(1 / Real.sqrt 6))
  let w' : E 3 := vec3 0 (-(1 / Real.sqrt 2)) (1 / Real.sqrt 2)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs6ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs23 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hp' : ‖p'‖ = 1 := by
    have hsq : ‖p'‖ ^ 2 = 1 := by
      rw [norm_sq_vec3]; simp only [p', vec3, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hs3ne]; linarith only [hs3]
    nlinarith only [hsq, norm_nonneg p']
  have hu' : ‖u'‖ = 1 := by
    have hsq : ‖u'‖ ^ 2 = 1 := by
      rw [norm_sq_vec3]; simp only [u', vec3, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hs6ne]; linarith only [hs6]
    nlinarith only [hsq, norm_nonneg u']
  have hw' : ‖w'‖ = 1 := by
    have hsq : ‖w'‖ ^ 2 = 1 := by
      rw [norm_sq_vec3]; simp only [w', vec3, WithLp.ofLp_toLp, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hs2ne]; linarith only [hs2]
    nlinarith only [hsq, norm_nonneg w']
  have hpu' : inner ℝ p' u' = 0 := by
    rw [inner_vec3]; simp only [p', u', vec3, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have hpw' : inner ℝ p' w' = 0 := by
    rw [inner_vec3]; simp only [p', w', vec3, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have huw' : inner ℝ u' w' = 0 := by
    rw [inner_vec3]; simp only [u', w', vec3, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  let U : O 3 := frameEquiv hp1 hu hw hpu hpw huw hp' hu' hw' hpu' hpw' huw'
  let scale : ℝ := Real.sqrt 3 / 2
  have hscale_pos : 0 < scale := by positivity
  let shift : E 3 := vec3 (1 / 6) (1 / 6) (1 / 6)
  have hsim_verts : simplexVertices 3 =
      (fun x => scale • U x + shift) '' orbitSet H p := by
    have hUp : scale • U p + shift = WithLp.toLp 2 (fun _ : Fin 3 => (1 - Real.sqrt ((3 : ℝ) + 1)) / (3 : ℝ)) := by
      have h1 : U p = p' := by
        have := frameEquiv_apply hp1 hu hw hpu hpw huw hp' hu' hw' hpu' hpw' huw' 1 0 0
        simpa [U] using this
      rw [h1]
      have hs4 : Real.sqrt ((3 : ℝ) + 1) = 2 := by
        have : (3 : ℝ) + 1 = 2 ^ 2 := by norm_num
        rw [this, Real.sqrt_sq (by norm_num)]
      ext i; fin_cases i <;>
        (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p', shift, vec3, scale,
          hs4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val];
         field_simp [hs3ne]; ring)
    have hUq : scale • U q + shift = stdBasis 0 := by
      have h1 : U q = c • p' + ρ • u' := by
        have := frameEquiv_apply hp1 hu hw hpu hpw huw hp' hu' hw' hpu' hpw' huw' c ρ 0
        simpa [U, hq_eq] using this
      rw [h1, hc_val, hρ_val]
      ext i; fin_cases i <;>
        (simp [p', u', shift, vec3, scale, stdBasis_apply];
         rw [← hs23]; field_simp [hs2ne, hs3ne]; ring)
    have hUrq : scale • U (r q) + shift = stdBasis 2 := by
      have h1 : U (r q) = c • p' + (-(1 / 2) * ρ) • u' + (Real.sqrt 3 / 2 * ρ) • w' := by
        have := frameEquiv_apply hp1 hu hw hpu hpw huw hp' hu' hw' hpu' hpw' huw'
          c (-(1 / 2) * ρ) (Real.sqrt 3 / 2 * ρ)
        simpa [U, hq1] using this
      rw [h1, hc_val, hρ_val]
      ext i; fin_cases i
      · simp [p', u', w', shift, vec3, scale, stdBasis_apply]
        rw [← hs23]; field_simp [hs2ne, hs3ne]; ring
      · simp [p', u', w', shift, vec3, scale, stdBasis_apply]
        rw [← hs23]; field_simp [hs2ne, hs3ne]; ring_nf; rw [hs3]; norm_num
      · simp [p', u', w', shift, vec3, scale, stdBasis_apply]
        rw [← hs23]; field_simp [hs2ne, hs3ne]; ring_nf; rw [hs3]; norm_num
    have hUr2q : scale • U ((r ^ 2) q) + shift = stdBasis 1 := by
      have h1 : U ((r ^ 2) q) = c • p' + (-(1 / 2) * ρ) • u' + (-(Real.sqrt 3 / 2) * ρ) • w' := by
        have := frameEquiv_apply hp1 hu hw hpu hpw huw hp' hu' hw' hpu' hpw' huw'
          c (-(1 / 2) * ρ) (-(Real.sqrt 3 / 2) * ρ)
        simpa [U, hq2] using this
      rw [h1, hc_val, hρ_val]
      ext i; fin_cases i
      · simp [p', u', w', shift, vec3, scale, stdBasis_apply]
        rw [← hs23]; field_simp [hs2ne, hs3ne]; ring
      · simp [p', u', w', shift, vec3, scale, stdBasis_apply]
        rw [← hs23]; field_simp [hs2ne, hs3ne]; ring_nf; rw [hs3]; norm_num
      · simp [p', u', w', shift, vec3, scale, stdBasis_apply]
        rw [← hs23]; field_simp [hs2ne, hs3ne]; ring_nf; rw [hs3]; norm_num
    ext v
    rw [horb_eq]
    simp only [simplexVertices, Set.mem_union, Set.mem_range, Set.mem_singleton_iff,
      Set.mem_image, Set.mem_insert_iff]
    constructor
    · rintro (⟨i, rfl⟩ | rfl)
      · fin_cases i
        · exact ⟨q, Or.inr (Or.inl rfl), hUq⟩
        · exact ⟨(r ^ 2) q, Or.inr (Or.inr (Or.inr rfl)), hUr2q⟩
        · exact ⟨r q, Or.inr (Or.inr (Or.inl rfl)), hUrq⟩
      · exact ⟨p, Or.inl rfl, hUp⟩
    · rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩
      · right; exact hUp
      · left; exact ⟨0, hUq.symm⟩
      · left; exact ⟨2, hUrq.symm⟩
      · left; exact ⟨1, hUr2q.symm⟩
  exact isSimilar_of_vertices hscale_pos U shift hsim_verts

/-! #### E2: 6-vertex orbit with 4-fold stabilizer => Regular Octahedron -/

lemma orbit_octahedron_of_four_similar {H : Subgroup (O 3)} (hHfin : (H : Set (O 3)).Finite)
    (hHso : ∀ g ∈ H, detO g = 1) {p : E 3} (hp1 : ‖p‖ = 1)
    (horb6 : (orbitSet H p).ncard = 6) (hstab4 : (pointStab H p).ncard = 4)
    (hneg_closed : ∀ q ∈ orbitSet H p, -q ∈ orbitSet H p) :
    IsSimilar (convexHull ℝ (orbitSet H p)) (crossPolytope 3) := by
  classical
  have horb_fin : (orbitSet H p).Finite := by
    have : orbitSet H p = (fun g : O 3 => g p) '' (H : Set (O 3)) := by ext y; simp [orbitSet]
    rw [this]; exact hHfin.image _
  have hp_mem : p ∈ orbitSet H p := ⟨1, H.one_mem, rfl⟩
  have hnp_mem : -p ∈ orbitSet H p := hneg_closed p hp_mem
  have hp_ne_np : p ≠ -p := by
    intro heq
    have h2 : (2 : ℝ) • p = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq
    have hp0 : p = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hp0, norm_zero] at hp1; norm_num at hp1
  have hdiff_card : (orbitSet H p \ {p, -p}).ncard = 4 := by
    have hsub : {p, -p} ⊆ orbitSet H p := by rintro x (rfl | rfl); exact hp_mem; exact hnp_mem
    rw [ncard_sdiff_of_subset hsub horb_fin, horb6, Set.ncard_pair hp_ne_np]
  obtain ⟨q, hq⟩ := (Set.ncard_pos horb_fin.sdiff).mp (by omega : 0 < (orbitSet H p \ {p, -p}).ncard)
  have hq_orb : q ∈ orbitSet H p := hq.1
  have hq_norm : ‖q‖ = 1 := by rcases hq_orb with ⟨g, _, rfl⟩; rw [g.norm_map, hp1]
  have hq_ne_p : q ≠ p := fun h => hq.2 (Or.inl h)
  have hq_ne_np : q ≠ -p := fun h => hq.2 (Or.inr h)
  obtain ⟨hρ_pos, u, w, hu, hw, hpu, hpw, huw, hwc, hq_eq⟩ :=
    frame_from_two_units hp1 hq_norm hq_ne_p hq_ne_np
  obtain ⟨r, hr, hru, hrw⟩ := exists_rot_generator hHfin hHso hp1 hu hw hpu hpw huw hwc
  rw [hstab4] at hru hrw
  push_cast at hru hrw
  have hcos : Real.cos (2 * Real.pi / 4) = 0 := by
    have : 2 * Real.pi / 4 = Real.pi / 2 := by ring
    rw [this, Real.cos_pi_div_two]
  have hsin : Real.sin (2 * Real.pi / 4) = 1 := by
    have : 2 * Real.pi / 4 = Real.pi / 2 := by ring
    rw [this, Real.sin_pi_div_two]
  rw [hcos, hsin] at hru hrw
  simp only [zero_smul, one_smul, zero_add, add_zero, neg_smul] at hru hrw
  set c := inner ℝ p q
  set ρ := Real.sqrt (1 - c ^ 2)
  have hq1 : r q = c • p + ρ • w := by
    rw [hq_eq, map_add, map_smul, map_smul, hr.2, hru]
  have hq2 : (r ^ 2) q = c • p + (-ρ) • u := by
    rw [pow_two]; change r (r q) = _
    rw [hq1, map_add, map_smul, map_smul, hr.2, hrw]; module
  have hq3 : (r ^ 3) q = c • p + (-ρ) • w := by
    rw [pow_succ']; change r ((r ^ 2) q) = _
    rw [hq2, map_add, map_smul, map_smul, hr.2, hru]
  have hup : inner ℝ u p = 0 := by rw [real_inner_comm]; exact hpu
  have hwp : inner ℝ w p = 0 := by rw [real_inner_comm]; exact hpw
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  have hdiff_eq : orbitSet H p \ {p, -p} = {q, r q, (r ^ 2) q, (r ^ 3) q} := by
    have hmem : ∀ k : ℕ, (r ^ k) q ∈ orbitSet H p \ {p, -p} := by
      intro k
      have hrkH : r ^ k ∈ H := H.pow_mem hr.1 k
      have hrkp : (r ^ k) p = p := pow_fix hr.2 k
      refine ⟨?_, ?_⟩
      · rcases hq_orb with ⟨g, hgH, rfl⟩; exact ⟨r ^ k * g, H.mul_mem hrkH hgH, rfl⟩
      · rintro (heq | heq)
        · apply hq_ne_p; apply (r ^ k).injective; rw [heq, hrkp]
        · apply hq_ne_np; apply (r ^ k).injective; rw [heq, map_neg, hrkp]
    have hsub : ({q, r q, (r ^ 2) q, (r ^ 3) q} : Set (E 3)) ⊆ orbitSet H p \ {p, -p} := by
      rintro x (rfl | rfl | rfl | rfl)
      · exact hmem 0
      · simpa using hmem 1
      · exact hmem 2
      · exact hmem 3
    have hd01 : q ≠ r q := by
      intro h; have := congr_arg (inner ℝ u) h; rw [hq1, hq_eq] at this
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, hup, huw, one_pow] at this
      linarith
    have hd02 : q ≠ (r ^ 2) q := by
      intro h; have := congr_arg (inner ℝ u) h; rw [hq2, hq_eq] at this
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, hup, one_pow] at this
      linarith
    have hd03 : q ≠ (r ^ 3) q := by
      intro h; have := congr_arg (inner ℝ u) h; rw [hq3, hq_eq] at this
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, hup, huw, one_pow] at this
      linarith
    have hd12 : r q ≠ (r ^ 2) q := by
      intro h; have := congr_arg (inner ℝ w) h; rw [hq1, hq2] at this
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hw, hwp, hwu, one_pow] at this
      linarith
    have hd13 : r q ≠ (r ^ 3) q := by
      intro h; have := congr_arg (inner ℝ w) h; rw [hq1, hq3] at this
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hw, hwp, one_pow] at this
      linarith
    have hd23 : (r ^ 2) q ≠ (r ^ 3) q := by
      intro h; have := congr_arg (inner ℝ w) h; rw [hq2, hq3] at this
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hw, hwp, hwu, one_pow] at this
      linarith
    have hcard4 : ({q, r q, (r ^ 2) q, (r ^ 3) q} : Set (E 3)).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [hd01, hd02, hd03]),
        Set.ncard_insert_of_notMem (by simp [hd12, hd13]), Set.ncard_pair hd23]
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hdiff_card, hcard4]) horb_fin.sdiff).symm
  -- Since -q ∈ orbitSet H p \ {p, -p}, its inner product with p equals c -> -c = c -> c = 0!
  have hc0 : c = 0 := by
    have hnq_diff : -q ∈ orbitSet H p \ {p, -p} :=
      ⟨hneg_closed q hq_orb, by rintro (h | h); exact hq_ne_np (neg_eq_iff_eq_neg.mp h); exact hq_ne_p (neg_inj.mp h)⟩
    rw [hdiff_eq] at hnq_diff
    have hin : inner ℝ p (-q) = -c := by rw [inner_neg_right]
    have h4 : ∀ x ∈ ({q, r q, (r ^ 2) q, (r ^ 3) q} : Set (E 3)), inner ℝ p x = c := by
      rintro x (rfl | rfl | rfl | rfl)
      · rfl
      · rw [hq1, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hp1, hpw]; ring
      · rw [hq2, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hp1, hpu]; ring
      · rw [hq3, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hp1, hpw]; ring
    have := h4 (-q) hnq_diff
    linarith
  have hρ1 : ρ = 1 := by
    have : ρ = Real.sqrt (1 - c ^ 2) := rfl
    rw [this, hc0]; norm_num
  have horb_eq : orbitSet H p = {p, -p, u, -u, w, -w} := by
    have hq_u : q = u := by rw [hq_eq, hc0, hρ1]; simp
    have hq1_w : r q = w := by rw [hq1, hc0, hρ1]; simp
    have hq2_nu : (r ^ 2) q = -u := by rw [hq2, hc0, hρ1]; simp
    have hq3_nw : (r ^ 3) q = -w := by rw [hq3, hc0, hρ1]; simp
    ext x
    by_cases hxp : x = p ∨ x = -p
    · rcases hxp with rfl | rfl <;> simp [hp_mem, hnp_mem]
    · have hiff : x ∈ orbitSet H p ↔ x ∈ orbitSet H p \ {p, -p} := by simp [hxp]
      rw [hiff, hdiff_eq, hq1_w, hq2_nu, hq3_nw, hq_u]
      simp
      tauto
  rcases stdBasis3_frame with ⟨he0, he1, he2, h01, h02, h12⟩
  let U : O 3 := frameEquiv hp1 hu hw hpu hpw huw he0 he1 he2 h01 h02 h12
  have hUp : U p = stdBasis 0 := by
    simpa [U] using frameEquiv_apply hp1 hu hw hpu hpw huw he0 he1 he2 h01 h02 h12 1 0 0
  have hUu : U u = stdBasis 1 := by
    simpa [U] using frameEquiv_apply hp1 hu hw hpu hpw huw he0 he1 he2 h01 h02 h12 0 1 0
  have hUw : U w = stdBasis 2 := by
    simpa [U] using frameEquiv_apply hp1 hu hw hpu hpw huw he0 he1 he2 h01 h02 h12 0 0 1
  have hverts : crossPolytopeVertices 3 =
      (fun x => (1 : ℝ) • U x + 0) '' orbitSet H p := by
    rw [horb_eq]
    ext v
    simp only [crossPolytopeVertices, Set.mem_image, one_smul, add_zero, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · fin_cases i
        · exact ⟨p, Or.inl rfl, hUp⟩
        · exact ⟨u, Or.inr (Or.inr (Or.inl rfl)), hUu⟩
        · exact ⟨w, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hUw⟩
      · fin_cases i
        · exact ⟨-p, Or.inr (Or.inl rfl), by dsimp only; rw [map_neg, hUp]; rfl⟩
        · exact ⟨-u, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by dsimp only; rw [map_neg, hUu]; rfl⟩
        · exact ⟨-w, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by dsimp only; rw [map_neg, hUw]; rfl⟩
    · rintro ⟨x, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
      · exact ⟨0, Or.inl hUp⟩
      · exact ⟨0, Or.inr (by rw [map_neg, hUp])⟩
      · exact ⟨1, Or.inl hUu⟩
      · exact ⟨1, Or.inr (by rw [map_neg, hUu])⟩
      · exact ⟨2, Or.inl hUw⟩
      · exact ⟨2, Or.inr (by rw [map_neg, hUw])⟩
  exact isSimilar_of_vertices one_pos U 0 hverts

/-! #### E3: 6-vertex orbit of 2-fold poles in T (|H|=12) => Regular Octahedron -/

lemma orbit_octahedron_of_two_in_T_similar {H : Subgroup (O 3)} (hHfin : (H : Set (O 3)).Finite)
    (hHso : ∀ g ∈ H, detO g = 1) (hH12 : (H : Set (O 3)).ncard = 12)
    {p1 : E 3} (hp1 : ‖p1‖ = 1)
    (horb6 : (orbitSet H p1).ncard = 6) (hstab2 : (pointStab H p1).ncard = 2)
    (hneg_closed : ∀ q ∈ orbitSet H p1, -q ∈ orbitSet H p1)
    (horder2_pole : ∀ g ∈ H, g ≠ 1 → g * g = 1 → ∃ q ∈ orbitSet H p1, g q = q) :
    IsSimilar (convexHull ℝ (orbitSet H p1)) (crossPolytope 3) := by
  classical
  have horb_fin : (orbitSet H p1).Finite := by
    have : orbitSet H p1 = (fun g : O 3 => g p1) '' (H : Set (O 3)) := by ext y; simp [orbitSet]
    rw [this]; exact hHfin.image _
  -- Every q ∈ orbitSet H p1 has a unique non-identity stabilizer h_q ∈ H (of order 2)!
  have hex_inv : ∀ q ∈ orbitSet H p1, ∃! h : O 3, h ∈ H ∧ h ≠ 1 ∧ h q = q := by
    intro q hq
    rcases hq with ⟨g, hgH, rfl⟩
    have hqst : (pointStab H (g p1)).ncard = 2 := by
      rw [pointStab_conj_ncard
        (fun x hx => H.mul_mem (H.mul_mem hgH hx) (H.inv_mem hgH))
        (fun x hx => H.mul_mem (H.mul_mem (H.inv_mem hgH) hx) hgH) p1, hstab2]
    have hSfin : (pointStab H (g p1)).Finite := hHfin.subset (fun _ x => x.1)
    have hdiff : (pointStab H (g p1) \ {1}).ncard = 1 := by
      rw [ncard_sdiff_of_subset (Set.singleton_subset_iff.mpr
        (show (1 : O 3) ∈ pointStab H (g p1) from ⟨H.one_mem, rfl⟩)) hSfin,
        hqst, Set.ncard_singleton]
    rcases Set.ncard_eq_one.mp hdiff with ⟨h, hh_eq⟩
    have hh_mem : h ∈ pointStab H (g p1) \ {1} := by rw [hh_eq]; rfl
    refine ⟨h, ⟨hh_mem.1.1, hh_mem.2, hh_mem.1.2⟩, ?_⟩
    intro h' ⟨hh'H, hh'1, hh'q⟩
    have : h' ∈ ({h} : Set (O 3)) := hh_eq ▸ ⟨⟨hh'H, hh'q⟩, hh'1⟩
    exact this
  let K : Set (O 3) := {h : O 3 | h ∈ H ∧ h ≠ 1 ∧ h * h = 1}
  have hKfin : K.Finite := hHfin.subset (fun _ h => h.1)
  -- For any h ∈ H with h ≠ 1 and h q = q for q ∈ orbitSet H p1, h * h = 1!
  have hstab_sq : ∀ q ∈ orbitSet H p1, ∀ h ∈ H, h ≠ 1 → h q = q → h * h = 1 := by
    intro q hq h hhH hh1 hhq
    obtain ⟨h0, hh0, huniq⟩ := hex_inv q hq
    have hheq : h = h0 := huniq h ⟨hhH, hh1, hhq⟩
    by_contra hne
    have hh2_eq : h * h = h0 := huniq (h * h) ⟨H.mul_mem hhH hhH, hne, by
      change h (h q) = q; rw [hhq, hhq]⟩
    rw [← hheq] at hh2_eq
    exact hh1 (mul_left_cancel (hh2_eq.trans (mul_one h).symm))
  -- K.ncard = 3 (each h ∈ K fixes exactly 2 points {q, -q} in orbitSet H p1, and orbitSet has size 6)
  have hK_card : K.ncard = 3 := by
    have hbi : horb_fin.toFinset.card =
        ∑ h ∈ hKfin.toFinset, (horb_fin.toFinset.filter (fun q => h q = q)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext q
        simp only [Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset]
        constructor
        · intro hq
          obtain ⟨h, ⟨hhH, hh1, hhq⟩, _⟩ := hex_inv q hq
          exact ⟨h, ⟨hhH, hh1, hstab_sq q hq h hhH hh1 hhq⟩, hq, hhq⟩
        · rintro ⟨_, _, hq, _⟩; exact hq
      · intro h1 hh1 h2 hh2 hne
        simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter, Set.Finite.mem_toFinset]
        intro q ⟨hq, h1q⟩ ⟨_, h2q⟩
        obtain ⟨_, _, huniq⟩ := hex_inv q hq
        have hh1K := hKfin.mem_toFinset.mp hh1
        have hh2K := hKfin.mem_toFinset.mp hh2
        exact hne ((huniq h1 ⟨hh1K.1, hh1K.2.1, h1q⟩).trans (huniq h2 ⟨hh2K.1, hh2K.2.1, h2q⟩).symm)
    have hfiber : ∀ h ∈ hKfin.toFinset, (horb_fin.toFinset.filter (fun q => h q = q)).card = 2 := by
      intro h hh
      have hhK := hKfin.mem_toFinset.mp hh
      obtain ⟨q0, hq0_orb, hhq0⟩ := horder2_pole h hhK.1 hhK.2.1 hhK.2.2
      have hq0_norm : ‖q0‖ = 1 := by rcases hq0_orb with ⟨g, _, rfl⟩; rw [g.norm_map, hp1]
      have hne_neg : q0 ≠ -q0 := by
        intro heq
        have h2 : (2 : ℝ) • q0 = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq
        have hq00 : q0 = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
        rw [hq00, norm_zero] at hq0_norm; norm_num at hq0_norm
      have hset : horb_fin.toFinset.filter (fun q => h q = q) = {q0, -q0} := by
        ext q
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hq_orb, hhq⟩
          have hq_norm : ‖q‖ = 1 := by rcases hq_orb with ⟨g, _, rfl⟩; rw [g.norm_map, hp1]
          exact so3_fixed_unit_unique (hHso h hhK.1) hhK.2.1 hq0_norm hq_norm hhq0 hhq
        · rintro (rfl | rfl)
          · exact ⟨hq0_orb, hhq0⟩
          · exact ⟨hneg_closed q0 hq0_orb, by rw [map_neg, hhq0]⟩
      rw [hset, Finset.card_pair hne_neg]
    have h1 : horb_fin.toFinset.card = 6 := by rw [← Set.ncard_coe_finset]; simpa using horb6
    have h2 : hKfin.toFinset.card = K.ncard := by rw [← Set.ncard_coe_finset]; simp
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, h1, h2] at hbi
    omega
  -- Helper: any rotation g ∈ SO(3) mapping a unit vector v to -v has g * g = 1!
  have hrot_neg_sq : ∀ g : O 3, detO g = 1 → ∀ v : E 3, ‖v‖ = 1 → g v = -v → g * g = 1 := by
    intro g hdet v hv hgv
    obtain ⟨p0, hp0, hgp0⟩ := exists_fixed_unit_of_det_one g hdet
    have hpv : inner ℝ p0 v = 0 := by
      have h := g.inner_map_map p0 v
      rw [hgp0, hgv, inner_neg_right] at h; linarith
    let w0 := cross3 p0 v
    have hpw0 : inner ℝ p0 w0 = 0 := inner_cross3_left p0 v
    have hvw0 : inner ℝ v w0 = 0 := inner_cross3_right p0 v
    have hw0 : ‖w0‖ = 1 := by
      have hsq : ‖w0‖ ^ 2 = 1 := by rw [norm_sq_cross3, hp0, hv, hpv]; norm_num
      nlinarith [norm_nonneg w0]
    rcases so3_frame_action hdet hp0 hv hw0 hpv hpw0 hvw0 rfl hgp0 with ⟨_, hgu, hgw⟩
    have hc : inner ℝ v (g v) = -1 := by
      rw [hgv, inner_neg_right, real_inner_self_eq_norm_sq, hv, one_pow]
    have hs : inner ℝ w0 (g v) = 0 := by
      rw [hgv, inner_neg_right, real_inner_comm, hvw0, neg_zero]
    rw [hc, hs] at hgu hgw
    ext x i
    have hx := expand_in_frame hp0 hv hw0 hpv hpw0 hvw0 x
    have hgg : (g * g) x = x := by
      change g (g x) = x
      conv_lhs => rw [hx]
      simp only [map_add, map_smul, hgp0, hgu, hgw, zero_smul, add_zero, neg_zero, zero_add,
        neg_one_smul, map_neg, neg_neg]
      exact hx.symm
    exact congr_fun (congr_arg WithLp.ofLp hgg) i
  -- Now show every two distinct elements of K commute (hence their axes are orthogonal)!
  have hK_comm : ∀ h1 ∈ K, ∀ h2 ∈ K, h1 * h2 = h2 * h1 := by
    intro h1 hh1
    obtain ⟨q1, hq1_orb, hh1q1⟩ := horder2_pole h1 hh1.1 hh1.2.1 hh1.2.2
    have hq1_norm : ‖q1‖ = 1 := by rcases hq1_orb with ⟨g, _, rfl⟩; rw [g.norm_map, hp1]
    let C : Set (O 3) := {g : O 3 | g ∈ H ∧ g * h1 * g⁻¹ = h1}
    let Cl : Set (O 3) := {k : O 3 | ∃ g ∈ H, g * h1 * g⁻¹ = k}
    have hCfin : C.Finite := hHfin.subset (fun _ hg => hg.1)
    have hCl_sub : Cl ⊆ K := by
      rintro k ⟨g, hgH, rfl⟩
      refine ⟨H.mul_mem (H.mul_mem hgH hh1.1) (H.inv_mem hgH), ?_, ?_⟩
      · intro heq; apply hh1.2.1
        calc h1 = g⁻¹ * (g * h1 * g⁻¹) * g := by simp [mul_assoc]
          _ = g⁻¹ * 1 * g := by rw [heq]
          _ = 1 := by simp
      · calc g * h1 * g⁻¹ * (g * h1 * g⁻¹) = g * (h1 * h1) * g⁻¹ := by simp [mul_assoc]
          _ = 1 := by rw [hh1.2.2, mul_one, mul_inv_cancel]
    have hCl_fin : Cl.Finite := hKfin.subset hCl_sub
    -- Orbit-stabilizer for conjugation of h1 in H: Cl.ncard * C.ncard = 12
    have hconj_os : Cl.ncard * C.ncard = 12 := by
      have hbi : hHfin.toFinset.card =
          ∑ k ∈ hCl_fin.toFinset, (hHfin.toFinset.filter (fun g => g * h1 * g⁻¹ = k)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext g
          simp only [Finset.mem_biUnion, Finset.mem_filter, Set.Finite.mem_toFinset]
          exact ⟨fun hg => ⟨g * h1 * g⁻¹, ⟨g, hg, rfl⟩, hg, rfl⟩, fun ⟨_, _, hg, _⟩ => hg⟩
        · intro k1 _ k2 _ hne
          simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
          intro g hg1 hg2; exact hne (hg1.2.symm.trans hg2.2)
      have hfib : ∀ k ∈ hCl_fin.toFinset,
          (hHfin.toFinset.filter (fun g => g * h1 * g⁻¹ = k)).card = hCfin.toFinset.card := by
        intro k hk
        rcases hCl_fin.mem_toFinset.mp hk with ⟨g0, hg0H, rfl⟩
        refine Finset.card_bij (fun g _ => g0⁻¹ * g) ?_ ?_ ?_
        · intro g hg
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hg
          rw [Set.Finite.mem_toFinset]
          refine ⟨H.mul_mem (H.inv_mem hg0H) hg.1, ?_⟩
          calc (g0⁻¹ * g) * h1 * (g0⁻¹ * g)⁻¹
              = g0⁻¹ * (g * h1 * g⁻¹) * g0 := by simp [mul_assoc, mul_inv_rev]
            _ = g0⁻¹ * (g0 * h1 * g0⁻¹) * g0 := by rw [hg.2]
            _ = h1 := by simp [mul_assoc]
        · intro _ _ _ _ heq; exact mul_left_cancel heq
        · intro c hc
          rw [Set.Finite.mem_toFinset] at hc
          refine ⟨g0 * c, ?_, by simp⟩
          simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
          refine ⟨H.mul_mem hg0H hc.1, ?_⟩
          calc (g0 * c) * h1 * (g0 * c)⁻¹ = g0 * (c * h1 * c⁻¹) * g0⁻¹ := by simp [mul_assoc, mul_inv_rev]
            _ = g0 * h1 * g0⁻¹ := by rw [hc.2]
      rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hbi
      have h1' : hHfin.toFinset.card = 12 := by rw [← Set.ncard_coe_finset]; simpa using hH12
      have h2' : hCl_fin.toFinset.card = Cl.ncard := by rw [← Set.ncard_coe_finset]; simp
      have h3' : hCfin.toFinset.card = C.ncard := by rw [← Set.ncard_coe_finset]; simp
      rw [h1', h2', h3'] at hbi
      exact hbi.symm
    have hCl_le3 : Cl.ncard ≤ 3 := by
      calc Cl.ncard ≤ K.ncard := Set.ncard_le_ncard hCl_sub hKfin
        _ = 3 := hK_card
    have hC_ge4 : 4 ≤ C.ncard := by nlinarith
    -- Every element of C lies in insert 1 K (which has size 4)!
    have hC_sub : C ⊆ insert 1 K := by
      intro g ⟨hgH, hgc⟩
      by_cases hg1 : g = 1
      · exact Or.inl hg1
      · right
        refine ⟨hgH, hg1, ?_⟩
        have hfix : h1 (g q1) = g q1 := by
          have : (g * h1 * g⁻¹) (g q1) = h1 (g q1) := by rw [hgc]
          rw [← this]
          change g (h1 (g.symm (g q1))) = g q1
          rw [LinearIsometryEquiv.symm_apply_apply, hh1q1]
        rcases so3_fixed_unit_unique (hHso h1 hh1.1) hh1.2.1 hq1_norm (by rw [g.norm_map, hq1_norm])
            hh1q1 hfix with hpos | hneg
        · exact hstab_sq q1 hq1_orb g hgH hg1 hpos
        · exact hrot_neg_sq g (hHso g hgH) q1 hq1_norm hneg
    have h1K_card : (insert (1 : O 3) K).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (fun h => h.2.1 rfl) hKfin, hK_card]
    have hC_eq : C = insert 1 K :=
      Set.eq_of_subset_of_ncard_le hC_sub (by rw [h1K_card]; exact hC_ge4) (hKfin.insert 1)
    intro h2 hh2
    have hh2C : h2 ∈ C := hC_eq.symm ▸ Or.inr hh2
    have hcomm := hh2C.2
    calc h1 * h2 = h2 * h1 * h2⁻¹ * h2 := by rw [hcomm]
      _ = h2 * h1 := by simp [mul_assoc]
  -- Extract the 3 mutually orthogonal unit axes!
  have h1K_fin : hKfin.toFinset.card = 3 := by rw [← Set.ncard_coe_finset]; simpa using hK_card
  rcases Finset.card_eq_three.mp h1K_fin with ⟨h1, h2, h3, h12, h13, h23, hKeq⟩
  have hh1K : h1 ∈ K := hKfin.mem_toFinset.mp (by rw [hKeq]; simp)
  have hh2K : h2 ∈ K := hKfin.mem_toFinset.mp (by rw [hKeq]; simp)
  have hh3K : h3 ∈ K := hKfin.mem_toFinset.mp (by rw [hKeq]; simp)
  obtain ⟨v1, hv1_orb, hh1v1⟩ := horder2_pole h1 hh1K.1 hh1K.2.1 hh1K.2.2
  obtain ⟨v2, hv2_orb, hh2v2⟩ := horder2_pole h2 hh2K.1 hh2K.2.1 hh2K.2.2
  obtain ⟨v3, hv3_orb, hh3v3⟩ := horder2_pole h3 hh3K.1 hh3K.2.1 hh3K.2.2
  have hv1n : ‖v1‖ = 1 := by rcases hv1_orb with ⟨g, _, rfl⟩; rw [g.norm_map, hp1]
  have hv2n : ‖v2‖ = 1 := by rcases hv2_orb with ⟨g, _, rfl⟩; rw [g.norm_map, hp1]
  have hv3n : ‖v3‖ = 1 := by rcases hv3_orb with ⟨g, _, rfl⟩; rw [g.norm_map, hp1]
  have horth_axes : ∀ a b : O 3, a ∈ K → b ∈ K → a ≠ b →
      ∀ x y : E 3, x ∈ orbitSet H p1 → y ∈ orbitSet H p1 → ‖x‖ = 1 → ‖y‖ = 1 →
      a x = x → b y = y → inner ℝ x y = 0 := by
    intro a b haK hbK hab x y hx_orb hy_orb hxn hyn hax hby
    have hcomm := hK_comm a haK b hbK
    have hab_fix : a (b x) = b x := by
      change (a * b) x = b x; rw [hcomm]; change b (a x) = b x; rw [hax]
    rcases so3_fixed_unit_unique (hHso a haK.1) haK.2.1 hxn (by rw [b.norm_map, hxn]) hax hab_fix with
      hpos | hneg
    · exfalso
      obtain ⟨_, _, huniq⟩ := hex_inv x hx_orb
      exact hab ((huniq a ⟨haK.1, haK.2.1, hax⟩).trans (huniq b ⟨hbK.1, hbK.2.1, hpos⟩).symm)
    · have h := b.inner_map_map x y
      rw [hneg, hby, inner_neg_left] at h; linarith
  have h12_orth : inner ℝ v1 v2 = 0 := horth_axes h1 h2 hh1K hh2K h12 v1 v2 hv1_orb hv2_orb hv1n hv2n hh1v1 hh2v2
  have h13_orth : inner ℝ v1 v3 = 0 := horth_axes h1 h3 hh1K hh3K h13 v1 v3 hv1_orb hv3_orb hv1n hv3n hh1v1 hh3v3
  have h23_orth : inner ℝ v2 v3 = 0 := horth_axes h2 h3 hh2K hh3K h23 v2 v3 hv2_orb hv3_orb hv2n hv3n hh2v2 hh3v3
  have horb_eq : orbitSet H p1 = {v1, -v1, v2, -v2, v3, -v3} := by
    ext q
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hq
      have hqn : ‖q‖ = 1 := by rcases hq with ⟨g, _, rfl⟩; rw [g.norm_map, hp1]
      obtain ⟨h, ⟨hhH, hh1, hhq⟩, _⟩ := hex_inv q hq
      have hhK : h ∈ K := ⟨hhH, hh1, hstab_sq q hq h hhH hh1 hhq⟩
      have hh_mem : h ∈ ({h1, h2, h3} : Finset (O 3)) := hKeq ▸ hKfin.mem_toFinset.mpr hhK
      simp only [Finset.mem_insert, Finset.mem_singleton] at hh_mem
      rcases hh_mem with hh1' | hh2' | hh3'
      · rw [hh1'] at hhq
        rcases so3_fixed_unit_unique (hHso h1 hh1K.1) hh1K.2.1 hv1n hqn hh1v1 hhq with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · rw [hh2'] at hhq
        rcases so3_fixed_unit_unique (hHso h2 hh2K.1) hh2K.2.1 hv2n hqn hh2v2 hhq with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [hh3'] at hhq
        rcases so3_fixed_unit_unique (hHso h3 hh3K.1) hh3K.2.1 hv3n hqn hh3v3 hhq with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact hv1_orb
      · exact hneg_closed v1 hv1_orb
      · exact hv2_orb
      · exact hneg_closed v2 hv2_orb
      · exact hv3_orb
      · exact hneg_closed v3 hv3_orb
  rcases stdBasis3_frame with ⟨he0, he1, he2, h01, h02, h12'⟩
  let U : O 3 := frameEquiv hv1n hv2n hv3n h12_orth h13_orth h23_orth he0 he1 he2 h01 h02 h12'
  have hU1 : U v1 = stdBasis 0 := by
    simpa [U] using frameEquiv_apply hv1n hv2n hv3n h12_orth h13_orth h23_orth he0 he1 he2 h01 h02 h12' 1 0 0
  have hU2 : U v2 = stdBasis 1 := by
    simpa [U] using frameEquiv_apply hv1n hv2n hv3n h12_orth h13_orth h23_orth he0 he1 he2 h01 h02 h12' 0 1 0
  have hU3 : U v3 = stdBasis 2 := by
    simpa [U] using frameEquiv_apply hv1n hv2n hv3n h12_orth h13_orth h23_orth he0 he1 he2 h01 h02 h12' 0 0 1
  have hverts : crossPolytopeVertices 3 =
      (fun x => (1 : ℝ) • U x + 0) '' orbitSet H p1 := by
    rw [horb_eq]
    ext v
    simp only [crossPolytopeVertices, Set.mem_image, one_smul, add_zero, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · fin_cases i
        · exact ⟨v1, Or.inl rfl, hU1⟩
        · exact ⟨v2, Or.inr (Or.inr (Or.inl rfl)), hU2⟩
        · exact ⟨v3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hU3⟩
      · fin_cases i
        · exact ⟨-v1, Or.inr (Or.inl rfl), by dsimp only; rw [map_neg, hU1]; rfl⟩
        · exact ⟨-v2, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by dsimp only; rw [map_neg, hU2]; rfl⟩
        · exact ⟨-v3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), by dsimp only; rw [map_neg, hU3]; rfl⟩
    · rintro ⟨x, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
      · exact ⟨0, Or.inl hU1⟩
      · exact ⟨0, Or.inr (by rw [map_neg, hU1])⟩
      · exact ⟨1, Or.inl hU2⟩
      · exact ⟨1, Or.inr (by rw [map_neg, hU2])⟩
      · exact ⟨2, Or.inl hU3⟩
      · exact ⟨2, Or.inr (by rw [map_neg, hU3])⟩
  exact isSimilar_of_vertices one_pos U 0 hverts

/-! #### E4: 12-vertex orbit with 5-fold stabilizer => Canonical Icosahedron Frame -/

noncomputable def canonicalIcoVerts : Set (E 3) :=
  {stdBasis 0, -stdBasis 0} ∪
  {v : E 3 | ∃ k : Fin 5, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    v = s • ((1 / Real.sqrt 5) • stdBasis 0 +
      (2 / Real.sqrt 5 * Real.cos (2 * Real.pi * (k.val : ℝ) / 5)) • stdBasis 1 +
      (2 / Real.sqrt 5 * Real.sin (2 * Real.pi * (k.val : ℝ) / 5)) • stdBasis 2)}

lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h1 : 2 * Real.pi / 5 = 2 * (Real.pi / 5) := by ring
  rw [h1, Real.cos_two_mul, Real.cos_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma cos_four_pi_div_five : Real.cos (4 * Real.pi / 5) = -(Real.sqrt 5 + 1) / 4 := by
  have h1 : 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) := by ring
  rw [h1, Real.cos_two_mul, cos_two_pi_div_five]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma orbit_icosahedron_canonical {H : Subgroup (O 3)} (hHfin : (H : Set (O 3)).Finite)
    (hHso : ∀ g ∈ H, detO g = 1) {p : E 3} (hp1 : ‖p‖ = 1)
    (horb12 : (orbitSet H p).ncard = 12) (hstab5 : (pointStab H p).ncard = 5)
    (hneg_closed : ∀ q ∈ orbitSet H p, -q ∈ orbitSet H p) :
    IsSimilar (convexHull ℝ (orbitSet H p)) (convexHull ℝ canonicalIcoVerts) := by
  classical
  have horb_fin : (orbitSet H p).Finite := by
    have : orbitSet H p = (fun g : O 3 => g p) '' (H : Set (O 3)) := by ext y; simp [orbitSet]
    rw [this]; exact hHfin.image _
  have hp_mem : p ∈ orbitSet H p := ⟨1, H.one_mem, rfl⟩
  have hnp_mem : -p ∈ orbitSet H p := hneg_closed p hp_mem
  have hp_ne_np : p ≠ -p := by
    intro heq
    have h2 : (2 : ℝ) • p = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr heq
    have hp0 : p = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    rw [hp0, norm_zero] at hp1; norm_num at hp1
  have hdiff_card : (orbitSet H p \ {p, -p}).ncard = 10 := by
    have hsub : {p, -p} ⊆ orbitSet H p := by rintro x (rfl | rfl); exact hp_mem; exact hnp_mem
    rw [ncard_sdiff_of_subset hsub horb_fin, horb12, Set.ncard_pair hp_ne_np]
  obtain ⟨q0, hq0⟩ := (Set.ncard_pos horb_fin.sdiff).mp (by omega : 0 < (orbitSet H p \ {p, -p}).ncard)
  -- Ensure inner ℝ p q ≥ 0 by taking q0 or -q0!
  let q : E 3 := if 0 ≤ inner ℝ p q0 then q0 else -q0
  have hq_diff : q ∈ orbitSet H p \ {p, -p} := by
    by_cases h : 0 ≤ inner ℝ p q0
    · simpa [q, h] using hq0
    · simp only [q, if_neg h]
      refine ⟨hneg_closed q0 hq0.1, ?_⟩
      rintro (heq | heq)
      · exact hq0.2 (Or.inr (neg_eq_iff_eq_neg.mp heq))
      · exact hq0.2 (Or.inl (neg_inj.mp heq))
  have hc_nonneg : 0 ≤ inner ℝ p q := by
    by_cases h : 0 ≤ inner ℝ p q0
    · simp [q, h]
    · simp only [q, if_neg h, inner_neg_right]; linarith
  have hq_orb : q ∈ orbitSet H p := hq_diff.1
  have hq_norm : ‖q‖ = 1 := by rcases hq_orb with ⟨g, _, hgpq⟩; rw [← hgpq, g.norm_map, hp1]
  have hq_ne_p : q ≠ p := fun h => hq_diff.2 (Or.inl h)
  have hq_ne_np : q ≠ -p := fun h => hq_diff.2 (Or.inr h)
  obtain ⟨hρ_pos, u, w, hu, hw, hpu, hpw, huw, hwc, hq_eq⟩ :=
    frame_from_two_units hp1 hq_norm hq_ne_p hq_ne_np
  obtain ⟨r, hr, hru, hrw⟩ := exists_rot_generator hHfin hHso hp1 hu hw hpu hpw huw hwc
  rw [hstab5] at hru hrw
  push_cast at hru hrw
  set θ : ℝ := 2 * Real.pi / 5
  set c : ℝ := inner ℝ p q
  set ρ : ℝ := Real.sqrt (1 - c ^ 2)
  have hρ_sq : ρ ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by
    have hlt : 0 < ρ ^ 2 := sq_pos_of_pos hρ_pos
    nlinarith [Real.sq_sqrt (show 0 ≤ 1 - c ^ 2 by
      by_contra hneg; push Not at hneg
      have := Real.sqrt_eq_zero_of_nonpos hneg.le
      linarith)])
  have hpow_q : ∀ k : ℕ, (r ^ k) q =
      c • p + (ρ * Real.cos ((k : ℝ) * θ)) • u + (ρ * Real.sin ((k : ℝ) * θ)) • w := by
    intro k
    rcases rot_pow_frame hr.2 hru hrw k with ⟨hp_k, hu_k, _⟩
    rw [hq_eq, map_add, map_smul, map_smul, hp_k, hu_k]
    module
  have hcos_vals :
      Real.cos 0 = 1 ∧
      Real.cos θ = (Real.sqrt 5 - 1) / 4 ∧
      Real.cos (2 * θ) = -(Real.sqrt 5 + 1) / 4 ∧
      Real.cos (3 * θ) = -(Real.sqrt 5 + 1) / 4 ∧
      Real.cos (4 * θ) = (Real.sqrt 5 - 1) / 4 := by
    refine ⟨Real.cos_zero, cos_two_pi_div_five, ?_, ?_, ?_⟩
    · have : 2 * θ = 4 * Real.pi / 5 := by simp [θ]; ring
      rw [this]; exact cos_four_pi_div_five
    · have : 3 * θ = 2 * Real.pi - 4 * Real.pi / 5 := by simp [θ]; ring
      rw [this, Real.cos_two_pi_sub]; exact cos_four_pi_div_five
    · have : 4 * θ = 2 * Real.pi - 2 * Real.pi / 5 := by simp [θ]; ring
      rw [this, Real.cos_two_pi_sub]; exact cos_two_pi_div_five
  have hsin_pos : 0 < Real.sin θ ∧ 0 < Real.sin (2 * θ) := by
    constructor
    · apply Real.sin_pos_of_pos_of_lt_pi (by simp [θ]; positivity)
      simp [θ]; linarith [Real.pi_pos]
    · apply Real.sin_pos_of_pos_of_lt_pi (by simp [θ]; positivity)
      simp [θ]; linarith [Real.pi_pos]
  have hsin_34 : Real.sin (3 * θ) = -Real.sin (2 * θ) ∧ Real.sin (4 * θ) = -Real.sin θ := by
    constructor
    · have : 3 * θ = 2 * Real.pi - 2 * θ := by simp [θ]; ring
      rw [this, Real.sin_two_pi_sub]
    · have : 4 * θ = 2 * Real.pi - θ := by simp [θ]; ring
      rw [this, Real.sin_two_pi_sub]
  have hcos_k : ∀ k : Fin 5, Real.cos ((k.val : ℝ) * θ) =
      match k.val with
      | 0 => 1
      | 1 => (Real.sqrt 5 - 1) / 4
      | 2 => -(Real.sqrt 5 + 1) / 4
      | 3 => -(Real.sqrt 5 + 1) / 4
      | _ => (Real.sqrt 5 - 1) / 4 := by
    intro k; fin_cases k
    · simp [hcos_vals.1]
    · simpa using hcos_vals.2.1
    · simpa using hcos_vals.2.2.1
    · simpa using hcos_vals.2.2.2.1
    · simpa using hcos_vals.2.2.2.2
  have hsin_k : ∀ k : Fin 5, Real.sin ((k.val : ℝ) * θ) =
      match k.val with
      | 0 => 0
      | 1 => Real.sin θ
      | 2 => Real.sin (2 * θ)
      | 3 => -Real.sin (2 * θ)
      | _ => -Real.sin θ := by
    intro k; fin_cases k
    · simp
    · simp
    · simp
    · simpa using hsin_34.1
    · simpa using hsin_34.2
  have hup : inner ℝ u p = 0 := by rw [real_inner_comm]; exact hpu
  have hwp : inner ℝ w p = 0 := by rw [real_inner_comm]; exact hpw
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  -- The 10 points {± (r^k q) | k : Fin 5} are pairwise distinct and fill orbitSet H p \ {p, -p}!
  let ringPt : Fin 5 × Bool → E 3 := fun ⟨k, b⟩ => if b then -((r ^ k.val) q) else (r ^ k.val) q
  have hring_mem : ∀ x : Fin 5 × Bool, ringPt x ∈ orbitSet H p \ {p, -p} := by
    rintro ⟨k, b⟩
    have hrkH : r ^ k.val ∈ H := H.pow_mem hr.1 k.val
    have hrkp : (r ^ k.val) p = p := (rot_pow_frame hr.2 hru hrw k.val).1
    have hpos : (r ^ k.val) q ∈ orbitSet H p \ {p, -p} := by
      refine ⟨?_, ?_⟩
      · rcases hq_orb with ⟨g, hgH, hgpq⟩
        exact ⟨r ^ k.val * g, H.mul_mem hrkH hgH, by change (r ^ k.val) (g p) = _; rw [hgpq]⟩
      · rintro (heq | heq)
        · apply hq_ne_p; apply (r ^ k.val).injective; rw [heq, hrkp]
        · apply hq_ne_np; apply (r ^ k.val).injective; rw [heq, map_neg, hrkp]
    cases b
    · exact hpos
    · refine ⟨hneg_closed _ hpos.1, ?_⟩
      rintro (heq | heq)
      · exact hpos.2 (Or.inr (neg_eq_iff_eq_neg.mp heq))
      · exact hpos.2 (Or.inl (neg_inj.mp heq))
  have hring_inj : Function.Injective ringPt := by
    have h5lt : 2 < Real.sqrt 5 := by
      have : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 5]
    have h5gt : Real.sqrt 5 < 3 := by
      have : Real.sqrt 5 ^ 2 < (3 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 5]
    have hproj : ∀ k : Fin 5,
        inner ℝ u ((r ^ k.val) q) = ρ * Real.cos ((k.val : ℝ) * θ) ∧
        inner ℝ w ((r ^ k.val) q) = ρ * Real.sin ((k.val : ℝ) * θ) := by
      intro k
      rw [hpow_q]
      constructor
      · simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, hup, huw, one_pow]; ring
      · simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hw, hwp, hwu, one_pow]; ring
    have hsame_sign : ∀ k1 k2 : Fin 5,
        Real.cos ((k1.val : ℝ) * θ) = Real.cos ((k2.val : ℝ) * θ) →
        Real.sin ((k1.val : ℝ) * θ) = Real.sin ((k2.val : ℝ) * θ) → k1 = k2 := by
      intro k1 k2 hc hs
      rw [hcos_k k1, hcos_k k2] at hc
      rw [hsin_k k1, hsin_k k2] at hs
      fin_cases k1 <;> fin_cases k2 <;>
        (simp only at hc hs;
         first | rfl | linarith only [hc, hs, h5lt, h5gt, hsin_pos.1, hsin_pos.2])
    have hopp_sign : ∀ k1 k2 : Fin 5,
        Real.cos ((k1.val : ℝ) * θ) ≠ -Real.cos ((k2.val : ℝ) * θ) := by
      intro k1 k2 hc
      rw [hcos_k k1, hcos_k k2] at hc
      fin_cases k1 <;> fin_cases k2 <;>
        (simp only at hc; linarith only [hc, h5lt, h5gt])
    rintro ⟨k1, b1⟩ ⟨k2, b2⟩ heq
    have hcu := congr_arg (inner ℝ u) heq
    have hcw := congr_arg (inner ℝ w) heq
    cases b1 <;> cases b2
    · simp only [ringPt, Bool.false_eq_true, ↓reduceIte, (hproj k1).1, (hproj k2).1,
        (hproj k1).2, (hproj k2).2] at hcu hcw
      have hk := hsame_sign k1 k2 (mul_left_cancel₀ hρ_pos.ne' hcu) (mul_left_cancel₀ hρ_pos.ne' hcw)
      simp [hk]
    · exfalso
      simp only [ringPt, Bool.false_eq_true, ↓reduceIte, inner_neg_right, (hproj k1).1, (hproj k2).1] at hcu
      exact hopp_sign k1 k2 (mul_left_cancel₀ hρ_pos.ne' (by linarith))
    · exfalso
      simp only [ringPt, Bool.false_eq_true, ↓reduceIte, inner_neg_right, (hproj k1).1, (hproj k2).1] at hcu
      exact hopp_sign k2 k1 (mul_left_cancel₀ hρ_pos.ne' (by linarith))
    · simp only [ringPt, ↓reduceIte, neg_inj] at heq
      have hcu' := congr_arg (inner ℝ u) heq
      have hcw' := congr_arg (inner ℝ w) heq
      rw [(hproj k1).1, (hproj k2).1] at hcu'
      rw [(hproj k1).2, (hproj k2).2] at hcw'
      have hk := hsame_sign k1 k2 (mul_left_cancel₀ hρ_pos.ne' hcu') (mul_left_cancel₀ hρ_pos.ne' hcw')
      simp [hk]
  have hdiff_eq : orbitSet H p \ {p, -p} = Set.range ringPt := by
    have hsub : Set.range ringPt ⊆ orbitSet H p \ {p, -p} := by
      rintro _ ⟨x, rfl⟩; exact hring_mem x
    have hcard10 : (Set.range ringPt).ncard = 10 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ hring_inj, Set.ncard_univ]
      simp [Nat.card_eq_fintype_card]
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hdiff_card, hcard10]) horb_fin.sdiff).symm
  -- Inner products with p lie in {1, -1, c, -c}; by transitivity, same holds for q!
  have hdot_p : ∀ v ∈ orbitSet H p,
      inner ℝ p v = 1 ∨ inner ℝ p v = -1 ∨ inner ℝ p v = c ∨ inner ℝ p v = -c := by
    intro v hv
    by_cases hvp : v = p ∨ v = -p
    · rcases hvp with rfl | rfl
      · left; rw [real_inner_self_eq_norm_sq, hp1, one_pow]
      · right; left; rw [inner_neg_right, real_inner_self_eq_norm_sq, hp1, one_pow]
    · have hv_diff : v ∈ Set.range ringPt := hdiff_eq ▸ ⟨hv, hvp⟩
      rcases hv_diff with ⟨⟨k, b⟩, rfl⟩
      have hpk : inner ℝ p ((r ^ k.val) q) = c := by
        rw [hpow_q, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, real_inner_self_eq_norm_sq, hp1, hpu, hpw, one_pow]; ring
      cases b
      · right; right; left; exact hpk
      · right; right; right; simp only [ringPt, ↓reduceIte, inner_neg_right, hpk]
  have hdot_q : ∀ v ∈ orbitSet H p,
      inner ℝ q v = 1 ∨ inner ℝ q v = -1 ∨ inner ℝ q v = c ∨ inner ℝ q v = -c := by
    intro v hv
    rcases hq_orb with ⟨g, hgH, hgpq⟩
    have hv' : g⁻¹ v ∈ orbitSet H p := by
      rcases hv with ⟨h, hhH, rfl⟩
      exact ⟨g⁻¹ * h, H.mul_mem (H.inv_mem hgH) hhH, rfl⟩
    have hsame : inner ℝ q v = inner ℝ p (g⁻¹ v) := by
      rw [← hgpq]
      have := g.inner_map_map p (g⁻¹ v)
      change inner ℝ (g p) (g (g.symm v)) = inner ℝ p (g⁻¹ v) at this
      rw [LinearIsometryEquiv.apply_symm_apply] at this
      exact this
    rw [hsame]
    exact hdot_p (g⁻¹ v) hv'
  -- Compute d1 = inner q (r q) and d2 = inner q (r^2 q) to solve for c = 1 / sqrt 5!
  have hd1_val : inner ℝ q (r q) = c ^ 2 + (1 - c ^ 2) * ((Real.sqrt 5 - 1) / 4) := by
    have h1 : r q = (r ^ 1) q := by simp
    rw [h1, hpow_q 1, hq_eq]
    simp only [Nat.cast_one, one_mul, hcos_vals.2.1, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      hp1, hu, hpu, hpw, huw, hup, one_pow]
    linear_combination (Real.sqrt 5 - 1) / 4 * hρ_sq
  have hd2_val : inner ℝ q ((r ^ 2) q) = c ^ 2 + (1 - c ^ 2) * (-(Real.sqrt 5 + 1) / 4) := by
    rw [hpow_q 2, hq_eq]
    simp only [Nat.cast_ofNat, hcos_vals.2.2.1, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      hp1, hu, hpu, hpw, huw, hup, one_pow]
    linear_combination (-(Real.sqrt 5 + 1) / 4) * hρ_sq
  have hd1_mem : r q ∈ orbitSet H p := by
    rcases hq_orb with ⟨g, hgH, hgpq⟩
    exact ⟨r * g, H.mul_mem hr.1 hgH, by change r (g p) = _; rw [hgpq]⟩
  have hd2_mem : (r ^ 2) q ∈ orbitSet H p := by
    rcases hq_orb with ⟨g, hgH, hgpq⟩
    exact ⟨r ^ 2 * g, H.mul_mem (H.pow_mem hr.1 2) hgH, by change (r ^ 2) (g p) = _; rw [hgpq]⟩
  have h5_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    constructor <;> nlinarith only [h5, Real.sqrt_nonneg 5]
  have h1mc2_pos : 0 < 1 - c ^ 2 := by nlinarith only [sq_pos_of_pos hρ_pos, hρ_sq]
  have hd_order : -1 < inner ℝ q ((r ^ 2) q) ∧ inner ℝ q ((r ^ 2) q) < inner ℝ q (r q) ∧
      inner ℝ q (r q) < 1 := by
    rw [hd1_val, hd2_val]
    refine ⟨by nlinarith only [h5_bounds.1, h5_bounds.2, h1mc2_pos],
      by nlinarith only [h5_bounds.1, h5_bounds.2, h1mc2_pos],
      by nlinarith only [h5_bounds.1, h5_bounds.2, h1mc2_pos]⟩
  have hd1_eq_c : inner ℝ q (r q) = c := by
    have h1 := hdot_q (r q) hd1_mem
    have h2 := hdot_q ((r ^ 2) q) hd2_mem
    rcases h1 with h1 | h1 | h1 | h1
    · linarith
    · linarith
    · exact h1
    · rcases h2 with h2 | h2 | h2 | h2 <;> linarith
  have hc_eq : c = 1 / Real.sqrt 5 := by
    rw [hd1_val] at hd1_eq_c
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hc_lt1 : c < 1 := by nlinarith only [h1mc2_pos]
    have hfact : (c - 1) * ((5 - Real.sqrt 5) * c - (Real.sqrt 5 - 1)) = 0 := by
      linear_combination 4 * hd1_eq_c
    have hlin : (5 - Real.sqrt 5) * c = Real.sqrt 5 - 1 := by
      have := (mul_eq_zero.mp hfact).resolve_left (sub_ne_zero.mpr (ne_of_lt hc_lt1))
      linarith only [this]
    have hmul : (5 - Real.sqrt 5) * (1 / Real.sqrt 5) = Real.sqrt 5 - 1 := by
      field_simp [h5pos.ne']; linarith only [h5]
    have hne0 : 5 - Real.sqrt 5 ≠ 0 := by linarith only [h5_bounds.2]
    exact mul_left_cancel₀ hne0 (hlin.trans hmul.symm)
  have hρ_eq : ρ = 2 / Real.sqrt 5 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have h5pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : ρ ^ 2 = (2 / Real.sqrt 5) ^ 2 := by
      rw [hρ_sq, hc_eq]; field_simp [h5pos.ne']; linarith only [h5]
    nlinarith only [hsq, hρ_pos, div_pos (by norm_num : (0 : ℝ) < 2) h5pos]
  -- Map (p, u, w) to (stdBasis 0, stdBasis 1, stdBasis 2) via frameEquiv!
  rcases stdBasis3_frame with ⟨he0, he1, he2, h01, h02, h12⟩
  let U : O 3 := frameEquiv hp1 hu hw hpu hpw huw he0 he1 he2 h01 h02 h12
  have hUp : U p = stdBasis 0 := by
    simpa [U] using frameEquiv_apply hp1 hu hw hpu hpw huw he0 he1 he2 h01 h02 h12 1 0 0
  have hUrk : ∀ k : Fin 5, U ((r ^ k.val) q) =
      (1 / Real.sqrt 5) • stdBasis 0 +
      (2 / Real.sqrt 5 * Real.cos (2 * Real.pi * (k.val : ℝ) / 5)) • stdBasis 1 +
      (2 / Real.sqrt 5 * Real.sin (2 * Real.pi * (k.val : ℝ) / 5)) • stdBasis 2 := by
    intro k
    rw [hpow_q k.val, frameEquiv_apply hp1 hu hw hpu hpw huw he0 he1 he2 h01 h02 h12,
      hc_eq, hρ_eq]
    have harg : (k.val : ℝ) * θ = 2 * Real.pi * (k.val : ℝ) / 5 := by simp [θ]; ring
    rw [harg]
  have hverts : canonicalIcoVerts = (fun x => (1 : ℝ) • U x + 0) '' orbitSet H p := by
    ext v
    simp only [canonicalIcoVerts, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_image, one_smul, add_zero]
    constructor
    · rintro ((rfl | rfl) | ⟨k, s, rfl | rfl, rfl⟩)
      · exact ⟨p, hp_mem, hUp⟩
      · exact ⟨-p, hnp_mem, by rw [map_neg, hUp]⟩
      · refine ⟨ringPt (k, false), (hring_mem (k, false)).1, ?_⟩
        simp only [ringPt, Bool.false_eq_true, ↓reduceIte, one_smul, hUrk k]
      · refine ⟨ringPt (k, true), (hring_mem (k, true)).1, ?_⟩
        simp only [ringPt, ↓reduceIte, map_neg, neg_one_smul, hUrk k]
    · rintro ⟨x, hx, rfl⟩
      by_cases hxp : x = p ∨ x = -p
      · rcases hxp with rfl | rfl
        · left; left; exact hUp
        · left; right; rw [map_neg, hUp]
      · right
        have hx_r : x ∈ Set.range ringPt := hdiff_eq ▸ ⟨hx, hxp⟩
        rcases hx_r with ⟨⟨k, b⟩, rfl⟩
        cases b
        · exact ⟨k, 1, Or.inl rfl, by simp only [ringPt, Bool.false_eq_true, ↓reduceIte, one_smul, hUrk k]⟩
        · exact ⟨k, -1, Or.inr rfl, by simp only [ringPt, ↓reduceIte, map_neg, neg_one_smul, hUrk k]⟩
  exact isSimilar_of_vertices one_pos U 0 hverts

/-! #### E5: 3D Icosahedral Group via 2I Conjugation, Canonical Similarity, and Recovery -/

noncomputable def imToQuat (v : E 3) : Quaternion ℝ := ⟨0, v 0, v 1, v 2⟩

noncomputable def quatToIm (q : Quaternion ℝ) : E 3 := vec3 q.imI q.imJ q.imK

lemma quatToIm_imToQuat (v : E 3) : quatToIm (imToQuat v) = v := by
  ext i; fin_cases i <;> simp [quatToIm, imToQuat, vec3]

lemma imToQuat_quatToIm {q : Quaternion ℝ} (hre : q.re = 0) :
    imToQuat (quatToIm q) = q := by
  ext <;> simp [imToQuat, quatToIm, vec3, hre]

lemma imToQuat_add (v w : E 3) : imToQuat (v + w) = imToQuat v + imToQuat w := by
  ext
  · change (0 : ℝ) = 0 + 0; ring
  · rfl
  · rfl
  · rfl

lemma imToQuat_smul (c : ℝ) (v : E 3) : imToQuat (c • v) = c • imToQuat v := by
  ext
  · change (0 : ℝ) = c * 0; ring
  · rfl
  · rfl
  · rfl

lemma quatToIm_add (p q : Quaternion ℝ) : quatToIm (p + q) = quatToIm p + quatToIm q := by
  ext i; fin_cases i <;> simp [quatToIm, vec3]

lemma quatToIm_smul (c : ℝ) (q : Quaternion ℝ) : quatToIm (c • q) = c • quatToIm q := by
  ext i; fin_cases i <;> simp [quatToIm, vec3]

lemma normSq_imToQuat (v : E 3) : Quaternion.normSq (imToQuat v) = ‖v‖ ^ 2 := by
  rw [Quaternion.normSq_def', norm_sq_vec3]
  simp only [imToQuat]; ring

lemma norm_sq_quatToIm {q : Quaternion ℝ} (hre : q.re = 0) :
    ‖quatToIm q‖ ^ 2 = Quaternion.normSq q := by
  rw [norm_sq_vec3, Quaternion.normSq_def']
  simp only [quatToIm, vec3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hre]; ring

lemma conj_imToQuat_re (u : Quaternion ℝ) (v : E 3) :
    (u * imToQuat v * star u).re = 0 := by
  have hsre : (star u).re = u.re := Quaternion.re_star u
  have hsi : (star u).imI = -u.imI := rfl
  have hsj : (star u).imJ = -u.imJ := rfl
  have hsk : (star u).imK = -u.imK := rfl
  rw [Quaternion.re_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  simp only [imToQuat, hsre, hsi, hsj, hsk]
  ring

lemma quat_mul_star_of_norm_one {u : Quaternion ℝ} (hu : ‖u‖ = 1) :
    u * star u = 1 ∧ star u * u = 1 := by
  have hns : Quaternion.normSq u = 1 := (quat_norm_eq_one_iff u).mp hu
  constructor
  · rw [Quaternion.self_mul_star, hns]; simp
  · rw [Quaternion.star_mul_self, hns]; simp

/-- SO(3) action of a unit quaternion u by conjugation on purely imaginary quaternions R^3. -/
noncomputable def conjAct3 (u : Quaternion ℝ) (hu : ‖u‖ = 1) : O 3 :=
  have hns : Quaternion.normSq u = 1 := (quat_norm_eq_one_iff u).mp hu
  have hns_star : Quaternion.normSq (star u) = 1 := by rw [Quaternion.normSq_star, hns]
  have hmul := quat_mul_star_of_norm_one hu
  LinearIsometryEquiv.ofBounds
    { toFun := fun v => quatToIm (u * imToQuat v * star u)
      invFun := fun v => quatToIm (star u * imToQuat v * u)
      map_add' := fun x y => by
        rw [imToQuat_add, mul_add, add_mul, quatToIm_add]
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, imToQuat_smul, mul_smul_comm, smul_mul_assoc, quatToIm_smul]
      left_inv := fun v => by
        dsimp only
        rw [imToQuat_quatToIm (conj_imToQuat_re u v)]
        have h : star u * (u * imToQuat v * star u) * u = imToQuat v := by
          calc star u * (u * imToQuat v * star u) * u
              = (star u * u) * imToQuat v * (star u * u) := by simp only [mul_assoc]
            _ = 1 * imToQuat v * 1 := by rw [hmul.2]
            _ = imToQuat v := by simp
        rw [h, quatToIm_imToQuat]
      right_inv := fun v => by
        dsimp only
        have hre' : (star u * imToQuat v * u).re = 0 := by
          have : star u * imToQuat v * u = star u * imToQuat v * star (star u) := by simp
          rw [this]; exact conj_imToQuat_re (star u) v
        rw [imToQuat_quatToIm hre']
        have h : u * (star u * imToQuat v * u) * star u = imToQuat v := by
          calc u * (star u * imToQuat v * u) * star u
              = (u * star u) * imToQuat v * (u * star u) := by simp only [mul_assoc]
            _ = 1 * imToQuat v * 1 := by rw [hmul.1]
            _ = imToQuat v := by simp
        rw [h, quatToIm_imToQuat] }
    (fun v => by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      change ‖quatToIm (u * imToQuat v * star u)‖ ^ 2 ≤ ‖v‖ ^ 2
      rw [norm_sq_quatToIm (conj_imToQuat_re u v), map_mul, map_mul, hns, hns_star,
        normSq_imToQuat]
      linarith)
    (fun v => by
      have hre' : (star u * imToQuat v * u).re = 0 := by
        have : star u * imToQuat v * u = star u * imToQuat v * star (star u) := by simp
        rw [this]; exact conj_imToQuat_re (star u) v
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
      change ‖quatToIm (star u * imToQuat v * u)‖ ^ 2 ≤ ‖v‖ ^ 2
      rw [norm_sq_quatToIm hre', map_mul, map_mul, hns, hns_star, normSq_imToQuat]
      linarith)

lemma conjAct3_apply (u : Quaternion ℝ) (hu : ‖u‖ = 1) (v : E 3) :
    conjAct3 u hu v = quatToIm (u * imToQuat v * star u) := rfl

lemma conjAct3_one (h1 : ‖(1 : Quaternion ℝ)‖ = 1) : conjAct3 1 h1 = 1 := by
  ext v i
  change (conjAct3 1 h1 v) i = v i
  rw [conjAct3_apply, star_one, one_mul, mul_one, quatToIm_imToQuat]

lemma conjAct3_mul {u w : Quaternion ℝ} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huw : ‖u * w‖ = 1) :
    conjAct3 (u * w) huw = conjAct3 u hu * conjAct3 w hw := by
  ext v i
  have hvec : conjAct3 (u * w) huw v = conjAct3 u hu (conjAct3 w hw v) := by
    rw [conjAct3_apply, conjAct3_apply, conjAct3_apply,
      imToQuat_quatToIm (conj_imToQuat_re w v), star_mul]
    congr 1; simp only [mul_assoc]
  exact congr_fun (congr_arg WithLp.ofLp hvec) i

lemma conjAct3_star {u : Quaternion ℝ} (hu : ‖u‖ = 1) (hsu : ‖star u‖ = 1) :
    conjAct3 (star u) hsu = (conjAct3 u hu)⁻¹ := by
  have h1 : ‖u * star u‖ = 1 := by rw [(quat_mul_star_of_norm_one hu).1]; simp
  have hprod : conjAct3 u hu * conjAct3 (star u) hsu = 1 := by
    rw [← conjAct3_mul hu hsu h1]
    have heq : u * star u = 1 := (quat_mul_star_of_norm_one hu).1
    ext v i
    change (conjAct3 (u * star u) h1 v) i = v i
    rw [conjAct3_apply, heq, star_one, one_mul, mul_one, quatToIm_imToQuat]
  exact eq_inv_of_mul_eq_one_right hprod

lemma conjAct3_coords (u : Quaternion ℝ) (hu : ‖u‖ = 1) (v : E 3) :
    conjAct3 u hu v 0 =
      (u.re ^ 2 + u.imI ^ 2 - u.imJ ^ 2 - u.imK ^ 2) * v 0 +
      2 * (u.imI * u.imJ - u.re * u.imK) * v 1 +
      2 * (u.imI * u.imK + u.re * u.imJ) * v 2 ∧
    conjAct3 u hu v 1 =
      2 * (u.imI * u.imJ + u.re * u.imK) * v 0 +
      (u.re ^ 2 - u.imI ^ 2 + u.imJ ^ 2 - u.imK ^ 2) * v 1 +
      2 * (u.imJ * u.imK - u.re * u.imI) * v 2 ∧
    conjAct3 u hu v 2 =
      2 * (u.imI * u.imK - u.re * u.imJ) * v 0 +
      2 * (u.imJ * u.imK + u.re * u.imI) * v 1 +
      (u.re ^ 2 - u.imI ^ 2 - u.imJ ^ 2 + u.imK ^ 2) * v 2 := by
  have hsre : (star u).re = u.re := Quaternion.re_star u
  have hsi : (star u).imI = -u.imI := rfl
  have hsj : (star u).imJ = -u.imJ := rfl
  have hsk : (star u).imK = -u.imK := rfl
  refine ⟨?_, ?_, ?_⟩
  · change (u * imToQuat v * star u).imI = _
    rw [Quaternion.imI_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul]
    simp only [imToQuat, hsre, hsi, hsj, hsk]; ring
  · change (u * imToQuat v * star u).imJ = _
    rw [Quaternion.imJ_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul]
    simp only [imToQuat, hsre, hsi, hsj, hsk]; ring
  · change (u * imToQuat v * star u).imK = _
    rw [Quaternion.imK_mul, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul]
    simp only [imToQuat, hsre, hsi, hsj, hsk]; ring

lemma detO_conjAct3 (u : Quaternion ℝ) (hu : ‖u‖ = 1) : detO (conjAct3 u hu) = 1 := by
  have hns : u.re ^ 2 + u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2 = 1 := by
    have h := (quat_norm_eq_one_iff u).mp hu
    rw [Quaternion.normSq_def'] at h
    linarith
  have hc0 := conjAct3_coords u hu (stdBasis 0)
  have hc1 := conjAct3_coords u hu (stdBasis 1)
  have hc2 := conjAct3_coords u hu (stdBasis 2)
  have h00 : matO (conjAct3 u hu) 0 0 = u.re ^ 2 + u.imI ^ 2 - u.imJ ^ 2 - u.imK ^ 2 := by
    rw [matO_apply, hc0.1]; simp [stdBasis_apply]
  have h10 : matO (conjAct3 u hu) 1 0 = 2 * (u.imI * u.imJ + u.re * u.imK) := by
    rw [matO_apply, hc0.2.1]; simp [stdBasis_apply]
  have h20 : matO (conjAct3 u hu) 2 0 = 2 * (u.imI * u.imK - u.re * u.imJ) := by
    rw [matO_apply, hc0.2.2]; simp [stdBasis_apply]
  have h01 : matO (conjAct3 u hu) 0 1 = 2 * (u.imI * u.imJ - u.re * u.imK) := by
    rw [matO_apply, hc1.1]; simp [stdBasis_apply]
  have h11 : matO (conjAct3 u hu) 1 1 = u.re ^ 2 - u.imI ^ 2 + u.imJ ^ 2 - u.imK ^ 2 := by
    rw [matO_apply, hc1.2.1]; simp [stdBasis_apply]
  have h21 : matO (conjAct3 u hu) 2 1 = 2 * (u.imJ * u.imK + u.re * u.imI) := by
    rw [matO_apply, hc1.2.2]; simp [stdBasis_apply]
  have h02 : matO (conjAct3 u hu) 0 2 = 2 * (u.imI * u.imK + u.re * u.imJ) := by
    rw [matO_apply, hc2.1]; simp [stdBasis_apply]
  have h12 : matO (conjAct3 u hu) 1 2 = 2 * (u.imJ * u.imK - u.re * u.imI) := by
    rw [matO_apply, hc2.2.1]; simp [stdBasis_apply]
  have h22 : matO (conjAct3 u hu) 2 2 = u.re ^ 2 - u.imI ^ 2 - u.imJ ^ 2 + u.imK ^ 2 := by
    rw [matO_apply, hc2.2.2]; simp [stdBasis_apply]
  rw [detO_eq_matO_det, Matrix.det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  have hpoly :
      (u.re ^ 2 + u.imI ^ 2 - u.imJ ^ 2 - u.imK ^ 2) *
        (u.re ^ 2 - u.imI ^ 2 + u.imJ ^ 2 - u.imK ^ 2) *
        (u.re ^ 2 - u.imI ^ 2 - u.imJ ^ 2 + u.imK ^ 2) -
      (u.re ^ 2 + u.imI ^ 2 - u.imJ ^ 2 - u.imK ^ 2) *
        (2 * (u.imJ * u.imK - u.re * u.imI)) *
        (2 * (u.imJ * u.imK + u.re * u.imI)) -
      2 * (u.imI * u.imJ - u.re * u.imK) *
        (2 * (u.imI * u.imJ + u.re * u.imK)) *
        (u.re ^ 2 - u.imI ^ 2 - u.imJ ^ 2 + u.imK ^ 2) +
      2 * (u.imI * u.imJ - u.re * u.imK) *
        (2 * (u.imJ * u.imK - u.re * u.imI)) *
        (2 * (u.imI * u.imK - u.re * u.imJ)) +
      2 * (u.imI * u.imK + u.re * u.imJ) *
        (2 * (u.imI * u.imJ + u.re * u.imK)) *
        (2 * (u.imJ * u.imK + u.re * u.imI)) -
      2 * (u.imI * u.imK + u.re * u.imJ) *
        (u.re ^ 2 - u.imI ^ 2 + u.imJ ^ 2 - u.imK ^ 2) *
        (2 * (u.imI * u.imK - u.re * u.imJ)) =
      (u.re ^ 2 + u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2) ^ 3 := by ring
  rw [hpoly, hns]; norm_num

lemma conjAct3_eq_iff {u1 u2 : Quaternion ℝ} (hu1 : ‖u1‖ = 1) (hu2 : ‖u2‖ = 1) :
    conjAct3 u1 hu1 = conjAct3 u2 hu2 ↔ u1 = u2 ∨ u1 = -u2 := by
  constructor
  · intro heq
    let w : Quaternion ℝ := star u2 * u1
    have hsu2 : ‖star u2‖ = 1 := by rw [norm_star, hu2]
    have hw_norm : ‖w‖ = 1 := by
      change ‖star u2 * u1‖ = 1
      rw [norm_mul, hsu2, hu1, one_mul]
    have hw_act : conjAct3 w hw_norm = 1 := by
      have hmul : conjAct3 (star u2 * u1) hw_norm = conjAct3 (star u2) hsu2 * conjAct3 u1 hu1 :=
        conjAct3_mul hsu2 hu1 hw_norm
      change conjAct3 (star u2 * u1) hw_norm = 1
      rw [hmul, conjAct3_star hu2 hsu2, heq, inv_mul_cancel]
    have hcomm : ∀ v : E 3, w * imToQuat v = imToQuat v * w := by
      intro v
      have hv : conjAct3 w hw_norm v = v := by rw [hw_act]; rfl
      rw [conjAct3_apply] at hv
      have hq : w * imToQuat v * star w = imToQuat v := by
        rw [← imToQuat_quatToIm (conj_imToQuat_re w v), hv]
      have hsw : star w * w = 1 := (quat_mul_star_of_norm_one hw_norm).2
      calc w * imToQuat v = (w * imToQuat v) * (star w * w) := by rw [hsw, mul_one]
        _ = (w * imToQuat v * star w) * w := by simp only [mul_assoc]
        _ = imToQuat v * w := by rw [hq]
    have hi := hcomm (stdBasis 0)
    have hj := hcomm (stdBasis 1)
    let qi : Quaternion ℝ := ⟨0, 1, 0, 0⟩
    let qj : Quaternion ℝ := ⟨0, 0, 1, 0⟩
    have hi0 : imToQuat (stdBasis 0) = qi := by
      ext <;> simp [imToQuat, qi, stdBasis_apply]
    have hj0 : imToQuat (stdBasis 1) = qj := by
      ext <;> simp [imToQuat, qj, stdBasis_apply]
    rw [hi0] at hi
    rw [hj0] at hj
    have hci : (w * qi).imJ = (qi * w).imJ :=
      congr_arg (fun q : Quaternion ℝ => q.imJ) hi
    have hdi : (w * qi).imK = (qi * w).imK :=
      congr_arg (fun q : Quaternion ℝ => q.imK) hi
    have hbj : (w * qj).imK = (qj * w).imK :=
      congr_arg (fun q : Quaternion ℝ => q.imK) hj
    rw [Quaternion.imJ_mul w qi, Quaternion.imJ_mul qi w] at hci
    rw [Quaternion.imK_mul w qi, Quaternion.imK_mul qi w] at hdi
    rw [Quaternion.imK_mul w qj, Quaternion.imK_mul qj w] at hbj
    simp only [qi, qj] at hci hdi hbj
    have hwj : w.imJ = 0 := by linarith
    have hwk : w.imK = 0 := by linarith
    have hwi : w.imI = 0 := by linarith
    have hns : Quaternion.normSq w = 1 := (quat_norm_eq_one_iff w).mp hw_norm
    rw [Quaternion.normSq_def', hwi, hwj, hwk] at hns
    have hre : w.re = 1 ∨ w.re = -1 := by
      have : (w.re - 1) * (w.re + 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    have hu1_eq : u1 = u2 * w := by
      simp only [w, ← mul_assoc, (quat_mul_star_of_norm_one hu2).1, one_mul]
    have h1re : (1 : Quaternion ℝ).re = 1 := rfl
    have h1i : (1 : Quaternion ℝ).imI = 0 := rfl
    have h1j : (1 : Quaternion ℝ).imJ = 0 := rfl
    have h1k : (1 : Quaternion ℝ).imK = 0 := rfl
    rcases hre with h1 | hm1
    · left
      have hw1 : w = 1 := by ext <;> simp [h1, hwi, hwj, hwk, h1re, h1i, h1j, h1k]
      rw [hu1_eq, hw1, mul_one]
    · right
      have hwm1 : w = -1 := by
        ext
        · change w.re = -(1 : Quaternion ℝ).re; rw [hm1, h1re]
        · change w.imI = -(1 : Quaternion ℝ).imI; rw [hwi, h1i, neg_zero]
        · change w.imJ = -(1 : Quaternion ℝ).imJ; rw [hwj, h1j, neg_zero]
        · change w.imK = -(1 : Quaternion ℝ).imK; rw [hwk, h1k, neg_zero]
      rw [hu1_eq, hwm1, mul_neg, mul_one]
  · rintro (rfl | rfl)
    · rfl
    · ext v i
      change (conjAct3 (-u2) hu1 v) i = (conjAct3 u2 hu2 v) i
      simp only [conjAct3_apply, star_neg, neg_mul, mul_neg, neg_neg]

/-- The 3D icosahedral rotation group I <= SO(3) obtained by 2I conjugation. -/
noncomputable def groupIco3 : Subgroup (O 3) where
  carrier := {g : O 3 | ∃ (p : Q5Quat) (hp : p ∈ icosianList),
    g = conjAct3 (evalQ5Quat p) (evalQ5Quat_norm (icosian_norm1 p hp))}
  one_mem' := by
    have h1 : ((4, 0), (0, 0), (0, 0), (0, 0)) ∈ icosianList := by decide
    refine ⟨((4, 0), (0, 0), (0, 0), (0, 0)), h1, ?_⟩
    have heq : evalQ5Quat ((4, 0), (0, 0), (0, 0), (0, 0)) = 1 := evalQ5Quat_one
    ext v i
    change v i = (conjAct3 (evalQ5Quat ((4, 0), (0, 0), (0, 0), (0, 0))) _ v) i
    rw [conjAct3_apply, heq, star_one, one_mul, mul_one, quatToIm_imToQuat]
  mul_mem' := by
    rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    obtain ⟨r, hr, hmul⟩ := icosian_mul_mem_eval hp hq
    refine ⟨r, hr, ?_⟩
    have h1 := evalQ5Quat_norm (icosian_norm1 p hp)
    have h2 := evalQ5Quat_norm (icosian_norm1 q hq)
    have h3 : ‖evalQ5Quat p * evalQ5Quat q‖ = 1 := by rw [norm_mul, h1, h2, one_mul]
    rw [← conjAct3_mul h1 h2 h3]
    ext v i
    change (conjAct3 (evalQ5Quat p * evalQ5Quat q) h3 v) i = (conjAct3 (evalQ5Quat r) _ v) i
    simp only [conjAct3_apply, hmul]
  inv_mem' := by
    rintro _ ⟨p, hp, rfl⟩
    have hc : q5QuatConj p ∈ icosianList := icosian_conj_mem p hp
    refine ⟨q5QuatConj p, hc, ?_⟩
    have h1 := evalQ5Quat_norm (icosian_norm1 p hp)
    have h2 : ‖star (evalQ5Quat p)‖ = 1 := by rw [norm_star, h1]
    rw [← conjAct3_star h1 h2]
    ext v i
    change (conjAct3 (star (evalQ5Quat p)) h2 v) i = (conjAct3 (evalQ5Quat (q5QuatConj p)) _ v) i
    simp only [conjAct3_apply, evalQ5Quat_conj]

lemma groupIco3_det : ∀ g ∈ groupIco3, detO g = 1 := by
  rintro _ ⟨p, hp, rfl⟩
  exact detO_conjAct3 _ _

lemma groupIco3_finite : (groupIco3 : Set (O 3)).Finite := by
  have hsub : (groupIco3 : Set (O 3)) ⊆
      (fun p : {p : Q5Quat // p ∈ icosianList} =>
        conjAct3 (evalQ5Quat p.1) (evalQ5Quat_norm (icosian_norm1 p.1 p.2))) '' Set.univ := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, Set.mem_univ _, rfl⟩
  have : Finite {p : Q5Quat // p ∈ icosianList} :=
    Set.Finite.to_subtype (icosianList.finite_toSet)
  exact (Set.finite_univ.image _).subset hsub

lemma groupIco3_irreducible : IsIrreducible groupIco3 := by
  intro W hW
  by_cases hbot : W = ⊥
  · left; exact hbot
  · right
    have hex : ∃ v ∈ W, v ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot
      ext v
      simp only [Submodule.mem_bot]
      exact ⟨fun hv => h v hv, fun hv => hv ▸ W.zero_mem⟩
    rcases hex with ⟨v, hvW, hv0⟩
    have hi_mem : ((0, 0), (4, 0), (0, 0), (0, 0)) ∈ icosianList := by decide
    have hj_mem : ((0, 0), (0, 0), (4, 0), (0, 0)) ∈ icosianList := by decide
    have hk_mem : ((0, 0), (0, 0), (0, 0), (4, 0)) ∈ icosianList := by decide
    have hg1_mem : icosianG1 ∈ icosianList := by decide
    let gi : O 3 := conjAct3 (evalQ5Quat ((0, 0), (4, 0), (0, 0), (0, 0)))
      (evalQ5Quat_norm (icosian_norm1 _ hi_mem))
    let gj : O 3 := conjAct3 (evalQ5Quat ((0, 0), (0, 0), (4, 0), (0, 0)))
      (evalQ5Quat_norm (icosian_norm1 _ hj_mem))
    let gk : O 3 := conjAct3 (evalQ5Quat ((0, 0), (0, 0), (0, 0), (4, 0)))
      (evalQ5Quat_norm (icosian_norm1 _ hk_mem))
    let g1 : O 3 := conjAct3 (evalQ5Quat icosianG1)
      (evalQ5Quat_norm (icosian_norm1 _ hg1_mem))
    have hgiG : gi ∈ groupIco3 := ⟨_, hi_mem, rfl⟩
    have hgjG : gj ∈ groupIco3 := ⟨_, hj_mem, rfl⟩
    have hgkG : gk ∈ groupIco3 := ⟨_, hk_mem, rfl⟩
    have hg1G : g1 ∈ groupIco3 := ⟨_, hg1_mem, rfl⟩
    have hgi_val : ∀ x : E 3, gi x = vec3 (x 0) (-(x 1)) (-(x 2)) := by
      intro x
      have hc := conjAct3_coords (evalQ5Quat ((0, 0), (4, 0), (0, 0), (0, 0)))
        (evalQ5Quat_norm (icosian_norm1 _ hi_mem)) x
      ext r; fin_cases r
      · change gi x 0 = _; rw [show gi x 0 = _ from hc.1]; simp [evalQ5Quat, evalQ5, vec3]
      · change gi x 1 = _; rw [show gi x 1 = _ from hc.2.1]; simp [evalQ5Quat, evalQ5, vec3]
      · change gi x 2 = _; rw [show gi x 2 = _ from hc.2.2]; simp [evalQ5Quat, evalQ5, vec3]
    have hgj_val : ∀ x : E 3, gj x = vec3 (-(x 0)) (x 1) (-(x 2)) := by
      intro x
      have hc := conjAct3_coords (evalQ5Quat ((0, 0), (0, 0), (4, 0), (0, 0)))
        (evalQ5Quat_norm (icosian_norm1 _ hj_mem)) x
      ext r; fin_cases r
      · change gj x 0 = _; rw [show gj x 0 = _ from hc.1]; simp [evalQ5Quat, evalQ5, vec3]
      · change gj x 1 = _; rw [show gj x 1 = _ from hc.2.1]; simp [evalQ5Quat, evalQ5, vec3]
      · change gj x 2 = _; rw [show gj x 2 = _ from hc.2.2]; simp [evalQ5Quat, evalQ5, vec3]
    have hgk_val : ∀ x : E 3, gk x = vec3 (-(x 0)) (-(x 1)) (x 2) := by
      intro x
      have hc := conjAct3_coords (evalQ5Quat ((0, 0), (0, 0), (0, 0), (4, 0)))
        (evalQ5Quat_norm (icosian_norm1 _ hk_mem)) x
      ext r; fin_cases r
      · change gk x 0 = _; rw [show gk x 0 = _ from hc.1]; simp [evalQ5Quat, evalQ5, vec3]
      · change gk x 1 = _; rw [show gk x 1 = _ from hc.2.1]; simp [evalQ5Quat, evalQ5, vec3]
      · change gk x 2 = _; rw [show gk x 2 = _ from hc.2.2]; simp [evalQ5Quat, evalQ5, vec3]
    have hg1_val : ∀ x : E 3, g1 x = vec3 (x 2) (x 0) (x 1) := by
      intro x
      have hc := conjAct3_coords (evalQ5Quat icosianG1)
        (evalQ5Quat_norm (icosian_norm1 _ hg1_mem)) x
      ext r; fin_cases r
      · change g1 x 0 = _; rw [show g1 x 0 = _ from hc.1]; simp [icosianG1, evalQ5Quat, evalQ5, vec3]; ring
      · change g1 x 1 = _; rw [show g1 x 1 = _ from hc.2.1]; simp [icosianG1, evalQ5Quat, evalQ5, vec3]; ring
      · change g1 x 2 = _; rw [show g1 x 2 = _ from hc.2.2]; simp [icosianG1, evalQ5Quat, evalQ5, vec3]; ring
    have hg1_e0 : g1 (stdBasis 0) = stdBasis 1 := by
      rw [hg1_val]; ext r; fin_cases r <;> simp [vec3, stdBasis_apply]
    have hg1_e1 : g1 (stdBasis 1) = stdBasis 2 := by
      rw [hg1_val]; ext r; fin_cases r <;> simp [vec3, stdBasis_apply]
    have hg1_e2 : g1 (stdBasis 2) = stdBasis 0 := by
      rw [hg1_val]; ext r; fin_cases r <;> simp [vec3, stdBasis_apply]
    have hcoord_mem : ∀ r : Fin 3, (v r) • stdBasis r ∈ W := by
      intro r; fin_cases r
      · dsimp only
        have heq : (v 0) • stdBasis 0 = (1 / 2 : ℝ) • (v + gi v) := by
          ext j; rw [hgi_val]; fin_cases j <;> (simp [vec3, stdBasis_apply]; try ring)
        change (v 0) • stdBasis 0 ∈ W
        rw [heq]; exact W.smul_mem _ (W.add_mem hvW (hW gi hgiG v hvW))
      · dsimp only
        have heq : (v 1) • stdBasis 1 = (1 / 2 : ℝ) • (v + gj v) := by
          ext j; rw [hgj_val]; fin_cases j <;> (simp [vec3, stdBasis_apply]; try ring)
        change (v 1) • stdBasis 1 ∈ W
        rw [heq]; exact W.smul_mem _ (W.add_mem hvW (hW gj hgjG v hvW))
      · dsimp only
        have heq : (v 2) • stdBasis 2 = (1 / 2 : ℝ) • (v + gk v) := by
          ext j; rw [hgk_val]; fin_cases j <;> (simp [vec3, stdBasis_apply]; try ring)
        change (v 2) • stdBasis 2 ∈ W
        rw [heq]; exact W.smul_mem _ (W.add_mem hvW (hW gk hgkG v hvW))
    have hex_r : ∃ r : Fin 3, v r ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv0; ext r; exact hall r
    rcases hex_r with ⟨r0, hr0⟩
    have hr0_mem : stdBasis r0 ∈ W := by
      have h := W.smul_mem (v r0)⁻¹ (hcoord_mem r0)
      rwa [smul_smul, inv_mul_cancel₀ hr0, one_smul] at h
    have hall_basis : ∀ r : Fin 3, stdBasis r ∈ W := by
      have h012 : stdBasis 0 ∈ W ∧ stdBasis 1 ∈ W ∧ stdBasis 2 ∈ W := by
        fin_cases r0
        · change stdBasis 0 ∈ W at hr0_mem
          have h1 := hW g1 hg1G _ hr0_mem; rw [hg1_e0] at h1
          have h2 := hW g1 hg1G _ h1; rw [hg1_e1] at h2
          exact ⟨hr0_mem, h1, h2⟩
        · change stdBasis 1 ∈ W at hr0_mem
          have h2 := hW g1 hg1G _ hr0_mem; rw [hg1_e1] at h2
          have h0 := hW g1 hg1G _ h2; rw [hg1_e2] at h0
          exact ⟨h0, hr0_mem, h2⟩
        · change stdBasis 2 ∈ W at hr0_mem
          have h0 := hW g1 hg1G _ hr0_mem; rw [hg1_e2] at h0
          have h1 := hW g1 hg1G _ h0; rw [hg1_e0] at h1
          exact ⟨h0, h1, hr0_mem⟩
      intro r; fin_cases r; exact h012.1; exact h012.2.1; exact h012.2.2
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • stdBasis 0 + x 1 • stdBasis 1 + x 2 • stdBasis 2 := by
      ext j; fin_cases j <;> simp [stdBasis_apply]
    rw [hx]
    exact W.add_mem (W.add_mem (W.smul_mem _ (hall_basis 0)) (W.smul_mem _ (hall_basis 1)))
      (W.smul_mem _ (hall_basis 2))

/-! Exact div-by-16 arithmetic for the icosahedron orbit of groupIco3. -/

def q5Div16 (x : Q5) : Q5 := (x.1 / 16, x.2 / 16)
def q5Div16Exact (x : Q5) : Bool := (x.1 % 16 == 0) && (x.2 % 16 == 0)
def q5QuatDiv16 (p : Q5Quat) : Q5Quat :=
  (q5Div16 p.1, q5Div16 p.2.1, q5Div16 p.2.2.1, q5Div16 p.2.2.2)
def q5QuatDiv16Exact (p : Q5Quat) : Bool :=
  q5Div16Exact p.1 && q5Div16Exact p.2.1 && q5Div16Exact p.2.2.1 && q5Div16Exact p.2.2.2

def icoV0Q5 : Q5Quat := ((0, 0), (-2, 0), (-1, 1), (0, 0))

def q5Conj3Raw (p : Q5Quat) : Q5Quat :=
  q5QuatMulRaw (q5QuatMulRaw p icoV0Q5) (q5QuatConj p)

def q5Conj3 (p : Q5Quat) : Q5Quat := q5QuatDiv16 (q5Conj3Raw p)
def q5Conj3Exact (p : Q5Quat) : Bool := q5QuatDiv16Exact (q5Conj3Raw p)

def ico12Q5 : List Q5Quat :=
  [(1 : ℤ), -1].flatMap fun s1 =>
    [(1 : ℤ), -1].flatMap fun s2 =>
      [ ((0, 0), (2 * s1, 0), (-s2, s2), (0, 0)),
        ((0, 0), (0, 0), (2 * s1, 0), (-s2, s2)),
        ((0, 0), (-s2, s2), (0, 0), (2 * s1, 0)) ]

def q5Any (P : Q5Quat → Bool) : List Q5Quat → Bool
  | [] => false
  | x :: xs => P x || q5Any P xs

lemma q5Any_iff (P : Q5Quat → Bool) (L : List Q5Quat) :
    q5Any P L = true ↔ ∃ x ∈ L, P x = true := by
  induction L with
  | nil => simp [q5Any]
  | cons a t ih => simp [q5Any, ih]

def q5AnyFast (P : Q5Quat → Bool) (L : List Q5Quat) : Bool :=
  q5Any P (L.take 30) || q5Any P ((L.drop 30).take 30) ||
  q5Any P ((L.drop 60).take 30) || q5Any P (L.drop 90)

lemma q5AnyFast_imp {P : Q5Quat → Bool} {L : List Q5Quat} (h : q5AnyFast P L = true) :
    ∃ x ∈ L, P x = true := by
  unfold q5AnyFast at h
  simp only [Bool.or_eq_true, q5Any_iff] at h
  rcases h with ((⟨x, hx, hP⟩ | ⟨x, hx, hP⟩) | ⟨x, hx, hP⟩) | ⟨x, hx, hP⟩
  · exact ⟨x, List.mem_of_mem_take hx, hP⟩
  · exact ⟨x, List.mem_of_mem_drop (List.mem_of_mem_take hx), hP⟩
  · exact ⟨x, List.mem_of_mem_drop (List.mem_of_mem_take hx), hP⟩
  · exact ⟨x, List.mem_of_mem_drop hx, hP⟩

noncomputable def evalQ5_16 (x : Q5) : ℝ := ((x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 5) / 16
noncomputable def evalQ5_64 (x : Q5) : ℝ := ((x.1 : ℝ) + (x.2 : ℝ) * Real.sqrt 5) / 64

noncomputable def evalQ5Quat_16 (p : Q5Quat) : Quaternion ℝ :=
  ⟨evalQ5_16 p.1, evalQ5_16 p.2.1, evalQ5_16 p.2.2.1, evalQ5_16 p.2.2.2⟩

lemma evalQ5_16_mul_raw (x y : Q5) :
    evalQ5_16 x * evalQ5 y = evalQ5_64 (q5MulRaw x y) := by
  simp only [evalQ5_16, evalQ5, evalQ5_64, q5MulRaw]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  push_cast
  ring_nf
  rw [h5]
  ring

lemma evalQ5_div16 {x : Q5} (h : q5Div16Exact x = true) :
    evalQ5 (q5Div16 x) = evalQ5_64 x := by
  simp only [q5Div16Exact, Bool.and_eq_true, beq_iff_eq] at h
  simp only [evalQ5, evalQ5_64, q5Div16]
  have h1 : (16 : ℤ) * (x.1 / 16) = x.1 := by omega
  have h2 : (16 : ℤ) * (x.2 / 16) = x.2 := by omega
  have h1r : (16 : ℝ) * ((x.1 / 16 : ℤ) : ℝ) = (x.1 : ℝ) := by exact_mod_cast h1
  have h2r : (16 : ℝ) * ((x.2 / 16 : ℤ) : ℝ) = (x.2 : ℝ) := by exact_mod_cast h2
  rw [← h1r, ← h2r]
  ring

lemma evalQ5Quat_mul_16 (p q : Q5Quat) :
    evalQ5Quat p * evalQ5Quat q = evalQ5Quat_16 (q5QuatMulRaw p q) := by
  ext
  · rw [Quaternion.re_mul]
    simp only [evalQ5Quat, evalQ5Quat_16, evalQ5_16, evalQ5_mul_raw, q5QuatMulRaw, q5Sub, q5Add]
    push_cast; ring
  · rw [Quaternion.imI_mul]
    simp only [evalQ5Quat, evalQ5Quat_16, evalQ5_16, evalQ5_mul_raw, q5QuatMulRaw, q5Sub, q5Add]
    push_cast; ring
  · rw [Quaternion.imJ_mul]
    simp only [evalQ5Quat, evalQ5Quat_16, evalQ5_16, evalQ5_mul_raw, q5QuatMulRaw, q5Sub, q5Add]
    push_cast; ring
  · rw [Quaternion.imK_mul]
    simp only [evalQ5Quat, evalQ5Quat_16, evalQ5_16, evalQ5_mul_raw, q5QuatMulRaw, q5Sub, q5Add]
    push_cast; ring

lemma evalQ5Quat_conj3 {p : Q5Quat} (h : q5Conj3Exact p = true) :
    evalQ5Quat p * evalQ5Quat icoV0Q5 * star (evalQ5Quat p) = evalQ5Quat (q5Conj3 p) := by
  rw [evalQ5Quat_mul_16, evalQ5Quat_conj]
  simp only [q5Conj3Exact, q5QuatDiv16Exact, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  ext
  · rw [Quaternion.re_mul]
    simp only [evalQ5Quat, evalQ5Quat_16, q5Conj3, q5QuatDiv16]
    rw [evalQ5_div16 h0, evalQ5_16_mul_raw, evalQ5_16_mul_raw, evalQ5_16_mul_raw, evalQ5_16_mul_raw]
    simp only [q5Conj3Raw, evalQ5_64, q5QuatMulRaw, q5Sub, q5Add]; push_cast; ring
  · rw [Quaternion.imI_mul]
    simp only [evalQ5Quat, evalQ5Quat_16, q5Conj3, q5QuatDiv16]
    rw [evalQ5_div16 h1, evalQ5_16_mul_raw, evalQ5_16_mul_raw, evalQ5_16_mul_raw, evalQ5_16_mul_raw]
    simp only [q5Conj3Raw, evalQ5_64, q5QuatMulRaw, q5Sub, q5Add]; push_cast; ring
  · rw [Quaternion.imJ_mul]
    simp only [evalQ5Quat, evalQ5Quat_16, q5Conj3, q5QuatDiv16]
    rw [evalQ5_div16 h2, evalQ5_16_mul_raw, evalQ5_16_mul_raw, evalQ5_16_mul_raw, evalQ5_16_mul_raw]
    simp only [q5Conj3Raw, evalQ5_64, q5QuatMulRaw, q5Sub, q5Add]; push_cast; ring
  · rw [Quaternion.imK_mul]
    simp only [evalQ5Quat, evalQ5Quat_16, q5Conj3, q5QuatDiv16]
    rw [evalQ5_div16 h3, evalQ5_16_mul_raw, evalQ5_16_mul_raw, evalQ5_16_mul_raw, evalQ5_16_mul_raw]
    simp only [q5Conj3Raw, evalQ5_64, q5QuatMulRaw, q5Sub, q5Add]; push_cast; ring

lemma icosian_conj3_exact_and_mem :
    ∀ p ∈ icosianList, q5Conj3Exact p = true ∧ q5Conj3 p ∈ ico12Q5 := by
  have h := q5All_chunked (P := fun p => q5Conj3Exact p && q5Mem (q5Conj3 p) ico12Q5)
    (L := icosianList) (by decide) (by decide) (by decide) (by decide)
  intro p hp
  have h2 := Bool.and_eq_true_iff.mp (h p hp)
  exact ⟨h2.1, (q5Mem_iff _ _).mp h2.2⟩

lemma ico12Q5_surj :
    ∀ w ∈ ico12Q5, ∃ p ∈ icosianList, q5Conj3 p = w := by
  have h : q5All (fun w => q5AnyFast (fun p => q5Conj3 p == w) icosianList) ico12Q5 = true := by
    decide
  intro w hw
  obtain ⟨p, hp, heq⟩ := q5AnyFast_imp ((q5All_iff _ _).mp h w hw)
  exact ⟨p, hp, beq_iff_eq.mp heq⟩

noncomputable def icoV0 : E 3 := vec3 (-(1 / 2)) ((goldenRatio - 1) / 2) 0

lemma evalQ5Quat_icoV0Q5 : evalQ5Quat icoV0Q5 = imToQuat icoV0 := by
  ext <;> simp [icoV0Q5, icoV0, evalQ5Quat, evalQ5, imToQuat, vec3, goldenRatio] <;> ring

lemma goldenRatio_pos : 0 < goldenRatio := by
  simp only [goldenRatio]
  have : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  linarith

lemma goldenRatio_inv_eq : 1 / (2 * goldenRatio) = (goldenRatio - 1) / 2 := by
  have hφ : goldenRatio ^ 2 = goldenRatio + 1 := by
    simp only [goldenRatio]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hpos := goldenRatio_pos
  field_simp [hpos.ne']
  linarith

lemma groupIco3_orbit_icoV0 :
    orbitSet groupIco3 icoV0 =
      (fun x : E 3 => (1 / (2 * goldenRatio)) • x) '' icosahedronVertices := by
  have hφpos := goldenRatio_pos
  have hφne : goldenRatio ≠ 0 := hφpos.ne'
  have hscale_eval : ∀ (s1 s2 : ℤ), (s1 = 1 ∨ s1 = -1) → (s2 = 1 ∨ s2 = -1) →
      evalQ5 (2 * s1, 0) = (1 / (2 * goldenRatio)) * ((s1 : ℝ) * goldenRatio) ∧
      evalQ5 (-s2, s2) = (1 / (2 * goldenRatio)) * (s2 : ℝ) := by
    intro s1 s2 hs1 hs2
    constructor
    · simp only [evalQ5]; push_cast; field_simp [hφne]; ring
    · rw [goldenRatio_inv_eq]; simp only [evalQ5, goldenRatio]; push_cast; ring
  have heval0 : evalQ5 (0, 0) = 0 := by simp [evalQ5]
  ext y
  simp only [orbitSet, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨g, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨hexact, hmem12⟩ := icosian_conj3_exact_and_mem p hp
    have hconj : conjAct3 (evalQ5Quat p) (evalQ5Quat_norm (icosian_norm1 p hp)) icoV0 =
        quatToIm (evalQ5Quat (q5Conj3 p)) := by
      rw [conjAct3_apply, ← evalQ5Quat_icoV0Q5, evalQ5Quat_conj3 hexact]
    rw [hconj]
    simp only [ico12Q5, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hmem12
    rcases hmem12 with ⟨s1, hs1, s2, hs2, hcase⟩
    have hse := hscale_eval s1 s2 hs1 hs2
    have hs1r : (s1 : ℝ) = 1 ∨ (s1 : ℝ) = -1 := by rcases hs1 with rfl | rfl <;> simp
    have hs2r : (s2 : ℝ) = 1 ∨ (s2 : ℝ) = -1 := by rcases hs2 with rfl | rfl <;> simp
    rcases hcase with hq | hq | hq
    · refine ⟨vec3 ((s1 : ℝ) * goldenRatio) (s2 : ℝ) 0,
        ⟨(s1 : ℝ), (s2 : ℝ), hs1r, hs2r, Or.inl rfl⟩, ?_⟩
      rw [hq]; ext i; fin_cases i <;>
        simp [quatToIm, evalQ5Quat, vec3, hse.1, hse.2, heval0]
    · refine ⟨vec3 0 ((s1 : ℝ) * goldenRatio) (s2 : ℝ),
        ⟨(s1 : ℝ), (s2 : ℝ), hs1r, hs2r, Or.inr (Or.inl rfl)⟩, ?_⟩
      rw [hq]; ext i; fin_cases i <;>
        simp [quatToIm, evalQ5Quat, vec3, hse.1, hse.2, heval0]
    · refine ⟨vec3 (s2 : ℝ) 0 ((s1 : ℝ) * goldenRatio),
        ⟨(s1 : ℝ), (s2 : ℝ), hs1r, hs2r, Or.inr (Or.inr rfl)⟩, ?_⟩
      rw [hq]; ext i; fin_cases i <;>
        simp [quatToIm, evalQ5Quat, vec3, hse.1, hse.2, heval0]
  · rintro ⟨v, ⟨s1r, s2r, hs1r, hs2r, hv⟩, rfl⟩
    let s1 : ℤ := if s1r = 1 then 1 else -1
    let s2 : ℤ := if s2r = 1 then 1 else -1
    have hs1_eq : (s1 : ℝ) = s1r := by
      rcases hs1r with rfl | rfl
      · simp [s1]
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [s1, hne]
    have hs2_eq : (s2 : ℝ) = s2r := by
      rcases hs2r with rfl | rfl
      · simp [s2]
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [s2, hne]
    have hs1 : s1 = 1 ∨ s1 = -1 := by
      rcases hs1r with rfl | rfl
      · left; simp [s1]
      · right
        have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [s1, hne]
    have hs2 : s2 = 1 ∨ s2 = -1 := by
      rcases hs2r with rfl | rfl
      · left; simp [s2]
      · right
        have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [s2, hne]
    have hse := hscale_eval s1 s2 hs1 hs2
    have hmem_of : ∀ w : Q5Quat,
        w = ((0, 0), (2 * s1, 0), (-s2, s2), (0, 0)) ∨
        w = ((0, 0), (0, 0), (2 * s1, 0), (-s2, s2)) ∨
        w = ((0, 0), (-s2, s2), (0, 0), (2 * s1, 0)) →
        w ∈ ico12Q5 := by
      intro w hw
      simp only [ico12Q5, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨s1, hs1, s2, hs2, hw⟩
    rcases hv with rfl | rfl | rfl
    · obtain ⟨p, hp, hcp⟩ := ico12Q5_surj _ (hmem_of _ (Or.inl rfl))
      have hexact := (icosian_conj3_exact_and_mem p hp).1
      refine ⟨conjAct3 (evalQ5Quat p) (evalQ5Quat_norm (icosian_norm1 p hp)), ⟨p, hp, rfl⟩, ?_⟩
      rw [conjAct3_apply, ← evalQ5Quat_icoV0Q5, evalQ5Quat_conj3 hexact, hcp]
      ext i; fin_cases i <;> simp [quatToIm, evalQ5Quat, vec3, hse.1, hse.2, heval0, hs1_eq, hs2_eq]
    · obtain ⟨p, hp, hcp⟩ := ico12Q5_surj _ (hmem_of _ (Or.inr (Or.inl rfl)))
      have hexact := (icosian_conj3_exact_and_mem p hp).1
      refine ⟨conjAct3 (evalQ5Quat p) (evalQ5Quat_norm (icosian_norm1 p hp)), ⟨p, hp, rfl⟩, ?_⟩
      rw [conjAct3_apply, ← evalQ5Quat_icoV0Q5, evalQ5Quat_conj3 hexact, hcp]
      ext i; fin_cases i <;> simp [quatToIm, evalQ5Quat, vec3, hse.1, hse.2, heval0, hs1_eq, hs2_eq]
    · obtain ⟨p, hp, hcp⟩ := ico12Q5_surj _ (hmem_of _ (Or.inr (Or.inr rfl)))
      have hexact := (icosian_conj3_exact_and_mem p hp).1
      refine ⟨conjAct3 (evalQ5Quat p) (evalQ5Quat_norm (icosian_norm1 p hp)), ⟨p, hp, rfl⟩, ?_⟩
      rw [conjAct3_apply, ← evalQ5Quat_icoV0Q5, evalQ5Quat_conj3 hexact, hcp]
      ext i; fin_cases i <;> simp [quatToIm, evalQ5Quat, vec3, hse.1, hse.2, heval0, hs1_eq, hs2_eq]

lemma groupIco3_stab_icoV0_ge_five : 5 ≤ (pointStab groupIco3 icoV0).ncard := by
  have hg2_mem : icosianG2 ∈ icosianList := by decide
  let q2 : Quaternion ℝ := evalQ5Quat icosianG2
  have hq2_norm : ‖q2‖ = 1 := evalQ5Quat_norm (icosian_norm1 _ hg2_mem)
  let g2 : O 3 := conjAct3 q2 hq2_norm
  have hg2G : g2 ∈ groupIco3 := ⟨icosianG2, hg2_mem, rfl⟩
  have hg2_fix : g2 icoV0 = icoV0 := by
    have hexact := (icosian_conj3_exact_and_mem icosianG2 hg2_mem).1
    have hval : q5Conj3 icosianG2 = icoV0Q5 := by decide
    rw [show g2 icoV0 = conjAct3 (evalQ5Quat icosianG2) _ icoV0 from rfl,
      conjAct3_apply, ← evalQ5Quat_icoV0Q5, evalQ5Quat_conj3 hexact, hval,
      evalQ5Quat_icoV0Q5, quatToIm_imToQuat]
  -- 5 powers of icosianG2 in Q5Quat
  let p0 : Q5Quat := ((4, 0), (0, 0), (0, 0), (0, 0))
  let p1 : Q5Quat := icosianG2
  let p2 : Q5Quat := ((-1, 1), (-1, -1), (2, 0), (0, 0))
  let p3 : Q5Quat := ((1, -1), (-1, -1), (2, 0), (0, 0))
  let p4 : Q5Quat := ((-1, -1), (-2, 0), (-1, 1), (0, 0))
  have hm0 : p0 ∈ icosianList := by decide
  have hm1 : p1 ∈ icosianList := hg2_mem
  have hm2 : p2 ∈ icosianList := by decide
  have hm3 : p3 ∈ icosianList := by decide
  have hm4 : p4 ∈ icosianList := by decide
  let pOf : Fin 5 → Q5Quat := fun k => match k.val with
    | 0 => p0
    | 1 => p1
    | 2 => p2
    | 3 => p3
    | _ => p4
  have hpmem : ∀ k : Fin 5, pOf k ∈ icosianList := by
    intro k; fin_cases k <;> assumption
  have hmul12 : evalQ5Quat p1 * evalQ5Quat p1 = evalQ5Quat p2 := by
    have he : q5QuatMulExact p1 p1 = true := by decide
    have hv : q5QuatMul p1 p1 = p2 := by decide
    rw [evalQ5Quat_mul he, hv]
  have hmul23 : evalQ5Quat p2 * evalQ5Quat p1 = evalQ5Quat p3 := by
    have he : q5QuatMulExact p2 p1 = true := by decide
    have hv : q5QuatMul p2 p1 = p3 := by decide
    rw [evalQ5Quat_mul he, hv]
  have hmul34 : evalQ5Quat p3 * evalQ5Quat p1 = evalQ5Quat p4 := by
    have he : q5QuatMulExact p3 p1 = true := by decide
    have hv : q5QuatMul p3 p1 = p4 := by decide
    rw [evalQ5Quat_mul he, hv]
  have hg2_2 : g2 ^ 2 = conjAct3 (evalQ5Quat p2) (evalQ5Quat_norm (icosian_norm1 _ hm2)) := by
    rw [pow_two]
    have h12n : ‖evalQ5Quat p1 * evalQ5Quat p1‖ = 1 := by
      rw [hmul12]; exact evalQ5Quat_norm (icosian_norm1 _ hm2)
    change conjAct3 (evalQ5Quat p1) _ * conjAct3 (evalQ5Quat p1) _ = _
    rw [← conjAct3_mul _ _ h12n]
    ext v i; simp only [conjAct3_apply, hmul12]
  have hg2_3 : g2 ^ 3 = conjAct3 (evalQ5Quat p3) (evalQ5Quat_norm (icosian_norm1 _ hm3)) := by
    rw [pow_succ, hg2_2]
    have h23n : ‖evalQ5Quat p2 * evalQ5Quat p1‖ = 1 := by
      rw [hmul23]; exact evalQ5Quat_norm (icosian_norm1 _ hm3)
    change conjAct3 (evalQ5Quat p2) _ * conjAct3 (evalQ5Quat p1) _ = _
    rw [← conjAct3_mul _ _ h23n]
    ext v i; simp only [conjAct3_apply, hmul23]
  have hg2_4 : g2 ^ 4 = conjAct3 (evalQ5Quat p4) (evalQ5Quat_norm (icosian_norm1 _ hm4)) := by
    rw [pow_succ, hg2_3]
    have h34n : ‖evalQ5Quat p3 * evalQ5Quat p1‖ = 1 := by
      rw [hmul34]; exact evalQ5Quat_norm (icosian_norm1 _ hm4)
    change conjAct3 (evalQ5Quat p3) _ * conjAct3 (evalQ5Quat p1) _ = _
    rw [← conjAct3_mul _ _ h34n]
    ext v i; simp only [conjAct3_apply, hmul34]
  have hq2_pow : ∀ k : Fin 5, g2 ^ k.val =
      conjAct3 (evalQ5Quat (pOf k)) (evalQ5Quat_norm (icosian_norm1 _ (hpmem k))) := by
    intro k; fin_cases k
    · change (1 : O 3) = conjAct3 (evalQ5Quat p0) _
      ext v i
      change v i = (conjAct3 (evalQ5Quat p0) _ v) i
      rw [conjAct3_apply, evalQ5Quat_one, star_one, one_mul, mul_one, quatToIm_imToQuat]
    · exact pow_one g2
    · exact hg2_2
    · exact hg2_3
    · exact hg2_4
  have h5_bounds : 2 < Real.sqrt 5 ∧ Real.sqrt 5 < 3 := by
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    constructor <;> nlinarith only [h5, Real.sqrt_nonneg 5]
  have hpOf_re : ∀ k : Fin 5, (evalQ5Quat (pOf k)).re =
      match k.val with
      | 0 => 1
      | 1 => (1 + Real.sqrt 5) / 4
      | 2 => (-1 + Real.sqrt 5) / 4
      | 3 => (1 - Real.sqrt 5) / 4
      | _ => (-1 - Real.sqrt 5) / 4 := by
    intro k; fin_cases k <;> (simp only [pOf, p0, p1, p2, p3, p4, icosianG2, evalQ5Quat, evalQ5]; push_cast; ring)
  have hpOf_imI : ∀ k : Fin 5, (evalQ5Quat (pOf k)).imI =
      match k.val with
      | 0 => 0
      | 1 => -(1 / 2)
      | 2 => (-1 - Real.sqrt 5) / 4
      | 3 => (-1 - Real.sqrt 5) / 4
      | _ => -(1 / 2) := by
    intro k; fin_cases k <;> (simp only [pOf, p0, p1, p2, p3, p4, icosianG2, evalQ5Quat, evalQ5]; push_cast; ring)
  have hinj : Function.Injective (fun k : Fin 5 => g2 ^ k.val) := by
    intro k1 k2 heq
    dsimp only at heq
    rw [hq2_pow k1, hq2_pow k2, conjAct3_eq_iff] at heq
    rcases heq with h | h
    · have hre := congr_arg (fun q : Quaternion ℝ => q.re) h
      rw [hpOf_re k1, hpOf_re k2] at hre
      fin_cases k1 <;> fin_cases k2 <;>
        (simp only at hre; first | rfl | linarith only [hre, h5_bounds.1, h5_bounds.2])
    · exfalso
      have hre : (evalQ5Quat (pOf k1)).re = -(evalQ5Quat (pOf k2)).re :=
        congr_arg (fun q : Quaternion ℝ => q.re) h
      have him : (evalQ5Quat (pOf k1)).imI = -(evalQ5Quat (pOf k2)).imI :=
        congr_arg (fun q : Quaternion ℝ => q.imI) h
      rw [hpOf_re k1, hpOf_re k2] at hre
      rw [hpOf_imI k1, hpOf_imI k2] at him
      fin_cases k1 <;> fin_cases k2 <;>
        (simp only at hre him; linarith only [hre, him, h5_bounds.1, h5_bounds.2])
  have hsub : Set.range (fun k : Fin 5 => g2 ^ k.val) ⊆ pointStab groupIco3 icoV0 := by
    rintro _ ⟨k, rfl⟩
    exact ⟨groupIco3.pow_mem hg2G k.val, pow_fix hg2_fix k.val⟩
  have hcard5 : (Set.range (fun k : Fin 5 => g2 ^ k.val)).ncard = 5 := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
    simp [Nat.card_eq_fintype_card]
  have hSfin : (pointStab groupIco3 icoV0).Finite := groupIco3_finite.subset (fun _ h => h.1)
  exact hcard5 ▸ Set.ncard_le_ncard hsub hSfin

lemma groupIco3_properties :
    HasMaxStab groupIco3 icoV0 ∧
    IsSimilar (convexHull ℝ canonicalIcoVerts) icosahedron := by
  have hv0_ne : icoV0 ≠ 0 := by
    intro h
    have := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [icoV0, vec3] at this
  have hv0_pos : 0 < ‖icoV0‖ := norm_pos_iff.mpr hv0_ne
  let u0 : E 3 := ‖icoV0‖⁻¹ • icoV0
  have hu0_norm : ‖u0‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0_pos), inv_mul_cancel₀ hv0_pos.ne']
  have hstab_eq : ∀ g : O 3, g u0 = u0 ↔ g icoV0 = icoV0 := by
    intro g
    simp only [u0, map_smul]
    exact smul_right_inj (inv_ne_zero hv0_pos.ne')
  have hstab_u0_eq : pointStab groupIco3 u0 = pointStab groupIco3 icoV0 := by
    ext g; simp only [pointStab, Set.mem_ofPred_eq, hstab_eq]
  have hstab_u0_ge5 : 5 ≤ (pointStab groupIco3 u0).ncard := by
    rw [hstab_u0_eq]; exact groupIco3_stab_icoV0_ge_five
  have hrot_eq : rotSubgroup groupIco3 = groupIco3 := by
    ext g; exact ⟨fun h => h.1, fun hg => ⟨hg, groupIco3_det g hg⟩⟩
  obtain ⟨p1, p2, p3, hp1, hp2, hp3, hcov, _, _, _, hcases⟩ :=
    irreducible_rotSubgroup_cases groupIco3_finite groupIco3_irreducible
  rw [hrot_eq] at hp1 hp2 hp3 hcov hcases
  have hu0_pole : u0 ∈ so3Poles groupIco3 := by
    have hSfin : (pointStab groupIco3 u0).Finite := groupIco3_finite.subset (fun _ h => h.1)
    have hdiff : (pointStab groupIco3 u0 \ {1}).ncard = (pointStab groupIco3 u0).ncard - 1 := by
      rw [ncard_sdiff_of_subset (Set.singleton_subset_iff.mpr
        (show (1 : O 3) ∈ pointStab groupIco3 u0 from ⟨groupIco3.one_mem, rfl⟩)) hSfin,
        Set.ncard_singleton]
    obtain ⟨g, hg⟩ := (Set.ncard_pos hSfin.sdiff).mp (by omega : 0 < (pointStab groupIco3 u0 \ {1}).ncard)
    exact ⟨hu0_norm, g, hg.1.1, hg.2, hg.1.2⟩
  have hstab_on_orb : ∀ p q : E 3, q ∈ orbitSet groupIco3 p →
      (pointStab groupIco3 q).ncard = (pointStab groupIco3 p).ncard := by
    rintro p _ ⟨g, hg, rfl⟩
    exact pointStab_conj_ncard
      (fun x hx => groupIco3.mul_mem (groupIco3.mul_mem hg hx) (groupIco3.inv_mem hg))
      (fun x hx => groupIco3.mul_mem (groupIco3.mul_mem (groupIco3.inv_mem hg) hx) hg) p
  -- Extract the {2, 3, 5} case (the other two have max stab <= 4 < 5)
  have h60_case : (groupIco3 : Set (O 3)).ncard = 60 ∧
      (pointStab groupIco3 p1).ncard = 2 ∧
      (pointStab groupIco3 p2).ncard = 3 ∧
      (pointStab groupIco3 p3).ncard = 5 := by
    have hu0_mem := hcov ▸ hu0_pole
    rcases hcases with ⟨_, h1, h2, h3⟩ | ⟨_, h1, h2, h3⟩ | h60
    · rcases hu0_mem with (hu | hu) | hu <;>
        have := hstab_on_orb _ _ hu <;> omega
    · rcases hu0_mem with (hu | hu) | hu <;>
        have := hstab_on_orb _ _ hu <;> omega
    · exact h60
  rcases h60_case with ⟨hcard60, hst1, hst2, hst3⟩
  have hu0_in_p3 : u0 ∈ orbitSet groupIco3 p3 := by
    have hu0_mem := hcov ▸ hu0_pole
    rcases hu0_mem with (hu | hu) | hu
    · have := hstab_on_orb _ _ hu; omega
    · have := hstab_on_orb _ _ hu; omega
    · exact hu
  have hu0_stab5 : (pointStab groupIco3 u0).ncard = 5 := by
    rw [hstab_on_orb _ _ hu0_in_p3, hst3]
  have hu0_orb12 : (orbitSet groupIco3 u0).ncard = 12 := by
    have hos := orbitSet_stabilizer_ncard groupIco3_finite u0
    rw [hcard60, hu0_stab5] at hos; omega
  have hu0_orb_eq : orbitSet groupIco3 u0 = orbitSet groupIco3 p3 := by
    rcases hu0_in_p3 with ⟨g0, hg0, hg0p⟩
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨g * g0, groupIco3.mul_mem hg hg0, by change g (g0 p3) = g u0; rw [hg0p]⟩
    · rintro ⟨g, hg, rfl⟩; exact ⟨g * g0⁻¹, groupIco3.mul_mem hg (groupIco3.inv_mem hg0), by
        change g (g0.symm u0) = g p3; rw [← hg0p, LinearIsometryEquiv.symm_apply_apply]⟩
  have hu0_neg_closed : ∀ q ∈ orbitSet groupIco3 u0, -q ∈ orbitSet groupIco3 u0 := by
    intro q hq
    have hq_norm : ‖q‖ = 1 := by rcases hq with ⟨g, _, rfl⟩; rw [g.norm_map, hu0_norm]
    have hq_st5 : (pointStab groupIco3 q).ncard = 5 := by rw [hstab_on_orb _ _ hq, hu0_stab5]
    have hnq_st : pointStab groupIco3 (-q) = pointStab groupIco3 q := by
      ext g; simp only [pointStab, Set.mem_ofPred_eq, map_neg, neg_inj]
    have hnq_pole : -q ∈ so3Poles groupIco3 := by
      have hSfin : (pointStab groupIco3 (-q)).Finite := groupIco3_finite.subset (fun _ h => h.1)
      have hdiff : (pointStab groupIco3 (-q) \ {1}).ncard = 4 := by
        rw [ncard_sdiff_of_subset (Set.singleton_subset_iff.mpr
          (show (1 : O 3) ∈ pointStab groupIco3 (-q) from ⟨groupIco3.one_mem, rfl⟩)) hSfin,
          hnq_st, hq_st5, Set.ncard_singleton]
      obtain ⟨g, hg⟩ := (Set.ncard_pos hSfin.sdiff).mp (by omega : 0 < (pointStab groupIco3 (-q) \ {1}).ncard)
      exact ⟨by rw [norm_neg, hq_norm], g, hg.1.1, hg.2, hg.1.2⟩
    have hnq_mem := hcov ▸ hnq_pole
    rw [hu0_orb_eq]
    rcases hnq_mem with (h | h) | h
    · have := hstab_on_orb _ _ h; rw [hnq_st] at this; omega
    · have := hstab_on_orb _ _ h; rw [hnq_st] at this; omega
    · exact h
  -- Part 1: HasMaxStab groupIco3 icoV0
  have hmax : HasMaxStab groupIco3 icoV0 := by
    refine ⟨hv0_ne, fun y hy => ?_⟩
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    let uy : E 3 := ‖y‖⁻¹ • y
    have huy_norm : ‖uy‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hypos), inv_mul_cancel₀ hypos.ne']
    have hsy_eq : pointStab groupIco3 uy = pointStab groupIco3 y := by
      ext g; simp only [pointStab, Set.mem_ofPred_eq, uy, map_smul, smul_right_inj (inv_ne_zero hypos.ne')]
    rw [← hstab_u0_eq, hu0_stab5, ← hsy_eq]
    by_cases hpole : uy ∈ so3Poles groupIco3
    · rcases (hcov ▸ hpole) with (h | h) | h <;>
        have := hstab_on_orb _ _ h <;> omega
    · have hsub1 : pointStab groupIco3 uy ⊆ {1} := by
        intro g ⟨hg, hgy⟩
        by_contra hg1
        exact hpole ⟨huy_norm, g, hg, hg1, hgy⟩
      have := Set.ncard_le_ncard hsub1 (Set.finite_singleton 1)
      rw [Set.ncard_singleton] at this; omega
  -- Part 2: IsSimilar (convexHull ℝ canonicalIcoVerts) icosahedron
  have hsim_can : IsSimilar (convexHull ℝ (orbitSet groupIco3 u0)) (convexHull ℝ canonicalIcoVerts) :=
    orbit_icosahedron_canonical groupIco3_finite groupIco3_det hu0_norm hu0_orb12 hu0_stab5 hu0_neg_closed
  have hsim_ico : IsSimilar (convexHull ℝ (orbitSet groupIco3 u0)) icosahedron := by
    have hverts : icosahedronVertices =
        (fun x : E 3 => (2 * goldenRatio * ‖icoV0‖) • (1 : O 3) x + 0) '' orbitSet groupIco3 u0 := by
      have horb_u0 : orbitSet groupIco3 u0 = (fun x : E 3 => ‖icoV0‖⁻¹ • x) '' orbitSet groupIco3 icoV0 := by
        ext z; simp only [orbitSet, Set.mem_ofPred_eq, Set.mem_image, u0, map_smul]
        constructor
        · rintro ⟨g, hg, rfl⟩; exact ⟨g icoV0, ⟨g, hg, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g, hg, rfl⟩
      rw [horb_u0, groupIco3_orbit_icoV0]
      have hφpos := goldenRatio_pos
      ext z
      simp only [Set.mem_image, add_zero]
      constructor
      · intro hz
        refine ⟨‖icoV0‖⁻¹ • ((1 / (2 * goldenRatio)) • z),
          ⟨(1 / (2 * goldenRatio)) • z, ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
        change (2 * goldenRatio * ‖icoV0‖) • (‖icoV0‖⁻¹ • ((1 / (2 * goldenRatio)) • z)) = z
        rw [smul_smul, smul_smul]
        have hc : 2 * goldenRatio * ‖icoV0‖ * ‖icoV0‖⁻¹ * (1 / (2 * goldenRatio)) = 1 := by
          field_simp [hφpos.ne', hv0_pos.ne']
        rw [hc, one_smul]
      · rintro ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
        change (2 * goldenRatio * ‖icoV0‖) • (‖icoV0‖⁻¹ • ((1 / (2 * goldenRatio)) • w)) ∈ icosahedronVertices
        rw [smul_smul, smul_smul]
        have hc : 2 * goldenRatio * ‖icoV0‖ * ‖icoV0‖⁻¹ * (1 / (2 * goldenRatio)) = 1 := by
          field_simp [hφpos.ne', hv0_pos.ne']
        rw [hc, one_smul]; exact hw
    exact isSimilar_of_vertices (mul_pos (mul_pos two_pos goldenRatio_pos) hv0_pos) 1 0 hverts
  exact ⟨hmax, isSimilar_trans (isSimilar_symm hsim_can) hsim_ico⟩

lemma canonicalIco_similar_icosahedron :
    IsSimilar (convexHull ℝ canonicalIcoVerts) icosahedron :=
  groupIco3_properties.2

lemma recover_icosahedron_and_dodecahedron :
    ∃ (Γ : Subgroup (O 3)) (x : E 3),
      (Γ : Set (O 3)).Finite ∧ IsIrreducible Γ ∧ HasMaxStab Γ x ∧
      IsSimilar (orbitHull Γ x) icosahedron ∧
      IsSimilar (polarDual (orbitHull Γ x)) dodecahedron := by
  refine ⟨groupIco3, icoV0, groupIco3_finite, groupIco3_irreducible, groupIco3_properties.1, ?_, ?_⟩
  · have hverts : icosahedronVertices =
        (fun x : E 3 => (2 * goldenRatio) • (1 : O 3) x + 0) '' orbitSet groupIco3 icoV0 := by
      rw [groupIco3_orbit_icoV0]
      have hφpos := goldenRatio_pos
      ext z; simp only [Set.mem_image, add_zero]
      constructor
      · intro hz
        refine ⟨(1 / (2 * goldenRatio)) • z, ⟨z, hz, rfl⟩, ?_⟩
        change (2 * goldenRatio) • ((1 / (2 * goldenRatio)) • z) = z
        rw [smul_smul, show 2 * goldenRatio * (1 / (2 * goldenRatio)) = 1 by field_simp [hφpos.ne'],
          one_smul]
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        change (2 * goldenRatio) • ((1 / (2 * goldenRatio)) • w) ∈ icosahedronVertices
        rw [smul_smul, show 2 * goldenRatio * (1 / (2 * goldenRatio)) = 1 by field_simp [hφpos.ne'],
          one_smul]; exact hw
    exact isSimilar_of_vertices (mul_pos two_pos goldenRatio_pos) 1 0 hverts
  · have hcentered : icosahedron =
        (fun x : E 3 => (2 * goldenRatio) • (1 : O 3) x) '' orbitHull groupIco3 icoV0 := by
      have hφpos := goldenRatio_pos
      let f : E 3 →ᵃ[ℝ] E 3 := ((2 * goldenRatio) • (1 : O 3).toLinearMap).toAffineMap
      have hf_eq : ∀ x : E 3, f x = (2 * goldenRatio) • (1 : O 3) x := fun _ => rfl
      have hverts : icosahedronVertices = f '' orbitSet groupIco3 icoV0 := by
        rw [groupIco3_orbit_icoV0]
        ext z; simp only [Set.mem_image, hf_eq]
        constructor
        · intro hz
          refine ⟨(1 / (2 * goldenRatio)) • z, ⟨z, hz, rfl⟩, ?_⟩
          change (2 * goldenRatio) • ((1 / (2 * goldenRatio)) • z) = z
          rw [smul_smul, show 2 * goldenRatio * (1 / (2 * goldenRatio)) = 1 by field_simp [hφpos.ne'],
            one_smul]
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
          change (2 * goldenRatio) • ((1 / (2 * goldenRatio)) • w) ∈ icosahedronVertices
          rw [smul_smul, show 2 * goldenRatio * (1 / (2 * goldenRatio)) = 1 by field_simp [hφpos.ne'],
            one_smul]; exact hw
      rw [icosahedron, hverts, ← AffineMap.image_convexHull]
      rfl
    exact isSimilar_polarDual_of_centered (mul_pos two_pos goldenRatio_pos) 1 hcentered

/-! #### E6: Part 1 — Every max-stabilizer orbit of a finite irreducible Γ <= O(3) is Platonic -/

lemma stab_index_le_two {Γ : Subgroup (O 3)} (hΓfin : (Γ : Set (O 3)).Finite) (v : E 3) :
    (pointStab Γ v).ncard = (pointStab (rotSubgroup Γ) v).ncard ∨
    (pointStab Γ v).ncard = 2 * (pointStab (rotSubgroup Γ) v).ncard := by
  classical
  let S := pointStab Γ v
  let SH := pointStab (rotSubgroup Γ) v
  have hSfin : S.Finite := hΓfin.subset (fun _ h => h.1)
  have hSH_sub : SH ⊆ S := fun _ h => ⟨h.1.1, h.2⟩
  have hSHfin : SH.Finite := hSfin.subset hSH_sub
  by_cases hneg : ∃ g0 ∈ S, detO g0 = -1
  · right
    rcases hneg with ⟨g0, hg0S, hd0⟩
    let Sneg : Set (O 3) := {g ∈ S | detO g = -1}
    have hSneg_fin : Sneg.Finite := hSfin.subset (fun _ h => h.1)
    have hdisj : Disjoint SH Sneg := by
      rw [Set.disjoint_left]
      intro g hg1 hg2
      have h1 : detO g = 1 := hg1.1.2
      have h2 : detO g = -1 := hg2.2
      linarith
    have hunion : S = SH ∪ Sneg := by
      ext g; constructor
      · intro hg
        rcases detO_eq_one_or_neg_one g with hd | hd
        · exact Or.inl ⟨⟨hg.1, hd⟩, hg.2⟩
        · exact Or.inr ⟨hg, hd⟩
      · rintro (hg | hg); exact hSH_sub hg; exact hg.1
    have hbij : Sneg = (fun h : O 3 => g0 * h) '' SH := by
      ext g; simp only [Set.mem_image]
      constructor
      · intro ⟨hgS, hdg⟩
        refine ⟨g0⁻¹ * g, ⟨⟨Γ.mul_mem (Γ.inv_mem hg0S.1) hgS.1, ?_⟩, ?_⟩, by simp⟩
        · rw [detO_mul, detO_inv, hd0, hdg]; norm_num
        · change g0.symm (g v) = v
          conv_lhs => rw [hgS.2, ← hg0S.2]
          exact LinearIsometryEquiv.symm_apply_apply g0 v
      · rintro ⟨h, ⟨⟨hhΓ, hdh⟩, hhv⟩, rfl⟩
        refine ⟨⟨Γ.mul_mem hg0S.1 hhΓ, ?_⟩, ?_⟩
        · change g0 (h v) = v; rw [hhv, hg0S.2]
        · rw [detO_mul, hd0, hdh]; norm_num
    have hcard_neg : Sneg.ncard = SH.ncard := by
      rw [hbij, Set.ncard_image_of_injective _ (fun _ _ h => mul_left_cancel h)]
    change S.ncard = 2 * SH.ncard
    rw [hunion, Set.ncard_union_eq hdisj hSHfin hSneg_fin, hcard_neg]; omega
  · left
    push Not at hneg
    have heq : S = SH := by
      ext g; constructor
      · intro hg
        rcases detO_eq_one_or_neg_one g with hd | hd
        · exact ⟨⟨hg.1, hd⟩, hg.2⟩
        · exact absurd hd (hneg g hg)
      · exact fun hg => hSH_sub hg
    change S.ncard = SH.ncard
    rw [heq]

lemma part1_platonic_solid (Γ : Subgroup (O 3)) (hΓfin : (Γ : Set (O 3)).Finite)
    (hΓirr : IsIrreducible Γ) (x : E 3) (hmax : HasMaxStab Γ x) :
    IsPlatonicSolid (orbitHull Γ x) := by
  classical
  have hx0 : x ≠ 0 := hmax.1
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  let u : E 3 := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']
  have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
  have hstab_u_eq : pointStab Γ u = pointStab Γ x := by
    ext g; simp only [pointStab, Set.mem_ofPred_eq, u, map_smul, smul_right_inj (inv_ne_zero hxpos.ne')]
  have hmax_u : HasMaxStab Γ u := ⟨hu_ne, fun y hy => by rw [hstab_u_eq]; exact hmax.2 y hy⟩
  have hsim_xu : IsSimilar (orbitHull Γ x) (convexHull ℝ (orbitSet Γ u)) := by
    have hverts : orbitSet Γ u = (fun y : E 3 => ‖x‖⁻¹ • (1 : O 3) y + 0) '' orbitSet Γ x := by
      ext z; simp only [orbitSet, Set.mem_ofPred_eq, Set.mem_image, add_zero, u, map_smul]
      constructor
      · rintro ⟨g, hg, rfl⟩; exact ⟨g x, ⟨g, hg, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g, hg, rfl⟩
    exact isSimilar_of_vertices (inv_pos.mpr hxpos) 1 0 hverts
  -- It suffices to show IsPlatonicSolid (convexHull ℝ (orbitSet Γ u))
  suffices hplat_u : IsPlatonicSolid (convexHull ℝ (orbitSet Γ u)) by
    rcases hplat_u with h | h | h | h | h
    · exact Or.inl (isSimilar_trans hsim_xu h)
    · exact Or.inr (Or.inl (isSimilar_trans hsim_xu h))
    · exact Or.inr (Or.inr (Or.inl (isSimilar_trans hsim_xu h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (isSimilar_trans hsim_xu h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (isSimilar_trans hsim_xu h))))
  have hH_idx := rotSubgroup_index_le_two hΓfin
  obtain ⟨p1, p2, p3, hp1, hp2, hp3, hcov, hd12, hd13, hd23, hcases⟩ :=
    irreducible_rotSubgroup_cases hΓfin hΓirr
  set H := rotSubgroup Γ
  have hHfin : (H : Set (O 3)).Finite := hΓfin.subset (fun _ h => h.1)
  have hHso : ∀ h ∈ H, detO h = 1 := fun _ h => h.2
  -- Helper lemmas on H-stabilizer and Γ-action on so3Poles H
  have hHstab_conj : ∀ g ∈ Γ, ∀ q : E 3,
      (pointStab H (g q)).ncard = (pointStab H q).ncard := fun g hg q =>
    pointStab_conj_ncard
      (fun _ hh => rotSubgroup_normal hg hh)
      (fun _ hh => rotSubgroup_normal (Γ.inv_mem hg) hh) q
  have hHstab_on_orb : ∀ p q : E 3, q ∈ orbitSet H p →
      (pointStab H q).ncard = (pointStab H p).ncard := by
    rintro p _ ⟨h, hh, rfl⟩
    exact hHstab_conj h hh.1 p
  have hΓ_pres_poles : ∀ g ∈ Γ, ∀ q ∈ so3Poles H, g q ∈ so3Poles H := by
    intro g hg q ⟨hqn, h, hhH, hh1, hhq⟩
    refine ⟨by rw [g.norm_map, hqn], g * h * g⁻¹, rotSubgroup_normal hg hhH, ?_, ?_⟩
    · intro heq; apply hh1
      calc h = g⁻¹ * (g * h * g⁻¹) * g := by simp [mul_assoc]
        _ = g⁻¹ * 1 * g := by rw [heq]
        _ = 1 := by simp
    · change g (h (g.symm (g q))) = g q
      rw [LinearIsometryEquiv.symm_apply_apply, hhq]
  have hneg_pole : ∀ q ∈ so3Poles H, -q ∈ so3Poles H ∧
      (pointStab H (-q)).ncard = (pointStab H q).ncard := by
    intro q ⟨hqn, h, hhH, hh1, hhq⟩
    refine ⟨⟨by rw [norm_neg, hqn], h, hhH, hh1, by rw [map_neg, hhq]⟩, ?_⟩
    congr 1; ext g; simp only [pointStab, Set.mem_ofPred_eq, map_neg, neg_inj]
  have hstab_H_le_Γ : ∀ v : E 3, (pointStab H v).ncard ≤ (pointStab Γ v).ncard := by
    intro v
    exact Set.ncard_le_ncard (fun _ h => ⟨h.1.1, h.2⟩) (hΓfin.subset (fun _ h => h.1))
  have hstab_Γ_le_2H : ∀ v : E 3, (pointStab Γ v).ncard ≤ 2 * (pointStab H v).ncard := by
    intro v
    have hidx := stab_index_le_two hΓfin v
    change (pointStab Γ v).ncard = (pointStab H v).ncard ∨
      (pointStab Γ v).ncard = 2 * (pointStab H v).ncard at hidx
    rcases hidx with h | h <;> omega
  have hstab_Γ_eq_H : (Γ : Set (O 3)).ncard = (H : Set (O 3)).ncard →
      ∀ v : E 3, (pointStab Γ v).ncard = (pointStab H v).ncard ∧ orbitSet Γ v = orbitSet H v := by
    intro hcard_eq v
    have hΓeqH : (Γ : Set (O 3)) = (H : Set (O 3)) :=
      (Set.eq_of_subset_of_ncard_le (fun _ h => h.1) (by omega) hΓfin).symm
    have hmem_iff : ∀ g : O 3, g ∈ Γ ↔ g ∈ H := fun g => Set.ext_iff.mp hΓeqH g
    refine ⟨?_, ?_⟩
    · congr 1; ext g; simp only [pointStab, Set.mem_ofPred_eq, hmem_iff]
    · ext y; simp only [orbitSet, Set.mem_ofPred_eq, hmem_iff]
  have horb_eq_of_mem : ∀ (K : Subgroup (O 3)) (p q : E 3), q ∈ orbitSet K p →
      orbitSet K q = orbitSet K p := by
    rintro K p _ ⟨g0, hg0, rfl⟩
    ext y
    constructor
    · rintro ⟨g, hg, rfl⟩; exact ⟨g * g0, K.mul_mem hg hg0, rfl⟩
    · rintro ⟨g, hg, rfl⟩; exact ⟨g * g0⁻¹, K.mul_mem hg (K.inv_mem hg0), by
        change g (g0.symm (g0 p)) = g p; rw [LinearIsometryEquiv.symm_apply_apply]⟩
  -- Helper: u must lie in so3Poles H (since p2 has H-stab 3 > 2 >= max non-pole Γ-stab)
  have hu_pole : u ∈ so3Poles H := by
    have hp2_ne : p2 ≠ 0 := by intro h; have := hp2.1; rw [h, norm_zero] at this; norm_num at this
    have hp2_ge3 : 3 ≤ (pointStab H p2).ncard := by
      rcases hcases with ⟨_, _, h2, _⟩ | ⟨_, _, h2, _⟩ | ⟨_, _, h2, _⟩ <;> omega
    have hu_ge3 : 3 ≤ (pointStab Γ u).ncard :=
      le_trans (le_trans hp2_ge3 (hstab_H_le_Γ p2)) (hmax_u.2 p2 hp2_ne)
    by_contra hnot
    have hsub1 : pointStab H u ⊆ {1} := by
      intro g ⟨hg, hgu⟩
      by_contra hg1
      exact hnot ⟨hu_norm, g, hg, hg1, hgu⟩
    have hle1 : (pointStab H u).ncard ≤ 1 := by
      have := Set.ncard_le_ncard hsub1 (Set.finite_singleton 1)
      rwa [Set.ncard_singleton] at this
    have := hstab_Γ_le_2H u
    omega
  -- Helper for a unique H-orbit of stabilizer size m: it is Γ-invariant and neg-closed!
  have hunique_orbit : ∀ (p : E 3) (m : ℕ), p ∈ so3Poles H →
      (∀ q ∈ so3Poles H, (pointStab H q).ncard = m ↔ q ∈ orbitSet H p) →
      (∀ q ∈ orbitSet H p, orbitSet Γ q = orbitSet H p) ∧
      (∀ q ∈ orbitSet H p, -q ∈ orbitSet H p) := by
    intro p m _ huniq
    have hinv : ∀ q ∈ orbitSet H p, ∀ g ∈ Γ, g q ∈ orbitSet H p := by
      intro q hq g hg
      have hqP : q ∈ so3Poles H := by
        rcases hq with ⟨h, hh, rfl⟩
        exact hΓ_pres_poles h hh.1 p (by assumption)
      have hqm : (pointStab H q).ncard = m := (huniq q hqP).mpr hq
      exact (huniq (g q) (hΓ_pres_poles g hg q hqP)).mp (by rw [hHstab_conj g hg q, hqm])
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · ext y
      constructor
      · rintro ⟨g, hg, rfl⟩; exact hinv q hq g hg
      · intro hy
        rw [← horb_eq_of_mem H p q hq] at hy
        rcases hy with ⟨h, hh, rfl⟩
        exact ⟨h, hh.1, rfl⟩
    · have hqP : q ∈ so3Poles H := by
        rcases hq with ⟨h, hh, rfl⟩
        exact hΓ_pres_poles h hh.1 p (by assumption)
      have hqm : (pointStab H q).ncard = m := (huniq q hqP).mpr hq
      have hnq := hneg_pole q hqP
      exact (huniq (-q) hnq.1).mp (by rw [hnq.2, hqm])
  -- Now dispatch the 3 cases of irreducible_rotSubgroup_cases!
  rcases hcases with ⟨hH12, hst1, hst2, hst3⟩ | ⟨hH24, hst1, hst2, hst3⟩ | ⟨hH60, hst1, hst2, hst3⟩
  · -- Case 1: {2, 3, 3}, |H| = 12
    have horb1_6 : (orbitSet H p1).ncard = 6 := by
      have hos := orbitSet_stabilizer_ncard hHfin p1; rw [hH12, hst1] at hos; omega
    have horb2_4 : (orbitSet H p2).ncard = 4 := by
      have hos := orbitSet_stabilizer_ncard hHfin p2; rw [hH12, hst2] at hos; omega
    have horb3_4 : (orbitSet H p3).ncard = 4 := by
      have hos := orbitSet_stabilizer_ncard hHfin p3; rw [hH12, hst3] at hos; omega
    have huniq1 : ∀ q ∈ so3Poles H, (pointStab H q).ncard = 2 ↔ q ∈ orbitSet H p1 := by
      intro q hqP
      constructor
      · intro hq2
        rcases (hcov ▸ hqP) with (h | h) | h
        · exact h
        · have := hHstab_on_orb _ _ h; omega
        · have := hHstab_on_orb _ _ h; omega
      · intro hq1; rw [hHstab_on_orb _ _ hq1, hst1]
    obtain ⟨horb1_Γ, horb1_neg⟩ := hunique_orbit p1 2 hp1 huniq1
    rcases hH_idx with hΓ12 | hΓ24
    · -- Subcase 1a: |Γ| = 12, Γ = H -> max stab is 3 -> tetrahedron!
      have hΓ12' : (Γ : Set (O 3)).ncard = 12 := by omega
      have hp2_ne : p2 ≠ 0 := by intro h; have := hp2.1; rw [h, norm_zero] at this; norm_num at this
      have hu_st_ge3 : 3 ≤ (pointStab H u).ncard := by
        have h1 := hmax_u.2 p2 hp2_ne
        rw [(hstab_Γ_eq_H hΓ12 u).1, (hstab_Γ_eq_H hΓ12 p2).1, hst2] at h1
        exact h1
      have hu_st3 : (pointStab H u).ncard = 3 := by
        rcases (hcov ▸ hu_pole) with (hu | hu) | hu <;>
          have := hHstab_on_orb _ _ hu <;> omega
      have hu_orb4 : (orbitSet H u).ncard = 4 := by
        have hos := orbitSet_stabilizer_ncard hHfin u; rw [hH12, hu_st3] at hos; omega
      rw [(hstab_Γ_eq_H hΓ12 u).2]
      exact Or.inl (orbit_tetrahedron_similar hHfin hHso hu_norm hu_orb4 hu_st3)
    · -- Subcase 1b: |Γ| = 24
      have hΓ24' : (Γ : Set (O 3)).ncard = 24 := by omega
      have hp1_ne : p1 ≠ 0 := by intro h; have := hp1.1; rw [h, norm_zero] at this; norm_num at this
      have hp2_ne : p2 ≠ 0 := by intro h; have := hp2.1; rw [h, norm_zero] at this; norm_num at this
      have hp1_Γst4 : (pointStab Γ p1).ncard = 4 := by
        have hos := orbitSet_stabilizer_ncard hΓfin p1
        rw [hΓ24', horb1_Γ p1 ⟨1, H.one_mem, rfl⟩, horb1_6] at hos; omega
      -- S3 = orbitSet H p2 ∪ orbitSet H p3 is Γ-invariant
      have hS3_inv : ∀ q ∈ orbitSet H p2 ∪ orbitSet H p3, ∀ g ∈ Γ,
          g q ∈ orbitSet H p2 ∪ orbitSet H p3 := by
        intro q hq g hg
        have hqP : q ∈ so3Poles H := by
          rw [hcov]; rcases hq with h | h; exact Or.inl (Or.inr h); exact Or.inr h
        have hq3 : (pointStab H q).ncard = 3 := by
          rcases hq with h | h <;> rw [hHstab_on_orb _ _ h] <;> omega
        have hgqP := hΓ_pres_poles g hg q hqP
        rcases (hcov ▸ hgqP) with (h | h) | h
        · have := hHstab_on_orb _ _ h; rw [hHstab_conj g hg q, hq3, hst1] at this; omega
        · exact Or.inl h
        · exact Or.inr h
      by_cases hpres : ∀ g ∈ Γ, g p2 ∈ orbitSet H p2
      · -- Subcase 1b-i: T_d (preserves the two 4-vertex orbits) -> max stab 6 -> tetrahedron!
        have horb2_Γ : orbitSet Γ p2 = orbitSet H p2 := by
          ext y; constructor
          · rintro ⟨g, hg, rfl⟩; exact hpres g hg
          · rintro ⟨h, hh, rfl⟩; exact ⟨h, hh.1, rfl⟩
        have hp2_Γst6 : (pointStab Γ p2).ncard = 6 := by
          have hos := orbitSet_stabilizer_ncard hΓfin p2
          rw [hΓ24', horb2_Γ, horb2_4] at hos; omega
        have hu_Γst_ge6 : 6 ≤ (pointStab Γ u).ncard := hp2_Γst6 ▸ hmax_u.2 p2 hp2_ne
        have hu_not_p1 : u ∉ orbitSet H p1 := by
          intro hu1
          have horb_u := horb1_Γ u hu1
          have hos := orbitSet_stabilizer_ncard hΓfin u
          rw [hΓ24', horb_u, horb1_6] at hos; omega
        have hu_st3 : (pointStab H u).ncard = 3 := by
          rcases (hcov ▸ hu_pole) with (hu | hu) | hu
          · exact absurd hu hu_not_p1
          · rw [hHstab_on_orb _ _ hu, hst2]
          · rw [hHstab_on_orb _ _ hu, hst3]
        have hu_orbH4 : (orbitSet H u).ncard = 4 := by
          have hos := orbitSet_stabilizer_ncard hHfin u; rw [hH12, hu_st3] at hos; omega
        have hu_orbΓ_eq : orbitSet Γ u = orbitSet H u := by
          have hsub : orbitSet H u ⊆ orbitSet Γ u := by rintro _ ⟨h, hh, rfl⟩; exact ⟨h, hh.1, rfl⟩
          have hfinΓ : (orbitSet Γ u).Finite := by
            have : orbitSet Γ u = (fun g : O 3 => g u) '' (Γ : Set (O 3)) := by ext y; simp [orbitSet]
            rw [this]; exact hΓfin.image _
          have hos := orbitSet_stabilizer_ncard hΓfin u
          rw [hΓ24'] at hos
          have hle4 : (orbitSet Γ u).ncard ≤ 4 := by nlinarith
          exact (Set.eq_of_subset_of_ncard_le hsub (by omega) hfinΓ).symm
        rw [hu_orbΓ_eq]
        exact Or.inl (orbit_tetrahedron_similar hHfin hHso hu_norm hu_orbH4 hu_st3)
      · -- Subcase 1b-ii: T_h (swaps the two 4-vertex orbits) -> max stab 4 on 2-fold poles -> octahedron!
        push Not at hpres
        rcases hpres with ⟨g0, hg0, hg0_not⟩
        have hg0_in3 : g0 p2 ∈ orbitSet H p3 := by
          have h := hS3_inv p2 (Or.inl ⟨1, H.one_mem, rfl⟩) g0 hg0
          exact h.resolve_left hg0_not
        have hΓorb_p2 : orbitSet Γ p2 = orbitSet H p2 ∪ orbitSet H p3 := by
          ext y; constructor
          · rintro ⟨g, hg, rfl⟩; exact hS3_inv p2 (Or.inl ⟨1, H.one_mem, rfl⟩) g hg
          · rintro (⟨h, hh, rfl⟩ | hy3)
            · exact ⟨h, hh.1, rfl⟩
            · rw [← horb_eq_of_mem H p3 (g0 p2) hg0_in3] at hy3
              rcases hy3 with ⟨h, hh, rfl⟩
              exact ⟨h * g0, Γ.mul_mem hh.1 hg0, rfl⟩
        have hfin2 : (orbitSet H p2).Finite := by
          have : orbitSet H p2 = (fun h : O 3 => h p2) '' (H : Set (O 3)) := by ext y; simp [orbitSet]
          rw [this]; exact hHfin.image _
        have hfin3 : (orbitSet H p3).Finite := by
          have : orbitSet H p3 = (fun h : O 3 => h p3) '' (H : Set (O 3)) := by ext y; simp [orbitSet]
          rw [this]; exact hHfin.image _
        have hΓorb_p2_card : (orbitSet Γ p2).ncard = 8 := by
          rw [hΓorb_p2, Set.ncard_union_eq hd23 hfin2 hfin3, horb2_4, horb3_4]
        have hu_in_p1 : u ∈ orbitSet H p1 := by
          have hu_ge4 : 4 ≤ (pointStab Γ u).ncard := hp1_Γst4 ▸ hmax_u.2 p1 hp1_ne
          rcases (hcov ▸ hu_pole) with (hu | hu) | hu
          · exact hu
          · exfalso
            have hu_orb : orbitSet Γ u = orbitSet Γ p2 :=
              horb_eq_of_mem Γ p2 u (hΓorb_p2.symm ▸ Or.inl hu)
            have hos := orbitSet_stabilizer_ncard hΓfin u
            rw [hΓ24', hu_orb, hΓorb_p2_card] at hos; omega
          · exfalso
            have hu_orb : orbitSet Γ u = orbitSet Γ p2 :=
              horb_eq_of_mem Γ p2 u (hΓorb_p2.symm ▸ Or.inr hu)
            have hos := orbitSet_stabilizer_ncard hΓfin u
            rw [hΓ24', hu_orb, hΓorb_p2_card] at hos; omega
        have horder2_pole : ∀ g ∈ H, g ≠ 1 → g * g = 1 → ∃ q ∈ orbitSet H p1, g q = q := by
          intro g hgH hg1 hgsq
          obtain ⟨q, hqn, hgq⟩ := exists_fixed_unit_of_det_one g (hHso g hgH)
          have hqP : q ∈ so3Poles H := ⟨hqn, g, hgH, hg1, hgq⟩
          rcases (hcov ▸ hqP) with (hq1 | hq2) | hq3
          · exact ⟨q, hq1, hgq⟩
          · exfalso
            have hstq3 : (pointStab H q).ncard = 3 := by rw [hHstab_on_orb _ _ hq2, hst2]
            have hSfin : (pointStab H q).Finite := hHfin.subset (fun _ h => h.1)
            have hcard3 : hSfin.toFinset.card = 3 := by
              rw [← Set.ncard_coe_finset]; simpa using hstq3
            rcases Finset.card_eq_three.mp hcard3 with ⟨a, b, c, hab, hac, hbc, heq⟩
            have hmem : ∀ x, x ∈ pointStab H q ↔ x = a ∨ x = b ∨ x = c := by
              intro x; rw [← hSfin.mem_toFinset, heq]; simp
            have h1_mem : (1 : O 3) ∈ pointStab H q := ⟨H.one_mem, rfl⟩
            have hg_mem : g ∈ pointStab H q := ⟨hgH, hgq⟩
            -- Pick the third element k ∈ pointStab H q \ {1, g}
            have hdiff : (pointStab H q \ {1, g}).ncard = 1 := by
              have hsub : ({1, g} : Set (O 3)) ⊆ pointStab H q := by
                rintro x (rfl | rfl); exact h1_mem; exact hg_mem
              rw [ncard_sdiff_of_subset hsub hSfin, hstq3, Set.ncard_pair hg1.symm]
            obtain ⟨k, hk⟩ := (Set.ncard_pos hSfin.sdiff).mp (by omega : 0 < (pointStab H q \ {1, g}).ncard)
            have hk_ne1 : k ≠ 1 := fun h => hk.2 (Or.inl h)
            have hk_neg : k ≠ g := fun h => hk.2 (Or.inr h)
            have hgk_mem : g * k ∈ pointStab H q :=
              ⟨H.mul_mem hgH hk.1.1, by change g (k q) = q; rw [hk.1.2, hgq]⟩
            have h3set : pointStab H q = {1, g, k} := by
              have hsub : ({1, g, k} : Set (O 3)) ⊆ pointStab H q := by
                rintro x (rfl | rfl | rfl); exact h1_mem; exact hg_mem; exact hk.1
              have hc3 : ({1, g, k} : Set (O 3)).ncard = 3 := by
                rw [Set.ncard_insert_of_notMem (by simp [hg1.symm, hk_ne1.symm]),
                  Set.ncard_pair hk_neg.symm]
              exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hstq3, hc3]) hSfin).symm
            rw [h3set] at hgk_mem
            rcases hgk_mem with h1 | h2 | h3
            · apply hk_neg
              calc k = (g * g) * k := by rw [hgsq, one_mul]
                _ = g * (g * k) := by rw [mul_assoc]
                _ = g * 1 := by rw [h1]
                _ = g := mul_one g
            · exact hk_ne1 (mul_left_cancel (h2.trans (mul_one g).symm))
            · exact hg1 (mul_right_cancel (h3.trans (one_mul k).symm))
          · exfalso
            have hstq3 : (pointStab H q).ncard = 3 := by rw [hHstab_on_orb _ _ hq3, hst3]
            have hSfin : (pointStab H q).Finite := hHfin.subset (fun _ h => h.1)
            have h1_mem : (1 : O 3) ∈ pointStab H q := ⟨H.one_mem, rfl⟩
            have hg_mem : g ∈ pointStab H q := ⟨hgH, hgq⟩
            have hdiff : (pointStab H q \ {1, g}).ncard = 1 := by
              have hsub : ({1, g} : Set (O 3)) ⊆ pointStab H q := by
                rintro x (rfl | rfl); exact h1_mem; exact hg_mem
              rw [ncard_sdiff_of_subset hsub hSfin, hstq3, Set.ncard_pair hg1.symm]
            obtain ⟨k, hk⟩ := (Set.ncard_pos hSfin.sdiff).mp (by omega : 0 < (pointStab H q \ {1, g}).ncard)
            have hk_ne1 : k ≠ 1 := fun h => hk.2 (Or.inl h)
            have hk_neg : k ≠ g := fun h => hk.2 (Or.inr h)
            have hgk_mem : g * k ∈ pointStab H q :=
              ⟨H.mul_mem hgH hk.1.1, by change g (k q) = q; rw [hk.1.2, hgq]⟩
            have h3set : pointStab H q = {1, g, k} := by
              have hsub : ({1, g, k} : Set (O 3)) ⊆ pointStab H q := by
                rintro x (rfl | rfl | rfl); exact h1_mem; exact hg_mem; exact hk.1
              have hc3 : ({1, g, k} : Set (O 3)).ncard = 3 := by
                rw [Set.ncard_insert_of_notMem (by simp [hg1.symm, hk_ne1.symm]),
                  Set.ncard_pair hk_neg.symm]
              exact (Set.eq_of_subset_of_ncard_le hsub (by rw [hstq3, hc3]) hSfin).symm
            rw [h3set] at hgk_mem
            rcases hgk_mem with h1 | h2 | h3
            · apply hk_neg
              calc k = (g * g) * k := by rw [hgsq, one_mul]
                _ = g * (g * k) := by rw [mul_assoc]
                _ = g * 1 := by rw [h1]
                _ = g := mul_one g
            · exact hk_ne1 (mul_left_cancel (h2.trans (mul_one g).symm))
            · exact hg1 (mul_right_cancel (h3.trans (one_mul k).symm))
        rw [horb1_Γ u hu_in_p1]
        exact Or.inr (Or.inl (orbit_octahedron_of_two_in_T_similar hHfin hHso hH12 hp1.1
          horb1_6 hst1 horb1_neg horder2_pole))
  · -- Case 2: {2, 3, 4}, |H| = 24 -> max stab on 4-fold poles -> octahedron!
    have horb3_6 : (orbitSet H p3).ncard = 6 := by
      have hos := orbitSet_stabilizer_ncard hHfin p3; rw [hH24, hst3] at hos; omega
    have huniq3 : ∀ q ∈ so3Poles H, (pointStab H q).ncard = 4 ↔ q ∈ orbitSet H p3 := by
      intro q hqP
      constructor
      · intro hq4
        rcases (hcov ▸ hqP) with (h | h) | h
        · have := hHstab_on_orb _ _ h; omega
        · have := hHstab_on_orb _ _ h; omega
        · exact h
      · intro hq3; rw [hHstab_on_orb _ _ hq3, hst3]
    obtain ⟨horb3_Γ, horb3_neg⟩ := hunique_orbit p3 4 hp3 huniq3
    have hp3_ne : p3 ≠ 0 := by intro h; have := hp3.1; rw [h, norm_zero] at this; norm_num at this
    have hu_in_p3 : u ∈ orbitSet H p3 := by
      have hge := hmax_u.2 p3 hp3_ne
      rcases hH_idx with hΓ24 | hΓ48
      · rw [(hstab_Γ_eq_H hΓ24 u).1, (hstab_Γ_eq_H hΓ24 p3).1, hst3] at hge
        rcases (hcov ▸ hu_pole) with (hu | hu) | hu
        · have := hHstab_on_orb _ _ hu; omega
        · have := hHstab_on_orb _ _ hu; omega
        · exact hu
      · have hp3_Γ8 : (pointStab Γ p3).ncard = 8 := by
          have hos := orbitSet_stabilizer_ncard hΓfin p3
          rw [hΓ48, hH24, horb3_Γ p3 ⟨1, H.one_mem, rfl⟩, horb3_6] at hos; omega
        have hle := hstab_Γ_le_2H u
        rcases (hcov ▸ hu_pole) with (hu | hu) | hu
        · have := hHstab_on_orb _ _ hu; omega
        · have := hHstab_on_orb _ _ hu; omega
        · exact hu
    rw [horb3_Γ u hu_in_p3]
    exact Or.inr (Or.inl (orbit_octahedron_of_four_similar hHfin hHso hp3.1 horb3_6 hst3 horb3_neg))
  · -- Case 3: {2, 3, 5}, |H| = 60 -> max stab on 5-fold poles -> icosahedron!
    have horb3_12 : (orbitSet H p3).ncard = 12 := by
      have hos := orbitSet_stabilizer_ncard hHfin p3; rw [hH60, hst3] at hos; omega
    have huniq3 : ∀ q ∈ so3Poles H, (pointStab H q).ncard = 5 ↔ q ∈ orbitSet H p3 := by
      intro q hqP
      constructor
      · intro hq5
        rcases (hcov ▸ hqP) with (h | h) | h
        · have := hHstab_on_orb _ _ h; omega
        · have := hHstab_on_orb _ _ h; omega
        · exact h
      · intro hq3; rw [hHstab_on_orb _ _ hq3, hst3]
    obtain ⟨horb3_Γ, horb3_neg⟩ := hunique_orbit p3 5 hp3 huniq3
    have hp3_ne : p3 ≠ 0 := by intro h; have := hp3.1; rw [h, norm_zero] at this; norm_num at this
    have hu_in_p3 : u ∈ orbitSet H p3 := by
      have hge := hmax_u.2 p3 hp3_ne
      rcases hH_idx with hΓ60 | hΓ120
      · rw [(hstab_Γ_eq_H hΓ60 u).1, (hstab_Γ_eq_H hΓ60 p3).1, hst3] at hge
        rcases (hcov ▸ hu_pole) with (hu | hu) | hu
        · have := hHstab_on_orb _ _ hu; omega
        · have := hHstab_on_orb _ _ hu; omega
        · exact hu
      · have hp3_Γ10 : (pointStab Γ p3).ncard = 10 := by
          have hos := orbitSet_stabilizer_ncard hΓfin p3
          rw [hΓ120, hH60, horb3_Γ p3 ⟨1, H.one_mem, rfl⟩, horb3_12] at hos; omega
        have hle := hstab_Γ_le_2H u
        rcases (hcov ▸ hu_pole) with (hu | hu) | hu
        · have := hHstab_on_orb _ _ hu; omega
        · have := hHstab_on_orb _ _ hu; omega
        · exact hu
    rw [horb3_Γ u hu_in_p3]
    have hsim := isSimilar_trans
      (orbit_icosahedron_canonical hHfin hHso hp3.1 horb3_12 hst3 horb3_neg)
      canonicalIco_similar_icosahedron
    exact Or.inr (Or.inr (Or.inr (Or.inl hsim)))

/-! #### E7: Part 2 — Recovery of all regular convex n-polytopes (n >= 3) up to duality -/

lemma part2_recover_all (n : ℕ) (hn : 3 ≤ n) (P : Set (E n)) (hP : IsRegularPolytope hn P) :
    ∃ (Γ : Subgroup (O n)) (x : E n),
      (Γ : Set (O n)).Finite ∧ IsIrreducible Γ ∧ HasMaxStab Γ x ∧
      (IsSimilar (orbitHull Γ x) P ∨ IsSimilar (polarDual (orbitHull Γ x)) P) := by
  have handle_simplex : ∀ {m : ℕ} (hm : 3 ≤ m) {Q : Set (E m)}, IsSimilar Q (regularSimplex m) →
      ∃ (Γ : Subgroup (O m)) (x : E m),
        (Γ : Set (O m)).Finite ∧ IsIrreducible Γ ∧ HasMaxStab Γ x ∧
        (IsSimilar (orbitHull Γ x) Q ∨ IsSimilar (polarDual (orbitHull Γ x)) Q) := by
    intro m hm Q h
    obtain ⟨Γ, x, hfin, hirr, hmax, hsim⟩ := recover_simplex hm
    exact ⟨Γ, x, hfin, hirr, hmax, Or.inl (isSimilar_trans hsim (isSimilar_symm h))⟩
  have handle_cross : ∀ {m : ℕ} (hm : 3 ≤ m) {Q : Set (E m)}, IsSimilar Q (crossPolytope m) →
      ∃ (Γ : Subgroup (O m)) (x : E m),
        (Γ : Set (O m)).Finite ∧ IsIrreducible Γ ∧ HasMaxStab Γ x ∧
        (IsSimilar (orbitHull Γ x) Q ∨ IsSimilar (polarDual (orbitHull Γ x)) Q) := by
    intro m hm Q h
    obtain ⟨Γ, x, hfin, hirr, hmax, hcross, _⟩ := recover_cross_and_cube hm
    exact ⟨Γ, x, hfin, hirr, hmax, Or.inl (hcross ▸ isSimilar_symm h)⟩
  have handle_cube : ∀ {m : ℕ} (hm : 3 ≤ m) {Q : Set (E m)}, IsSimilar Q (hypercube m) →
      ∃ (Γ : Subgroup (O m)) (x : E m),
        (Γ : Set (O m)).Finite ∧ IsIrreducible Γ ∧ HasMaxStab Γ x ∧
        (IsSimilar (orbitHull Γ x) Q ∨ IsSimilar (polarDual (orbitHull Γ x)) Q) := by
    intro m hm Q h
    obtain ⟨Γ, x, hfin, hirr, hmax, _, hcube⟩ := recover_cross_and_cube hm
    exact ⟨Γ, x, hfin, hirr, hmax, Or.inr (hcube ▸ isSimilar_symm h)⟩
  match n, hn, P, hP with
  | 3, hn, P, hP =>
    rcases hP with h | h | h | h | h
    · exact handle_simplex hn h
    · exact handle_cross hn h
    · exact handle_cube hn h
    · obtain ⟨Γ, x, hfin, hirr, hmax, hico, _⟩ := recover_icosahedron_and_dodecahedron
      exact ⟨Γ, x, hfin, hirr, hmax, Or.inl (isSimilar_trans hico (isSimilar_symm h))⟩
    · obtain ⟨Γ, x, hfin, hirr, hmax, _, hdod⟩ := recover_icosahedron_and_dodecahedron
      exact ⟨Γ, x, hfin, hirr, hmax, Or.inr (isSimilar_trans hdod (isSimilar_symm h))⟩
  | 4, hn, P, hP =>
    rcases hP with h | h | h | h | h | h
    · exact handle_simplex hn h
    · exact handle_cross hn h
    · exact handle_cube hn h
    · obtain ⟨Γ, x, hfin, hirr, hmax, h24⟩ := recover_cell24
      exact ⟨Γ, x, hfin, hirr, hmax, Or.inl (h24 ▸ isSimilar_symm h)⟩
    · obtain ⟨Γ, x, hfin, hirr, hmax, h600, _⟩ := recover_cell600_and_120
      exact ⟨Γ, x, hfin, hirr, hmax, Or.inl (h600 ▸ isSimilar_symm h)⟩
    · obtain ⟨Γ, x, hfin, hirr, hmax, _, h120⟩ := recover_cell600_and_120
      exact ⟨Γ, x, hfin, hirr, hmax, Or.inr (h120 ▸ isSimilar_symm h)⟩
  | n + 5, hn, P, hP =>
    rcases hP with h | h | h
    · exact handle_simplex hn h
    · exact handle_cross hn h
    · exact handle_cube hn h

end OMA.P_mo_454430

theorem OMA.solution : type_of% @OMA.S_mo_454430.main :=
  ⟨OMA.P_mo_454430.part1_platonic_solid, OMA.P_mo_454430.part2_recover_all⟩
