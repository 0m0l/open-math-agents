import OMAStatements.S_mo_371937
import Mathlib

/-
Disproof of MathOverflow 371937 (Lusztig correspondence and unipotent support).

For G = GL_5 over the algebraic closure K of F_3 with standard split Frobenius F (q = 3),
standard Borel B, diagonal maximal torus T, and (3, 2)-Levi L = GL_3 x GL_2 = C_G(s) for
s = diag(1, 1, 1, -1, -1) with quadratic character theta(g_1, g_2) = sgn(det g_2) on L^F,
the principal-series unipotent characters psi_rho = St_3 boxtimes 1_2 and
psi_sigma = chi_{[2,1]} boxtimes St_2 of L^F yield irreducible characters
rho = R_L^G(theta * psi_rho) and sigma = R_L^G(theta * psi_sigma) in E(G^F, s).
Their unipotent supports in G have Jordan types [3, 1, 1] and [3, 2], so
O_rho subseteq closure(O_sigma), whereas the unipotent supports ([1^3], [2]) and
([2, 1], [1^2]) of L(rho) = psi_rho and L(sigma) = psi_sigma in L are incomparable under
Zariski closure.
-/

noncomputable section

open scoped BigOperators Matrix

namespace Mo371937

open OMA.S_mo_371937
open Matrix (GeneralLinearGroup)

abbrev SqMat (m : ℕ) (R : Type*) := Matrix (Fin m) (Fin m) R

lemma det_mul_inv_det {n : ℕ} {K : Type*} [CommRing K] (g : GLn n K) :
    ((g⁻¹ : GLn n K) : SqMat n K).det *
      (g : SqMat n K).det = 1 := by
  rw [← Matrix.det_mul]
  have hm : ((g⁻¹ : GLn n K) : SqMat n K) * (g : SqMat n K) = 1 := g.inv_val
  rw [hm, Matrix.det_one]

lemma clear_gl_denom {n : ℕ} {ι K : Type*} [CommRing K]
    (Δ : MvPolynomial ι K) (Q : Fin n × Fin n → MvPolynomial ι K)
    (f : MvPolynomial ((Fin n × Fin n) ⊕ Unit) K) :
    ∃ (N : ℕ) (F : MvPolynomial ι K),
      ∀ (g : GLn n K) (z : ι → K),
        (∀ p : Fin n × Fin n,
          (g : SqMat n K) p.1 p.2 = MvPolynomial.eval z (Q p)) →
        ((g⁻¹ : GLn n K) : SqMat n K).det * MvPolynomial.eval z Δ = 1 →
        MvPolynomial.eval (glCoords g) f * (MvPolynomial.eval z Δ) ^ N =
          MvPolynomial.eval z F := by
  classical
  refine ⟨f.totalDegree, ∑ s ∈ f.support,
    MvPolynomial.C (f.coeff s) *
      (∏ p : Fin n × Fin n, Q p ^ (s (Sum.inl p))) *
      Δ ^ (f.totalDegree - s (Sum.inr ())), ?_⟩
  intro g z hQ hΔ
  rw [MvPolynomial.eval_eq', Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hle : s (Sum.inr ()) ≤ f.totalDegree := by
    by_cases h0 : s (Sum.inr ()) = 0
    · omega
    · have hmem : Sum.inr () ∈ s.support := Finsupp.mem_support_iff.mpr h0
      have h1 : s (Sum.inr ()) ≤ s.sum fun _ e => e :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      exact h1.trans (Finset.le_sup (f := fun t => t.sum fun _ e => e) hs)
  simp only [map_mul, MvPolynomial.eval_C, map_prod, map_pow]
  have hprod : (∏ i : (Fin n × Fin n) ⊕ Unit, glCoords g i ^ s i) =
      (∏ p : Fin n × Fin n, (MvPolynomial.eval z (Q p)) ^ s (Sum.inl p)) *
        (glCoords g (Sum.inr ())) ^ s (Sum.inr ()) := by
    rw [Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun p _ => ?_
      simp [glCoords, hQ p]
    · simp
  have hsup : (∏ i ∈ s.support, glCoords g i ^ s i) =
      ∏ i : (Fin n × Fin n) ⊕ Unit, glCoords g i ^ s i := by
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi => ?_
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  simp only [hprod]
  have hcancel :
      glCoords g (Sum.inr ()) ^ s (Sum.inr ()) * MvPolynomial.eval z Δ ^ f.totalDegree =
        MvPolynomial.eval z Δ ^ (f.totalDegree - s (Sum.inr ())) := by
    have hsplit : f.totalDegree = s (Sum.inr ()) + (f.totalDegree - s (Sum.inr ())) :=
      (Nat.add_sub_of_le hle).symm
    conv_lhs => rw [hsplit, pow_add]
    rw [← mul_assoc, ← mul_pow]
    simp only [glCoords, hΔ, one_pow, one_mul]
  calc f.coeff s * ((∏ p, MvPolynomial.eval z (Q p) ^ s (Sum.inl p)) *
          glCoords g (Sum.inr ()) ^ s (Sum.inr ())) * MvPolynomial.eval z Δ ^ f.totalDegree
      = f.coeff s * (∏ p, MvPolynomial.eval z (Q p) ^ s (Sum.inl p)) *
          (glCoords g (Sum.inr ()) ^ s (Sum.inr ()) * MvPolynomial.eval z Δ ^ f.totalDegree) := by
        ring
    _ = f.coeff s * (∏ p, MvPolynomial.eval z (Q p) ^ s (Sum.inl p)) *
          MvPolynomial.eval z Δ ^ (f.totalDegree - s (Sum.inr ())) := by rw [hcancel]

lemma isZariskiConnected_of_principalOpen {n : ℕ} {ι K : Type*} [Field K] [Infinite K]
    (H : Subgroup (GLn n K))
    (Q : Fin n × Fin n → MvPolynomial ι K)
    (Δ : MvPolynomial ι K)
    (hdet : ∀ z : ι → K, (Matrix.of fun i j => MvPolynomial.eval z (Q (i, j))).det =
      MvPolynomial.eval z Δ)
    (hmem : ∀ z : ι → K, ∀ g : GLn n K,
      (g : SqMat n K) = Matrix.of (fun i j => MvPolynomial.eval z (Q (i, j))) →
        g ∈ H)
    (hsurj : ∀ g ∈ H, ∃ z : ι → K,
      (g : SqMat n K) = Matrix.of (fun i j => MvPolynomial.eval z (Q (i, j)))) :
    IsZariskiConnected H := by
  rintro C₁ C₂ ⟨P₁, rfl⟩ ⟨P₂, rfl⟩ hcov hdisj
  by_contra hne
  push Not at hne
  rcases hne with ⟨⟨g₁, hg₁H, hg₁C₁⟩, ⟨g₂, hg₂H, hg₂C₂⟩⟩
  have hg₁notC₂ : ¬ ∀ f ∈ P₂, MvPolynomial.eval (glCoords g₁) f = 0 := fun h =>
    Set.eq_empty_iff_forall_notMem.mp hdisj g₁ ⟨hg₁H, hg₁C₁, h⟩
  have hg₂notC₁ : ¬ ∀ f ∈ P₁, MvPolynomial.eval (glCoords g₂) f = 0 := fun h =>
    Set.eq_empty_iff_forall_notMem.mp hdisj g₂ ⟨hg₂H, h, hg₂C₂⟩
  push Not at hg₁notC₂ hg₂notC₁
  rcases hg₁notC₂ with ⟨f₂, hf₂P, hf₂ne⟩
  rcases hg₂notC₁ with ⟨f₁, hf₁P, hf₁ne⟩
  rcases clear_gl_denom Δ Q f₁ with ⟨N₁, F₁, hF₁⟩
  rcases clear_gl_denom Δ Q f₂ with ⟨N₂, F₂, hF₂⟩
  have hprod_zero : Δ * F₁ * F₂ = 0 := by
    apply MvPolynomial.funext
    intro z
    simp only [map_mul, map_zero]
    by_cases hΔz : MvPolynomial.eval z Δ = 0
    · simp [hΔz]
    · let M : SqMat n K := Matrix.of fun i j => MvPolynomial.eval z (Q (i, j))
      have hMdet : IsUnit M.det := IsUnit.mk0 M.det (by rw [hdet z]; exact hΔz)
      let g : GLn n K := GeneralLinearGroup.mk'' M hMdet
      have hgM : (g : SqMat n K) = M := rfl
      have hgH : g ∈ H := hmem z g hgM
      have hQ' : ∀ p : Fin n × Fin n, (g : SqMat n K) p.1 p.2 =
          MvPolynomial.eval z (Q p) := fun _ => rfl
      have hΔ' : ((g⁻¹ : GLn n K) : SqMat n K).det * MvPolynomial.eval z Δ = 1 := by
        rw [← hdet z]
        exact det_mul_inv_det g
      rw [← hF₁ g z hQ' hΔ', ← hF₂ g z hQ' hΔ']
      rcases hcov hgH with h1 | h2
      · simp [h1 f₁ hf₁P]
      · simp [h2 f₂ hf₂P]
  rcases hsurj g₁ hg₁H with ⟨z₁, hz₁⟩
  rcases hsurj g₂ hg₂H with ⟨z₂, hz₂⟩
  have hΔ₁ : MvPolynomial.eval z₁ Δ ≠ 0 := by
    rw [← hdet z₁, ← hz₁]; exact (GeneralLinearGroup.det g₁).ne_zero
  have hΔ₂ : MvPolynomial.eval z₂ Δ ≠ 0 := by
    rw [← hdet z₂, ← hz₂]; exact (GeneralLinearGroup.det g₂).ne_zero
  have hΔne : Δ ≠ 0 := fun h => hΔ₁ (by simp [h])
  have hF₁ne : F₁ ≠ 0 := by
    intro h
    have hq := hF₁ g₂ z₂ (fun p => by rw [hz₂]; rfl) (by rw [← hdet z₂, ← hz₂]; exact det_mul_inv_det g₂)
    rw [h, map_zero] at hq
    exact mul_ne_zero hf₁ne (pow_ne_zero N₁ hΔ₂) hq
  have hF₂ne : F₂ ≠ 0 := by
    intro h
    have hq := hF₂ g₁ z₁ (fun p => by rw [hz₁]; rfl) (by rw [← hdet z₁, ← hz₁]; exact det_mul_inv_det g₁)
    rw [h, map_zero] at hq
    exact mul_ne_zero hf₂ne (pow_ne_zero N₂ hΔ₁) hq
  exact mul_ne_zero (mul_ne_zero hΔne hF₁ne) hF₂ne hprod_zero

lemma isZariskiClosed_zeroEntries {n : ℕ} {K : Type*} [CommRing K]
    (Z : Set (Fin n × Fin n)) :
    IsZariskiClosed {g : GLn n K | ∀ p ∈ Z, (g : SqMat n K) p.1 p.2 = 0} := by
  refine ⟨(fun p : Fin n × Fin n => MvPolynomial.X (Sum.inl p)) '' Z, ?_⟩
  ext g
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    MvPolynomial.eval_X, glCoords]

lemma isZariskiConnected_gl (n : ℕ) (K : Type*) [Field K] [Infinite K] :
    IsZariskiConnected (⊤ : Subgroup (GLn n K)) := by
  let Q : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K := MvPolynomial.X
  let Mpoly : SqMat n (MvPolynomial (Fin n × Fin n) K) :=
    Matrix.of fun i j => Q (i, j)
  refine isZariskiConnected_of_principalOpen ⊤ Q Mpoly.det ?_ (fun _ _ _ => trivial) ?_
  · intro z
    have h1 := ((MvPolynomial.eval z).map_det Mpoly).symm
    convert h1 using 2
    ext i j; simp [Mpoly, Q]
  · intro g _
    refine ⟨fun p => (g : SqMat n K) p.1 p.2, ?_⟩
    ext i j; simp [Q]

lemma normal_unipotent_eq_bot {n m : ℕ} {K : Type*} [Field K] [Infinite K] (_hm : 1 ≤ m)
    (U : Subgroup (GLn n K))
    (hnorm : ∀ g : GLn n K, ∀ u ∈ U, g * u * g⁻¹ ∈ U)
    (hunip : ∀ u ∈ U, ((u : SqMat n K) - 1) ^ m = 0) :
    U = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro u hu
  by_cases hscal : ∃ c : K, (u : SqMat n K) = c • (1 : SqMat n K)
  · rcases hscal with ⟨c, hc⟩
    by_cases hn : n = 0
    · subst hn; ext i; exact Fin.elim0 i
    · have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
      have h1 := hunip u hu
      rw [hc, show c • (1 : SqMat n K) - 1 = (c - 1) • 1 by
        rw [sub_smul, one_smul], smul_pow, one_pow] at h1
      have h2 : (c - 1) ^ m = 0 := by simpa using congr_fun (congr_fun h1 i0) i0
      have hc1 : c = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero h2)
      ext i j; simp [hc, hc1]
  ·
    push Not at hscal
    have hex : ∃ v : Fin n → K, LinearIndependent K ![v, (u : SqMat n K).mulVec v] := by
      by_contra hall
      push Not at hall
      have hdep : ∀ v : Fin n → K, v ≠ 0 → ∃ c : K,
          (u : SqMat n K).mulVec v = c • v := by
        intro v hv
        have hnv := hall v
        rw [LinearIndependent.pair_iff' hv] at hnv
        push Not at hnv
        rcases hnv with ⟨a, ha⟩
        exact ⟨a, ha.symm⟩
      by_cases hn : n = 0
      · exact hscal 1 (by subst hn; ext i; exact Fin.elim0 i)
      · have i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        let e : Fin n → Fin n → K := fun i => Pi.single i 1
        rcases hdep (e i0) (by intro h; simpa [e] using congr_fun h i0) with ⟨c0, hc0⟩
        refine hscal c0 ?_
        have hcol : ∀ j : Fin n, (u : SqMat n K).mulVec (e j) = c0 • e j := by
          intro j
          by_cases hj : j = i0
          · subst hj; exact hc0
          · rcases hdep (e j) (by intro h; simpa [e] using congr_fun h j) with ⟨cj, hcj⟩
            rcases hdep (e i0 + e j) (by
              intro h; simpa [e, hj] using congr_fun h i0) with ⟨cij, hcij⟩
            rw [Matrix.mulVec_add, hc0, hcj] at hcij
            have hi0 := congr_fun hcij i0
            have hjj := congr_fun hcij j
            simp [e, hj, Ne.symm hj] at hi0 hjj
            have hceq : cj = c0 := hjj.trans hi0.symm
            rw [hceq] at hcj; exact hcj
        ext i j
        have := congr_fun (hcol j) i
        simpa [e, Pi.single_apply, Matrix.one_apply, eq_comm] using this
    rcases hex with ⟨v, hv⟩
    have hw : LinearIndependent K ![(u : SqMat n K).mulVec v, v] := by
      have := hv.comp ![1, 0] (by
        intro a b hab; fin_cases a <;> fin_cases b <;> simp_all)
      convert this using 1
      ext k; fin_cases k <;> rfl
    classical
    obtain ⟨c, hc⟩ : ∃ c : K, c ∉ ({0, 1} : Finset K) := Infinite.exists_notMem_finset _
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    rcases hc with ⟨hc0, hc1⟩
    have hw' : LinearIndependent K ![(u : SqMat n K).mulVec v, c • v] := by
      rw [LinearIndependent.pair_iff] at hw ⊢
      intro s t hst
      rw [smul_smul] at hst
      rcases hw s (t * c) hst with ⟨hs, htc⟩
      exact ⟨hs, (mul_eq_zero.mp htc).resolve_right hc0⟩
    let S1 := Submodule.span K (Set.range ![v, (u : SqMat n K).mulVec v])
    let S2 := Submodule.span K (Set.range ![(u : SqMat n K).mulVec v, c • v])
    let bs1 : Module.Basis (Fin 2) K S1 := Module.Basis.span hv
    let bs2 : Module.Basis (Fin 2) K S2 := Module.Basis.span hw'
    let e12 : S1 ≃ₗ[K] S2 := bs1.equiv bs2 (Equiv.refl (Fin 2))
    obtain ⟨C1, hC1⟩ := S1.exists_isCompl
    obtain ⟨C2, hC2⟩ := S2.exists_isCompl
    have hfin : Module.finrank K C1 = Module.finrank K C2 := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hC1
      have h2 := Submodule.finrank_add_eq_of_isCompl hC2
      have h3 : Module.finrank K S1 = Module.finrank K S2 := LinearEquiv.finrank_eq e12
      omega
    let eC : C1 ≃ₗ[K] C2 := LinearEquiv.ofFinrankEq C1 C2 hfin
    let eAll : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
      (Submodule.prodEquivOfIsCompl S1 C1 hC1).symm.trans
        ((e12.prodCongr eC).trans (Submodule.prodEquivOfIsCompl S2 C2 hC2))
    have he0 : eAll v = (u : SqMat n K).mulVec v := by
      have hv_mem : v ∈ S1 := Submodule.subset_span ⟨0, rfl⟩
      have hpair : Submodule.prodEquivOfIsCompl S1 C1 hC1 (⟨v, hv_mem⟩, 0) = v := by
        change (v : Fin n → K) + (0 : Fin n → K) = v; exact add_zero v
      rw [← hpair]
      simp only [eAll, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.prodCongr_apply, map_zero]
      change ((e12 ⟨v, hv_mem⟩ : S2) : Fin n → K) + (0 : Fin n → K) = _
      rw [add_zero]
      have h0 : (⟨v, hv_mem⟩ : S1) = bs1 0 := by
        apply Subtype.ext; change v = ((Module.Basis.span hv (0 : Fin 2) : S1) : Fin n → K)
        rw [Module.Basis.span_apply]; rfl
      have h12 : e12 ⟨v, hv_mem⟩ = bs2 0 := by rw [h0]; simp [e12]
      rw [h12]
      change ((Module.Basis.span hw' (0 : Fin 2) : S2) : Fin n → K) = _
      rw [Module.Basis.span_apply, hpair]; rfl
    have he1 : eAll ((u : SqMat n K).mulVec v) = c • v := by
      have hu_mem : (u : SqMat n K).mulVec v ∈ S1 := Submodule.subset_span ⟨1, rfl⟩
      have hpair : Submodule.prodEquivOfIsCompl S1 C1 hC1 (⟨_, hu_mem⟩, 0) =
          (u : SqMat n K).mulVec v := by
        change (u : SqMat n K).mulVec v + (0 : Fin n → K) = _; exact add_zero _
      rw [← hpair]
      simp only [eAll, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
        LinearEquiv.prodCongr_apply, map_zero]
      change ((e12 ⟨_, hu_mem⟩ : S2) : Fin n → K) + (0 : Fin n → K) = _
      rw [add_zero]
      have h1 : (⟨(u : SqMat n K).mulVec v, hu_mem⟩ : S1) = bs1 1 := by
        apply Subtype.ext
        change (u : SqMat n K).mulVec v = ((Module.Basis.span hv (1 : Fin 2) : S1) : Fin n → K)
        rw [Module.Basis.span_apply]; rfl
      rw [h1, show e12 (bs1 1) = bs2 1 by simp [e12]]
      change ((Module.Basis.span hw' (1 : Fin 2) : S2) : Fin n → K) = _
      rw [Module.Basis.span_apply]; rfl
    let g : GLn n K :=
      { val := LinearMap.toMatrix' eAll.toLinearMap
        inv := LinearMap.toMatrix' eAll.symm.toLinearMap
        val_inv := by
          rw [← LinearMap.toMatrix'_mul]
          have : eAll.toLinearMap * eAll.symm.toLinearMap = 1 := by ext x; simp
          rw [this]; exact LinearMap.toMatrix'_one
        inv_val := by
          rw [← LinearMap.toMatrix'_mul]
          have : eAll.symm.toLinearMap * eAll.toLinearMap = 1 := by ext x; simp
          rw [this]; exact LinearMap.toMatrix'_one }
    have hg_app : ∀ x : Fin n → K, (g : SqMat n K).mulVec x = eAll x := fun x =>
      LinearMap.toMatrix'_mulVec eAll.toLinearMap x
    have hginv_app : ∀ x : Fin n → K,
        ((g⁻¹ : GLn n K) : SqMat n K).mulVec x = eAll.symm x := fun x =>
      LinearMap.toMatrix'_mulVec eAll.symm.toLinearMap x
    let w : GLn n K := g * u * g⁻¹ * u
    have hwU : w ∈ U := mul_mem (hnorm g u hu) hu
    have hw_eig : (w : SqMat n K).mulVec v = c • v := by
      simp only [w, Units.val_mul, ← Matrix.mulVec_mulVec, hginv_app, hg_app]
      have hsym : eAll.symm ((u : SqMat n K).mulVec v) = v :=
        eAll.symm_apply_eq.mpr he0.symm
      rw [hsym, he1]
    have hpow : ∀ k : ℕ, (((w : SqMat n K) - 1) ^ k).mulVec v =
        (c - 1) ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
          Matrix.sub_mulVec, hw_eig, Matrix.one_mulVec]
        rw [show c • v - v = (c - 1) • v by rw [sub_smul, one_smul], smul_smul, pow_succ]
    have hzero := hpow m
    rw [hunip w hwU, Matrix.zero_mulVec] at hzero
    have hv0 : v ≠ 0 := hv.ne_zero (0 : Fin 2)
    have hcm : (c - 1) ^ m = 0 := (smul_eq_zero.mp hzero.symm).resolve_right hv0
    exact False.elim (hc1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hcm)))

lemma isConnectedReductive_gl (n : ℕ) (K : Type*) [Field K] [Infinite K] (hn : 1 ≤ n) :
    IsConnectedReductive (⊤ : Subgroup (GLn n K)) := by
  refine ⟨⟨∅, by ext; simp⟩, isZariskiConnected_gl n K, ?_⟩
  intro U _ _ _ hnorm hunip
  exact normal_unipotent_eq_bot hn U (fun g => hnorm g trivial) hunip

def upperTri (n : ℕ) (K : Type*) [CommRing K] : Subgroup (GLn n K) where
  carrier := {g | ∀ i j : Fin n, j < i → (g : SqMat n K) i j = 0}
  one_mem' := by
    intro i j hij
    exact Matrix.one_apply_ne (ne_of_gt hij)
  mul_mem' := by
    intro a b ha hb i j hij
    simp only [Units.val_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k < i
    · rw [ha i k hki, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le hij (not_lt.mp hki)
      rw [hb k j hjk, mul_zero]
  inv_mem' := by
    intro a ha
    have hbt : Matrix.BlockTriangular (a : SqMat n K) id := ha
    have hinv_mat : ((a⁻¹ : GLn n K) : SqMat n K) =
        (a : SqMat n K)⁻¹ := by
      have : IsUnit (a : SqMat n K) := a.isUnit
      exact (Matrix.inv_eq_left_inv a.inv_val).symm
    intro i j hij
    rw [hinv_mat]
    exact Matrix.blockTriangular_inv_of_blockTriangular hbt hij

def unitUpperGap (n k : ℕ) (K : Type*) [CommRing K] : Subgroup (upperTri n K) where
  carrier := {g | (∀ i : Fin n, (g.1 : SqMat n K) i i = 1) ∧
    ∀ i j : Fin n, i.1 < j.1 → j.1 - i.1 < k → (g.1 : SqMat n K) i j = 0}
  one_mem' := ⟨fun _ => Matrix.one_apply_eq _, fun _ _ hij _ => Matrix.one_apply_ne (Fin.ne_of_lt hij)⟩
  mul_mem' := by
    rintro a b ⟨had, hag⟩ ⟨hbd, hbg⟩
    have hmul : ∀ i j : Fin n, i.1 ≤ j.1 → j.1 - i.1 < k →
        ((a * b).1 : SqMat n K) i j = if i = j then 1 else 0 := by
      intro i j hij hgap
      change ((a.1 : SqMat n K) * (b.1 : SqMat n K)) i j = _
      rw [Matrix.mul_apply]
      have hterm : ∀ m : Fin n,
          (a.1 : SqMat n K) i m * (b.1 : SqMat n K) m j =
            if m = i ∧ m = j then 1 else 0 := by
        intro m
        by_cases hmi : m.1 < i.1
        · rw [a.2 i m hmi, zero_mul]; simp [Fin.ne_of_lt hmi]
        · by_cases hjm : j.1 < m.1
          · rw [b.2 m j hjm, mul_zero]; simp [Fin.ne_of_gt hjm]
          · by_cases hmi_eq : m = i
            · rw [hmi_eq]
              by_cases hij_eq : i = j
              · rw [← hij_eq, had i, hbd i, mul_one]; simp
              · have hlt : i.1 < j.1 := lt_of_le_of_ne hij (Fin.val_ne_of_ne hij_eq)
                rw [hbg i j hlt hgap, mul_zero]; simp [hij_eq]
            · have hlt : i.1 < m.1 := lt_of_le_of_ne (not_lt.mp hmi) (Fin.val_ne_of_ne (Ne.symm hmi_eq))
              rw [hag i m hlt (by omega), zero_mul]; simp [hmi_eq]
      simp_rw [hterm]
      by_cases hij_eq : i = j
      · subst hij_eq; simp
      · simp only [hij_eq, ↓reduceIte]
        exact Finset.sum_eq_zero fun m _ => if_neg fun h => hij_eq (h.1.symm.trans h.2)
    refine ⟨fun i => ?_, fun i j hij hgap => ?_⟩
    · by_cases hk : 0 < k
      · simpa using hmul i i le_rfl (by omega)
      · change ((a.1 : SqMat n K) * (b.1 : SqMat n K)) i i = 1
        rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [had i, hbd i, mul_one]
        · intro m _ hmi
          rcases lt_or_gt_of_ne hmi with h | h
          · rw [a.2 i m h, zero_mul]
          · rw [b.2 m i h, mul_zero]
        · simp
    · simpa [Fin.ne_of_lt hij] using hmul i j (le_of_lt hij) hgap
  inv_mem' := by
    intro a ha
    have had := ha.1; have hag := ha.2
    have hdiag : ∀ i : Fin n, ((a⁻¹).1 : SqMat n K) i i = 1 := by
      intro i
      have h1 : (((a⁻¹ * a).1 : GLn n K) : SqMat n K) i i = 1 := by
        rw [inv_mul_cancel]; simp
      change (((a⁻¹).1 : SqMat n K) * (a.1 : SqMat n K)) i i = 1 at h1
      rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
      · rwa [had i, mul_one] at h1
      · intro m _ hmi
        rcases lt_or_gt_of_ne hmi with h | h
        · rw [(a⁻¹).2 i m h, zero_mul]
        · rw [a.2 m i h, mul_zero]
      · simp
    refine ⟨hdiag, ?_⟩
    intro i j hij hgap
    obtain ⟨d, hd⟩ : ∃ d, j.1 - i.1 = d := ⟨_, rfl⟩
    induction d using Nat.strong_induction_on generalizing i j with
    | h d ih =>
      have h1 : (((a⁻¹ * a).1 : GLn n K) : SqMat n K) i j = 0 := by
        rw [inv_mul_cancel]; exact Matrix.one_apply_ne (Fin.ne_of_lt hij)
      change (((a⁻¹).1 : SqMat n K) * (a.1 : SqMat n K)) i j = 0 at h1
      rw [Matrix.mul_apply, Finset.sum_eq_single j] at h1
      · rwa [had j, mul_one] at h1
      · intro m _ hmj
        by_cases hmi : m.1 < i.1
        · rw [(a⁻¹).2 i m hmi, zero_mul]
        · by_cases hjm : j.1 < m.1
          · rw [a.2 m j hjm, mul_zero]
          · by_cases hmi_eq : m = i
            · rw [hmi_eq, hag i j hij hgap, mul_zero]
            · have him : i.1 < m.1 := lt_of_le_of_ne (not_lt.mp hmi) (Fin.val_ne_of_ne (Ne.symm hmi_eq))
              have hmj' : m.1 < j.1 := lt_of_le_of_ne (not_lt.mp hjm) (Fin.val_ne_of_ne hmj)
              rw [ih (m.1 - i.1) (by omega) i m him (by omega) rfl, zero_mul]
      · simp

lemma mem_unitUpperGap {n k : ℕ} {K : Type*} [CommRing K] {g : upperTri n K} :
    g ∈ unitUpperGap n k K ↔
      (∀ i : Fin n, (g.1 : SqMat n K) i i = 1) ∧
      ∀ i j : Fin n, i.1 < j.1 → j.1 - i.1 < k → (g.1 : SqMat n K) i j = 0 :=
  Iff.rfl

lemma upperTri_isSolvable (n : ℕ) (K : Type*) [Field K] :
    Group.IsSolvable (upperTri n K) := by
  have hdiag : ∀ (a : upperTri n K) (i : Fin n),
      ((a⁻¹).1 : SqMat n K) i i * (a.1 : SqMat n K) i i = 1 := by
    intro a i
    have h1 : (((a⁻¹ * a).1 : GLn n K) : SqMat n K) i i = 1 := by
      rw [inv_mul_cancel]; simp
    change (((a⁻¹).1 : SqMat n K) * (a.1 : SqMat n K)) i i = 1 at h1
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
    · exact h1
    · intro m _ hmi
      rcases lt_or_gt_of_ne hmi with h | h
      · rw [(a⁻¹).2 i m h, zero_mul]
      · rw [a.2 m i h, mul_zero]
    · simp
  have hmul_diag : ∀ (a b : upperTri n K) (i : Fin n),
      ((a * b).1 : SqMat n K) i i =
        (a.1 : SqMat n K) i i * (b.1 : SqMat n K) i i := by
    intro a b i
    change ((a.1 : SqMat n K) * (b.1 : SqMat n K)) i i = _
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · intro m _ hmi
      rcases lt_or_gt_of_ne hmi with h | h
      · rw [a.2 i m h, zero_mul]
      · rw [b.2 m i h, mul_zero]
    · simp
  have hfirst : derivedSeries (upperTri n K) 1 ≤ unitUpperGap n 1 K := by
    rw [derivedSeries_succ, derivedSeries_zero, Subgroup.commutator_le]
    intro a _ b _
    rw [mem_unitUpperGap]
    refine ⟨fun i => ?_, fun _ _ _ hgap => by omega⟩
    simp only [commutatorElement_def, hmul_diag]
    have ha := hdiag a i
    have hb := hdiag b i
    calc (a.1 : SqMat n K) i i * (b.1 : SqMat n K) i i *
            ((a⁻¹).1 : SqMat n K) i i * ((b⁻¹).1 : SqMat n K) i i
        = (((a⁻¹).1 : SqMat n K) i i * (a.1 : SqMat n K) i i) *
            (((b⁻¹).1 : SqMat n K) i i * (b.1 : SqMat n K) i i) := by
          ring
      _ = 1 := by rw [ha, hb, mul_one]
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ⁅unitUpperGap n k K, unitUpperGap n k K⁆ ≤ unitUpperGap n (k + 1) K := by
    intro k hk
    rw [Subgroup.commutator_le]
    intro a ha b hb
    have hcomm_ab : ∀ i j : Fin n, i.1 < j.1 → j.1 - i.1 < k + 1 →
        ((a * b).1 : SqMat n K) i j =
          ((b * a).1 : SqMat n K) i j := by
      intro i j hij hgap
      have hexp : ∀ u v : upperTri n K, u ∈ unitUpperGap n k K → v ∈ unitUpperGap n k K →
          ((u * v).1 : SqMat n K) i j =
            (u.1 : SqMat n K) i j + (v.1 : SqMat n K) i j := by
        intro u v hu hv
        rcases mem_unitUpperGap.mp hu with ⟨hud, hug⟩
        rcases mem_unitUpperGap.mp hv with ⟨hvd, hvg⟩
        change ((u.1 : SqMat n K) * (v.1 : SqMat n K)) i j = _
        rw [Matrix.mul_apply]
        have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.sum_subset hsub]
        · rw [Finset.sum_pair (Fin.ne_of_lt hij), hud i, one_mul, hvd j, mul_one, add_comm]
        · intro m _ hm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
          by_cases hmi : m.1 < i.1
          · rw [u.2 i m hmi, zero_mul]
          · by_cases hjm : j.1 < m.1
            · rw [v.2 m j hjm, mul_zero]
            · have him : i.1 < m.1 := lt_of_le_of_ne (not_lt.mp hmi) (Fin.val_ne_of_ne (Ne.symm hm.1))
              have hmj : m.1 < j.1 := lt_of_le_of_ne (not_lt.mp hjm) (Fin.val_ne_of_ne hm.2)
              rw [hug i m him (by omega), zero_mul]
      rw [hexp a b ha hb, hexp b a hb ha, add_comm]
    have hprod_mem : a * b ∈ unitUpperGap n k K := mul_mem ha hb
    have hba_inv : (b * a)⁻¹ ∈ unitUpperGap n k K := inv_mem (mul_mem hb ha)
    have habba : a * b * (b * a)⁻¹ ∈ unitUpperGap n k K := mul_mem hprod_mem hba_inv
    have hdiag1 : ∀ i, ((a * b * (b * a)⁻¹).1 : SqMat n K) i i = 1 := (mem_unitUpperGap.mp habba).1
    have heq_comm : a * b * a⁻¹ * b⁻¹ = a * b * (b * a)⁻¹ := by group
    rw [Bracket.bracket]; dsimp only; rw [heq_comm]
    refine ⟨hdiag1, fun i j hij hgap => ?_⟩
    change (((a * b).1 : SqMat n K) *
        (((b * a)⁻¹).1 : SqMat n K)) i j = 0
    have hzero : (((b * a).1 : SqMat n K) *
        (((b * a)⁻¹).1 : SqMat n K)) i j = 0 := by
      change (((b * a * (b * a)⁻¹).1 : GLn n K) : SqMat n K) i j = 0
      rw [mul_inv_cancel]; exact Matrix.one_apply_ne (Fin.ne_of_lt hij)
    rw [← hzero, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hmi : m.1 < i.1
    · rw [(a * b).2 i m hmi, (b * a).2 i m hmi]
    · by_cases hjm : j.1 < m.1
      · rw [((b * a)⁻¹).2 m j hjm, mul_zero, mul_zero]
      · by_cases hmi_eq : m = i
        · rw [hmi_eq, (mem_unitUpperGap.mp hprod_mem).1 i, (mem_unitUpperGap.mp (mul_mem hb ha)).1 i]
        · have him : i.1 < m.1 := lt_of_le_of_ne (not_lt.mp hmi) (Fin.val_ne_of_ne (Ne.symm hmi_eq))
          rw [hcomm_ab i m him (by omega)]
  have hind : ∀ k : ℕ, derivedSeries (upperTri n K) (k + 1) ≤ unitUpperGap n (k + 1) K := by
    intro k
    induction k with
    | zero => exact hfirst
    | succ k ih =>
      rw [derivedSeries_succ]
      exact (Subgroup.commutator_mono ih ih).trans (hstep (k + 1) (Nat.succ_pos k))
  refine ⟨n + 1, le_bot_iff.mp (le_trans (hind n) ?_)⟩
  intro a ha
  rcases mem_unitUpperGap.mp ha with ⟨had, hag⟩
  ext i j
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · rw [hag i j h (by omega)]; exact (Matrix.one_apply_ne (Fin.ne_of_lt h)).symm
  · have hij : i = j := Fin.ext h
    subst hij; simp [had i]
  · rw [a.2 i j h]; exact (Matrix.one_apply_ne (Fin.ne_of_gt h)).symm

def transv {n : ℕ} {K : Type*} [CommRing K] (i j : Fin n) (hij : i ≠ j) (x : K) : GLn n K where
  val := 1 + Matrix.single i j x
  inv := 1 + Matrix.single i j (-x)
  val_inv := by
    have hsq : Matrix.single i j x * Matrix.single i j (-x) = (0 : SqMat n K) := by
      ext a b; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkj : k = j
      · rw [hkj]; simp [hij]
      · simp [Ne.symm hkj]
    calc (1 + Matrix.single i j x) * (1 + Matrix.single i j (-x))
        = 1 + (Matrix.single i j x + Matrix.single i j (-x)) +
            Matrix.single i j x * Matrix.single i j (-x) := by noncomm_ring
      _ = 1 := by rw [hsq, add_zero, ← Matrix.single_add, add_neg_cancel, Matrix.single_zero, add_zero]
  inv_val := by
    have hsq : Matrix.single i j (-x) * Matrix.single i j x = (0 : SqMat n K) := by
      ext a b; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkj : k = j
      · rw [hkj]; simp [hij]
      · simp [Ne.symm hkj]
    calc (1 + Matrix.single i j (-x)) * (1 + Matrix.single i j x)
        = 1 + (Matrix.single i j (-x) + Matrix.single i j x) +
            Matrix.single i j (-x) * Matrix.single i j x := by noncomm_ring
      _ = 1 := by rw [hsq, add_zero, ← Matrix.single_add, neg_add_cancel, Matrix.single_zero, add_zero]

lemma transv_mem_upperTri {n : ℕ} {K : Type*} [CommRing K] {i j : Fin n} (hij : i < j) (x : K) :
    transv i j (ne_of_lt hij) x ∈ upperTri n K := by
  intro a b hba
  simp only [transv, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hba), zero_add,
    Matrix.single, Matrix.of_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; exact absurd hij (not_lt.mpr (le_of_lt hba))
  · rfl

def diagGL {n : ℕ} {K : Type*} [CommRing K] : (Fin n → Kˣ) →* GLn n K where
  toFun t :=
    { val := Matrix.diagonal fun i => (t i : K)
      inv := Matrix.diagonal fun i => (((t i)⁻¹ : Kˣ) : K)
      val_inv := by simp [← Matrix.diagonal_one]
      inv_val := by simp [← Matrix.diagonal_one] }
  map_one' := by ext i j; simp [← Matrix.diagonal_one]
  map_mul' a b := by
    ext i j
    have h : Matrix.diagonal (fun k => (a k : K) * (b k : K)) =
        Matrix.diagonal (fun k => (a k : K)) * Matrix.diagonal (fun k => (b k : K)) :=
      (Matrix.diagonal_mul_diagonal _ _).symm
    exact congr_fun (congr_fun h i) j

lemma diagGL_mem_upperTri {n : ℕ} {K : Type*} [CommRing K] (t : Fin n → Kˣ) :
    diagGL t ∈ upperTri n K := by
  intro i j hij
  exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)

lemma bruhat_decomp {n : ℕ} {K : Type*} [Field K] (g : GLn n K) :
    ∃ (b₁ b₂ : GLn n K) (σ : Equiv.Perm (Fin n)),
      b₁ ∈ upperTri n K ∧ b₂ ∈ upperTri n K ∧
      ((b₁ * g * b₂ : GLn n K) : SqMat n K) =
        Matrix.of fun i j => if i = σ j then (1 : K) else 0 := by
  classical
  have hstep : ∀ m : ℕ, ∀ hm : m ≤ n,
      ∃ (b₁ b₂ : GLn n K) (r : Fin m → Fin n),
        b₁ ∈ upperTri n K ∧ b₂ ∈ upperTri n K ∧ Function.Injective r ∧
        ∀ (j : Fin m) (i : Fin n),
          ((b₁ * g * b₂ : GLn n K) : SqMat n K) i ⟨j.1, Nat.lt_of_lt_of_le j.2 hm⟩ =
            (if i = r j then 1 else 0) ∧
          ∀ (k : Fin n), j.1 < k.1 →
            ((b₁ * g * b₂ : GLn n K) : SqMat n K) (r j) k = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨1, 1, Fin.elim0, one_mem _, one_mem _, fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
    | succ m ih =>
      intro hm
      rcases ih (Nat.le_of_succ_le hm) with ⟨b₁, b₂, r, hb₁, hb₂, hrinj, hcols⟩
      let A := b₁ * g * b₂
      let jm : Fin n := ⟨m, hm⟩
      let S : Finset (Fin n) := Finset.univ.filter fun i => (A : SqMat n K) i jm ≠ 0
      have hS : S.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have hcol0 : ∀ i : Fin n, (A : SqMat n K) i jm = 0 := by
          intro i
          by_contra hne
          have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
          simp [hempty] at this
        have hdet0 : (A : SqMat n K).det = 0 :=
          Matrix.det_eq_zero_of_column_eq_zero jm hcol0
        exact (GeneralLinearGroup.det A).ne_zero hdet0
      let im : Fin n := S.max' hS
      have him_ne : (A : SqMat n K) im jm ≠ 0 :=
        (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
      have him_max : ∀ i : Fin n, im < i → (A : SqMat n K) i jm = 0 := by
        intro i hi
        by_contra hne
        exact not_le.mpr hi (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
      have him_not_r : ∀ j : Fin m, im ≠ r j := by
        intro j heq
        have h0 := (hcols j im).2 jm j.2
        rw [← heq] at h0
        exact him_ne h0
      let c : Kˣ := Units.mk0 ((A : SqMat n K) im jm) him_ne
      let d : GLn n K := diagGL (fun k => if k = jm then c⁻¹ else 1)
      have hd : d ∈ upperTri n K := diagGL_mem_upperTri _
      let uL : GLn n K :=
        { val := 1 + Matrix.of fun i k =>
            if k = im ∧ i < im then -((A * d : GLn n K) : SqMat n K) i jm else 0
          inv := 1 + Matrix.of fun i k =>
            if k = im ∧ i < im then ((A * d : GLn n K) : SqMat n K) i jm else 0
          val_inv := by
            have hsq : (Matrix.of fun i k : Fin n =>
                if k = im ∧ i < im then -((A * d : GLn n K) : SqMat n K) i jm else 0) *
              (Matrix.of fun i k : Fin n =>
                if k = im ∧ i < im then ((A * d : GLn n K) : SqMat n K) i jm else 0) = 0 := by
              ext i k; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
              refine Finset.sum_eq_zero fun l _ => ?_
              by_cases hl : l = im ∧ i < im
              · rcases hl with ⟨rfl, _⟩; simp
              · simp [hl]
            ext i k
            have hsum : (1 + Matrix.of fun i k : Fin n =>
                if k = im ∧ i < im then -((A * d : GLn n K) : SqMat n K) i jm else 0) *
              (1 + Matrix.of fun i k : Fin n =>
                if k = im ∧ i < im then ((A * d : GLn n K) : SqMat n K) i jm else 0) = 1 := by
              rw [add_mul, one_mul, mul_add, mul_one, hsq, add_zero, add_assoc]
              convert add_zero (1 : SqMat n K)
              ext a b; simp; split_ifs <;> ring
            exact congr_fun (congr_fun hsum i) k
          inv_val := by
            have hsq : (Matrix.of fun i k : Fin n =>
                if k = im ∧ i < im then ((A * d : GLn n K) : SqMat n K) i jm else 0) *
              (Matrix.of fun i k : Fin n =>
                if k = im ∧ i < im then -((A * d : GLn n K) : SqMat n K) i jm else 0) = 0 := by
              ext i k; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
              refine Finset.sum_eq_zero fun l _ => ?_
              by_cases hl : l = im ∧ i < im
              · rcases hl with ⟨rfl, _⟩; simp
              · simp [hl]
            ext i k
            have hsum : (1 + Matrix.of fun i k : Fin n =>
                if k = im ∧ i < im then ((A * d : GLn n K) : SqMat n K) i jm else 0) *
              (1 + Matrix.of fun i k : Fin n =>
                if k = im ∧ i < im then -((A * d : GLn n K) : SqMat n K) i jm else 0) = 1 := by
              rw [add_mul, one_mul, mul_add, mul_one, hsq, add_zero, add_assoc]
              convert add_zero (1 : SqMat n K)
              ext a b; simp; split_ifs <;> ring
            exact congr_fun (congr_fun hsum i) k }
      have huL : uL ∈ upperTri n K := by
        intro a b hba
        simp only [uL, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hba), zero_add, Matrix.of_apply]
        split_ifs with h
        · rcases h with ⟨rfl, hab⟩; exact absurd hab (not_lt.mpr (le_of_lt hba))
        · rfl
      let B1 : GLn n K := uL * (A * d)
      let uR : GLn n K :=
        { val := 1 + Matrix.of fun l k =>
            if l = jm ∧ jm < k then -((B1 : GLn n K) : SqMat n K) im k else 0
          inv := 1 + Matrix.of fun l k =>
            if l = jm ∧ jm < k then ((B1 : GLn n K) : SqMat n K) im k else 0
          val_inv := by
            have hsq : (Matrix.of fun l k : Fin n =>
                if l = jm ∧ jm < k then -((B1 : GLn n K) : SqMat n K) im k else 0) *
              (Matrix.of fun l k : Fin n =>
                if l = jm ∧ jm < k then ((B1 : GLn n K) : SqMat n K) im k else 0) = 0 := by
              ext l k; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
              refine Finset.sum_eq_zero fun t _ => ?_
              by_cases ht : t = jm ∧ jm < k
              · rcases ht with ⟨rfl, _⟩; simp
              · simp [ht]
            have hsum : (1 + Matrix.of fun l k : Fin n =>
                if l = jm ∧ jm < k then -((B1 : GLn n K) : SqMat n K) im k else 0) *
              (1 + Matrix.of fun l k : Fin n =>
                if l = jm ∧ jm < k then ((B1 : GLn n K) : SqMat n K) im k else 0) = 1 := by
              rw [add_mul, one_mul, mul_add, mul_one, hsq, add_zero, add_assoc]
              convert add_zero (1 : SqMat n K)
              ext a b; simp; split_ifs <;> ring
            exact hsum
          inv_val := by
            have hsq : (Matrix.of fun l k : Fin n =>
                if l = jm ∧ jm < k then ((B1 : GLn n K) : SqMat n K) im k else 0) *
              (Matrix.of fun l k : Fin n =>
                if l = jm ∧ jm < k then -((B1 : GLn n K) : SqMat n K) im k else 0) = 0 := by
              ext l k; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
              refine Finset.sum_eq_zero fun t _ => ?_
              by_cases ht : t = jm ∧ jm < k
              · rcases ht with ⟨rfl, _⟩; simp
              · simp [ht]
            have hsum : (1 + Matrix.of fun l k : Fin n =>
                if l = jm ∧ jm < k then ((B1 : GLn n K) : SqMat n K) im k else 0) *
              (1 + Matrix.of fun l k : Fin n =>
                if l = jm ∧ jm < k then -((B1 : GLn n K) : SqMat n K) im k else 0) = 1 := by
              rw [add_mul, one_mul, mul_add, mul_one, hsq, add_zero, add_assoc]
              convert add_zero (1 : SqMat n K)
              ext a b; simp; split_ifs <;> ring
            exact hsum }
      have huR : uR ∈ upperTri n K := by
        intro a b hba
        simp only [uR, Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hba), zero_add, Matrix.of_apply]
        split_ifs with h
        · rcases h with ⟨rfl, hab⟩; exact absurd hab (not_lt.mpr (le_of_lt hba))
        · rfl
      have hAd : ∀ i k : Fin n, ((A * d : GLn n K) : SqMat n K) i k =
          (A : SqMat n K) i k * (if k = jm then ((c⁻¹ : Kˣ) : K) else 1) := by
        intro i k
        have hdeq : (fun l : Fin n => (((if l = jm then c⁻¹ else (1 : Kˣ)) : Kˣ) : K)) =
            (fun l : Fin n => if l = jm then ((c⁻¹ : Kˣ) : K) else 1) := by
          funext l; split_ifs <;> simp
        change ((A : SqMat n K) *
            Matrix.diagonal (fun l : Fin n => (((if l = jm then c⁻¹ else (1 : Kˣ)) : Kˣ) : K))) i k = _
        rw [hdeq, Matrix.mul_diagonal]
      have hB1 : ∀ i k : Fin n, (B1 : SqMat n K) i k =
          ((A * d : GLn n K) : SqMat n K) i k +
            if i < im then -((A * d : GLn n K) : SqMat n K) i jm *
              ((A * d : GLn n K) : SqMat n K) im k else 0 := by
        intro i k
        change ((uL : SqMat n K) * ((A * d : GLn n K) : SqMat n K)) i k = _
        rw [add_mul, one_mul, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single im]
        · simp
        · intro l _ hl; simp [hl]
        · simp
      have hB1_col_jm : ∀ i : Fin n, (B1 : SqMat n K) i jm =
          if i = im then 1 else 0 := by
        intro i
        have hAd_im : ((A * d : GLn n K) : SqMat n K) im jm = 1 := by
          rw [hAd]; simp [c, him_ne]
        rw [hB1]
        rcases lt_trichotomy i im with h | rfl | h
        · simp [h, ne_of_lt h, hAd_im]
        · simp [hAd_im]
        · simp [not_lt.mpr (le_of_lt h), ne_of_gt h, hAd, him_max i h]
      have hB1_old_col : ∀ (j : Fin m) (i : Fin n),
          (B1 : SqMat n K) i ⟨j.1, Nat.lt_trans j.2 hm⟩ = if i = r j then 1 else 0 := by
        intro j i
        let jj : Fin n := ⟨j.1, Nat.lt_trans j.2 hm⟩
        have hjj : jj ≠ jm := Fin.ne_of_lt j.2
        have hAd_im : ((A * d : GLn n K) : SqMat n K) im jj = 0 := by
          rw [hAd, if_neg hjj, mul_one]; exact ((hcols j im).1).trans (if_neg (him_not_r j))
        rw [hB1, hAd_im, mul_zero, ite_self, add_zero, hAd]
        rw [if_neg hjj, mul_one]; exact (hcols j i).1
      have hB1_old_row : ∀ (j : Fin m) (k : Fin n), j.1 < k.1 →
          (B1 : SqMat n K) (r j) k = 0 := by
        intro j k hjk
        have hAd_rj_jm : ((A * d : GLn n K) : SqMat n K) (r j) jm = 0 := by
          rw [hAd, (hcols j (r j)).2 jm j.2, zero_mul]
        have hAd_rj_k : ((A * d : GLn n K) : SqMat n K) (r j) k = 0 := by
          rw [hAd, (hcols j (r j)).2 k hjk, zero_mul]
        rw [hB1, hAd_rj_k, hAd_rj_jm]; simp
      have hB2 : ∀ i k : Fin n, ((B1 * uR : GLn n K) : SqMat n K) i k =
          (B1 : SqMat n K) i k +
            if jm < k then (B1 : SqMat n K) i jm *
              -(B1 : SqMat n K) im k else 0 := by
        intro i k
        change ((B1 : SqMat n K) * (uR : SqMat n K)) i k = _
        rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single jm]
        · simp
        · intro l _ hl; simp [hl]
        · simp
      let r' : Fin (m + 1) → Fin n := Fin.snoc r im
      have hr' : Function.Injective r' := by
        intro a b
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · refine Fin.lastCases (fun _ => rfl) (fun b' hab => ?_) b
          simp only [r', Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact False.elim (him_not_r b' hab)
        · refine Fin.lastCases (fun hab => ?_) (fun b' hab => ?_) b
          · simp only [r', Fin.snoc_last, Fin.snoc_castSucc] at hab
            exact False.elim (him_not_r a' hab.symm)
          · simp only [r', Fin.snoc_castSucc] at hab
            exact congr_arg Fin.castSucc (hrinj hab)
      have hmul_eq : (uL * b₁) * g * (b₂ * d * uR) = B1 * uR := by
        simp [B1, A, mul_assoc]
      refine ⟨uL * b₁, b₂ * d * uR, r', mul_mem huL hb₁, mul_mem (mul_mem hb₂ hd) huR, hr', ?_⟩
      intro j i
      rw [hmul_eq]
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [r', Fin.snoc_last, Fin.val_last]
        refine ⟨?_, ?_⟩
        · rw [hB2]; simp [jm, hB1_col_jm i]
        · intro k hmk
          have hjmk : jm < k := hmk
          rw [hB2]; simp [hjmk, hB1_col_jm im]
      · simp only [r', Fin.snoc_castSucc, Fin.val_castSucc]
        refine ⟨?_, ?_⟩
        · have hnot : ¬ jm < ⟨j'.1, by omega⟩ := not_lt.mpr (le_of_lt j'.2)
          rw [hB2]; simp [hnot, hB1_old_col j' i]
        · intro k hjk
          rw [hB2, hB1_old_row j' k hjk, hB1_col_jm (r j')]
          simp [(him_not_r j').symm]
  rcases hstep n le_rfl with ⟨b₁, b₂, r, hb₁, hb₂, hrinj, hcols⟩
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective r (Finite.injective_iff_bijective.mp hrinj)
  refine ⟨b₁, b₂, σ, hb₁, hb₂, ?_⟩
  ext i j
  exact (hcols j i).1

def sl2Embed {n : ℕ} {K : Type*} [CommRing K] (a b : Fin n) (hab : a ≠ b) :
    Matrix.SpecialLinearGroup (Fin 2) K →* GLn n K := by
  classical
  let toMat : SqMat 2 K → SqMat n K := fun M =>
    Matrix.of fun i j =>
      if i = a ∧ j = a then M 0 0
      else if i = a ∧ j = b then M 0 1
      else if i = b ∧ j = a then M 1 0
      else if i = b ∧ j = b then M 1 1
      else if i = j then 1 else 0
  have hone : toMat 1 = 1 := by
    ext i j
    simp only [toMat, Matrix.of_apply, Matrix.one_apply]
    by_cases hia : i = a <;> by_cases hib : i = b <;>
      by_cases hja : j = a <;> by_cases hjb : j = b <;> simp_all
  have hmul : ∀ M N : SqMat 2 K, toMat (M * N) = toMat M * toMat N := by
    intro M N
    ext i j
    simp only [toMat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
    by_cases hi : i = a ∨ i = b
    · have hsub : ({a, b} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub, Finset.sum_pair hab]
      · rcases hi with hia | hib
        · by_cases hja : j = a <;> by_cases hjb : j = b
          · simp [hia, hja, hab, hab.symm]
          · simp [hia, hja, hab, hab.symm]
          · simp [hia, hjb, hab.symm]
          · simp [hia, hja, hjb, Ne.symm hja, Ne.symm hjb, hab, hab.symm]
        · by_cases hja : j = a <;> by_cases hjb : j = b
          · simp [hib, hja, hab, hab.symm]
          · simp [hib, hja, hab, hab.symm]
          · simp [hib, hjb, hab, hab.symm]
          · simp [hib, hja, hjb, Ne.symm hja, Ne.symm hjb, hab, hab.symm]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        rcases hi with hia | hib
        · simp [hia, hab, hk.1, hk.2, Ne.symm hk.1]
        · simp [hib, hab.symm, hk.1, hk.2, Ne.symm hk.2]
    · push Not at hi
      rw [Finset.sum_eq_single i]
      · by_cases hja : j = a <;> by_cases hjb : j = b <;>
          simp [hi.1, hi.2, hja, hjb]
      · intro k _ hki
        simp [hi.1, hi.2, hki.symm]
      · simp
  exact
    { toFun := fun s =>
        { val := toMat s
          inv := toMat (s⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K)
          val_inv := by rw [← hmul, show (s : SqMat 2 K) * ((s⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : SqMat 2 K) = 1 by
            rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one], hone]
          inv_val := by rw [← hmul, show ((s⁻¹ : Matrix.SpecialLinearGroup (Fin 2) K) : SqMat 2 K) * (s : SqMat 2 K) = 1 by
            rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one], hone] }
      map_one' := by ext i j; exact congr_fun (congr_fun hone i) j
      map_mul' := fun s t => by ext i j; exact congr_fun (congr_fun (hmul s t) i) j }

lemma not_solvable_of_transv_pair {n : ℕ} {K : Type*} [Field K] [Infinite K]
    (H : Subgroup (GLn n K)) (a b : Fin n) (hab : a ≠ b)
    (hup : ∀ x : K, transv a b hab x ∈ H)
    (hlo : ∀ x : K, transv b a hab.symm x ∈ H) :
    ¬ Group.IsSolvable H := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : K, c ∉ ({0, 1, -1} : Finset K) := Infinite.exists_notMem_finset _
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  rcases hc with ⟨hc0, hc1, hcm1⟩
  have hc2 : c ^ 2 - 1 ≠ 0 := by
    intro h
    have : (c - 1) * (c + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h1 | h2
    · exact hc1 (sub_eq_zero.mp h1)
    · exact hcm1 (eq_neg_of_add_eq_zero_left h2)
  let φ := sl2Embed (n := n) (K := K) a b hab
  let uSL : K → Matrix.SpecialLinearGroup (Fin 2) K := fun x =>
    ⟨Matrix.of ![![1, x], ![0, 1]], by simp [Matrix.det_fin_two]⟩
  let lSL : K → Matrix.SpecialLinearGroup (Fin 2) K := fun x =>
    ⟨Matrix.of ![![1, 0], ![x, 1]], by simp [Matrix.det_fin_two]⟩
  let dSL : Kˣ → Matrix.SpecialLinearGroup (Fin 2) K := fun t =>
    ⟨Matrix.of ![![(t : K), 0], ![0, ((t⁻¹ : Kˣ) : K)]], by simp [Matrix.det_fin_two]⟩
  have hφu : ∀ x : K, φ (uSL x) = transv a b hab x := by
    intro x; ext i j
    change ((φ (uSL x) : GLn n K) : SqMat n K) i j =
      ((1 : SqMat n K) + Matrix.single a b x) i j
    dsimp only [φ, sl2Embed, uSL]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases hia : i = a
    · rw [hia]
      by_cases hja : j = a
      · rw [hja]; simp [hab.symm]
      · by_cases hjb : j = b
        · rw [hjb]; simp [hab, hab.symm]
        · simp [hja, hjb, Ne.symm hja, Ne.symm hjb]
    · by_cases hib : i = b
      · rw [hib]
        by_cases hjb : j = b
        · rw [hjb]; simp [hab, hab.symm]
        · by_cases hja : j = a
          · rw [hja]; simp [hab, hab.symm]
          · simp [hja, hjb, Ne.symm hjb, hab.symm]
      · simp [hia, hib, Ne.symm hia]
  have hφl : ∀ x : K, φ (lSL x) = transv b a hab.symm x := by
    intro x; ext i j
    change ((φ (lSL x) : GLn n K) : SqMat n K) i j =
      ((1 : SqMat n K) + Matrix.single b a x) i j
    dsimp only [φ, sl2Embed, lSL]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    by_cases hia : i = a
    · rw [hia]
      by_cases hja : j = a
      · rw [hja]; simp [hab.symm]
      · by_cases hjb : j = b
        · rw [hjb]; simp [hab, hab.symm]
        · simp [hja, hjb, Ne.symm hja, hab.symm]
    · by_cases hib : i = b
      · rw [hib]
        by_cases hja : j = a
        · rw [hja]; simp [hab.symm]
        · by_cases hjb : j = b
          · rw [hjb]; simp [hab, hab.symm]
          · simp [hja, hjb, Ne.symm hja, Ne.symm hjb]
      · simp [hia, hib, Ne.symm hib]
  have hd_prod : ∀ t : Kˣ,
      dSL t = uSL (t : K) * lSL (-((t⁻¹ : Kˣ) : K)) * uSL (t : K) *
        (uSL (-1) * lSL 1 * uSL (-1)) := by
    intro t
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, dSL, uSL, lSL]
    ext i j
    have ht : (t : K) * ((t⁻¹ : Kˣ) : K) = 1 := t.mul_inv
    have hmul3 : ∀ s : Kˣ,
        (Matrix.of ![![1, (s : K)], ![0, 1]] : SqMat 2 K) *
          Matrix.of ![![1, 0], ![-((s⁻¹ : Kˣ) : K), 1]] *
          Matrix.of ![![1, (s : K)], ![0, 1]] =
        Matrix.of ![![0, (s : K)], ![-((s⁻¹ : Kˣ) : K), 0]] := fun s => by
      have hs : (s : K) * ((s⁻¹ : Kˣ) : K) = 1 := s.mul_inv
      ext a' b'; fin_cases a' <;> fin_cases b'
      · simp
      · simp
      · simp
      · simp
    have h1 := hmul3 t
    have h2 := hmul3 (-1 : Kˣ)
    have hinv_m1 : ((-1 : Kˣ)⁻¹ : Kˣ) = -1 := by apply inv_eq_of_mul_eq_one_right; ext; simp
    simp only [hinv_m1, Units.val_neg, Units.val_one, neg_neg] at h2
    have htot : ((uSL (t : K) * lSL (-((t⁻¹ : Kˣ) : K)) * uSL (t : K) *
        (uSL (-1) * lSL 1 * uSL (-1)) : Matrix.SpecialLinearGroup (Fin 2) K) :
        SqMat 2 K) = Matrix.of ![![(t : K), 0], ![0, ((t⁻¹ : Kˣ) : K)]] := by
      change (Matrix.of ![![1, (t : K)], ![0, 1]] * Matrix.of ![![1, 0], ![-((t⁻¹ : Kˣ) : K), 1]] *
          Matrix.of ![![1, (t : K)], ![0, 1]]) *
        (Matrix.of ![![1, (-1 : K)], ![0, 1]] * Matrix.of ![![1, 0], ![1, 1]] *
          Matrix.of ![![1, (-1 : K)], ![0, 1]]) = _
      rw [h1, h2]
      ext a' b'; fin_cases a' <;> fin_cases b' <;> simp
    exact congr_fun (congr_fun htot.symm i) j
  let cu : Kˣ := Units.mk0 c hc0
  have hci : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0
  have hinv_d : (dSL cu)⁻¹ = dSL cu⁻¹ := by
    apply inv_eq_of_mul_eq_one_right; apply Subtype.ext
    change (dSL cu : SqMat 2 K) * (dSL cu⁻¹ : SqMat 2 K) = 1
    ext r s; fin_cases r <;> fin_cases s <;> simp [dSL, cu, hc0]
  have hu_comm : ∀ y : K, uSL ((c ^ 2 - 1) * y) =
      dSL cu * uSL y * (dSL cu)⁻¹ * (uSL y)⁻¹ := by
    intro y
    have hinv_u : (uSL y)⁻¹ = uSL (-y) := by
      apply inv_eq_of_mul_eq_one_right; apply Subtype.ext
      change (uSL y : SqMat 2 K) * (uSL (-y) : SqMat 2 K) = 1
      ext r s; fin_cases r <;> fin_cases s <;> simp [uSL]
    rw [hinv_d, hinv_u]; apply Subtype.ext
    change (uSL ((c ^ 2 - 1) * y) : SqMat 2 K) =
      (dSL cu : SqMat 2 K) * (uSL y : SqMat 2 K) *
        (dSL cu⁻¹ : SqMat 2 K) * (uSL (-y) : SqMat 2 K)
    ext r s; fin_cases r <;> fin_cases s
    · simp [uSL, dSL, cu, hci]
    · simp [uSL, dSL, cu]; linear_combination y * hci
    · simp [uSL, dSL, cu]
    · simp [uSL, dSL, cu, mul_comm c⁻¹ c, hci]
  have hl_comm : ∀ y : K, lSL (((c⁻¹) ^ 2 - 1) * y) =
      dSL cu * lSL y * (dSL cu)⁻¹ * (lSL y)⁻¹ := by
    intro y
    have hinv_l : (lSL y)⁻¹ = lSL (-y) := by
      apply inv_eq_of_mul_eq_one_right; apply Subtype.ext
      change (lSL y : SqMat 2 K) * (lSL (-y) : SqMat 2 K) = 1
      ext r s; fin_cases r <;> fin_cases s <;> simp [lSL]
    rw [hinv_d, hinv_l]; apply Subtype.ext
    change (lSL (((c⁻¹) ^ 2 - 1) * y) : SqMat 2 K) =
      (dSL cu : SqMat 2 K) * (lSL y : SqMat 2 K) *
        (dSL cu⁻¹ : SqMat 2 K) * (lSL (-y) : SqMat 2 K)
    ext r s; fin_cases r <;> fin_cases s
    · simp [lSL, dSL, cu, hci]
    · simp [lSL, dSL, cu]
    · simp [lSL, dSL, cu]; linear_combination y * hci
    · simp [lSL, dSL, cu, mul_comm c⁻¹ c, hci]
  have hcinv2 : (c⁻¹) ^ 2 - 1 ≠ 0 := by
    intro h
    have : 1 - c ^ 2 = 0 := by
      have := congr_arg (· * c ^ 2) h
      field_simp [hc0] at this
      linear_combination this
    exact hc2 (by linear_combination -this)
  have hall : ∀ k : ℕ, (∀ x : K, ⟨transv a b hab x, hup x⟩ ∈ derivedSeries H k) ∧
      (∀ x : K, ⟨transv b a hab.symm x, hlo x⟩ ∈ derivedSeries H k) := by
    intro k
    induction k with
    | zero => simp [derivedSeries_zero]
    | succ k ih =>
      have hdH : φ (dSL cu) ∈ H := by
        rw [hd_prod]; simp only [map_mul, hφu, hφl]
        exact mul_mem (mul_mem (mul_mem (hup _) (hlo _)) (hup _))
          (mul_mem (mul_mem (hup _) (hlo _)) (hup _))
      have hd_mem : (⟨φ (dSL cu), hdH⟩ : H) ∈ derivedSeries H k := by
        have h1 : ∀ x : K, (⟨φ (uSL x), (hφu x).symm ▸ hup x⟩ : H) ∈ derivedSeries H k := fun x => by
          have : (⟨φ (uSL x), (hφu x).symm ▸ hup x⟩ : H) = ⟨transv a b hab x, hup x⟩ :=
            Subtype.ext (hφu x)
          rw [this]; exact ih.1 x
        have h2 : ∀ x : K, (⟨φ (lSL x), (hφl x).symm ▸ hlo x⟩ : H) ∈ derivedSeries H k := fun x => by
          have : (⟨φ (lSL x), (hφl x).symm ▸ hlo x⟩ : H) = ⟨transv b a hab.symm x, hlo x⟩ :=
            Subtype.ext (hφl x)
          rw [this]; exact ih.2 x
        have hprod_mem := mul_mem (mul_mem (mul_mem (h1 (cu : K)) (h2 (-((cu⁻¹ : Kˣ) : K)))) (h1 (cu : K)))
          (mul_mem (mul_mem (h1 (-1)) (h2 1)) (h1 (-1)))
        convert hprod_mem using 1
        apply Subtype.ext; simp [hd_prod]
      rw [derivedSeries_succ]
      refine ⟨fun x => ?_, fun x => ?_⟩
      · let y := (c ^ 2 - 1)⁻¹ * x
        have hxy : (c ^ 2 - 1) * y = x := mul_inv_cancel_left₀ hc2 x
        have hc_mem := Subgroup.commutator_mem_commutator hd_mem (ih.1 y)
        have heq_el : (⟨transv a b hab x, hup x⟩ : H) =
            (⟨φ (dSL cu), hdH⟩ : H) * ⟨transv a b hab y, hup y⟩ *
              (⟨φ (dSL cu), hdH⟩ : H)⁻¹ * (⟨transv a b hab y, hup y⟩ : H)⁻¹ := by
          apply Subtype.ext
          change transv a b hab x =
            φ (dSL cu) * transv a b hab y * (φ (dSL cu))⁻¹ * (transv a b hab y)⁻¹
          rw [← hxy, ← hφu ((c ^ 2 - 1) * y), hu_comm y]; simp [map_mul, map_inv, hφu]
        rw [heq_el]; exact hc_mem
      · let y := ((c⁻¹) ^ 2 - 1)⁻¹ * x
        have hxy : ((c⁻¹) ^ 2 - 1) * y = x := mul_inv_cancel_left₀ hcinv2 x
        have hc_mem := Subgroup.commutator_mem_commutator hd_mem (ih.2 y)
        have heq_el : (⟨transv b a hab.symm x, hlo x⟩ : H) =
            (⟨φ (dSL cu), hdH⟩ : H) * ⟨transv b a hab.symm y, hlo y⟩ *
              (⟨φ (dSL cu), hdH⟩ : H)⁻¹ * (⟨transv b a hab.symm y, hlo y⟩ : H)⁻¹ := by
          apply Subtype.ext
          change transv b a hab.symm x =
            φ (dSL cu) * transv b a hab.symm y * (φ (dSL cu))⁻¹ * (transv b a hab.symm y)⁻¹
          rw [← hxy, ← hφl ((c⁻¹ ^ 2 - 1) * y), hl_comm y]; simp [map_mul, map_inv, hφl]
        rw [heq_el]; exact hc_mem
  rintro ⟨k, hk⟩
  have hmem := (hall k).1 1
  rw [hk, Subgroup.mem_bot] at hmem
  have hval : transv a b hab (1 : K) = 1 := congr_arg Subtype.val hmem
  have h1 : ((transv a b hab (1 : K) : GLn n K) : SqMat n K) a b =
      ((1 : GLn n K) : SqMat n K) a b := by rw [hval]
  simp [transv, Matrix.one_apply_ne hab] at h1

lemma upperTri_maximal_solvable (n : ℕ) (K : Type*) [Field K] [Infinite K]
    (H : Subgroup (GLn n K)) (hBH : upperTri n K ≤ H) (hsolv : Group.IsSolvable H) :
    H = upperTri n K := by
  refine le_antisymm ?_ hBH
  intro g hg
  by_contra hgB
  rcases bruhat_decomp g with ⟨b₁, b₂, σ, hb₁, hb₂, hσ⟩
  let w : GLn n K := b₁ * g * b₂
  have hwH : w ∈ H := mul_mem (mul_mem (hBH hb₁) hg) (hBH hb₂)
  have hσ_ne : σ ≠ 1 := by
    intro h1
    have hw1 : w = 1 := by
      ext i j; change (w : SqMat n K) i j = (1 : SqMat n K) i j
      rw [hσ, h1, Matrix.one_apply]; rfl
    have hgeq : g = b₁⁻¹ * b₂⁻¹ := by
      calc g = b₁⁻¹ * (b₁ * g * b₂) * b₂⁻¹ := by group
        _ = b₁⁻¹ * b₂⁻¹ := by rw [show b₁ * g * b₂ = w from rfl, hw1, mul_one]
    exact hgB (hgeq ▸ mul_mem (inv_mem hb₁) (inv_mem hb₂))
  have hinv : ∃ j i : Fin n, j < i ∧ σ i < σ j := by
    by_contra hmono
    push Not at hmono
    have hsm : StrictMono σ := fun j i hji =>
      lt_of_le_of_ne (hmono j i hji) (σ.injective.ne (ne_of_lt hji))
    have hid : ∀ k : Fin n, σ k = k := by
      have hge : ∀ k : Fin n, k.1 ≤ (σ k).1 := by
        intro ⟨k, hk⟩
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have hlt : σ ⟨k, by omega⟩ < σ ⟨k + 1, hk⟩ := hsm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
          have := ih (by omega)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt this hlt)
      have hle : ∀ k : Fin n, (σ k).1 ≤ k.1 := by
        intro k
        obtain ⟨m, rfl⟩ : ∃ m, k = σ.symm m := ⟨σ k, by simp⟩
        have hdown : ∀ d : ℕ, ∀ j : Fin n, n - 1 - j.1 = d → (σ j).1 ≤ j.1 := by
          intro d
          induction d with
          | zero =>
            intro j hj
            have hjlt := j.2
            have hσlt := (σ j).2
            omega
          | succ d ih =>
            intro j hj
            have hjn : j.1 + 1 < n := by omega
            let j1 : Fin n := ⟨j.1 + 1, hjn⟩
            have hlt : (σ j).1 < (σ j1).1 := hsm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
            have h1 : (σ j1).1 ≤ j.1 + 1 := ih j1 (by simp [j1]; omega)
            omega
        exact hdown _ _ rfl
      exact fun k => Fin.ext (le_antisymm (hle k) (hge k))
    exact hσ_ne (Equiv.ext hid)
  rcases hinv with ⟨j, i, hji, hσij⟩
  let a := σ i
  let b := σ j
  have hab : a < b := hσij
  have hup : ∀ x : K, transv a b (ne_of_lt hab) x ∈ H :=
    fun x => hBH (transv_mem_upperTri hab x)
  have hwinv : ((w⁻¹ : GLn n K) : SqMat n K) =
      Matrix.of fun r s => if s = σ r then (1 : K) else 0 := by
    have hmul1 : (w : SqMat n K) *
        (Matrix.of fun r s => if s = σ r then (1 : K) else 0) = 1 := by
      ext r s
      rw [hσ, Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.of_apply]
      rw [Finset.sum_eq_single (σ.symm r)]
      · by_cases hrs : r = s
        · subst hrs; simp
        · simp [hrs, Ne.symm hrs]
      · intro k _ hk
        have : r ≠ σ k := fun h => hk (by rw [h, Equiv.symm_apply_apply])
        simp [this]
      · simp
    have : ((w⁻¹ : GLn n K) : SqMat n K) =
        ((w⁻¹ : GLn n K) : SqMat n K) *
          ((w : SqMat n K) * Matrix.of fun r s => if s = σ r then 1 else 0) := by
      rw [hmul1, mul_one]
    have hinvw : ((w⁻¹ : GLn n K) : SqMat n K) * (w : SqMat n K) = 1 := w.inv_val
    rw [this, ← mul_assoc, hinvw, one_mul]
  have hconj : ∀ x : K, w * transv j i (ne_of_lt hji) x * w⁻¹ = transv b a (ne_of_gt hab) x := by
    intro x
    ext r s
    change ((w : SqMat n K) * (transv j i (ne_of_lt hji) x : SqMat n K) *
      ((w⁻¹ : GLn n K) : SqMat n K)) r s = _
    change ((w : SqMat n K) * (1 + Matrix.single j i x) *
      ((w⁻¹ : GLn n K) : SqMat n K)) r s =
      ((1 : SqMat n K) + Matrix.single b a x) r s
    have hww : (w : SqMat n K) * ((w⁻¹ : GLn n K) : SqMat n K) = 1 := w.val_inv
    rw [mul_add, mul_one, add_mul, hww, Matrix.add_apply, Matrix.add_apply]
    congr 1
    rw [hσ, hwinv, Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp only [Matrix.of_apply, Matrix.single_apply, and_self, ite_true]
        by_cases hrb : r = b <;> by_cases hsa : s = a <;>
          simp [hrb, hsa, a, b, eq_comm]
      · intro k _ hkj; simp [hkj.symm]
      · simp
    · intro k _ hki
      rw [Matrix.mul_apply]
      simp [hki.symm]
    · simp
  have hlo : ∀ x : K, transv b a (ne_of_gt hab) x ∈ H := fun x => by
    rw [← hconj x]
    exact mul_mem (mul_mem hwH (hBH (transv_mem_upperTri hji x))) (inv_mem hwH)
  exact not_solvable_of_transv_pair H a b (ne_of_lt hab) hup hlo hsolv

lemma isZariskiConnected_upperTri (n : ℕ) (K : Type*) [Field K] [Infinite K] :
    IsZariskiConnected (upperTri n K) := by
  let Q : Fin n × Fin n → MvPolynomial (Fin n × Fin n) K := fun p =>
    if p.2 < p.1 then 0 else MvPolynomial.X p
  let Δ : MvPolynomial (Fin n × Fin n) K := ∏ i : Fin n, MvPolynomial.X (i, i)
  refine isZariskiConnected_of_principalOpen (upperTri n K) Q Δ ?_ ?_ ?_
  · intro z
    have hbt : Matrix.BlockTriangular
        (Matrix.of fun i j : Fin n => MvPolynomial.eval z (Q (i, j))) id := by
      intro i j hij
      have hji : j < i := hij
      simp [Q, hji]
    rw [Matrix.det_of_isUpperTriangular hbt]
    simp [Q, Δ]
  · intro z g hg i j hij
    rw [hg]; simp [Q, hij]
  · intro g hg
    refine ⟨fun p => (g : SqMat n K) p.1 p.2, ?_⟩
    ext i j
    simp only [Q, Matrix.of_apply]
    split_ifs with h
    · simp [hg i j h]
    · simp

lemma isBorel_upperTri (n : ℕ) (K : Type*) [Field K] [Infinite K] :
    IsBorelSubgroup (⊤ : Subgroup (GLn n K)) (upperTri n K) := by
  refine ⟨le_top, ?_, isZariskiConnected_upperTri n K, upperTri_isSolvable n K, ?_⟩
  · convert isZariskiClosed_zeroEntries (K := K) {p : Fin n × Fin n | p.2 < p.1} using 1
    ext g; simp [upperTri]
  · intro B' hBB' _ _ _ hsolv
    exact upperTri_maximal_solvable n K B' hBB' hsolv

lemma isZariskiClosed_inter {n : ℕ} {K : Type*} [CommRing K] {S₁ S₂ : Set (GLn n K)}
    (h₁ : IsZariskiClosed S₁) (h₂ : IsZariskiClosed S₂) :
    IsZariskiClosed (S₁ ∩ S₂) := by
  rcases h₁ with ⟨P₁, rfl⟩; rcases h₂ with ⟨P₂, rfl⟩
  refine ⟨P₁ ∪ P₂, ?_⟩
  ext g; simp only [Set.mem_inter_iff, Set.mem_ofPred, Set.mem_union]
  exact ⟨fun ⟨h1, h2⟩ f hf => hf.elim (h1 f) (h2 f),
    fun h => ⟨fun f hf => h f (Or.inl hf), fun f hf => h f (Or.inr hf)⟩⟩

lemma zpow_inj_of_forall_units {K : Type*} [Field K] [Infinite K] {z₁ z₂ : ℤ}
    (h : ∀ c : Kˣ, (c : K) ^ z₁ = (c : K) ^ z₂) : z₁ = z₂ := by
  suffices h0 : ∀ m : ℕ, (∀ c : Kˣ, (c : K) ^ m = 1) → m = 0 by
    rcases lt_trichotomy z₁ z₂ with hlt | heq | hgt
    · have hm : 0 < (z₂ - z₁).toNat := by omega
      have hall : ∀ c : Kˣ, (c : K) ^ (z₂ - z₁).toNat = 1 := fun c => by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ c.ne_zero, h c,
          div_self (zpow_ne_zero _ c.ne_zero)]
      exact absurd (h0 _ hall) (by omega)
    · exact heq
    · have hm : 0 < (z₁ - z₂).toNat := by omega
      have hall : ∀ c : Kˣ, (c : K) ^ (z₁ - z₂).toNat = 1 := fun c => by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_sub₀ c.ne_zero, h c,
          div_self (zpow_ne_zero _ c.ne_zero)]
      exact absurd (h0 _ hall) (by omega)
  intro m hm
  by_contra hne
  let P : Polynomial K := Polynomial.X ^ m - 1
  have hPne : P ≠ 0 := fun h0 => by
    classical
    have := congr_arg (fun q : Polynomial K => q.coeff m) h0
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_pos rfl, Polynomial.coeff_one,
      if_neg hne, sub_zero, Polynomial.coeff_zero] at this
    exact one_ne_zero this
  classical
  have hinf : (Set.univ \ {(0 : K)}).Infinite := Set.infinite_univ.sdiff (Set.finite_singleton 0)
  have hsub : Set.univ \ {(0 : K)} ⊆ (P.roots.toFinset : Set K) := by
    intro x hx
    have hx0 : x ≠ 0 := hx.2
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot]
    have hxm : x ^ m = 1 := hm (Units.mk0 x hx0)
    simp [P, hxm]
  exact hinf (Set.Finite.subset (Finset.finite_toSet _) hsub)

lemma isRootCorootPair_of_isRoot_gl {n : ℕ} {K : Type*} [Field K] [Infinite K]
    (sl2E : ∀ a b : Fin n, a ≠ b → Matrix.SpecialLinearGroup (Fin 2) K →* GLn n K)
    (hsl2_up : ∀ (a b : Fin n) (hab : a ≠ b) (m : Matrix.SpecialLinearGroup (Fin 2) K) (x : K),
      (m : SqMat 2 K) = Matrix.of ![![1, x], ![0, 1]] →
      sl2E a b hab m = transv a b hab x)
    (hsl2_diag : ∀ (a b : Fin n) (hab : a ≠ b) (m : Matrix.SpecialLinearGroup (Fin 2) K) (c : Kˣ),
      (m : SqMat 2 K) = Matrix.of ![![(c : K), 0], ![0, ((c⁻¹ : Kˣ) : K)]] →
      sl2E a b hab m = diagGL (fun k => if k = a then c else if k = b then c⁻¹ else 1))
    (a : Fin n → ℤ) (hroot : IsRoot (⊤ : Subgroup (GLn n K)) diagGL a) :
    IsRootCorootPair (⊤ : Subgroup (GLn n K)) diagGL a a := by
  rcases hroot with ⟨ha, u, ⟨⟨x₀, hx₀⟩, hpoly⟩, _, hconj⟩
  have hex : ∃ i j : Fin n, ∃ P : Polynomial K,
      (∀ x : K, ((u (Multiplicative.ofAdd x) : GLn n K) : SqMat n K) i j = P.eval x) ∧
      ∃ m : ℕ, 1 ≤ m ∧ P.coeff m ≠ 0 := by
    by_contra hall; push Not at hall
    apply hx₀; ext i j
    rcases hpoly i j with ⟨P, hP⟩
    have hconst : P = Polynomial.C (P.coeff 0) := by
      ext m; rcases m with _ | m
      · simp
      · simpa using hall i j P hP (m + 1) (Nat.succ_pos m)
    have h0 : P.eval 0 = (1 : SqMat n K) i j := by
      rw [← hP 0]
      have hu0 : u (Multiplicative.ofAdd (0 : K)) = 1 := map_one u
      rw [hu0]; rfl
    change ((u (Multiplicative.ofAdd x₀) : GLn n K) : SqMat n K) i j = (1 : SqMat n K) i j
    rw [hP x₀, ← h0, hconst]; simp
  rcases hex with ⟨i, j, P, hP, m, hm1, hcm⟩
  have hchar : ∀ t : Fin n → Kˣ,
      (t i : K) * ((t j : K))⁻¹ = ∏ k : Fin n, (t k : K) ^ ((m : ℤ) * a k) := by
    intro t
    let α : K := ∏ k : Fin n, (t k : K) ^ (a k)
    have heval : ∀ x : K,
        (Polynomial.C ((t i : K) * (t j : K)⁻¹) * P).eval x =
          (P.comp (Polynomial.C α * Polynomial.X)).eval x := by
      intro x
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X]
      rw [← hP x, ← hP (α * x)]
      have hc := congr_fun (congr_fun (congr_arg (fun g : GLn n K => (g : SqMat n K))
        (hconj t x)) i) j
      change (Matrix.diagonal (fun k => (t k : K)) *
          (u (Multiplicative.ofAdd x) : SqMat n K) *
          Matrix.diagonal (fun k => (((t k)⁻¹ : Kˣ) : K))) i j = _ at hc
      have hdm : (Matrix.diagonal (fun k => (t k : K)) *
          (u (Multiplicative.ofAdd x) : SqMat n K) *
          Matrix.diagonal (fun k => (((t k)⁻¹ : Kˣ) : K))) i j =
          (t i : K) * (u (Multiplicative.ofAdd x) : SqMat n K) i j * ((t j)⁻¹ : K) := by
        rw [Matrix.mul_diagonal, Matrix.diagonal_mul]; simp
      rw [hdm] at hc; rw [← hc]; ring
    have hpeq : Polynomial.C ((t i : K) * (t j : K)⁻¹) * P = P.comp (Polynomial.C α * Polynomial.X) :=
      Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_univ.mono fun x _ => heval x)
    have hcf := congr_arg (fun q : Polynomial K => q.coeff m) hpeq
    have hlhs : (Polynomial.C ((t i : K) * (t j : K)⁻¹) * P).coeff m =
        ((t i : K) * (t j : K)⁻¹) * P.coeff m := Polynomial.coeff_C_mul P
    have hrhs : (P.comp (Polynomial.C α * Polynomial.X)).coeff m = α ^ m * P.coeff m := by
      rw [Polynomial.comp, Polynomial.eval₂_eq_sum_range]
      rw [Polynomial.finsetSum_coeff]
      have hmem : m ∈ Finset.range (P.natDegree + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hcm))
      have hterm : ∀ k : ℕ, (Polynomial.C (P.coeff k) * (Polynomial.C α * Polynomial.X) ^ k).coeff m =
          if m = k then α ^ k * P.coeff k else 0 := fun k => by
        rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_eq_single m]
      · simp
      · intro k _ hkm; exact if_neg (Ne.symm hkm)
      · intro hn; exact absurd hmem hn
    rw [hlhs, hrhs] at hcf
    have hα : (t i : K) * (t j : K)⁻¹ = α ^ m := mul_right_cancel₀ hcm hcf
    rw [hα]; simp only [α, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← zpow_natCast, ← zpow_mul, mul_comm]
  have hma : ∀ k : Fin n, (m : ℤ) * a k = (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
    intro k
    classical
    refine (zpow_inj_of_forall_units (K := K) fun c => ?_).symm
    let t : Fin n → Kˣ := fun l => if l = k then c else 1
    have ht := hchar t
    have hr : (∏ l : Fin n, (t l : K) ^ ((m : ℤ) * a l)) = (c : K) ^ ((m : ℤ) * a k) := by
      rw [Finset.prod_eq_single k]
      · simp [t]
      · intro l _ hlk; simp [t, hlk]
      · simp
    have hl : (t i : K) * (t j : K)⁻¹ =
        (c : K) ^ ((if k = i then (1 : ℤ) else 0) - (if k = j then 1 else 0)) := by
      by_cases hki : k = i <;> by_cases hkj : k = j
      · rw [if_pos hki, if_pos hkj, ← hki, ← hkj]; simp [t, c.ne_zero]
      · rw [if_pos hki, if_neg hkj, ← hki]; simp [t, show ¬(j = k) from fun h => hkj h.symm]
      · rw [if_neg hki, if_pos hkj, ← hkj]; simp [t, show ¬(i = k) from fun h => hki h.symm]
      · rw [if_neg hki, if_neg hkj]; simp [t, show ¬(i = k) from fun h => hki h.symm, show ¬(j = k) from fun h => hkj h.symm]
    rw [← hl, ← hr, ht]
  have hij : i ≠ j := by
    intro heq; subst heq; apply ha; funext k
    have hk := hma k; simp at hk
    exact hk.resolve_left (by omega)
  have hm_one : m = 1 := by
    have hi := hma i; simp [hij] at hi
    have hle : (m : ℤ) ≤ 1 := Int.le_of_dvd one_pos ⟨a i, hi.symm⟩
    omega
  have ha_eq : ∀ k : Fin n, a k = (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
    intro k; have hk := hma k; rw [hm_one, Nat.cast_one, one_mul] at hk; exact hk
  refine ⟨ha, ?_, sl2E i j hij, ?_⟩
  · have hsq : ∀ k : Fin n, a k * a k = (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
      intro k; rw [ha_eq k]
      rcases eq_or_ne k i with rfl | hki
      · simp [hij]
      · rcases eq_or_ne k j with rfl | hkj
        · simp [hki]
        · simp [hki, hkj]
    simp_rw [hsq]; rw [Finset.sum_add_distrib]; simp
  · let uij : Multiplicative K →* GLn n K :=
      { toFun := fun x => transv i j hij (Multiplicative.toAdd x)
        map_one' := by ext r s; simp [transv, toAdd_one]
        map_mul' := fun x y => by
          ext r s
          change ((1 + Matrix.single i j (Multiplicative.toAdd x + Multiplicative.toAdd y)) :
              SqMat n K) r s =
            ((1 + Matrix.single i j (Multiplicative.toAdd x)) *
              (1 + Matrix.single i j (Multiplicative.toAdd y))) r s
          have h0 : (Matrix.single i j (Multiplicative.toAdd x) : SqMat n K) *
              Matrix.single i j (Multiplicative.toAdd y) = 0 := by
            ext p q; simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases hkj : k = j
            · rw [hkj]; simp [hij]
            · simp [Ne.symm hkj]
          have hring : (1 + Matrix.single i j (Multiplicative.toAdd x) : SqMat n K) *
              (1 + Matrix.single i j (Multiplicative.toAdd y)) =
              1 + Matrix.single i j (Multiplicative.toAdd x + Multiplicative.toAdd y) := by
            calc _ = 1 + (Matrix.single i j (Multiplicative.toAdd x) +
                      Matrix.single i j (Multiplicative.toAdd y)) +
                    Matrix.single i j (Multiplicative.toAdd x) *
                      Matrix.single i j (Multiplicative.toAdd y) := by noncomm_ring
              _ = _ := by rw [h0, add_zero, ← Matrix.single_add]
          rw [hring] }
    refine ⟨uij, fun _ => trivial, ⟨⟨1, fun h1 => ?_⟩, fun r s => ?_⟩,
      hsl2_up i j hij, fun m c hm => ?_, fun t x => ?_⟩
    · have := congr_fun (congr_fun (congr_arg (fun g : GLn n K => (g : SqMat n K)) h1) i) j
      simp [uij, transv, hij] at this
    · refine ⟨Polynomial.C ((1 : SqMat n K) r s) +
          Polynomial.C ((Matrix.single i j (1 : K) : SqMat n K) r s) * Polynomial.X,
        fun x => ?_⟩
      simp only [uij, transv, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Matrix.add_apply, Matrix.single_apply,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      by_cases h : i = r ∧ j = s <;> simp [h]
    · rw [hsl2_diag i j hij m c hm]; congr 1; funext k; rw [ha_eq k]
      rcases eq_or_ne k i with rfl | hki
      · simp [hij]
      · rcases eq_or_ne k j with rfl | hkj
        · simp [hki]
        · simp [hki, hkj]
    · have hprod : (∏ k : Fin n, (t k : K) ^ (a k)) = (t i : K) * (t j : K)⁻¹ := by
        classical
        have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
        rw [← Finset.prod_subset hsub, Finset.prod_pair hij, ha_eq i, ha_eq j]
        · simp [hij, hij.symm]
        · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          rw [ha_eq k]; simp [hk.1, hk.2]
      rw [hprod]
      ext r s
      change (Matrix.diagonal (fun k => (t k : K)) * (1 + Matrix.single i j x) *
          Matrix.diagonal (fun k => (((t k)⁻¹ : Kˣ) : K))) r s =
        (1 + Matrix.single i j ((t i : K) * (t j : K)⁻¹ * x)) r s
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      by_cases hrs : r = s
      · rw [hrs]; simp [show ¬(i = s ∧ j = s) from fun h => hij (h.1.trans h.2.symm)]
      · by_cases hri : r = i <;> by_cases hsj : s = j
        · rw [hri, hsj]; simp [hij]; ring
        · simp [hrs, show ¬(j = s) from fun h => hsj h.symm]
        · simp [hrs, show ¬(i = r) from fun h => hri h.symm]
        · simp [hrs, show ¬(i = r) from fun h => hri h.symm]

abbrev F3 : Type := ZMod 3

local instance instFactPrime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

abbrev K3 : Type := AlgebraicClosure F3

local instance instInfK3 : Infinite K3 := IsAlgClosed.instInfinite

local instance instCharPK3 : CharP K3 3 :=
  charP_of_injective_algebraMap (algebraMap F3 K3).injective 3

lemma frob3_eq_iff (x : K3) : x ^ 3 = x ↔ ∃ c : F3, x = algebraMap F3 K3 c := by
  constructor
  · intro hx
    have hfac : x * (x - 1) * (x + 1) = 0 := by
      calc x * (x - 1) * (x + 1) = x ^ 3 - x := by ring
        _ = 0 := sub_eq_zero.mpr hx
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with rfl | h1'
      · exact ⟨0, (map_zero _).symm⟩
      · exact ⟨1, (sub_eq_zero.mp h1').trans (map_one _).symm⟩
    · refine ⟨2, (eq_neg_of_add_eq_zero_left h2).trans ?_⟩
      have h21 : algebraMap F3 K3 (2 + 1) = 0 := by
        have : (2 + 1 : F3) = 0 := rfl
        rw [this, map_zero]
      rw [map_add, map_one] at h21
      exact (eq_neg_of_add_eq_zero_left h21).symm
  · rintro ⟨c, rfl⟩
    rw [← map_pow]; congr 1
    fin_cases c <;> rfl

lemma glFrob_one_apply {m : ℕ} (g : GLn m K3) (i j : Fin m) :
    ((glFrob m 3 1 K3 g : GLn m K3) : SqMat m K3) i j =
      ((g : SqMat m K3) i j) ^ 3 := by
  simp [glFrob, pow_one, frobenius_def]

lemma isFrobStable_of_entry_cond {m : ℕ} (H : Subgroup (GLn m K3))
    (h : ∀ g : GLn m K3, g ∈ H ↔ glFrob m 3 1 K3 g ∈ H) :
    IsFrobStable (p := 3) 1 H := h

lemma cube_eq_zero_iff (x : K3) : x ^ 3 = 0 ↔ x = 0 :=
  ⟨eq_zero_of_pow_eq_zero, fun h => by simp [h]⟩

lemma cube_eq_one_of_one (x : K3) (h : x = 1) : x ^ 3 = 1 := by simp [h]

def memP5 {K : Type*} [Field K] (g : GLn 5 K) : Prop :=
  ∀ i j : Fin 5, 3 ≤ i.1 → j.1 < 3 → (g : SqMat 5 K) i j = 0

def P5 (K : Type*) [Field K] : Subgroup (GLn 5 K) where
  carrier := {g | memP5 g}
  one_mem' := fun _ _ hi hj => Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))
  mul_mem' := fun {a b} ha hb i j hi hj => by
    change ((a : SqMat 5 K) * (b : SqMat 5 K)) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k.1 < 3
    · rw [ha i k hi hk, zero_mul]
    · rw [hb k j (by omega) hj, mul_zero]
  inv_mem' := fun {a} ha => by
    let W : Submodule K (Fin 5 → K) :=
      Submodule.span K (Set.range fun r : Fin 3 => Pi.single (⟨r.1, by omega⟩ : Fin 5) (1 : K))
    have hmap : ∀ x ∈ W, (a : SqMat 5 K).mulVec x ∈ W := by
      have hgen : ∀ r : Fin 3,
          (a : SqMat 5 K).mulVec (Pi.single ⟨r.1, by omega⟩ 1) ∈ W := by
        intro r
        have heq : (a : SqMat 5 K).mulVec (Pi.single ⟨r.1, by omega⟩ 1) =
            ∑ s : Fin 3, (a : SqMat 5 K) ⟨s.1, by omega⟩ ⟨r.1, by omega⟩ •
              Pi.single (⟨s.1, by omega⟩ : Fin 5) (1 : K) := by
          ext i
          simp only [Matrix.mulVec_single, mul_one, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            Pi.single_apply, mul_ite, mul_zero]
          by_cases hi : i.1 < 3
          · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
            · simp
            · intro (s : Fin 3) _ hs
              refine if_neg fun h => hs (Fin.ext ?_)
              exact (congr_arg Fin.val h).symm
            · simp
          · have h0 : (a : SqMat 5 K) i ⟨r.1, by omega⟩ = 0 := ha i ⟨r.1, by omega⟩ (by omega) r.2
            simp only [Matrix.col_apply, op_smul_eq_mul, h0, zero_mul]
            symm; refine Finset.sum_eq_zero (M := K) fun (s : Fin 3) _ => ?_
            refine if_neg fun h => hi ?_
            have hv : i.1 = s.1 := congr_arg Fin.val h; omega
        rw [heq]
        exact W.sum_mem fun s _ => W.smul_mem _ (Submodule.subset_span ⟨s, rfl⟩)
      intro x hx
      refine Submodule.span_induction (fun _ ⟨r, hr⟩ => hr ▸ hgen r) (by simp)
        (fun u v _ _ hu hv => by rw [Matrix.mulVec_add]; exact W.add_mem hu hv)
        (fun c u _ hu => by rw [Matrix.mulVec_smul]; exact W.smul_mem c hu) hx
    let fW : W →ₗ[K] W :=
      { toFun := fun x => ⟨(a : SqMat 5 K).mulVec x.1, hmap x.1 x.2⟩
        map_add' := fun x y => Subtype.ext (Matrix.mulVec_add _ x.1 y.1)
        map_smul' := fun c x => Subtype.ext (Matrix.mulVec_smul _ c x.1) }
    have hinj : Function.Injective fW := fun x y h => by
      apply Subtype.ext
      have h1 := congr_arg ((a⁻¹ : GLn 5 K) : SqMat 5 K).mulVec (congr_arg Subtype.val h)
      have haiv : ((a⁻¹ : GLn 5 K) : SqMat 5 K) * (a : SqMat 5 K) = 1 := a.inv_val
      change ((a⁻¹ : GLn 5 K) : SqMat 5 K).mulVec ((a : SqMat 5 K).mulVec x.1) =
        ((a⁻¹ : GLn 5 K) : SqMat 5 K).mulVec ((a : SqMat 5 K).mulVec y.1) at h1
      rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, haiv, Matrix.one_mulVec, Matrix.one_mulVec] at h1
    have hsurj : Function.Surjective fW := LinearMap.injective_iff_surjective.mp hinj
    intro i j hi hj
    obtain ⟨w, hw⟩ := hsurj ⟨Pi.single j 1, Submodule.subset_span ⟨⟨j.1, hj⟩, rfl⟩⟩
    have hcol : ((a⁻¹ : GLn 5 K) : SqMat 5 K).mulVec (Pi.single j 1) = w.1 := by
      have h1 := congr_arg ((a⁻¹ : GLn 5 K) : SqMat 5 K).mulVec (congr_arg Subtype.val hw)
      have haiv : ((a⁻¹ : GLn 5 K) : SqMat 5 K) * (a : SqMat 5 K) = 1 := a.inv_val
      simpa only [fW, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_mulVec, haiv,
        Matrix.one_mulVec] using h1.symm
    have hwi : ∀ u ∈ W, u i = 0 := fun u hu =>
      Submodule.span_induction
        (fun _ ⟨r, hr⟩ => by subst hr; exact Pi.single_eq_of_ne (Fin.ne_of_val_ne (by dsimp; omega)) 1)
        rfl (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun c _ _ h1 => by simp [h1]) hu
    have := congr_fun hcol i
    have hci : ((a⁻¹ : GLn 5 K) : SqMat 5 K).mulVec (Pi.single j 1) i =
        ((a⁻¹ : GLn 5 K) : SqMat 5 K) i j := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    exact hci.symm.trans (this.trans (hwi w.1 w.2))

def L5 (K : Type*) [Field K] : Subgroup (GLn 5 K) where
  carrier := {g | ∀ i j : Fin 5, (i.1 < 3 ↔ ¬ j.1 < 3) → (g : SqMat 5 K) i j = 0}
  one_mem' := fun _ _ h => Matrix.one_apply_ne (fun heq => by subst heq; tauto)
  mul_mem' := fun {a b} ha hb i j hij => by
    change ((a : SqMat 5 K) * (b : SqMat 5 K)) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hi : i.1 < 3
    · have hj : ¬ j.1 < 3 := hij.mp hi
      by_cases hk : k.1 < 3
      · rw [hb k j ⟨fun _ => hj, fun _ => hk⟩, mul_zero]
      · rw [ha i k ⟨fun _ => hk, fun _ => hi⟩, zero_mul]
    · have hj : j.1 < 3 := (by by_contra hnj; exact hi (hij.mpr hnj))
      by_cases hk : k.1 < 3
      · rw [ha i k ⟨fun h => absurd h hi, fun h => absurd hk h⟩, zero_mul]
      · rw [hb k j ⟨fun h => absurd h hk, fun h => absurd hj h⟩, mul_zero]
  inv_mem' := fun {a} ha i j hij => by
    have haP : a ∈ P5 K := fun (r s : Fin 5) (hr : 3 ≤ r.1) (hs : s.1 < 3) => ha r s (by omega)
    have hainvP : a⁻¹ ∈ P5 K := (P5 K).inv_mem haP
    by_cases hi : i.1 < 3
    · have hj : 3 ≤ j.1 := by have := hij.mp hi; omega
      let aT : GLn 5 K :=
        { val := (a : SqMat 5 K).transpose
          inv := ((a⁻¹ : GLn 5 K) : SqMat 5 K).transpose
          val_inv := by have hv : ((a⁻¹ : GLn 5 K) : SqMat 5 K) * (a : SqMat 5 K) = 1 := a.inv_val; rw [← Matrix.transpose_mul, hv, Matrix.transpose_one]
          inv_val := by have hv : (a : SqMat 5 K) * ((a⁻¹ : GLn 5 K) : SqMat 5 K) = 1 := a.val_inv; rw [← Matrix.transpose_mul, hv, Matrix.transpose_one] }
      have haTP : aT ∈ P5 K := fun (r s : Fin 5) (hr : 3 ≤ r.1) (hs : s.1 < 3) => ha s r (by omega)
      have haTi : aT⁻¹ ∈ P5 K := (P5 K).inv_mem haTP
      exact haTi j i hj hi
    · have hj : j.1 < 3 := by
        by_contra hnj; exact hi (hij.mpr hnj)
      have hPmem : ∀ r s : Fin 5, 3 ≤ r.1 → s.1 < 3 → ((a⁻¹ : GLn 5 K) : SqMat 5 K) r s = 0 := hainvP
      exact hPmem i j (by omega) hj

def U5 (K : Type*) [Field K] : Subgroup (GLn 5 K) where
  carrier := {g | (∀ i : Fin 5, (g : SqMat 5 K) i i = 1) ∧
    ∀ i j : Fin 5, i ≠ j → ¬ (i.1 < 3 ∧ 3 ≤ j.1) → (g : SqMat 5 K) i j = 0}
  one_mem' := ⟨fun _ => Matrix.one_apply_eq _, fun _ _ hij _ => Matrix.one_apply_ne hij⟩
  mul_mem' := fun {a b} ⟨had, hao⟩ ⟨hbd, hbo⟩ => by
    refine ⟨fun i => ?_, fun i j hij hnot => ?_⟩
    · change ((a : SqMat 5 K) * (b : SqMat 5 K)) i i = 1
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [had i, hbd i, mul_one]
      · intro k _ hki
        by_cases h1 : i.1 < 3 ∧ 3 ≤ k.1
        · rw [hbo k i hki (by omega), mul_zero]
        · rw [hao i k hki.symm h1, zero_mul]
      · simp
    · change ((a : SqMat 5 K) * (b : SqMat 5 K)) i j = 0
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hki : k = i
      · rw [hki, had i, one_mul, hbo i j hij hnot]
      · by_cases hkj : k = j
        · rw [hkj, hao i j hij hnot, zero_mul]
        · by_cases h1 : i.1 < 3 ∧ 3 ≤ k.1
          · rw [hbo k j hkj (by omega), mul_zero]
          · rw [hao i k (Ne.symm hki) h1, zero_mul]
  inv_mem' := fun {a} ⟨had, hao⟩ => by
    let N : SqMat 5 K := (a : SqMat 5 K) - 1
    have hN : ∀ i j : Fin 5, ¬ (i.1 < 3 ∧ 3 ≤ j.1) → N i j = 0 := fun i j h => by
      by_cases hij : i = j
      · subst hij; simp [N, had i]
      · simp [N, hao i j hij h, Matrix.one_apply_ne hij]
    have hN2 : N * N = 0 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.1 < 3
      · rw [hN i k (by omega), zero_mul]
      · rw [hN k j (by omega), mul_zero]
    have hinv : ((a⁻¹ : GLn 5 K) : SqMat 5 K) = 1 - N := by
      have hmul : (a : SqMat 5 K) * (1 - N) = 1 := by
        have haN : (a : SqMat 5 K) = 1 + N := by simp [N]
        calc (a : SqMat 5 K) * (1 - N)
            = (1 + N) * (1 - N) := by rw [haN]
          _ = 1 - N * N := by noncomm_ring
          _ = 1 := by rw [hN2, sub_zero]
      calc ((a⁻¹ : GLn 5 K) : SqMat 5 K)
          = ((a⁻¹ : GLn 5 K) : SqMat 5 K) * ((a : SqMat 5 K) * (1 - N)) := by
              rw [hmul, Matrix.mul_one]
        _ = 1 - N := by have hv : ((a⁻¹ : GLn 5 K) : SqMat 5 K) * (a : SqMat 5 K) = 1 := a.inv_val; rw [← Matrix.mul_assoc, hv, Matrix.one_mul]
    exact ⟨fun i => by rw [hinv]; simp [hN i i (by omega)],
      fun i j hij hnot => by rw [hinv]; simp [Matrix.one_apply_ne hij, hN i j hnot]⟩

def split5 : Fin 5 ≃ Fin 3 ⊕ Fin 2 where
  toFun i := if h : i.1 < 3 then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - 3, by omega⟩
  invFun
    | Sum.inl a => ⟨a.1, by omega⟩
    | Sum.inr b => ⟨b.1 + 3, by omega⟩
  left_inv i := by
    by_cases h : i.1 < 3
    · simp [h]
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega
  right_inv x := by cases x with | inl a => simp | inr b => simp [show ¬(b.1 + 3 < 3) by omega]

def blockMat {R : Type*} [Zero R] (A : SqMat 3 R) (D : SqMat 2 R) :
    SqMat 5 R :=
  Matrix.reindex split5.symm split5.symm (Matrix.fromBlocks A 0 0 D)

lemma blockMat_one {R : Type*} [CommRing R] :
    blockMat (1 : SqMat 3 R) (1 : SqMat 2 R) = 1 := by
  simp [blockMat, Matrix.fromBlocks_one]

lemma blockMat_mul {R : Type*} [CommRing R]
    (A₁ A₂ : SqMat 3 R) (D₁ D₂ : SqMat 2 R) :
    blockMat A₁ D₁ * blockMat A₂ D₂ = blockMat (A₁ * A₂) (D₁ * D₂) := by
  simp [blockMat, Matrix.fromBlocks_multiply]

lemma blockMat_det {R : Type*} [CommRing R]
    (A : SqMat 3 R) (D : SqMat 2 R) :
    (blockMat A D).det = A.det * D.det := by
  simp [blockMat, Matrix.det_fromBlocks_zero₂₁]

def blockEquivL5 (K : Type*) [Field K] : GLn 3 K × GLn 2 K ≃* L5 K where
  toFun p :=
    ⟨{ val := blockMat (p.1 : SqMat 3 K) (p.2 : SqMat 2 K)
       inv := blockMat ((p.1⁻¹ : GLn 3 K) : SqMat 3 K)
         ((p.2⁻¹ : GLn 2 K) : SqMat 2 K)
       val_inv := by
         have h1 : (p.1 : SqMat 3 K) * ((p.1⁻¹ : GLn 3 K) : SqMat 3 K) = 1 := p.1.val_inv
         have h2 : (p.2 : SqMat 2 K) * ((p.2⁻¹ : GLn 2 K) : SqMat 2 K) = 1 := p.2.val_inv
         rw [blockMat_mul, h1, h2, blockMat_one]
       inv_val := by
         have h1 : ((p.1⁻¹ : GLn 3 K) : SqMat 3 K) * (p.1 : SqMat 3 K) = 1 := p.1.inv_val
         have h2 : ((p.2⁻¹ : GLn 2 K) : SqMat 2 K) * (p.2 : SqMat 2 K) = 1 := p.2.inv_val
         rw [blockMat_mul, h1, h2, blockMat_one] },
     fun i j hij => by
       dsimp only [blockMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, split5,
         Equiv.coe_fn_mk]
       by_cases hi : i.1 < 3
       · have hj : ¬ j.1 < 3 := hij.mp hi; simp [hi, hj]
       · have hj : j.1 < 3 := by by_contra h; exact hi (hij.mpr h)
         simp [hi, hj]⟩
  invFun g :=
    let sub1 : GLn 5 K → SqMat 3 K := fun x =>
      Matrix.of fun a b => (x : SqMat 5 K) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
    let sub2 : GLn 5 K → SqMat 2 K := fun x =>
      Matrix.of fun a b => (x : SqMat 5 K) ⟨a.1 + 3, by omega⟩ ⟨b.1 + 3, by omega⟩
    have hmul1 : ∀ x y : L5 K, sub1 (x.1 * y.1) = sub1 x.1 * sub1 y.1 := fun x y => by
      ext a b; simp only [sub1, Matrix.of_apply, Matrix.mul_apply, Units.val_mul]
      have hsub : ({(0 : Fin 5), 1, 2} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, Fin.sum_univ_three]
        exact (add_assoc _ _ _).symm
      · intro k _ hk; have hk3 : ¬ k.1 < 3 := by fin_cases k <;> simp_all
        rw [x.2 ⟨a.1, by omega⟩ k ⟨fun _ => hk3, fun _ => a.2⟩, zero_mul]
    have hmul2 : ∀ x y : L5 K, sub2 (x.1 * y.1) = sub2 x.1 * sub2 y.1 := fun x y => by
      ext a b; simp only [sub2, Matrix.of_apply, Matrix.mul_apply, Units.val_mul]
      have hsub : ({(3 : Fin 5), 4} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Fin.sum_univ_two]; simp
      · intro k _ hk; have hk3 : k.1 < 3 := by fin_cases k <;> simp_all
        rw [x.2 ⟨a.1 + 3, by omega⟩ k (by dsimp; omega), zero_mul]
    have hone1 : sub1 1 = 1 := by
      ext a b; simp [sub1, Matrix.one_apply, Fin.ext_iff]
    have hone2 : sub2 1 = 1 := by
      ext a b; simp [sub2, Matrix.one_apply, Fin.ext_iff]
    ({ val := sub1 g.1, inv := sub1 (g⁻¹).1,
       val_inv := by rw [← hmul1 g g⁻¹]; simp [hone1],
       inv_val := by rw [← hmul1 g⁻¹ g]; simp [hone1] },
     { val := sub2 g.1, inv := sub2 (g⁻¹).1,
       val_inv := by rw [← hmul2 g g⁻¹]; simp [hone2],
       inv_val := by rw [← hmul2 g⁻¹ g]; simp [hone2] })
  left_inv p := by
    apply Prod.ext <;> ext a b
    · simp [blockMat, split5]
    · simp [blockMat, split5]
  right_inv g := by
    apply Subtype.ext; ext i j
    dsimp only [blockMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, split5,
      Equiv.coe_fn_mk]
    by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
    · simp [hi, hj]
    · simp [hi, hj]; exact (g.2 i j ⟨fun _ => hj, fun _ => hi⟩).symm
    · simp [hi, hj]; exact (g.2 i j ⟨fun h => absurd h hi, fun h => absurd hj h⟩).symm
    · simp only [hi, hj, ↓reduceDIte, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
      have hi' : (⟨i.1 - 3 + 3, by omega⟩ : Fin 5) = i := Fin.ext (by dsimp; omega)
      have hj' : (⟨j.1 - 3 + 3, by omega⟩ : Fin 5) = j := Fin.ext (by dsimp; omega)
      exact congr_arg₂ (g.1 : SqMat 5 K) hi' hj'
  map_mul' p q := by
    apply Subtype.ext; ext i j
    exact congr_fun (congr_fun (blockMat_mul (p.1 : SqMat 3 K) (q.1 : SqMat 3 K) (p.2 : SqMat 2 K) (q.2 : SqMat 2 K)).symm i) j

lemma nilp_pow_dim_eq_zero {m k : ℕ} {K : Type*} [Field K]
    (N : SqMat m K) (hk : N ^ k = 0) : N ^ m = 0 := by
  let R : ℕ → Submodule K (Fin m → K) := fun t => LinearMap.range (N ^ t).mulVecLin
  have hanti : ∀ t : ℕ, R (t + 1) ≤ R t := fun t => by
    rintro _ ⟨x, rfl⟩
    exact ⟨N.mulVec x, by change (N ^ t).mulVec (N.mulVec x) = (N ^ (t + 1)).mulVec x; rw [Matrix.mulVec_mulVec, ← pow_succ]⟩
  have hstep : ∀ d : ℕ, R (d + 1) = R d → R (d + 2) = R (d + 1) := fun d hd => by
    refine le_antisymm (hanti (d + 1)) ?_
    rintro _ ⟨y, rfl⟩
    have hy : (N ^ d).mulVec y ∈ R (d + 1) := hd.symm ▸ ⟨y, rfl⟩
    rcases hy with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    change (N ^ (d + 2)).mulVec z = (N ^ (d + 1)).mulVec y
    have hz' : (N ^ (d + 1)).mulVec z = (N ^ d).mulVec y := by simpa using hz
    calc (N ^ (d + 2)).mulVec z = (N * N ^ (d + 1)).mulVec z := by rw [pow_succ']
      _ = N.mulVec ((N ^ (d + 1)).mulVec z) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = N.mulVec ((N ^ d).mulVec y) := congr_arg N.mulVec hz'
      _ = (N * N ^ d).mulVec y := Matrix.mulVec_mulVec _ _ _
      _ = (N ^ (d + 1)).mulVec y := by rw [← pow_succ']
  have hstab : ∀ t : ℕ, R (t + 1) = R t → ∀ s : ℕ, R (t + s) = R t := by
    intro t ht s; induction s with
    | zero => rfl
    | succ s ih =>
      have hnext : ∀ u : ℕ, R (t + u + 1) = R (t + u) := fun u => by
        induction u with
        | zero => exact ht
        | succ u ihu => exact hstep (t + u) ihu
      exact (hnext s).trans ih
  have hex_eq : ∃ t ≤ m, R (t + 1) = R t := by
    by_contra hall; push Not at hall
    have hlt : ∀ t ≤ m, Module.finrank K (R (t + 1)) < Module.finrank K (R t) := fun t ht =>
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hanti t) (hall t ht))
    have hbound : ∀ t ≤ m + 1, Module.finrank K (R t) + t ≤ m := by
      intro t; induction t with
      | zero => intro _; have h := (Submodule.finrank_le (R 0)).trans_eq (Module.finrank_fin_fun (R := K) (n := m)); omega
      | succ t ih =>
        intro ht; have := ih (by omega); have := hlt t (by omega); omega
    have := hbound (m + 1) le_rfl; omega
  rcases hex_eq with ⟨t, htm, ht⟩
  have hRm : R m = ⊥ := by
    rcases le_or_gt k m with hkm | hmk
    · have h0 : N ^ m = 0 := by
        have hm' : m = k + (m - k) := by omega
        calc N ^ m = N ^ (k + (m - k)) := congr_arg (N ^ ·) hm'
          _ = 0 := by rw [pow_add, hk, zero_mul]
      ext x; simp [R, h0]
    · have h1 : R m = R t := by simpa [Nat.add_sub_of_le htm] using hstab t ht (m - t)
      have h2 : R k = R t := by simpa [Nat.add_sub_of_le (htm.trans hmk.le)] using hstab t ht (k - t)
      rw [h1, ← h2]; ext x; simp [R, hk]
  exact Matrix.ext_of_mulVec_single fun j => by
    have h0 : (N ^ m).mulVec (Pi.single j 1) = 0 :=
      (Submodule.mem_bot K).mp (hRm ▸ ⟨Pi.single j 1, rfl⟩)
    simpa only [Matrix.zero_mulVec] using h0

noncomputable def g0K3 : K3ˣ := Units.mk0 (-1 : K3) (neg_ne_zero.mpr one_ne_zero)

lemma two_ne_zero_K3 : (2 : K3) ≠ 0 := by
  intro h
  have h3 : (3 : K3) = 0 := CharP.cast_eq_zero K3 3
  have h1 : (1 : K3) = 0 := by linear_combination h3 - h
  exact one_ne_zero h1

noncomputable def s5 : GLn 5 K3 := diagGL (fun k : Fin 5 => g0K3 ^ (![0, 0, 0, 1, 1] k))

noncomputable def omegaC : ℂˣ := Units.mk0 (-1 : ℂ) (by norm_num)

noncomputable def glFrobEquiv (m : ℕ) :
    frobFixed (p := 3) 1 (⊤ : Subgroup (GLn m K3)) ≃* GLn m F3 := by
  let emb : GLn m F3 →* frobFixed (p := 3) 1 (⊤ : Subgroup (GLn m K3)) :=
    { toFun := fun g =>
        ⟨⟨GeneralLinearGroup.map (algebraMap F3 K3) g, trivial⟩, by
          change glFrob m 3 1 K3 _ = _; ext i j; rw [glFrob_one_apply]
          change (algebraMap F3 K3 ((g : SqMat m F3) i j)) ^ 3 =
            algebraMap F3 K3 ((g : SqMat m F3) i j)
          exact (frob3_eq_iff _).mpr ⟨_, rfl⟩⟩
      map_one' := by apply Subtype.ext; apply Subtype.ext; simp
      map_mul' := fun a b => by apply Subtype.ext; apply Subtype.ext; simp }
  have hbij : Function.Bijective emb := by
    refine ⟨fun a b h => ?_, fun g => ?_⟩
    · ext i j
      have hij := congr_fun (congr_fun (congr_arg
        (fun z : frobFixed (p := 3) 1 (⊤ : Subgroup (GLn m K3)) =>
          (z.1.1 : SqMat m K3)) h) i) j
      exact (algebraMap F3 K3).injective hij
    · have hfix : glFrob m 3 1 K3 g.1.1 = g.1.1 := g.2
      have hfix_inv : glFrob m 3 1 K3 (g.1.1)⁻¹ = (g.1.1)⁻¹ := by
        rw [map_inv, hfix]
      have hent : ∀ i j, ∃ c : F3, (g.1.1 : SqMat m K3) i j = algebraMap F3 K3 c :=
        fun i j => (frob3_eq_iff _).mp (by
          rw [← glFrob_one_apply, hfix])
      have hentI : ∀ i j, ∃ c : F3, ((g.1.1⁻¹ : GLn m K3) : SqMat m K3) i j = algebraMap F3 K3 c :=
        fun i j => (frob3_eq_iff _).mp (by
          rw [← glFrob_one_apply, hfix_inv])
      let M : SqMat m F3 := fun i j => Classical.choose (hent i j)
      let N : SqMat m F3 := fun i j => Classical.choose (hentI i j)
      have hM : ∀ i j, algebraMap F3 K3 (M i j) = (g.1.1 : SqMat m K3) i j :=
        fun i j => (Classical.choose_spec (hent i j)).symm
      have hN : ∀ i j, algebraMap F3 K3 (N i j) = ((g.1.1⁻¹ : GLn m K3) : SqMat m K3) i j :=
        fun i j => (Classical.choose_spec (hentI i j)).symm
      have hMN : M * N = 1 := by
        ext i j; apply (algebraMap F3 K3).injective
        simp only [Matrix.mul_apply, map_sum, map_mul, hM, hN, Matrix.one_apply, apply_ite (algebraMap F3 K3),
          map_one, map_zero]
        exact congr_fun (congr_fun g.1.1.val_inv i) j
      have hNM : N * M = 1 := by
        ext i j; apply (algebraMap F3 K3).injective
        simp only [Matrix.mul_apply, map_sum, map_mul, hM, hN, Matrix.one_apply, apply_ite (algebraMap F3 K3),
          map_one, map_zero]
        exact congr_fun (congr_fun g.1.1.inv_val i) j
      refine ⟨⟨M, N, hMN, hNM⟩, ?_⟩
      apply Subtype.ext; apply Subtype.ext; ext i j
      exact hM i j
  exact (MulEquiv.ofBijective emb hbij).symm

noncomputable def l5FrobEquiv :
    frobFixed (p := 3) 1 (L5 K3) ≃* GLn 3 F3 × GLn 2 F3 where
  toFun l :=
    let p := (blockEquivL5 K3).symm l.1
    have hfix : glFrob 5 3 1 K3 l.1.1 = l.1.1 := l.2
    have hp1_ent : ∀ a b : Fin 3, (p.1 : SqMat 3 K3) a b =
        (l.1.1 : SqMat 5 K3) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ := fun _ _ => rfl
    have hp2_ent : ∀ a b : Fin 2, (p.2 : SqMat 2 K3) a b =
        (l.1.1 : SqMat 5 K3) ⟨a.1 + 3, by omega⟩ ⟨b.1 + 3, by omega⟩ := fun _ _ => rfl
    have hf1 : glFrob 3 3 1 K3 p.1 = p.1 := by
      ext a b; rw [glFrob_one_apply, hp1_ent, ← glFrob_one_apply, hfix]
    have hf2 : glFrob 2 3 1 K3 p.2 = p.2 := by
      ext a b; rw [glFrob_one_apply, hp2_ent, ← glFrob_one_apply, hfix]
    (glFrobEquiv 3 ⟨⟨p.1, trivial⟩, hf1⟩, glFrobEquiv 2 ⟨⟨p.2, trivial⟩, hf2⟩)
  invFun q :=
    let g1 : GLn 3 K3 := ((glFrobEquiv 3).symm q.1).1.1
    let g2 : GLn 2 K3 := ((glFrobEquiv 2).symm q.2).1.1
    ⟨blockEquivL5 K3 (g1, g2), by
      have hf1 : glFrob 3 3 1 K3 g1 = g1 := ((glFrobEquiv 3).symm q.1).2
      have hf2 : glFrob 2 3 1 K3 g2 = g2 := ((glFrobEquiv 2).symm q.2).2
      change glFrob 5 3 1 K3 (blockEquivL5 K3 (g1, g2)).1 = (blockEquivL5 K3 (g1, g2)).1
      ext i j; rw [glFrob_one_apply]
      change (blockMat (g1 : SqMat 3 K3) (g2 : SqMat 2 K3) i j) ^ 3 =
        blockMat (g1 : SqMat 3 K3) (g2 : SqMat 2 K3) i j
      change (Matrix.fromBlocks (g1 : SqMat 3 K3) 0 0 (g2 : SqMat 2 K3) (split5 i) (split5 j)) ^ 3 =
        Matrix.fromBlocks (g1 : SqMat 3 K3) 0 0 (g2 : SqMat 2 K3) (split5 i) (split5 j)
      by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
      · have hsi : split5 i = Sum.inl ⟨i.1, hi⟩ := dif_pos hi
        have hsj : split5 j = Sum.inl ⟨j.1, hj⟩ := dif_pos hj
        rw [hsi, hsj, Matrix.fromBlocks_apply₁₁, ← glFrob_one_apply, hf1]
      · simp [split5, hi, hj]
      · simp [split5, hi, hj]
      · have hsi : split5 i = Sum.inr ⟨i.1 - 3, by omega⟩ := dif_neg hi
        have hsj : split5 j = Sum.inr ⟨j.1 - 3, by omega⟩ := dif_neg hj
        rw [hsi, hsj, Matrix.fromBlocks_apply₂₂, ← glFrob_one_apply, hf2]⟩
  left_inv l := by
    apply Subtype.ext
    change blockEquivL5 K3 _ = l.1
    simp only [MulEquiv.symm_apply_apply]
    exact (blockEquivL5 K3).apply_symm_apply l.1
  right_inv q := by
    apply Prod.ext
    · refine (congr_arg (glFrobEquiv 3) ?_).trans ((glFrobEquiv 3).apply_symm_apply q.1)
      apply Subtype.ext; apply Subtype.ext
      exact congr_arg Prod.fst ((blockEquivL5 K3).symm_apply_apply _)
    · refine (congr_arg (glFrobEquiv 2) ?_).trans ((glFrobEquiv 2).apply_symm_apply q.2)
      apply Subtype.ext; apply Subtype.ext
      exact congr_arg Prod.snd ((blockEquivL5 K3).symm_apply_apply _)
  map_mul' a b := by
    apply Prod.ext
    · change glFrobEquiv 3 _ = glFrobEquiv 3 _ * glFrobEquiv 3 _
      rw [← map_mul]; congr 1; apply Subtype.ext; apply Subtype.ext
      exact congr_arg Prod.fst (map_mul (blockEquivL5 K3).symm a.1 b.1)
    · change glFrobEquiv 2 _ = glFrobEquiv 2 _ * glFrobEquiv 2 _
      rw [← map_mul]; congr 1; apply Subtype.ext; apply Subtype.ext
      exact congr_arg Prod.snd (map_mul (blockEquivL5 K3).symm a.1 b.1)

lemma glFrobEquiv_symm_val {m : ℕ} (g : GLn m F3) :
    (((glFrobEquiv m).symm g).1.1 : GLn m K3) =
      GeneralLinearGroup.map (algebraMap F3 K3) g := rfl

noncomputable def f3Sign : F3ˣ →* ℂˣ where
  toFun u := if (u : F3) = 1 then 1 else omegaC
  map_one' := rfl
  map_mul' a b := by
    have h12 : ∀ x : F3, x ≠ 0 → x = 1 ∨ x = 2 := by decide
    have ha := h12 (a : F3) a.ne_zero
    have hb := h12 (b : F3) b.ne_zero
    have hsq : omegaC * omegaC = 1 := by ext; simp [omegaC]
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp [Units.val_mul, ha, hb, hsq, show (2 : F3) ≠ 1 by decide,
        show ((2 : F3) * 2 = 1) by decide]

noncomputable def theta5 : frobFixed (p := 3) 1 (L5 K3) →* ℂˣ :=
  f3Sign.comp (GeneralLinearGroup.det.comp
    ((MonoidHom.snd (GLn 3 F3) (GLn 2 F3)).comp (l5FrobEquiv : frobFixed (p := 3) 1 (L5 K3) →* GLn 3 F3 × GLn 2 F3)))

lemma isRegularLeviSeriesPair_5 :
    IsRegularLeviSeriesPair (p := 3) 1 (⊤ : Subgroup (GLn 5 K3)) (L5 K3) diagGL s5 theta5 := by
  have hs_diag : ∀ k : Fin 5, (g0K3 ^ (![0, 0, 0, 1, 1] k) : K3) =
      if k.1 < 3 then 1 else -1 := fun k => by fin_cases k <;> simp [g0K3]
  refine ⟨fun g _ => ?_, fun l hunip => ?_, g0K3, omegaC, ![0, 0, 0, 1, 1], ?_, ?_, ?_, rfl, ?_⟩
  · constructor
    · intro hg; ext i j
      change ((g : SqMat 5 K3) * Matrix.diagonal (fun k => (g0K3 ^ (![0, 0, 0, 1, 1] k) : K3))) i j =
        (Matrix.diagonal (fun k => (g0K3 ^ (![0, 0, 0, 1, 1] k) : K3)) * (g : SqMat 5 K3)) i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [hs_diag]
      by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
      · simp [hi, hj]
      · simp [hi, hj, hg i j ⟨fun _ => hj, fun _ => hi⟩]
      · simp [hi, hj, hg i j ⟨fun h => absurd h hi, fun h => absurd hj h⟩]
      · simp [hi, hj, mul_comm]
    · intro hcomm i j hij
      have hc := congr_fun (congr_fun (congr_arg (fun x : GLn 5 K3 => (x : SqMat 5 K3)) hcomm) i) j
      change ((g : SqMat 5 K3) * Matrix.diagonal (fun k => (g0K3 ^ (![0, 0, 0, 1, 1] k) : K3))) i j =
        (Matrix.diagonal (fun k => (g0K3 ^ (![0, 0, 0, 1, 1] k) : K3)) * (g : SqMat 5 K3)) i j at hc
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
      simp only [hs_diag] at hc
      by_cases hi : i.1 < 3
      · have hj : ¬ j.1 < 3 := hij.mp hi
        simp only [hi, hj, ↓reduceIte, mul_neg, mul_one, one_mul] at hc
        have h2 : (2 : K3) * (g : SqMat 5 K3) i j = 0 := by linear_combination -hc
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero_K3
      · have hj : j.1 < 3 := by by_contra h; exact hi (hij.mpr h)
        simp only [hi, hj, ↓reduceIte, mul_one, neg_mul, one_mul] at hc
        have h2 : (2 : K3) * (g : SqMat 5 K3) i j = 0 := by linear_combination hc
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero_K3
  ·
    have hl9 : l ^ 9 = 1 := by
      apply Subtype.ext; apply Subtype.ext; ext i j
      let N : SqMat 5 K3 := (l.1.1 : SqMat 5 K3) - 1
      have hN5 : N ^ 5 = 0 := hunip
      have hN9 : N ^ 9 = 0 := by rw [show (9 : ℕ) = 5 + 4 by rfl, pow_add, hN5, zero_mul]
      have hpow : (l.1.1 : SqMat 5 K3) ^ 9 = 1 := by
        have hlN : (l.1.1 : SqMat 5 K3) = 1 + N := by simp [N]
        have hadd3 : ∀ M : SqMat 5 K3, (1 + M) ^ 3 = 1 + M ^ 3 := fun M => by
          have h3 : (3 : K3) = 0 := CharP.cast_eq_zero K3 3
          have hexp : (1 + M) ^ 3 = 1 + (3 : K3) • M + (3 : K3) • M ^ 2 + M ^ 3 := by
            ext r s; simp [pow_succ, mul_add, add_mul]; ring
          rw [hexp, h3]; simp
        rw [hlN, show (9 : ℕ) = 3 * 3 by rfl, pow_mul, hadd3 N, hadd3 (N ^ 3), ← pow_mul, hN9, add_zero]
      exact congr_fun (congr_fun hpow i) j
    have h9 : theta5 l ^ 9 = 1 := by rw [← map_pow, hl9, map_one]
    have h2 : theta5 l ^ 2 = 1 := by
      have hfs : ∀ u : F3ˣ, f3Sign u ^ 2 = 1 := fun u => by
        change (if (u : F3) = 1 then (1 : ℂˣ) else omegaC) ^ 2 = 1
        split_ifs <;> (ext; simp [omegaC])
      exact hfs _
    calc theta5 l = theta5 l ^ 9 * (theta5 l ^ 2)⁻¹ ^ 4 := by group
      _ = 1 := by rw [h9, h2]; simp
  · norm_num [g0K3]
  · intro c hc
    rcases (frob3_eq_iff (c : K3)).mp (by simpa using hc) with ⟨x, hx⟩
    fin_cases x
    · exact absurd (hx.trans (map_zero _)) c.ne_zero
    · exact ⟨0, Units.ext (by rw [pow_zero, Units.val_one, hx]; exact (map_one (algebraMap F3 K3)).symm)⟩
    · refine ⟨1, Units.ext ?_⟩
      have h2 : algebraMap F3 K3 2 = -1 := by
        have : algebraMap F3 K3 (2 + 1) = 0 := by
          rw [show (2 + 1 : F3) = 0 from rfl, map_zero]
        rw [map_add, map_one] at this; exact eq_neg_of_add_eq_zero_left this
      rw [pow_one, hx]; exact h2.symm
  · change orderOf omegaC = 2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    refine orderOf_eq_prime ?_ ?_
    · ext; simp [omegaC]
    · intro h; have := congr_arg Units.val h; norm_num [omegaC] at this
  · intro a l hl
    have hsum : (∑ k : Fin 5, (![0, 0, 0, 1, 1] k) * a k) = a 3 + a 4 := by
      simp [Fin.sum_univ_five]
    rw [hsum]
    have hq2 : (l5FrobEquiv l).2 =
        diagGL (fun b : Fin 2 => (Units.mk0 (-1 : F3) (by decide)) ^ (if b = 0 then a 3 else a 4)) := by
      apply (glFrobEquiv 2).symm.injective
      apply Subtype.ext; apply Subtype.ext; ext r s
      have heq : l.1 = blockEquivL5 K3
          (((glFrobEquiv 3).symm (l5FrobEquiv l).1).1.1,
           ((glFrobEquiv 2).symm (l5FrobEquiv l).2).1.1) := (congr_arg Subtype.val (l5FrobEquiv.left_inv l)).symm
      have h34 := congr_fun (congr_fun (congr_arg (fun g : GLn 5 K3 => (g : SqMat 5 K3))
        (hl.symm.trans (congr_arg Subtype.val heq))) ⟨r.1 + 3, by omega⟩) ⟨s.1 + 3, by omega⟩
      have hlr : ((blockEquivL5 K3 (((glFrobEquiv 3).symm (l5FrobEquiv l).1).1.1,
          ((glFrobEquiv 2).symm (l5FrobEquiv l).2).1.1)).1 : SqMat 5 K3)
          ⟨r.1 + 3, by omega⟩ ⟨s.1 + 3, by omega⟩ =
          (((glFrobEquiv 2).symm (l5FrobEquiv l).2).1.1 : SqMat 2 K3) r s := by
        simp [blockEquivL5, blockMat, split5, show ¬(r.1 + 3 < 3) by omega, show ¬(s.1 + 3 < 3) by omega]
      rw [hlr] at h34; rw [← h34, glFrobEquiv_symm_val]
      have hmap_neg : ∀ k : ℕ,
          algebraMap F3 K3 (((Units.mk0 (-1 : F3) (by decide) ^ k : F3ˣ) : F3)) =
            ((g0K3 ^ k : K3ˣ) : K3) := fun k => by
        simp [g0K3]
      fin_cases r <;> fin_cases s
      · exact (hmap_neg (a 3)).symm
      · exact (map_zero (algebraMap F3 K3)).symm
      · exact (map_zero (algebraMap F3 K3)).symm
      · exact (hmap_neg (a 4)).symm
    change f3Sign (GeneralLinearGroup.det (l5FrobEquiv l).2) = omegaC ^ (a 3 + a 4)
    have hsign_neg1 : ∀ m : ℕ,
        f3Sign ((Units.mk0 (-1 : F3) (by decide)) ^ m) = omegaC ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, map_mul, ih, pow_succ]; congr 1
    rw [hq2]
    have hdet : GeneralLinearGroup.det
        (diagGL (fun b : Fin 2 => (Units.mk0 (-1 : F3) (by decide)) ^ (if b = 0 then a 3 else a 4))) =
        (Units.mk0 (-1 : F3) (by decide)) ^ (a 3 + a 4) := by
      apply Units.ext
      change (Matrix.diagonal fun b : Fin 2 => (((Units.mk0 (-1 : F3) (by decide)) ^ (if b = 0 then a 3 else a 4) : F3ˣ) : F3)).det =
        (-1 : F3) ^ (a 3 + a 4)
      rw [Matrix.det_diagonal, Fin.prod_univ_two]
      change (-1 : F3) ^ a 3 * (-1 : F3) ^ a 4 = (-1 : F3) ^ (a 3 + a 4); rw [pow_add]
    rw [hdet, hsign_neg1]

lemma isZariskiConnected_L5
    (hisZC : ∀ {m : ℕ} {ι : Type} [Fintype ι] (H : Subgroup (GLn m K3))
      (P : Fin m → Fin m → MvPolynomial ι K3) (hpoly Q : MvPolynomial ι K3),
      hpoly ≠ 0 →
      (∀ x : ι → K3, MvPolynomial.eval x hpoly ≠ 0 →
        ∃ g ∈ H,
          (∀ i j, (g : SqMat m K3) i j = MvPolynomial.eval x (P i j)) ∧
          ((g⁻¹ : GLn m K3) : SqMat m K3).det =
            MvPolynomial.eval x Q * (MvPolynomial.eval x hpoly)⁻¹) →
      (∀ g ∈ H, ∃ x : ι → K3, MvPolynomial.eval x hpoly ≠ 0 ∧
        (∀ i j, (g : SqMat m K3) i j = MvPolynomial.eval x (P i j)) ∧
        ((g⁻¹ : GLn m K3) : SqMat m K3).det =
          MvPolynomial.eval x Q * (MvPolynomial.eval x hpoly)⁻¹) →
      IsZariskiConnected H) :
    IsZariskiConnected (L5 K3) := by
  classical
  let ιL := (Fin 3 × Fin 3) ⊕ (Fin 2 × Fin 2)
  let PA : SqMat 3 (MvPolynomial ιL K3) := fun a b => MvPolynomial.X (Sum.inl (a, b))
  let PD : SqMat 2 (MvPolynomial ιL K3) := fun a b => MvPolynomial.X (Sum.inr (a, b))
  let PL : SqMat 5 (MvPolynomial ιL K3) := blockMat PA PD
  let hpoly : MvPolynomial ιL K3 := PA.det * PD.det
  have hevalA : ∀ x : ιL → K3, (PA.map (MvPolynomial.eval x)).det = MvPolynomial.eval x PA.det :=
    fun x => ((MvPolynomial.eval x).map_det PA).symm
  have hevalD : ∀ x : ιL → K3, (PD.map (MvPolynomial.eval x)).det = MvPolynomial.eval x PD.det :=
    fun x => ((MvPolynomial.eval x).map_det PD).symm
  have heval_block : ∀ (x : ιL → K3) (i j : Fin 5),
      blockMat (PA.map (MvPolynomial.eval x)) (PD.map (MvPolynomial.eval x)) i j =
        MvPolynomial.eval x (PL i j) := fun x i j => by
    dsimp only [PL, blockMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    cases split5 i <;> cases split5 j <;> simp
  refine hisZC (L5 K3) (fun i j => PL i j) hpoly (1 : MvPolynomial ιL K3) ?_ ?_ ?_
  · intro h0
    let x0 : ιL → K3
      | Sum.inl p => if p.1 = p.2 then 1 else 0
      | Sum.inr p => if p.1 = p.2 then 1 else 0
    have h := congr_arg (MvPolynomial.eval x0) h0
    simp only [hpoly, map_mul, ← hevalA, ← hevalD, map_zero] at h
    have hA1 : PA.map (MvPolynomial.eval x0) = 1 := by
      ext a b; change MvPolynomial.eval x0 (MvPolynomial.X (Sum.inl (a, b))) = (1 : SqMat 3 K3) a b
      rw [MvPolynomial.eval_X, Matrix.one_apply]
    have hD1 : PD.map (MvPolynomial.eval x0) = 1 := by
      ext a b; change MvPolynomial.eval x0 (MvPolynomial.X (Sum.inr (a, b))) = (1 : SqMat 2 K3) a b
      rw [MvPolynomial.eval_X, Matrix.one_apply]
    rw [hA1, hD1, Matrix.det_one, Matrix.det_one, mul_one] at h
    exact one_ne_zero h
  · intro x hx
    have hx' : (PA.map (MvPolynomial.eval x)).det * (PD.map (MvPolynomial.eval x)).det ≠ 0 := by
      rwa [hevalA, hevalD, ← map_mul]
    let gA := GeneralLinearGroup.mk'' _ (isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hx'))
    let gD := GeneralLinearGroup.mk'' _ (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hx'))
    let g := blockEquivL5 K3 (gA, gD)
    refine ⟨g.1, g.2, fun i j => heval_block x i j, ?_⟩
    have hdi : (g.1 : SqMat 5 K3).det * ((g.1⁻¹ : GLn 5 K3) : SqMat 5 K3).det = 1 := by
      have hv : (g.1 : SqMat 5 K3) * ((g.1⁻¹ : GLn 5 K3) : SqMat 5 K3) = 1 := g.1.val_inv; rw [← Matrix.det_mul, hv, Matrix.det_one]
    have hdg : (g.1 : SqMat 5 K3).det = MvPolynomial.eval x hpoly := by
      change (blockMat (PA.map (MvPolynomial.eval x)) (PD.map (MvPolynomial.eval x))).det = _
      rw [blockMat_det, hevalA, hevalD, map_mul]
    rw [hdg] at hdi
    simp only [map_one, one_mul]
    exact mul_left_cancel₀ hx (hdi.trans (mul_inv_cancel₀ hx).symm)
  · intro g hg
    let p := (blockEquivL5 K3).symm ⟨g, hg⟩
    have hp : (blockEquivL5 K3 p).1 = g := congr_arg Subtype.val ((blockEquivL5 K3).apply_symm_apply ⟨g, hg⟩)
    let x : ιL → K3
      | Sum.inl ab => (p.1 : SqMat 3 K3) ab.1 ab.2
      | Sum.inr ab => (p.2 : SqMat 2 K3) ab.1 ab.2
    have hPAx : PA.map (MvPolynomial.eval x) = (p.1 : SqMat 3 K3) := by
      ext a b; exact MvPolynomial.eval_X _
    have hPDx : PD.map (MvPolynomial.eval x) = (p.2 : SqMat 2 K3) := by
      ext a b; exact MvPolynomial.eval_X _
    have hbg : blockMat (p.1 : SqMat 3 K3) (p.2 : SqMat 2 K3) =
        (g : SqMat 5 K3) := congr_arg (fun z : GLn 5 K3 => (z : SqMat 5 K3)) hp
    have hdetx : MvPolynomial.eval x hpoly = (g : SqMat 5 K3).det := by
      rw [← hbg, blockMat_det, ← hPAx, ← hPDx, hevalA, hevalD, map_mul]
    have hxne : MvPolynomial.eval x hpoly ≠ 0 := hdetx.symm ▸ g.det.ne_zero
    refine ⟨x, hxne, fun i j => ?_, ?_⟩
    · rw [← heval_block, hPAx, hPDx, ← hp]; rfl
    · simp only [map_one, one_mul, hdetx]
      have hdi : (g : SqMat 5 K3).det * ((g⁻¹ : GLn 5 K3) : SqMat 5 K3).det = 1 := by
        have hv : (g : SqMat 5 K3) * ((g⁻¹ : GLn 5 K3) : SqMat 5 K3) = 1 := g.val_inv; rw [← Matrix.det_mul, hv, Matrix.det_one]
      exact mul_left_cancel₀ g.det.ne_zero (hdi.trans (mul_inv_cancel₀ g.det.ne_zero).symm)

lemma isZariskiConnected_BL5
    (hisZC : ∀ {m : ℕ} {ι : Type} [Fintype ι] (H : Subgroup (GLn m K3))
      (P : Fin m → Fin m → MvPolynomial ι K3) (hpoly Q : MvPolynomial ι K3),
      hpoly ≠ 0 →
      (∀ x : ι → K3, MvPolynomial.eval x hpoly ≠ 0 →
        ∃ g ∈ H,
          (∀ i j, (g : SqMat m K3) i j = MvPolynomial.eval x (P i j)) ∧
          ((g⁻¹ : GLn m K3) : SqMat m K3).det =
            MvPolynomial.eval x Q * (MvPolynomial.eval x hpoly)⁻¹) →
      (∀ g ∈ H, ∃ x : ι → K3, MvPolynomial.eval x hpoly ≠ 0 ∧
        (∀ i j, (g : SqMat m K3) i j = MvPolynomial.eval x (P i j)) ∧
        ((g⁻¹ : GLn m K3) : SqMat m K3).det =
          MvPolynomial.eval x Q * (MvPolynomial.eval x hpoly)⁻¹) →
      IsZariskiConnected H) :
    IsZariskiConnected (upperTri 5 K3 ⊓ L5 K3) := by
  classical
  let ιBL := {p : Fin 5 × Fin 5 // p.1.1 ≤ p.2.1 ∧ (p.1.1 < 3 ↔ p.2.1 < 3)}
  let PBL : Fin 5 → Fin 5 → MvPolynomial ιBL K3 := fun i j =>
    if h : i.1 ≤ j.1 ∧ (i.1 < 3 ↔ j.1 < 3) then MvPolynomial.X ⟨(i, j), h⟩ else 0
  let hpoly : MvPolynomial ιBL K3 :=
    ∏ i : Fin 5, MvPolynomial.X ⟨(i, i), ⟨le_rfl, Iff.rfl⟩⟩
  refine hisZC (upperTri 5 K3 ⊓ L5 K3) PBL hpoly (1 : MvPolynomial ιBL K3) ?_ ?_ ?_
  · intro h0
    have := congr_arg (MvPolynomial.eval (fun _ : ιBL => (1 : K3))) h0
    simp [hpoly] at this
  · intro x hx
    let M : SqMat 5 K3 := fun i j => MvPolynomial.eval x (PBL i j)
    have hM_up : M.BlockTriangular id := fun i j hji => by
      change MvPolynomial.eval x (PBL i j) = 0
      have hn : ¬ (i.1 ≤ j.1 ∧ (i.1 < 3 ↔ j.1 < 3)) := fun h => not_lt_of_ge h.1 hji
      simp only [PBL, dif_neg hn, map_zero]
    have hM_det : M.det = MvPolynomial.eval x hpoly := by
      rw [Matrix.det_of_isUpperTriangular hM_up, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [M, PBL]
    let g := GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr (hM_det.symm ▸ hx))
    have hgL : g ∈ L5 K3 := fun i j hij => by
      have hn : ¬ (i.1 ≤ j.1 ∧ (i.1 < 3 ↔ j.1 < 3)) := fun h => by tauto
      change MvPolynomial.eval x (PBL i j) = 0; simp only [PBL, dif_neg hn, map_zero]
    refine ⟨g, ⟨hM_up, hgL⟩, fun _ _ => rfl, ?_⟩
    simp only [map_one, one_mul]
    have hdi : (g : SqMat 5 K3).det * ((g⁻¹ : GLn 5 K3) : SqMat 5 K3).det = 1 := by
      have hv : (g : SqMat 5 K3) * ((g⁻¹ : GLn 5 K3) : SqMat 5 K3) = 1 := g.val_inv; rw [← Matrix.det_mul, hv, Matrix.det_one]
    have hdg : (g : SqMat 5 K3).det = MvPolynomial.eval x hpoly := hM_det
    rw [hdg] at hdi
    exact mul_left_cancel₀ hx (hdi.trans (mul_inv_cancel₀ hx).symm)
  · rintro g ⟨hgB, hgL⟩
    let x : ιBL → K3 := fun p => (g : SqMat 5 K3) p.1.1 p.1.2
    have hdg : (g : SqMat 5 K3).det = MvPolynomial.eval x hpoly := by
      rw [Matrix.det_of_isUpperTriangular hgB, map_prod]
      exact Finset.prod_congr rfl fun i _ => by simp [x]
    have hx : MvPolynomial.eval x hpoly ≠ 0 := hdg.symm ▸ g.det.ne_zero
    refine ⟨x, hx, fun i j => ?_, ?_⟩
    · dsimp only [PBL]; split_ifs with h
      · simp [x]
      · simp only [map_zero]
        by_cases hle : i.1 ≤ j.1
        · exact hgL i j (by tauto)
        · exact hgB i j (Fin.lt_def.mpr (by omega))
    · simp only [map_one, one_mul, ← hdg]
      have hdi : (g : SqMat 5 K3).det * ((g⁻¹ : GLn 5 K3) : SqMat 5 K3).det = 1 := by
        have hv : (g : SqMat 5 K3) * ((g⁻¹ : GLn 5 K3) : SqMat 5 K3) = 1 := g.val_inv; rw [← Matrix.det_mul, hv, Matrix.det_one]
      exact mul_left_cancel₀ g.det.ne_zero (hdi.trans (mul_inv_cancel₀ g.det.ne_zero).symm)

lemma isZariskiConnected_U5
    (hisZC : ∀ {m : ℕ} {ι : Type} [Fintype ι] (H : Subgroup (GLn m K3))
      (P : Fin m → Fin m → MvPolynomial ι K3) (hpoly Q : MvPolynomial ι K3),
      hpoly ≠ 0 →
      (∀ x : ι → K3, MvPolynomial.eval x hpoly ≠ 0 →
        ∃ g ∈ H,
          (∀ i j, (g : SqMat m K3) i j = MvPolynomial.eval x (P i j)) ∧
          ((g⁻¹ : GLn m K3) : SqMat m K3).det =
            MvPolynomial.eval x Q * (MvPolynomial.eval x hpoly)⁻¹) →
      (∀ g ∈ H, ∃ x : ι → K3, MvPolynomial.eval x hpoly ≠ 0 ∧
        (∀ i j, (g : SqMat m K3) i j = MvPolynomial.eval x (P i j)) ∧
        ((g⁻¹ : GLn m K3) : SqMat m K3).det =
          MvPolynomial.eval x Q * (MvPolynomial.eval x hpoly)⁻¹) →
      IsZariskiConnected H) :
    IsZariskiConnected (U5 K3) := by
  classical
  let ιU := Fin 3 × Fin 2
  let PU : Fin 5 → Fin 5 → MvPolynomial ιU K3 := fun i j =>
    if i = j then 1
    else if h : i.1 < 3 ∧ 3 ≤ j.1 then MvPolynomial.X (⟨i.1, h.1⟩, ⟨j.1 - 3, by omega⟩)
    else 0
  refine hisZC (U5 K3) PU (1 : MvPolynomial ιU K3) (1 : MvPolynomial ιU K3) (one_ne_zero : (1 : MvPolynomial ιU K3) ≠ 0) ?_ ?_
  · intro x _
    let N : SqMat 5 K3 := fun i j =>
      if h : i.1 < 3 ∧ 3 ≤ j.1 then x (⟨i.1, h.1⟩, ⟨j.1 - 3, by omega⟩) else 0
    have hN2 : N * N = 0 := by
      ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.1 < 3
      · have : ¬(3 ≤ k.1) := by omega
        simp [N, this]
      · simp [N, hk]
    let g : GLn 5 K3 :=
      { val := 1 + N, inv := 1 - N,
        val_inv := by calc (1 + N) * (1 - N) = 1 - N * N := by noncomm_ring
                        _ = 1 := by rw [hN2, sub_zero],
        inv_val := by calc (1 - N) * (1 + N) = 1 - N * N := by noncomm_ring
                        _ = 1 := by rw [hN2, sub_zero] }
    have hN_apply : ∀ i j : Fin 5, N i j =
        if h : i.1 < 3 ∧ 3 ≤ j.1 then x (⟨i.1, h.1⟩, ⟨j.1 - 3, by omega⟩) else 0 := fun _ _ => rfl
    have hgU : g ∈ U5 K3 := ⟨fun i => by
        change (1 : SqMat 5 K3) i i + N i i = 1
        rw [Matrix.one_apply_eq, hN_apply, dif_neg (by omega), add_zero],
      fun i j hij hnot => by
        change (1 : SqMat 5 K3) i j + N i j = 0
        rw [Matrix.one_apply_ne hij, hN_apply, dif_neg hnot, add_zero]⟩
    refine ⟨g, hgU, fun i j => ?_, ?_⟩
    · change (1 : SqMat 5 K3) i j + N i j = MvPolynomial.eval x (PU i j)
      by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq, hN_apply, dif_neg (by omega), add_zero]; simp [PU]
      · rw [Matrix.one_apply_ne hij, zero_add, hN_apply]
        by_cases h : i.1 < 3 ∧ 3 ≤ j.1 <;> simp [PU, hij, h]
    · have hinv_ent : ∀ i j : Fin 5, ((g⁻¹ : GLn 5 K3) : SqMat 5 K3) i j =
          (1 : SqMat 5 K3) i j - N i j := fun _ _ => rfl
      have hup : ((g⁻¹ : GLn 5 K3) : SqMat 5 K3).BlockTriangular id :=
        fun i j hji => by
          have hlt : j.1 < i.1 := hji
          have hne : (i : Fin 5) ≠ j := ne_of_gt hlt
          rw [hinv_ent, Matrix.one_apply_ne hne, hN_apply, dif_neg (by omega), sub_zero]
      rw [Matrix.det_of_isUpperTriangular hup, map_one, one_mul, inv_one]
      exact Finset.prod_eq_one fun i _ => by
        rw [hinv_ent, Matrix.one_apply_eq, hN_apply, dif_neg (by omega), sub_zero]
  · rintro g ⟨hgd, hgo⟩
    refine ⟨fun p => (g : SqMat 5 K3) ⟨p.1.1, by omega⟩ ⟨p.2.1 + 3, by omega⟩,
      by simp, fun i j => ?_, ?_⟩
    · by_cases hij : i = j
      · subst hij; simp [PU, hgd i]
      · by_cases h : i.1 < 3 ∧ 3 ≤ j.1
        · dsimp only [PU]; rw [if_neg hij, dif_pos h, MvPolynomial.eval_X]
          exact congr_arg (fun j' => (g : SqMat 5 K3) i j') (Fin.ext (by dsimp; omega))
        · simp [PU, hij, h, hgo i j hij h]
    · rcases (U5 K3).inv_mem ⟨hgd, hgo⟩ with ⟨hid, hio⟩
      have hup : ((g⁻¹ : GLn 5 K3) : SqMat 5 K3).BlockTriangular id :=
        fun i j hji => by have hlt : j.1 < i.1 := hji; exact hio i j (ne_of_gt hlt) (by omega)
      rw [Matrix.det_of_isUpperTriangular hup, map_one, one_mul, inv_one]
      exact Finset.prod_eq_one fun i _ => hid i

lemma isSelfDualSplitLeviDatum_5
    (hisZC : ∀ {m : ℕ} {ι : Type} [Fintype ι] (H : Subgroup (GLn m K3))
      (P : Fin m → Fin m → MvPolynomial ι K3) (hpoly Q : MvPolynomial ι K3),
      hpoly ≠ 0 →
      (∀ x : ι → K3, MvPolynomial.eval x hpoly ≠ 0 →
        ∃ g ∈ H,
          (∀ i j, (g : SqMat m K3) i j = MvPolynomial.eval x (P i j)) ∧
          ((g⁻¹ : GLn m K3) : SqMat m K3).det =
            MvPolynomial.eval x Q * (MvPolynomial.eval x hpoly)⁻¹) →
      (∀ g ∈ H, ∃ x : ι → K3, MvPolynomial.eval x hpoly ≠ 0 ∧
        (∀ i j, (g : SqMat m K3) i j = MvPolynomial.eval x (P i j)) ∧
        ((g⁻¹ : GLn m K3) : SqMat m K3).det =
          MvPolynomial.eval x Q * (MvPolynomial.eval x hpoly)⁻¹) →
      IsZariskiConnected H)
    (hred5 : IsConnectedReductive (⊤ : Subgroup (GLn 5 K3)))
    (hbor5 : IsBorelSubgroup (⊤ : Subgroup (GLn 5 K3)) (upperTri 5 K3))
    (hunip_bot : ∀ (m : ℕ) (U : Subgroup (GLn m K3)),
      (∀ h : GLn m K3, ∀ u ∈ U, h * u * h⁻¹ ∈ U) →
      (∀ u ∈ U, IsUnipotent u) → U = ⊥)
    (hmax_solv : ∀ (m : ℕ) (B' : Subgroup (GLn m K3)),
      upperTri m K3 ≤ B' → Group.IsSolvable B' → B' = upperTri m K3)
    (sl2E : ∀ a b : Fin 5, a ≠ b → Matrix.SpecialLinearGroup (Fin 2) K3 →* GLn 5 K3)
    (hsl2_up : ∀ (a b : Fin 5) (hab : a ≠ b) (m : Matrix.SpecialLinearGroup (Fin 2) K3) (x : K3),
      (m : SqMat 2 K3) = Matrix.of ![![1, x], ![0, 1]] →
      sl2E a b hab m = transv a b hab x)
    (hsl2_diag : ∀ (a b : Fin 5) (hab : a ≠ b) (m : Matrix.SpecialLinearGroup (Fin 2) K3) (c : K3ˣ),
      (m : SqMat 2 K3) = Matrix.of ![![(c : K3), 0], ![0, ((c⁻¹ : K3ˣ) : K3)]] →
      sl2E a b hab m = diagGL (fun k => if k = a then c else if k = b then c⁻¹ else 1)) :
    IsSelfDualSplitLeviDatum (p := 3) 1 (⊤ : Subgroup (GLn 5 K3)) (upperTri 5 K3)
      (diagGL.range : Subgroup (GLn 5 K3)) (P5 K3) (L5 K3) (U5 K3) diagGL := by
  let T5 : Subgroup (GLn 5 K3) := diagGL.range
  have hT_mem : ∀ g : GLn 5 K3, g ∈ T5 ↔
      ∀ i j : Fin 5, i ≠ j → (g : SqMat 5 K3) i j = 0 := by
    intro g; constructor
    · rintro ⟨t, rfl⟩ i j hij; exact Matrix.diagonal_apply_ne _ hij
    · intro hoff
      have hdiag_eq : (g : SqMat 5 K3) =
          Matrix.diagonal (fun i => (g : SqMat 5 K3) i i) := by
        ext i j; by_cases h : i = j
        · subst h; simp
        · rw [hoff i j h, Matrix.diagonal_apply_ne _ h]
      have hne : ∀ i : Fin 5, (g : SqMat 5 K3) i i ≠ 0 := fun i h0 => by
        have hd : (g : SqMat 5 K3).det = 0 := by
          rw [hdiag_eq, Matrix.det_diagonal]
          exact Finset.prod_eq_zero (Finset.mem_univ i) h0
        exact g.det.ne_zero hd
      refine ⟨fun i => Units.mk0 _ (hne i), ?_⟩
      ext i j; exact (congr_fun (congr_fun hdiag_eq i) j).symm
  have hP_cl : IsZariskiClosed (P5 K3 : Set (GLn 5 K3)) := by
    convert isZariskiClosed_zeroEntries (K := K3) {p : Fin 5 × Fin 5 | 3 ≤ p.1.1 ∧ p.2.1 < 3} using 1
    ext g; exact ⟨fun h ⟨a, b⟩ ⟨ha, hb⟩ => h a b ha hb, fun h a b ha hb => h (a, b) ⟨ha, hb⟩⟩
  have hL_cl : IsZariskiClosed (L5 K3 : Set (GLn 5 K3)) := by
    convert isZariskiClosed_zeroEntries (K := K3) {p : Fin 5 × Fin 5 | p.1.1 < 3 ↔ ¬ p.2.1 < 3} using 1
    ext g; simp only [SetLike.mem_coe, Set.mem_ofPred, Prod.forall]; rfl
  have hT_cl : IsZariskiClosed (T5 : Set (GLn 5 K3)) := by
    convert isZariskiClosed_zeroEntries (K := K3) {p : Fin 5 × Fin 5 | p.1 ≠ p.2} using 1
    ext g; simp only [SetLike.mem_coe, hT_mem, Set.mem_ofPred, Prod.forall]
  have hU_cl : IsZariskiClosed (U5 K3 : Set (GLn 5 K3)) := by
    let S1 : Set (MvPolynomial ((Fin 5 × Fin 5) ⊕ Unit) K3) :=
      Set.range fun i : Fin 5 => MvPolynomial.X (Sum.inl (i, i)) - 1
    let S2 : Set (MvPolynomial ((Fin 5 × Fin 5) ⊕ Unit) K3) :=
      (fun p : Fin 5 × Fin 5 => MvPolynomial.X (Sum.inl p)) ''
        {p : Fin 5 × Fin 5 | p.1 ≠ p.2 ∧ ¬ (p.1.1 < 3 ∧ 3 ≤ p.2.1)}
    refine ⟨S1 ∪ S2, ?_⟩
    ext g; simp only [SetLike.mem_coe, Set.mem_ofPred, Set.mem_union, S1, S2, Set.mem_range,
      Set.mem_image, Prod.exists]
    constructor
    · rintro ⟨hd, ho⟩ f (⟨i, rfl⟩ | ⟨a, b, ⟨hab, hn⟩, rfl⟩)
      · simp [glCoords, hd i]
      · simp [glCoords, ho a b hab hn]
    · intro h; refine ⟨fun i => sub_eq_zero.mp (by simpa [glCoords] using h _ (Or.inl ⟨i, rfl⟩)),
        fun a b hab hn => by simpa [glCoords] using h _ (Or.inr ⟨a, b, ⟨hab, hn⟩, rfl⟩)⟩
  have hT_conn : IsZariskiConnected T5 := by
    classical
    refine hisZC T5
      (fun i j => if i = j then MvPolynomial.X i else (0 : MvPolynomial (Fin 5) K3))
      (∏ i : Fin 5, (MvPolynomial.X i : MvPolynomial (Fin 5) K3)) 1 ?_ ?_ ?_
    · intro h0
      have h1 := congr_arg (MvPolynomial.eval (fun _ : Fin 5 => (1 : K3))) h0
      rw [map_prod, map_zero] at h1
      have h2 : (∏ i : Fin 5, MvPolynomial.eval (fun _ : Fin 5 => (1 : K3)) (MvPolynomial.X i)) = 1 :=
        Finset.prod_eq_one fun i _ => MvPolynomial.eval_X i
      exact one_ne_zero (h2.symm.trans h1)
    · intro x hx
      rw [map_prod] at hx
      have hxi : ∀ i, x i ≠ 0 := fun i hi => hx (Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hi))
      refine ⟨diagGL (fun i => Units.mk0 (x i) (hxi i)), ⟨_, rfl⟩, fun i j => ?_, ?_⟩
      · by_cases h : i = j <;> simp [diagGL, h]
      · simp [diagGL, Matrix.det_diagonal, Finset.prod_inv_distrib]
    · rintro _ ⟨t, rfl⟩
      refine ⟨fun i => (t i : K3), ?_, fun i j => ?_, ?_⟩
      · rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ => by simp [(t i).ne_zero]
      · by_cases h : i = j <;> simp [diagGL, h]
      · simp [diagGL, Matrix.det_diagonal, Finset.prod_inv_distrib, Units.val_inv_eq_inv_val]
  have hL_conn : IsZariskiConnected (L5 K3) := isZariskiConnected_L5 hisZC
  have hL_red : IsConnectedReductive (L5 K3) := by
    refine ⟨hL_cl, hL_conn, fun U' hU' _ _ hnorm hunip => ?_⟩
    let UL : Subgroup (L5 K3) := U'.comap (L5 K3).subtype
    let U1 : Subgroup (GLn 3 K3) := UL.map ((MonoidHom.fst _ _).comp (blockEquivL5 K3).symm.toMonoidHom)
    let U2 : Subgroup (GLn 2 K3) := UL.map ((MonoidHom.snd _ _).comp (blockEquivL5 K3).symm.toMonoidHom)
    have hpow_block : ∀ (A : SqMat 3 K3) (D : SqMat 2 K3) (k : ℕ),
        (blockMat A D - 1) ^ k = blockMat ((A - 1) ^ k) ((D - 1) ^ k) := fun A D k => by
      have hsub : blockMat A D - 1 = blockMat (A - 1) (D - 1) := by
        ext i j; dsimp only [blockMat, Matrix.sub_apply, Matrix.one_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, split5, Equiv.coe_fn_mk]
        by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3 <;> simp [hi, hj, Matrix.one_apply, Fin.ext_iff]
        · intro heq; omega
        · intro heq; omega
        · by_cases heq : i.1 = j.1
          · simp [heq]
          · have hne : ¬(i.1 - 3 = j.1 - 3) := by omega
            simp [heq, hne]
      rw [hsub]; induction k with
      | zero => simp [blockMat_one]
      | succ k ih => rw [pow_succ, ih, blockMat_mul, ← pow_succ, ← pow_succ]
    have hU1 : U1 = ⊥ := hunip_bot 3 U1
      (by rintro h _ ⟨u, hu, rfl⟩
          refine ⟨blockEquivL5 K3 (h, 1) * u * (blockEquivL5 K3 (h, 1))⁻¹,
            hnorm _ (blockEquivL5 K3 (h, 1)).2 _ hu, ?_⟩
          simp [map_mul, map_inv])
      (by rintro _ ⟨u, hu, rfl⟩
          let p := (blockEquivL5 K3).symm u
          have hp : blockMat (p.1 : SqMat 3 K3) (p.2 : SqMat 2 K3) = (u.1 : SqMat 5 K3) :=
            congr_arg (fun z : L5 K3 => (z.1 : SqMat 5 K3)) ((blockEquivL5 K3).apply_symm_apply u)
          have h5 : (blockMat (p.1 : SqMat 3 K3) (p.2 : SqMat 2 K3) - 1) ^ 5 = 0 := by rw [hp]; exact hunip u.1 hu
          rw [hpow_block] at h5
          have hA5 : ((p.1 : SqMat 3 K3) - 1) ^ 5 = 0 := by
            ext a b
            have := congr_fun (congr_fun h5 ⟨a.1, by omega⟩) ⟨b.1, by omega⟩
            simpa [blockMat, split5] using this
          exact nilp_pow_dim_eq_zero _ hA5)
    have hU2 : U2 = ⊥ := hunip_bot 2 U2
      (by rintro h _ ⟨u, hu, rfl⟩
          refine ⟨blockEquivL5 K3 (1, h) * u * (blockEquivL5 K3 (1, h))⁻¹,
            hnorm _ (blockEquivL5 K3 (1, h)).2 _ hu, ?_⟩
          simp [map_mul, map_inv])
      (by rintro _ ⟨u, hu, rfl⟩
          let p := (blockEquivL5 K3).symm u
          have hp : blockMat (p.1 : SqMat 3 K3) (p.2 : SqMat 2 K3) = (u.1 : SqMat 5 K3) :=
            congr_arg (fun z : L5 K3 => (z.1 : SqMat 5 K3)) ((blockEquivL5 K3).apply_symm_apply u)
          have h5 : (blockMat (p.1 : SqMat 3 K3) (p.2 : SqMat 2 K3) - 1) ^ 5 = 0 := by rw [hp]; exact hunip u.1 hu
          rw [hpow_block] at h5
          have hD5 : ((p.2 : SqMat 2 K3) - 1) ^ 5 = 0 := by
            ext a b
            have := congr_fun (congr_fun h5 ⟨a.1 + 3, by omega⟩) ⟨b.1 + 3, by omega⟩
            simpa [blockMat, split5, show ¬(a.1 + 3 < 3) by omega, show ¬(b.1 + 3 < 3) by omega] using this
          exact nilp_pow_dim_eq_zero _ hD5)
    rw [eq_bot_iff]; intro g hg
    let u : L5 K3 := ⟨g, hU' hg⟩
    have h1 : ((blockEquivL5 K3).symm u).1 = 1 :=
      Subgroup.mem_bot.mp (hU1 ▸ ⟨u, hg, rfl⟩)
    have h2 : ((blockEquivL5 K3).symm u).2 = 1 :=
      Subgroup.mem_bot.mp (hU2 ▸ ⟨u, hg, rfl⟩)
    have hu1 : u = 1 := (blockEquivL5 K3).symm.injective ((Prod.ext h1 h2).trans (map_one (blockEquivL5 K3).symm).symm)
    exact Subgroup.mem_bot.mpr (congr_arg Subtype.val hu1)
  have hBL_conn : IsZariskiConnected (upperTri 5 K3 ⊓ L5 K3) := isZariskiConnected_BL5 hisZC
  have hBL_bor : IsBorelSubgroup (L5 K3) (upperTri 5 K3 ⊓ L5 K3) := by
    have : Group.IsSolvable (upperTri 5 K3) := hbor5.2.2.2.1
    have hsolv : Group.IsSolvable ↥(upperTri 5 K3 ⊓ L5 K3) :=
      Group.isSolvable_of_ker_le_range (1 : PUnit.{1} →* ↥(upperTri 5 K3 ⊓ L5 K3))
        (Subgroup.inclusion (inf_le_left : upperTri 5 K3 ⊓ L5 K3 ≤ upperTri 5 K3))
        fun a ha => by
          rw [MonoidHom.mem_ker] at ha
          have h1 : a.1 = 1 := congr_arg Subtype.val ha
          exact ⟨PUnit.unit, (Subtype.ext h1).symm⟩
    refine ⟨inf_le_right, isZariskiClosed_inter hbor5.2.1 hL_cl, hBL_conn, hsolv,
      fun B' hle hB'L _ _ hB'solv => le_antisymm ?_ hle⟩
    let BL' : Subgroup (L5 K3) := B'.comap (L5 K3).subtype
    have : Group.IsSolvable ↥BL' := by
      let eqv : ↥BL' ≃* ↥B' :=
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun y => ⟨⟨y.1, hB'L y.2⟩, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      exact Group.isSolvable_of_ker_le_range (1 : PUnit.{1} →* ↥BL') (eqv : ↥BL' →* ↥B')
        fun a ha => ⟨PUnit.unit, (eqv.injective (ha.trans (map_one eqv).symm)).symm⟩
    let p1 : L5 K3 →* GLn 3 K3 := (MonoidHom.fst _ _).comp (blockEquivL5 K3).symm.toMonoidHom
    let p2 : L5 K3 →* GLn 2 K3 := (MonoidHom.snd _ _).comp (blockEquivL5 K3).symm.toMonoidHom
    let B1 : Subgroup (GLn 3 K3) := BL'.map p1
    let B2 : Subgroup (GLn 2 K3) := BL'.map p2
    have hB1_up : upperTri 3 K3 ≤ B1 := fun b hb => by
      have hmem : (blockEquivL5 K3 (b, 1)).1 ∈ upperTri 5 K3 ⊓ L5 K3 := by
        refine ⟨fun i j hji => ?_, (blockEquivL5 K3 (b, 1)).2⟩
        change blockMat (b : SqMat 3 K3) (1 : SqMat 2 K3) i j = 0
        have hlt : j.1 < i.1 := hji
        change Matrix.fromBlocks (b : SqMat 3 K3) 0 0 (1 : SqMat 2 K3) (split5 i) (split5 j) = 0
        by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
        · have hsi : split5 i = Sum.inl ⟨i.1, hi⟩ := dif_pos hi
          have hsj : split5 j = Sum.inl ⟨j.1, hj⟩ := dif_pos hj
          rw [hsi, hsj, Matrix.fromBlocks_apply₁₁]
          exact hb ⟨i.1, hi⟩ ⟨j.1, hj⟩ (Fin.lt_def.mpr hlt)
        · omega
        · simp [split5, hi, hj]
        · have hsi : split5 i = Sum.inr ⟨i.1 - 3, by omega⟩ := dif_neg hi
          have hsj : split5 j = Sum.inr ⟨j.1 - 3, by omega⟩ := dif_neg hj
          rw [hsi, hsj, Matrix.fromBlocks_apply₂₂]
          exact Matrix.one_apply_ne (Fin.ne_of_val_ne (by dsimp; omega))
      refine ⟨blockEquivL5 K3 (b, 1), hle hmem, ?_⟩
      change ((blockEquivL5 K3).symm (blockEquivL5 K3 (b, 1))).1 = b
      rw [MulEquiv.symm_apply_apply]
    have hB2_up : upperTri 2 K3 ≤ B2 := fun b hb => by
      have hmem : (blockEquivL5 K3 (1, b)).1 ∈ upperTri 5 K3 ⊓ L5 K3 := by
        refine ⟨fun i j hji => ?_, (blockEquivL5 K3 (1, b)).2⟩
        change blockMat (1 : SqMat 3 K3) (b : SqMat 2 K3) i j = 0
        have hlt : j.1 < i.1 := hji
        change Matrix.fromBlocks (1 : SqMat 3 K3) 0 0 (b : SqMat 2 K3) (split5 i) (split5 j) = 0
        by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
        · have hsi : split5 i = Sum.inl ⟨i.1, hi⟩ := dif_pos hi
          have hsj : split5 j = Sum.inl ⟨j.1, hj⟩ := dif_pos hj
          rw [hsi, hsj, Matrix.fromBlocks_apply₁₁]
          exact Matrix.one_apply_ne (Fin.ne_of_val_ne (by dsimp; omega))
        · omega
        · simp [split5, hi, hj]
        · have hsi : split5 i = Sum.inr ⟨i.1 - 3, by omega⟩ := dif_neg hi
          have hsj : split5 j = Sum.inr ⟨j.1 - 3, by omega⟩ := dif_neg hj
          rw [hsi, hsj, Matrix.fromBlocks_apply₂₂]
          exact hb ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
      refine ⟨blockEquivL5 K3 (1, b), hle hmem, ?_⟩
      change ((blockEquivL5 K3).symm (blockEquivL5 K3 (1, b))).2 = b
      rw [MulEquiv.symm_apply_apply]
    have hB1_solv : Group.IsSolvable ↥B1 :=
      Group.isSolvable_of_surjective (f := p1.subgroupMap BL') fun y => by
        rcases y.2 with ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    have hB2_solv : Group.IsSolvable ↥B2 :=
      Group.isSolvable_of_surjective (f := p2.subgroupMap BL') fun y => by
        rcases y.2 with ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    have hB1_eq := hmax_solv 3 B1 hB1_up hB1_solv
    have hB2_eq := hmax_solv 2 B2 hB2_up hB2_solv
    intro g hg
    refine ⟨fun i j hji => ?_, hB'L hg⟩
    let u : L5 K3 := ⟨g, hB'L hg⟩
    have hu1 : ((blockEquivL5 K3).symm u).1 ∈ upperTri 3 K3 := hB1_eq ▸ ⟨u, hg, rfl⟩
    have hu2 : ((blockEquivL5 K3).symm u).2 ∈ upperTri 2 K3 := hB2_eq ▸ ⟨u, hg, rfl⟩
    by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
    · exact hu1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (Fin.lt_def.mpr hji)
    · omega
    · exact (hB'L hg) i j ⟨fun h => absurd h hi, fun h => absurd hj h⟩
    · have h : (g : SqMat 5 K3) ⟨i.1 - 3 + 3, by omega⟩ ⟨j.1 - 3 + 3, by omega⟩ = 0 :=
        hu2 ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
      have hi' : (⟨i.1 - 3 + 3, by omega⟩ : Fin 5) = i := Fin.ext (by dsimp; omega)
      have hj' : (⟨j.1 - 3 + 3, by omega⟩ : Fin 5) = j := Fin.ext (by dsimp; omega)
      rwa [hi', hj'] at h
  have hU_unip : ∀ u ∈ U5 K3, IsUnipotent u := fun u ⟨hud, huo⟩ => by
    let N : SqMat 5 K3 := (u : SqMat 5 K3) - 1
    have hN : ∀ i j : Fin 5, ¬ (i.1 < 3 ∧ 3 ≤ j.1) → N i j = 0 := fun i j h => by
      by_cases hij : i = j
      · subst hij; simp [N, hud i]
      · simp [N, huo i j hij h, Matrix.one_apply_ne hij]
    have hN2 : N ^ 2 = 0 := by
      rw [sq]; ext i j; simp only [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.1 < 3
      · rw [hN i k (by omega), zero_mul]
      · rw [hN k j (by omega), mul_zero]
    show N ^ (2 + 3) = 0
    rw [pow_add, hN2, zero_mul]
  have hU_conn : IsZariskiConnected (U5 K3) := isZariskiConnected_U5 hisZC
  refine ⟨le_rfl, hred5, fun _ => by simp, hbor5, ?_, ?_, ?_,
    isRootCorootPair_of_isRoot_gl sl2E hsl2_up hsl2_diag,
    ?_, fun _ _ => trivial, hP_cl, ?_, ?_, ?_, hL_red, ?_, hBL_bor,
    ?_, hU_cl, hU_conn, ?_, ?_, hU_unip, ?_, ?_⟩
  ·
    intro g; refine ⟨fun h i j hji => by rw [glFrob_one_apply, h i j hji, zero_pow (by omega)], fun h i j hji => eq_zero_of_pow_eq_zero (by rw [← glFrob_one_apply]; exact h i j hji)⟩
  ·
    refine ⟨fun a b h => ?_, rfl, fun _ _ => trivial, hT_cl, hT_conn, fun i j => ?_, fun t => ?_,
      fun g _ hcomm => ?_⟩
    · funext i; apply Units.ext
      have := congr_fun (congr_fun (congr_arg (fun x : GLn 5 K3 => (x : SqMat 5 K3)) h) i) i
      simpa [diagGL] using this
    · by_cases hij : i = j
      · subst hij; right
        refine ⟨1, Pi.single i 1, fun t => ?_⟩
        rw [one_mul, Finset.prod_eq_single i]
        · simp [diagGL]
        · intro k _ hki; simp [Pi.single_eq_of_ne hki]
        · simp
      · left; intro t; exact Matrix.diagonal_apply_ne _ hij
    · ext i j; rw [glFrob_one_apply]
      by_cases h : i = j <;> simp [diagGL, h]
    · rw [hT_mem]; intro i j hij
      let tj : GLn 5 K3 := diagGL (fun k => if k = j then g0K3 else 1)
      have hgt : g * tj = tj * g := hcomm tj ⟨_, rfl⟩
      have hmat : ((g * tj : GLn 5 K3) : SqMat 5 K3) =
          ((tj * g : GLn 5 K3) : SqMat 5 K3) := by rw [hgt]
      have hc := congr_fun (congr_fun hmat i) j
      change ((g : SqMat 5 K3) * Matrix.diagonal (fun k => ((if k = j then g0K3 else 1 : K3ˣ) : K3))) i j =
        (Matrix.diagonal (fun k => ((if k = j then g0K3 else 1 : K3ˣ) : K3)) * (g : SqMat 5 K3)) i j at hc
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
      simp only [hij, ↓reduceIte, Units.val_one, one_mul, g0K3, Units.val_mk0, mul_neg, mul_one] at hc
      have h2 : (2 : K3) * (g : SqMat 5 K3) i j = 0 := by linear_combination -hc
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero_K3
  ·
    rintro _ ⟨t, rfl⟩ i j hji; exact Matrix.diagonal_apply_ne _ (ne_of_gt hji)
  ·
    intro g hg; exact fun (i j : Fin 5) (hi : 3 ≤ i.1) (hj : j.1 < 3) => hg i j (Fin.lt_def.mpr (by omega))
  ·
    intro g; refine ⟨fun h (i j : Fin 5) hi hj => by rw [glFrob_one_apply]; have h0 : (g : SqMat 5 K3) i j = 0 := h i j hi hj; rw [h0, zero_pow (by omega)],
      fun h (i j : Fin 5) hi hj => eq_zero_of_pow_eq_zero (by rw [← glFrob_one_apply]; exact h i j hi hj)⟩
  ·
    rintro _ ⟨t, rfl⟩; exact fun (i j : Fin 5) hij => Matrix.diagonal_apply_ne _ (fun h => by subst h; tauto)
  ·
    intro g hg; exact fun (i j : Fin 5) (hi : 3 ≤ i.1) (hj : j.1 < 3) => hg i j (by omega)
  ·
    intro g; refine ⟨fun h (i j : Fin 5) hij => by rw [glFrob_one_apply]; have h0 : (g : SqMat 5 K3) i j = 0 := h i j hij; rw [h0, zero_pow (by omega)],
      fun h (i j : Fin 5) hij => eq_zero_of_pow_eq_zero (by rw [← glFrob_one_apply]; exact h i j hij)⟩
  ·
    rintro g ⟨_, hgo⟩; exact fun (i j : Fin 5) (hi : 3 ≤ i.1) (hj : j.1 < 3) => hgo i j (Fin.ne_of_val_ne (by omega)) (by omega)
  ·
    intro g; constructor
    · rintro ⟨hd, ho⟩
      exact ⟨fun i => by rw [glFrob_one_apply, hd i, one_pow],
        fun i j hij hn => by rw [glFrob_one_apply, ho i j hij hn, zero_pow (by omega)]⟩
    · rintro ⟨hd, ho⟩
      refine ⟨fun i => ?_, fun i j hij hn => eq_zero_of_pow_eq_zero (by rw [← glFrob_one_apply]; exact ho i j hij hn)⟩
      have h1 : ((g : SqMat 5 K3) i i) ^ 3 = 1 := by rw [← glFrob_one_apply]; exact hd i
      have hsub : ((g : SqMat 5 K3) i i - 1) ^ 3 = 0 := by
        rw [sub_pow_char, h1, one_pow, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
  ·
    intro x hx u ⟨hud, huo⟩
    have hxinv : x⁻¹ ∈ P5 K3 := (P5 K3).inv_mem hx
    let N : SqMat 5 K3 := (u : SqMat 5 K3) - 1
    have hN : ∀ i j : Fin 5, ¬ (i.1 < 3 ∧ 3 ≤ j.1) → N i j = 0 := fun i j h => by
      by_cases hij : i = j
      · subst hij; simp [N, hud i]
      · simp [N, huo i j hij h, Matrix.one_apply_ne hij]
    have hconj : ((x * u * x⁻¹ : GLn 5 K3) : SqMat 5 K3) =
        1 + (x : SqMat 5 K3) * N * ((x⁻¹ : GLn 5 K3) : SqMat 5 K3) := by
      have huN : (u : SqMat 5 K3) = 1 + N := by simp [N]
      change (x : SqMat 5 K3) * (u : SqMat 5 K3) *
        ((x⁻¹ : GLn 5 K3) : SqMat 5 K3) = _
      have hv : (x : SqMat 5 K3) * ((x⁻¹ : GLn 5 K3) : SqMat 5 K3) = 1 := x.val_inv; rw [huN, mul_add, mul_one, add_mul, hv]
    have hzero : ∀ i j : Fin 5, ¬ (i.1 < 3 ∧ 3 ≤ j.1) →
        ((x : SqMat 5 K3) * N * ((x⁻¹ : GLn 5 K3) : SqMat 5 K3)) i j = 0 := by
      intro i j hnot
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : 3 ≤ b.1
      · by_cases hi : i.1 < 3
        · have hj : j.1 < 3 := by omega
          have h0 : ((x⁻¹ : GLn 5 K3) : SqMat 5 K3) b j = 0 := hxinv b j hb hj
          rw [h0, mul_zero]
        · have h1 : ((x : SqMat 5 K3) * N) i b = 0 := by
            rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun a _ => ?_
            by_cases ha : a.1 < 3
            · have h0 : (x : SqMat 5 K3) i a = 0 := hx i a (by omega) ha
              rw [h0, zero_mul]
            · rw [hN a b (by omega), mul_zero]
          rw [h1, zero_mul]
      · have h1 : ((x : SqMat 5 K3) * N) i b = 0 := by
          rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun a _ => by rw [hN a b (by omega), mul_zero]
        rw [h1, zero_mul]
    exact ⟨fun i => by rw [hconj, Matrix.add_apply, Matrix.one_apply_eq, hzero i i (by omega), add_zero],
      fun i j hij hnot => by rw [hconj, Matrix.add_apply, Matrix.one_apply_ne hij, hzero i j hnot, add_zero]⟩
  ·
    intro x hx
    have hxinv : x⁻¹ ∈ P5 K3 := (P5 K3).inv_mem hx
    let blk : GLn 5 K3 → SqMat 5 K3 := fun y =>
      Matrix.of fun i j => if (i.1 < 3 ↔ j.1 < 3) then (y : SqMat 5 K3) i j else 0
    have hmul : ∀ a b : GLn 5 K3, a ∈ P5 K3 → b ∈ P5 K3 → blk a * blk b = blk (a * b) :=
      fun a b ha hb => by
        ext i j; simp only [blk, Matrix.mul_apply, Matrix.of_apply, Units.val_mul]
        by_cases h : (i.1 < 3 ↔ j.1 < 3)
        · simp only [h, ↓reduceIte]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : (i.1 < 3 ↔ k.1 < 3)
          · have hkj : (k.1 < 3 ↔ j.1 < 3) := hk.symm.trans h
            simp [hkj]
          · have hnj : ¬ (j.1 < 3 ↔ k.1 < 3) := fun hjk => hk (h.trans hjk)
            have hnkj : ¬ (k.1 < 3 ↔ j.1 < 3) := fun hkj => hnj hkj.symm
            rw [if_neg hnj, if_neg hnkj, zero_mul]
            by_cases hi : i.1 < 3
            · have h0 : (b : SqMat 5 K3) k j = 0 := hb k j (by omega) (h.mp hi)
              rw [h0, mul_zero]
            · have hk3 : k.1 < 3 := by by_contra hnk; exact hk ⟨fun h1 => absurd h1 hi, fun h2 => absurd h2 hnk⟩
              have h0 : (a : SqMat 5 K3) i k = 0 := ha i k (by omega) hk3
              rw [h0, zero_mul]
        · simp only [h, ↓reduceIte]
          exact Finset.sum_eq_zero fun k _ => by
            by_cases hk : (i.1 < 3 ↔ k.1 < 3)
            · have hkj : ¬(k.1 < 3 ↔ j.1 < 3) := fun h2 => h (hk.trans h2)
              simp [hkj]
            · simp [hk]
    have hblk1 : blk 1 = 1 := by
      ext i j; by_cases hij : i = j <;> simp [blk, hij, Matrix.one_apply]
    let l : GLn 5 K3 :=
      { val := blk x, inv := blk x⁻¹,
        val_inv := by rw [hmul x x⁻¹ hx hxinv, mul_inv_cancel, hblk1],
        inv_val := by rw [hmul x⁻¹ x hxinv hx, inv_mul_cancel, hblk1] }
    have hlL : l ∈ L5 K3 := fun i j hij => by
      have : ¬(i.1 < 3 ↔ j.1 < 3) := by tauto
      simp [l, blk, this]
    let u : GLn 5 K3 := l⁻¹ * x
    have huU : u ∈ U5 K3 := by
      have hent : ∀ i j : Fin 5, ¬(i.1 < 3 ∧ 3 ≤ j.1) →
          (u : SqMat 5 K3) i j = (1 : SqMat 5 K3) i j := by
        intro i j hnot
        by_cases h : (i.1 < 3 ↔ j.1 < 3)
        · have h1 : (u : SqMat 5 K3) i j = (blk x⁻¹ * blk x) i j := by
            change (blk x⁻¹ * (x : SqMat 5 K3)) i j = _
            simp only [Matrix.mul_apply, blk, Matrix.of_apply]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hik : (i.1 < 3 ↔ k.1 < 3)
            · have hkj : (k.1 < 3 ↔ j.1 < 3) := hik.symm.trans h
              simp [hik, hkj]
            · simp [hik]
          rw [h1, hmul x⁻¹ x hxinv hx, inv_mul_cancel, hblk1]
        · have hi3 : 3 ≤ i.1 := by omega
          have hj3 : j.1 < 3 := by omega
          rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))]
          have hlP : l ∈ P5 K3 := fun (r s : Fin 5) (hr : 3 ≤ r.1) (hs : s.1 < 3) => hlL r s (by omega)
          have huP : u ∈ P5 K3 := (P5 K3).mul_mem ((P5 K3).inv_mem hlP) hx
          exact huP i j hi3 hj3
      exact ⟨fun i => (hent i i (by omega)).trans (Matrix.one_apply_eq i),
        fun i j hij hnot => (hent i j hnot).trans (Matrix.one_apply_ne hij)⟩
    exact ⟨l, hlL, u, huU, by simp [u]⟩
  ·
    rw [eq_bot_iff]; rintro g ⟨hgL, hgd, hgo⟩
    rw [Subgroup.mem_bot]; ext i j
    change (g : SqMat 5 K3) i j = (1 : SqMat 5 K3) i j
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq]; exact hgd i
    · rw [Matrix.one_apply_ne hij]
      by_cases h : i.1 < 3 ∧ 3 ≤ j.1
      · exact hgL i j (by omega)
      · exact hgo i j hij h

lemma trace_idempotent {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (e : V →ₗ[ℂ] V) (he : e ∘ₗ e = e) :
    LinearMap.trace ℂ V e = (Module.finrank ℂ (LinearMap.range e) : ℂ) := by
  have hcompl : IsCompl (LinearMap.range e) (LinearMap.ker e) := by
    refine IsCompl.of_eq ?_ ?_
    · ext x
      simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.mem_ker, Submodule.mem_bot]
      refine ⟨fun ⟨⟨y, hy⟩, hx0⟩ => ?_, fun hx => by subst hx; exact ⟨⟨0, map_zero e⟩, map_zero e⟩⟩
      have h1 : e (e y) = e y := LinearMap.congr_fun he y
      rw [hy] at h1; exact h1.symm.trans hx0
    · rw [eq_top_iff]
      intro x _
      have h1 : e x ∈ LinearMap.range e := ⟨x, rfl⟩
      have h2 : x - e x ∈ LinearMap.ker e := by
        simp only [LinearMap.mem_ker, map_sub]
        have := LinearMap.congr_fun he x
        simp only [LinearMap.comp_apply] at this
        rw [this, sub_self]
      have hx : e x + (x - e x) = x := add_sub_cancel _ _
      exact hx ▸ Submodule.add_mem_sup h1 h2
  let eqv := Submodule.prodEquivOfIsCompl (LinearMap.range e) (LinearMap.ker e) hcompl
  let f : (LinearMap.range e × LinearMap.ker e) →ₗ[ℂ] (LinearMap.range e × LinearMap.ker e) :=
    LinearMap.prodMap LinearMap.id 0
  have hconj : e = eqv.toLinearMap ∘ₗ f ∘ₗ eqv.symm.toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨⟨a, b⟩, rfl⟩ := eqv.surjective x
    have hb : e b.1 = 0 := b.2
    rcases a.2 with ⟨y, hy⟩
    have ha : e a.1 = a.1 := by rw [← hy]; exact LinearMap.congr_fun he y
    change e (a.1 + b.1) = (eqv (f (eqv.symm (eqv (a, b)))))
    rw [LinearEquiv.symm_apply_apply, map_add, ha, hb, add_zero]
    change a.1 = a.1 + (0 : V); exact (add_zero _).symm
  have htr : LinearMap.trace ℂ V e = LinearMap.trace ℂ _ f := by
    conv_lhs => rw [hconj]
    exact LinearMap.trace_conj' f eqv
  have hfp : LinearMap.trace ℂ _ f =
      LinearMap.trace ℂ (LinearMap.range e) LinearMap.id +
        LinearMap.trace ℂ (LinearMap.ker e) 0 := LinearMap.trace_prodMap' _ _
  rw [htr, hfp, LinearMap.trace_id, map_zero, add_zero]

lemma trace_conj_end {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (A B : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ (V →ₗ[ℂ] V)
      { toFun := fun f => A ∘ₗ f ∘ₗ B
        map_add' := fun f₁ f₂ => by ext; simp
        map_smul' := fun c f => by ext; simp } =
      LinearMap.trace ℂ V A * LinearMap.trace ℂ V B := by
  classical
  let b := Module.finBasis ℂ V
  let n := Module.finrank ℂ V
  let mA := LinearMap.toMatrix b b A
  let mB := LinearMap.toMatrix b b B
  let eEnd : (V →ₗ[ℂ] V) ≃ₗ[ℂ] SqMat n ℂ := LinearMap.toMatrix b b
  let T : SqMat n ℂ →ₗ[ℂ] SqMat n ℂ :=
    { toFun := fun M => mA * M * mB
      map_add' := fun M₁ M₂ => by simp [mul_add, add_mul]
      map_smul' := fun c M => by simp }
  have hconj : ({ toFun := fun f => A ∘ₗ f ∘ₗ B
                  map_add' := fun f₁ f₂ => by ext; simp
                  map_smul' := fun c f => by ext; simp } : (V →ₗ[ℂ] V) →ₗ[ℂ] (V →ₗ[ℂ] V)) =
      eEnd.symm.toLinearMap ∘ₗ T ∘ₗ eEnd.toLinearMap := by
    apply LinearMap.ext; intro f
    apply eEnd.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    change (LinearMap.toMatrix b b) (A ∘ₗ (f ∘ₗ B)) = mA * (LinearMap.toMatrix b b f) * mB
    rw [LinearMap.toMatrix_comp b b b A (f ∘ₗ B), LinearMap.toMatrix_comp b b b f B, Matrix.mul_assoc]
  have htr_eq : LinearMap.trace ℂ _ (eEnd.symm.toLinearMap ∘ₗ T ∘ₗ eEnd.toLinearMap) =
      LinearMap.trace ℂ _ T := by
    simpa [LinearEquiv.conj_apply, LinearMap.comp_assoc] using LinearMap.trace_conj' T eEnd.symm
  rw [hconj, htr_eq]
  let bMat : Module.Basis (Fin n × Fin n) ℂ (SqMat n ℂ) :=
    Matrix.stdBasis ℂ (Fin n) (Fin n)
  rw [LinearMap.trace_eq_matrix_trace ℂ bMat, Matrix.trace]
  simp only [Matrix.diag_apply]
  have hbval : ∀ i j : Fin n, bMat (i, j) = Matrix.single i j 1 := fun i j => by
    ext r s; simp only [bMat, Matrix.stdBasis, Matrix.single_apply]
    by_cases h1 : r = i <;> by_cases h2 : s = j
    · simp [h1, h2]
    · simp [h1, h2, Ne.symm h2]
    · simp [h1, Ne.symm h1]
    · simp [h1, Ne.symm h1]
  have hentry : ∀ p : Fin n × Fin n, LinearMap.toMatrix bMat bMat T p p = mA p.1 p.1 * mB p.2 p.2 := by
    intro ⟨i, j⟩
    rw [LinearMap.toMatrix_apply]
    change (bMat.repr (mA * bMat (i, j) * mB)) (i, j) = mA i i * mB j j
    have hrepr : ∀ M : SqMat n ℂ, (bMat.repr M) (i, j) = M i j := fun M => by
      have hM := congr_fun (congr_fun (bMat.sum_repr M) i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Fintype.sum_prod_type, hbval,
        Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hM
      rw [Finset.sum_eq_single i] at hM
      · rw [Finset.sum_eq_single j] at hM
        · simpa using hM
        · intro s _ hs; simp [hs]
        · simp
      · intro r _ hr; exact Finset.sum_eq_zero fun s _ => by simp [hr]
      · simp
    rw [hrepr, hbval i j, Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · simp
    · intro k _ hkj
      rw [Matrix.mul_apply]
      have : ∀ l, mA i l * (Matrix.single i j (1 : ℂ) : SqMat n ℂ) l k = 0 := by
        intro l; simp [hkj.symm]
      simp [this]
    · simp
  simp_rw [hentry]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hA : LinearMap.trace ℂ V A = ∑ i : Fin n, mA i i :=
    LinearMap.trace_eq_matrix_trace ℂ b A
  have hB : LinearMap.trace ℂ V B = ∑ j : Fin n, mB j j :=
    LinearMap.trace_eq_matrix_trace ℂ b B
  rw [hA, hB]

def intertwinerSub {Γ : Type*} [Group Γ]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ Γ V) :
    Submodule ℂ (V →ₗ[ℂ] V) where
  carrier := {f | ∀ g : Γ, π g ∘ₗ f = f ∘ₗ π g}
  zero_mem' _ := by ext; simp
  add_mem' hf₁ hf₂ g := by rw [LinearMap.comp_add, LinearMap.add_comp, hf₁ g, hf₂ g]
  smul_mem' a f hf g := by rw [LinearMap.comp_smul, LinearMap.smul_comp, hf g]

lemma card_smul_finrank_intertwiners {Γ : Type*} [Group Γ] [Fintype Γ]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (π : Representation ℂ Γ V) :
    (∑ g : Γ, LinearMap.trace ℂ V (π g) * LinearMap.trace ℂ V (π g⁻¹)) =
      (Fintype.card Γ : ℂ) * (Module.finrank ℂ (intertwinerSub π) : ℂ) := by
  let c : ℂ := (Fintype.card Γ : ℂ)⁻¹
  have hcard : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let cg : Γ → (V →ₗ[ℂ] V) →ₗ[ℂ] (V →ₗ[ℂ] V) := fun g =>
    { toFun := fun f => π g ∘ₗ f ∘ₗ π g⁻¹
      map_add' := fun f₁ f₂ => by ext; simp
      map_smul' := fun a f => by ext; simp }
  let Q : (V →ₗ[ℂ] V) →ₗ[ℂ] (V →ₗ[ℂ] V) := c • ∑ g : Γ, cg g
  have hcg_mul : ∀ g h : Γ, cg g ∘ₗ cg h = cg (g * h) := by
    intro g h; apply LinearMap.ext; intro f
    ext x; simp [cg, map_mul, mul_inv_rev]
  have hQ_fix : ∀ g : Γ, cg g ∘ₗ Q = Q := by
    intro g; apply LinearMap.ext; intro f
    simp only [Q, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
    exact LinearMap.congr_fun (hcg_mul g h) f
  have hQ_idem : Q ∘ₗ Q = Q := by
    apply LinearMap.ext; intro f
    have hf : ∀ g : Γ, cg g (Q f) = Q f := fun g => LinearMap.congr_fun (hQ_fix g) f
    simp only [LinearMap.comp_apply]
    conv_lhs => arg 1; dsimp [Q]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, hf, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, c, inv_mul_cancel₀ hcard, one_smul]
  classical
  let S : Submodule ℂ (V →ₗ[ℂ] V) := intertwinerSub π
  have hrange : LinearMap.range Q = S := by
    ext f
    simp only [LinearMap.mem_range]
    refine ⟨fun ⟨f₀, hf₀⟩ g => ?_, fun hf => ⟨f, ?_⟩⟩
    · have h1 : cg g (Q f₀) = Q f₀ := LinearMap.congr_fun (hQ_fix g) f₀
      rw [hf₀] at h1
      apply LinearMap.ext; intro v
      have h2 := LinearMap.congr_fun h1 (π g v)
      simp only [cg, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply] at h2 ⊢
      have h3 : π g⁻¹ (π g v) = v := by
        change (π g⁻¹ * π g) v = v; rw [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rwa [h3] at h2
    · have hfix : ∀ g : Γ, cg g f = f := fun g => by
        apply LinearMap.ext; intro v
        have hfg := LinearMap.congr_fun (hf g) (π g⁻¹ v)
        simp only [cg, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply] at hfg ⊢
        rw [hfg]
        change f ((π g * π g⁻¹) v) = f v
        rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      simp only [Q, LinearMap.smul_apply, LinearMap.sum_apply]
      simp_rw [hfix]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
        inv_mul_cancel₀ hcard, one_smul]
  have htr : LinearMap.trace ℂ _ Q = c * ∑ g : Γ,
      LinearMap.trace ℂ V (π g) * LinearMap.trace ℂ V (π g⁻¹) := by
    simp only [Q, map_smul, map_sum, smul_eq_mul, cg, trace_conj_end]
  rw [trace_idempotent Q hQ_idem, hrange] at htr
  have := congr_arg ((Fintype.card Γ : ℂ) * ·) htr
  simp only [c, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul] at this
  exact this.symm

lemma sum_trace_mul_inv_nonneg_nat {Γ : Type*} [Group Γ] [Fintype Γ]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    (π₁ : Representation ℂ Γ V₁) (π₂ : Representation ℂ Γ V₂) :
    ∃ d : ℕ, (∑ g : Γ, LinearMap.trace ℂ V₁ (π₁ g) * LinearMap.trace ℂ V₂ (π₂ g⁻¹)) =
      (Fintype.card Γ : ℂ) * (d : ℂ) := by
  classical
  let c : ℂ := (Fintype.card Γ : ℂ)⁻¹
  have hcard : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let cg : Γ → (V₂ →ₗ[ℂ] V₁) →ₗ[ℂ] (V₂ →ₗ[ℂ] V₁) := fun g =>
    { toFun := fun f => π₁ g ∘ₗ f ∘ₗ π₂ g⁻¹
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  let Q : (V₂ →ₗ[ℂ] V₁) →ₗ[ℂ] (V₂ →ₗ[ℂ] V₁) := c • ∑ g : Γ, cg g
  have hcg_mul : ∀ g h : Γ, cg g ∘ₗ cg h = cg (g * h) := by
    intro g h; apply LinearMap.ext; intro f
    ext x; simp [cg, map_mul, mul_inv_rev]
  have hQ_fix : ∀ g : Γ, cg g ∘ₗ Q = Q := by
    intro g; apply LinearMap.ext; intro f
    simp only [Q, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
    exact LinearMap.congr_fun (hcg_mul g h) f
  have hQ_idem : Q ∘ₗ Q = Q := by
    apply LinearMap.ext; intro f
    have hf : ∀ g : Γ, cg g (Q f) = Q f := fun g => LinearMap.congr_fun (hQ_fix g) f
    simp only [LinearMap.comp_apply]
    conv_lhs => arg 1; dsimp [Q]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, hf, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, c, inv_mul_cancel₀ hcard, one_smul]
  have htr_cg : ∀ g : Γ, LinearMap.trace ℂ _ (cg g) =
      LinearMap.trace ℂ V₁ (π₁ g) * LinearMap.trace ℂ V₂ (π₂ g⁻¹) := by
    intro g
    let b₁ := Module.finBasis ℂ V₁
    let b₂ := Module.finBasis ℂ V₂
    let n₁ := Module.finrank ℂ V₁
    let n₂ := Module.finrank ℂ V₂
    let mA := LinearMap.toMatrix b₁ b₁ (π₁ g)
    let mB := LinearMap.toMatrix b₂ b₂ (π₂ g⁻¹)
    let eHom : (V₂ →ₗ[ℂ] V₁) ≃ₗ[ℂ] Matrix (Fin n₁) (Fin n₂) ℂ := LinearMap.toMatrix b₂ b₁
    let T : Matrix (Fin n₁) (Fin n₂) ℂ →ₗ[ℂ] Matrix (Fin n₁) (Fin n₂) ℂ :=
      { toFun := fun M => mA * M * mB
        map_add' := fun M₁ M₂ => by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun a M => by simp }
    have hconj : cg g = eHom.symm.toLinearMap ∘ₗ T ∘ₗ eHom.toLinearMap := by
      apply LinearMap.ext; intro f; apply eHom.injective
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
      change (LinearMap.toMatrix b₂ b₁) (π₁ g ∘ₗ (f ∘ₗ π₂ g⁻¹)) = mA * (LinearMap.toMatrix b₂ b₁ f) * mB
      rw [LinearMap.toMatrix_comp b₂ b₁ b₁ (π₁ g) (f ∘ₗ π₂ g⁻¹), LinearMap.toMatrix_comp b₂ b₂ b₁ f (π₂ g⁻¹), Matrix.mul_assoc]
    have htr_eq : LinearMap.trace ℂ _ (eHom.symm.toLinearMap ∘ₗ T ∘ₗ eHom.toLinearMap) =
        LinearMap.trace ℂ _ T := by
      simpa [LinearEquiv.conj_apply, LinearMap.comp_assoc] using LinearMap.trace_conj' T eHom.symm
    rw [hconj, htr_eq]
    let bMat := Matrix.stdBasis ℂ (Fin n₁) (Fin n₂)
    rw [LinearMap.trace_eq_matrix_trace ℂ bMat, Matrix.trace]
    simp only [Matrix.diag_apply]
    have hentry : ∀ p : Fin n₁ × Fin n₂,
        LinearMap.toMatrix bMat bMat T p p = mA p.1 p.1 * mB p.2 p.2 := by
      rintro ⟨i, j⟩
      rw [LinearMap.toMatrix_apply]
      change (bMat.repr (mA * bMat (i, j) * mB)) (i, j) = mA i i * mB j j
      have hbval : ∀ a : Fin n₁, ∀ b : Fin n₂, bMat (a, b) = Matrix.single a b 1 := fun a b => by
        ext r s; simp only [bMat, Matrix.stdBasis, Matrix.single_apply]
        by_cases h1 : r = a <;> by_cases h2 : s = b
        · simp [h1, h2]
        · simp [h1, h2, Ne.symm h2]
        · simp [h1, Ne.symm h1]
        · simp [h1, Ne.symm h1]
      have hr : ∀ M : Matrix (Fin n₁) (Fin n₂) ℂ, (bMat.repr M) (i, j) = M i j := fun M => by
        have hM := congr_fun (congr_fun (bMat.sum_repr M) i) j
        simp only [Matrix.sum_apply, Matrix.smul_apply, Fintype.sum_prod_type, hbval,
          Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hM
        rw [Finset.sum_eq_single i] at hM
        · rw [Finset.sum_eq_single j] at hM
          · simpa using hM
          · intro s _ hs; simp [hs]
          · simp
        · intro r _ hr; exact Finset.sum_eq_zero fun s _ => by simp [hr]
        · simp
      rw [hr, hbval i j, Matrix.mul_apply, Finset.sum_eq_single j]
      · rw [Matrix.mul_apply, Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki.symm]
        · simp
      · intro k _ hkj; rw [Matrix.mul_apply]; simp [hkj.symm]
      · simp
    simp_rw [hentry]; rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [LinearMap.trace_eq_matrix_trace ℂ b₁ (π₁ g),
        LinearMap.trace_eq_matrix_trace ℂ b₂ (π₂ g⁻¹), Matrix.trace, Matrix.trace]
    rfl
  refine ⟨Module.finrank ℂ (LinearMap.range Q), ?_⟩
  have htr : LinearMap.trace ℂ _ Q = c * ∑ g : Γ,
      LinearMap.trace ℂ V₁ (π₁ g) * LinearMap.trace ℂ V₂ (π₂ g⁻¹) := by
    simp only [Q, map_smul, map_sum, smul_eq_mul, htr_cg]
  rw [trace_idempotent Q hQ_idem] at htr
  have := congr_arg ((Fintype.card Γ : ℂ) * ·) htr
  simp only [c, ← mul_assoc, mul_inv_cancel₀ hcard, one_mul] at this
  exact this.symm

lemma finrank_intertwiners_pos {Γ : Type*} [Group Γ] [Fintype Γ]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (π : Representation ℂ Γ V) :
    ∃ d : ℕ, 1 ≤ d ∧
      (∑ g : Γ, LinearMap.trace ℂ V (π g) * LinearMap.trace ℂ V (π g⁻¹)) =
        (Fintype.card Γ : ℂ) * (d : ℂ) := by
  classical
  let S : Submodule ℂ (V →ₗ[ℂ] V) := intertwinerSub π
  have hid : (LinearMap.id : V →ₗ[ℂ] V) ∈ S := fun _ => rfl
  have hid_ne : (⟨LinearMap.id, hid⟩ : S) ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (by simpa using LinearMap.congr_fun (congr_arg Subtype.val h) v)
  have : Nontrivial S := ⟨⟨⟨LinearMap.id, hid⟩, 0, hid_ne⟩⟩
  exact ⟨Module.finrank ℂ S, Module.finrank_pos, card_smul_finrank_intertwiners π⟩

lemma isIrreducible_of_norm_one {Γ : Type*} [Group Γ] [Fintype Γ]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (π : Representation ℂ Γ V)
    (hnorm : (∑ g : Γ, LinearMap.trace ℂ V (π g) * LinearMap.trace ℂ V (π g⁻¹)) =
      (Fintype.card Γ : ℂ)) :
    IsSimpleOrder (Submodule (MonoidAlgebra ℂ Γ) π.asModule) := by
  have hcard : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  classical
  let S : Submodule ℂ (V →ₗ[ℂ] V) := intertwinerSub π
  have hfin1 : Module.finrank ℂ S = 1 := by
    have h := card_smul_finrank_intertwiners π
    rw [hnorm] at h
    have h1 : (Module.finrank ℂ S : ℂ) = 1 :=
      mul_left_cancel₀ hcard (by simpa using h.symm)
    exact_mod_cast h1
  have hVnt : Nontrivial V := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have : Subsingleton V := hnot
    have : Module.finrank ℂ S = 0 := Module.finrank_zero_of_subsingleton
    omega
  have : Nontrivial π.asModule := hVnt
  refine { eq_bot_or_eq_top := fun W => ?_ }
  by_contra hW
  push Not at hW
  rcases hW with ⟨hne_bot, hne_top⟩
  let W₀ : Submodule ℂ V :=
    { carrier := {x : V | (Representation.asModuleEquiv π).symm x ∈ W}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        change (Representation.asModuleEquiv π).symm (a + b) ∈ W
        rw [map_add]; exact W.add_mem ha hb
      smul_mem' := fun c x hx => by
        change (Representation.asModuleEquiv π).symm (c • x) ∈ W
        have h : MonoidAlgebra.single (1 : Γ) c • (Representation.asModuleEquiv π).symm x ∈ W :=
          W.smul_mem (MonoidAlgebra.single 1 c) hx
        have h1 : (Representation.asModuleEquiv π).symm (c • x) =
            MonoidAlgebra.single (1 : Γ) c • (Representation.asModuleEquiv π).symm x := by
          rw [map_smul, show MonoidAlgebra.single (1 : Γ) c = c • (1 : MonoidAlgebra ℂ Γ) by
            simp [MonoidAlgebra.one_def], smul_assoc, one_smul]
        change (Representation.asModuleEquiv π).symm (c • x) ∈ W
        rwa [h1] }
  have hWinv : ∀ g : Γ, ∀ w ∈ W₀, π g w ∈ W₀ := fun g w hw => by
    have h : MonoidAlgebra.single g (1 : ℂ) • (Representation.asModuleEquiv π).symm w ∈ W :=
      W.smul_mem (MonoidAlgebra.single g (1 : ℂ)) hw
    have h1 : (Representation.asModuleEquiv π).symm (π g w) =
        MonoidAlgebra.single g (1 : ℂ) • (Representation.asModuleEquiv π).symm w :=
      Representation.asModuleEquiv_symm_map_rho π g w
    change (Representation.asModuleEquiv π).symm (π g w) ∈ W
    rwa [h1]
  obtain ⟨C, hC⟩ := W₀.exists_isCompl
  let p₀ : V →ₗ[ℂ] V := W₀.subtype ∘ₗ W₀.projectionOnto C hC
  let p : V →ₗ[ℂ] V := (Fintype.card Γ : ℂ)⁻¹ • ∑ g : Γ, π g ∘ₗ p₀ ∘ₗ π g⁻¹
  have hpS : p ∈ S := by
    intro h
    apply LinearMap.ext; intro x
    simp only [p, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_
    symm
    change π (h * g) (p₀ (π (h * g)⁻¹ (π h x))) = π h (π g (p₀ (π g⁻¹ x)))
    rw [mul_inv_rev, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    have hcanc : π h⁻¹ (π h x) = x := by
      change (π h⁻¹ * π h) x = x; rw [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [hcanc]
  have hp_on_W : ∀ w ∈ W₀, p w = w := by
    intro w hw
    have hterm : ∀ g : Γ, (π g ∘ₗ p₀ ∘ₗ π g⁻¹) w = w := fun g => by
      have hw' : π g⁻¹ w ∈ W₀ := hWinv g⁻¹ w hw
      have hp0 : p₀ (π g⁻¹ w) = π g⁻¹ w := by
        change ((W₀.projectionOnto C hC (⟨π g⁻¹ w, hw'⟩ : W₀) : W₀) : V) = π g⁻¹ w
        rw [Submodule.projectionOnto_apply_left]
      simp only [LinearMap.comp_apply, hp0]
      change (π g * π g⁻¹) w = w
      rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    simp only [p, LinearMap.smul_apply, LinearMap.sum_apply, hterm, Finset.sum_const,
      Finset.card_univ]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hcard, one_smul]
  have hp_mem_W : ∀ v : V, p v ∈ W₀ := by
    intro v
    simp only [p, LinearMap.smul_apply, LinearMap.sum_apply]
    refine W₀.smul_mem _ (W₀.sum_mem fun g _ => ?_)
    exact hWinv g _ (W₀.projectionOnto C hC (π g⁻¹ v)).2
  obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W₀, w ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne_bot (le_bot_iff.mp fun x hx => hall x hx)
  obtain ⟨v, hvnotW⟩ : ∃ v : V, v ∉ W₀ := by
    by_contra hall; push Not at hall
    exact hne_top (top_le_iff.mp fun x _ => hall x)
  let u : V := v - p v
  have hu0 : u ≠ 0 := fun h => hvnotW (sub_eq_zero.mp h ▸ hp_mem_W v)
  have hpu : p u = 0 := by
    simp only [u, map_sub, hp_on_W (p v) (hp_mem_W v), sub_self]
  have hidS : (LinearMap.id : V →ₗ[ℂ] V) ∈ S := fun _ => rfl
  have hli : LinearIndependent ℂ ![(⟨LinearMap.id, hidS⟩ : S), ⟨p, hpS⟩] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have hfn : a • (LinearMap.id : V →ₗ[ℂ] V) + b • p = 0 := congr_arg Subtype.val hab
    have hu := LinearMap.congr_fun hfn u
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hpu, smul_zero,
      add_zero, LinearMap.zero_apply] at hu
    have ha0 : a = 0 := (smul_eq_zero.mp hu).resolve_right hu0
    have hw := LinearMap.congr_fun hfn w
    simp only [ha0, zero_smul, zero_add, LinearMap.smul_apply,
      hp_on_W w hwW, LinearMap.zero_apply] at hw
    exact ⟨ha0, (smul_eq_zero.mp hw).resolve_right hw0⟩
  have hge2 : 2 ≤ Module.finrank ℂ S := by
    simpa using hli.fintype_card_le_finrank
  omega

lemma isIrreducibleCharacter_of_norm_one {Γ : Type*} [Group Γ] [Fintype Γ]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (π : Representation ℂ Γ V)
    (hnorm : (∑ g : Γ, LinearMap.trace ℂ V (π g) * LinearMap.trace ℂ V (π g⁻¹)) =
      (Fintype.card Γ : ℂ)) :
    IsIrreducibleCharacter (fun g => LinearMap.trace ℂ V (π g)) :=
  ⟨V, inferInstance, inferInstance, inferInstance, π, isIrreducible_of_norm_one π hnorm,
    fun _ => rfl⟩

noncomputable def permRep (Γ X : Type*) [Group Γ] [MulAction Γ X] :
    Representation ℂ Γ (X → ℂ) where
  toFun g :=
    { toFun := fun f x => f (g⁻¹ • x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext f x; simp
  map_mul' g h := by ext f x; simp [mul_inv_rev, mul_smul]

lemma trace_permRep {Γ X : Type*} [Group Γ] [MulAction Γ X] [Fintype X] [DecidableEq X]
    (g : Γ) :
    LinearMap.trace ℂ (X → ℂ) (permRep Γ X g) =
      ((Finset.univ.filter fun x : X => g • x = x).card : ℂ) := by
  let b := Pi.basisFun ℂ X
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply]
  have hdiag : ∀ x : X, LinearMap.toMatrix b b (permRep Γ X g) x x =
      if g • x = x then (1 : ℂ) else 0 := by
    intro x
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
    simp only [permRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      b, Pi.basisFun_apply, Pi.single_apply]
    by_cases h : g • x = x
    · have hx : g⁻¹ • x = x := by conv_lhs => rw [← h]; rw [inv_smul_smul]
      simp [h, hx]
    · have hx : g⁻¹ • x ≠ x := fun h' => h (by conv_lhs => rw [← h']; rw [smul_inv_smul])
      simp [h, hx]
  simp_rw [hdiag]
  simp [Finset.sum_boole]

lemma trace_permRep_inv {Γ X : Type*} [Group Γ] [MulAction Γ X] [Fintype X] [DecidableEq X]
    (g : Γ) :
    LinearMap.trace ℂ (X → ℂ) (permRep Γ X g⁻¹) =
      LinearMap.trace ℂ (X → ℂ) (permRep Γ X g) := by
  rw [trace_permRep, trace_permRep]
  congr 2
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => by conv_lhs => rw [← h]; rw [smul_inv_smul], fun h => by conv_lhs => rw [← h]; rw [inv_smul_smul]⟩

lemma sum_trace_permRep_mul {Γ X Y : Type*} [Group Γ] [Fintype Γ]
    [MulAction Γ X] [Fintype X] [DecidableEq X]
    [MulAction Γ Y] [Fintype Y] [DecidableEq Y]
    (reps : Finset (X × Y))
    (hcov : ∀ p : X × Y, ∃ r ∈ reps, ∃ g : Γ, (g • r.1, g • r.2) = p) :
    (∑ g : Γ, ((Finset.univ.filter fun x : X => g • x = x).card : ℝ) *
        ((Finset.univ.filter fun y : Y => g • y = y).card : ℝ)) ≤
      (Fintype.card Γ : ℝ) * (reps.card : ℝ) := by
  classical
  have hpair : ∀ g : Γ,
      ((Finset.univ.filter fun x : X => g • x = x).card : ℝ) *
        ((Finset.univ.filter fun y : Y => g • y = y).card : ℝ) =
      ((Finset.univ.filter fun p : X × Y => g • p.1 = p.1 ∧ g • p.2 = p.2).card : ℝ) := by
    intro g
    norm_cast
    rw [← Finset.card_product]
    refine Finset.card_bij (fun p _ => p) ?_ (fun _ _ _ _ h => h) ?_
    · intro p hp; simp_all
    · intro p hp; refine ⟨p, ?_, rfl⟩; simp_all
  simp_rw [hpair]
  norm_cast
  have hswap : (∑ g : Γ, (Finset.univ.filter fun p : X × Y => g • p.1 = p.1 ∧ g • p.2 = p.2).card) =
      ∑ p : X × Y, (Finset.univ.filter fun g : Γ => g • p.1 = p.1 ∧ g • p.2 = p.2).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  let orb : X × Y → Finset (X × Y) := fun r =>
    Finset.univ.image fun g : Γ => (g • r.1, g • r.2)
  have hcover : (Finset.univ : Finset (X × Y)) ⊆ reps.biUnion orb := by
    intro p _
    rcases hcov p with ⟨r, hr, g, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image.mpr ⟨g, Finset.mem_univ g, rfl⟩⟩
  have horb_sum : ∀ r : X × Y,
      (∑ p ∈ orb r, (Finset.univ.filter fun g : Γ => g • p.1 = p.1 ∧ g • p.2 = p.2).card) =
        Fintype.card Γ := by
    intro r
    have hstab : ∀ p ∈ orb r,
        (Finset.univ.filter fun g : Γ => g • p.1 = p.1 ∧ g • p.2 = p.2).card =
          (Finset.univ.filter fun g : Γ => g • r.1 = r.1 ∧ g • r.2 = r.2).card := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨h, _, rfl⟩
      refine Finset.card_bij (fun g _ => h⁻¹ * g * h) ?_ ?_ ?_
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        refine ⟨?_, ?_⟩
        · rw [mul_smul, mul_smul, hg.1, inv_smul_smul]
        · rw [mul_smul, mul_smul, hg.2, inv_smul_smul]
      · intro g₁ _ g₂ _ heq
        calc g₁ = h * (h⁻¹ * g₁ * h) * h⁻¹ := by group
          _ = h * (h⁻¹ * g₂ * h) * h⁻¹ := by rw [heq]
          _ = g₂ := by group
      · intro g hg
        refine ⟨h * g * h⁻¹, ?_, by group⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
        exact ⟨by rw [mul_smul, mul_smul, inv_smul_smul, hg.1],
               by rw [mul_smul, mul_smul, inv_smul_smul, hg.2]⟩
    rw [Finset.sum_congr rfl hstab, Finset.sum_const, smul_eq_mul]
    have hfib : Fintype.card Γ = ∑ p ∈ orb r,
        (Finset.univ.filter fun g : Γ => (g • r.1, g • r.2) = p).card := by
      rw [← Finset.card_biUnion]
      · exact congr_arg Finset.card (by ext g; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, orb, Finset.mem_image]; exact ⟨fun _ => ⟨(g • r.1, g • r.2), ⟨g, rfl⟩, rfl⟩, fun _ => trivial⟩ : Finset.univ = _)
      · intro p₁ _ p₂ _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
    have hfib_eq : ∀ p ∈ orb r,
        (Finset.univ.filter fun g : Γ => (g • r.1, g • r.2) = p).card =
          (Finset.univ.filter fun g : Γ => g • r.1 = r.1 ∧ g • r.2 = r.2).card := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨h, _, rfl⟩
      refine Finset.card_bij (fun g _ => h⁻¹ * g) ?_
        (fun g₁ _ g₂ _ heq => mul_left_cancel heq) ?_
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hg ⊢
        exact ⟨by rw [mul_smul, hg.1, inv_smul_smul], by rw [mul_smul, hg.2, inv_smul_smul]⟩
      · intro g hg
        refine ⟨h * g, ?_, by group⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at hg ⊢
        exact ⟨by rw [mul_smul, hg.1], by rw [mul_smul, hg.2]⟩
    rw [hfib, Finset.sum_congr rfl hfib_eq, Finset.sum_const, smul_eq_mul]
  calc (∑ p : X × Y, (Finset.univ.filter fun g : Γ => g • p.1 = p.1 ∧ g • p.2 = p.2).card)
      ≤ ∑ p ∈ reps.biUnion orb,
          (Finset.univ.filter fun g : Γ => g • p.1 = p.1 ∧ g • p.2 = p.2).card :=
        Finset.sum_le_sum_of_subset hcover
    _ ≤ ∑ r ∈ reps, ∑ p ∈ orb r,
          (Finset.univ.filter fun g : Γ => g • p.1 = p.1 ∧ g • p.2 = p.2).card := by
        have hgen : ∀ s : Finset (X × Y),
            (∑ p ∈ s.biUnion orb,
              (Finset.univ.filter fun g : Γ => g • p.1 = p.1 ∧ g • p.2 = p.2).card) ≤
            ∑ r ∈ s, ∑ p ∈ orb r,
              (Finset.univ.filter fun g : Γ => g • p.1 = p.1 ∧ g • p.2 = p.2).card := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | @insert a t hat ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hat]
            have hu := Finset.sum_union_inter (s₁ := orb a) (s₂ := t.biUnion orb)
              (f := fun p => (Finset.univ.filter fun g : Γ => g • p.1 = p.1 ∧ g • p.2 = p.2).card)
            omega
        exact hgen reps
    _ = ∑ _r ∈ reps, Fintype.card Γ := Finset.sum_congr rfl fun r _ => horb_sum r
    _ = Fintype.card Γ * reps.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

def zeroSumSub (X : Type*) [Fintype X] : Submodule ℂ (X → ℂ) where
  carrier := {f | ∑ x : X, f x = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change ∑ x : X, (a x + b x) = 0
    rw [Finset.sum_add_distrib, ha, hb, add_zero]
  smul_mem' c f hf := by
    change ∑ x : X, c * f x = 0
    rw [← Finset.mul_sum, hf, mul_zero]

noncomputable def zeroSumRep (Γ X : Type*) [Group Γ] [MulAction Γ X] [Fintype X] :
    Representation ℂ Γ (zeroSumSub X) where
  toFun g := (permRep Γ X g).restrict fun f hf => by
    change ∑ x : X, f (g⁻¹ • x) = 0
    have : (∑ x : X, f (g⁻¹ • x)) = ∑ x : X, f x :=
      Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun _ => rfl
    rw [this]; exact hf
  map_one' := by apply LinearMap.ext; intro f; apply Subtype.ext; funext x; simp [permRep]
  map_mul' g h := by apply LinearMap.ext; intro f; apply Subtype.ext; funext x; simp [permRep, mul_inv_rev, mul_smul]

lemma trace_zeroSumRep {Γ X : Type*} [Group Γ] [MulAction Γ X] [Fintype X] [Nonempty X]
    [DecidableEq X] (g : Γ) :
    LinearMap.trace ℂ (zeroSumSub X) (zeroSumRep Γ X g) =
      ((Finset.univ.filter fun x : X => g • x = x).card : ℂ) - 1 := by
  have hcard : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let C : Submodule ℂ (X → ℂ) := Submodule.span ℂ {(fun _ : X => (1 : ℂ))}
  have hcompl : IsCompl (zeroSumSub X) C := by
    refine IsCompl.of_eq ?_ ?_
    · ext f
      simp only [Submodule.mem_inf, Submodule.mem_bot, C, Submodule.mem_span_singleton]
      refine ⟨fun ⟨hf, c, hc⟩ => ?_, fun h => by subst h; exact ⟨zero_mem _, 0, by simp⟩⟩
      have hf' : ∑ _x : X, c = 0 := by
        rw [← hc] at hf
        have h0 : ∑ x : X, (c • fun _ : X => (1 : ℂ)) x = 0 := hf
        simpa using h0
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hf'
      have hc0 : c = 0 := (mul_eq_zero.mp hf').resolve_left hcard
      rw [← hc, hc0, zero_smul]
    · rw [eq_top_iff]; intro f _
      let c : ℂ := (Fintype.card X : ℂ)⁻¹ * ∑ x : X, f x
      have h1 : f - c • (fun _ : X => (1 : ℂ)) ∈ zeroSumSub X := by
        show ∑ x : X, (f x - c * 1) = 0
        simp only [mul_one]
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
        rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul, sub_self]
      have h2 : c • (fun _ : X => (1 : ℂ)) ∈ C := Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
      have : (f - c • fun _ : X => (1 : ℂ)) + c • (fun _ : X => (1 : ℂ)) = f := sub_add_cancel _ _
      exact this ▸ Submodule.add_mem_sup h1 h2
  let eqv := Submodule.prodEquivOfIsCompl (zeroSumSub X) C hcompl
  have hC_inv : ∀ f ∈ C, permRep Γ X g f = f := by
    intro f hf
    rcases Submodule.mem_span_singleton.mp hf with ⟨c, rfl⟩
    ext x; simp [permRep]
  let fprod := LinearMap.prodMap (zeroSumRep Γ X g) (LinearMap.id : C →ₗ[ℂ] C)
  have hconj : permRep Γ X g = eqv.toLinearMap ∘ₗ fprod ∘ₗ eqv.symm.toLinearMap := by
    apply LinearMap.ext; intro f
    obtain ⟨⟨a, b⟩, rfl⟩ := eqv.surjective f
    change permRep Γ X g (a.1 + b.1) = eqv (fprod (eqv.symm (eqv (a, b))))
    rw [LinearEquiv.symm_apply_apply, map_add, hC_inv b.1 b.2]
    rfl
  have htr : LinearMap.trace ℂ (X → ℂ) (permRep Γ X g) =
      LinearMap.trace ℂ _ (zeroSumRep Γ X g) + LinearMap.trace ℂ C LinearMap.id := by
    have htr_eq : LinearMap.trace ℂ _ (eqv.toLinearMap ∘ₗ fprod ∘ₗ eqv.symm.toLinearMap) =
        LinearMap.trace ℂ _ fprod := by
      simpa [LinearEquiv.conj_apply, LinearMap.comp_assoc] using LinearMap.trace_conj' fprod eqv
    rw [hconj, htr_eq]; exact LinearMap.trace_prodMap' _ _
  have hC1 : Module.finrank ℂ C = 1 := finrank_span_singleton fun h =>
    one_ne_zero (congr_fun h (Classical.arbitrary X))
  rw [trace_permRep, LinearMap.trace_id, hC1, Nat.cast_one] at htr
  linear_combination -htr

lemma norm_zeroSumRep_of_two_trans {Γ X : Type*} [Group Γ] [Fintype Γ]
    [MulAction Γ X] [Fintype X] [DecidableEq X]
    (x₀ x₁ : X) (hne : x₀ ≠ x₁)
    (htrans2 : ∀ a b : X, a ≠ b → ∃ g : Γ, g • x₀ = a ∧ g • x₁ = b) :
    (∑ g : Γ, LinearMap.trace ℂ _ (zeroSumRep Γ X g) *
        LinearMap.trace ℂ _ (zeroSumRep Γ X g⁻¹)) = (Fintype.card Γ : ℂ) := by
  have : Nonempty X := ⟨x₀⟩
  have htrans1 : ∀ a : X, ∃ g : Γ, g • x₀ = a := by
    intro a
    by_cases ha : a = x₀
    · exact ⟨1, by simp [ha]⟩
    · rcases htrans2 a x₀ ha with ⟨g, hg, _⟩; exact ⟨g, hg⟩
  have h1 : (∑ g : Γ, ((Finset.univ.filter fun x : X => g • x = x).card : ℝ)) ≤
      (Fintype.card Γ : ℝ) := by
    have := sum_trace_permRep_mul (Γ := Γ) (X := X) (Y := Unit) {(x₀, ())} fun ⟨a, ()⟩ => by
      rcases htrans1 a with ⟨g, hg⟩
      exact ⟨(x₀, ()), by simp, g, by simp [hg]⟩
    simpa using this
  have h2 : (∑ g : Γ, ((Finset.univ.filter fun x : X => g • x = x).card : ℝ) *
        ((Finset.univ.filter fun x : X => g • x = x).card : ℝ)) ≤
      (Fintype.card Γ : ℝ) * 2 := by
    let reps : Finset (X × X) := {(x₀, x₀), (x₀, x₁)}
    have hrc : reps.card ≤ 2 := Finset.card_le_two
    have hle := sum_trace_permRep_mul (Γ := Γ) (X := X) (Y := X) reps fun ⟨a, b⟩ => by
      by_cases hab : a = b
      · subst hab; rcases htrans1 a with ⟨g, hg⟩
        exact ⟨(x₀, x₀), by simp [reps], g, by simp [hg]⟩
      · rcases htrans2 a b hab with ⟨g, hga, hgb⟩
        exact ⟨(x₀, x₁), by simp [reps], g, by simp [hga, hgb]⟩
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    exact_mod_cast hrc
  have h1_ge : (Fintype.card Γ : ℝ) ≤
      ∑ g : Γ, ((Finset.univ.filter fun x : X => g • x = x).card : ℝ) := by
    classical
    norm_cast
    have hswap : (∑ g : Γ, (Finset.univ.filter fun x : X => g • x = x).card) =
        ∑ x : X, (Finset.univ.filter fun g : Γ => g • x = x).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]
    have hfib : Fintype.card Γ = ∑ x : X, (Finset.univ.filter fun g : Γ => g • x₀ = x).card := by
      rw [← Finset.card_biUnion]
      · exact congr_arg Finset.card (by ext g; simp : Finset.univ = _)
      · intro a _ b _ hab; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hab (h1.symm.trans h2)
    rw [hfib]
    refine Finset.sum_le_sum fun x _ => ?_
    rcases htrans1 x with ⟨h, rfl⟩
    refine Finset.card_le_card_of_injOn (fun g => g * h⁻¹) ?_ ?_
    · intro g hg
      have hg' : g • x₀ = h • x₀ := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      rw [mul_smul, inv_smul_smul, hg']
    · intro g₁ _ g₂ _ heq; exact mul_right_cancel heq
  have h1_eq : (∑ g : Γ, ((Finset.univ.filter fun x : X => g • x = x).card : ℝ)) =
      Fintype.card Γ := le_antisymm h1 h1_ge
  let f0 : X → ℂ := fun x => if x = x₀ then 1 else if x = x₁ then -1 else 0
  have hf0 : f0 ∈ zeroSumSub X := by
    change ∑ x : X, f0 x = 0
    have hsub : ({x₀, x₁} : Finset X) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub, Finset.sum_pair hne]
    · simp [f0, hne.symm]
    · intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp [f0, hx.1, hx.2]
  have hf0_ne : (⟨f0, hf0⟩ : zeroSumSub X) ≠ 0 := fun h =>
    (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [f0] using congr_fun (congr_arg Subtype.val h) x₀)
  have : Nontrivial (zeroSumSub X) := ⟨⟨⟨f0, hf0⟩, 0, hf0_ne⟩⟩
  rcases finrank_intertwiners_pos (zeroSumRep Γ X) with ⟨d, hd1, hd_eq⟩
  have hsum_real : (∑ g : Γ, LinearMap.trace ℂ _ (zeroSumRep Γ X g) *
      LinearMap.trace ℂ _ (zeroSumRep Γ X g⁻¹)) =
      (((∑ g : Γ, (((Finset.univ.filter fun x : X => g • x = x).card : ℝ) - 1) *
        (((Finset.univ.filter fun x : X => g • x = x).card : ℝ) - 1)) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [trace_zeroSumRep, trace_zeroSumRep]
    congr 2
    have hinv := trace_permRep_inv (Γ := Γ) (X := X) g
    rw [trace_permRep, trace_permRep] at hinv
    exact hinv
  have hle_real : (∑ g : Γ, (((Finset.univ.filter fun x : X => g • x = x).card : ℝ) - 1) *
      (((Finset.univ.filter fun x : X => g • x = x).card : ℝ) - 1)) ≤ Fintype.card Γ := by
    have hexp : ∀ g : Γ, (((Finset.univ.filter fun x : X => g • x = x).card : ℝ) - 1) *
        (((Finset.univ.filter fun x : X => g • x = x).card : ℝ) - 1) =
        ((Finset.univ.filter fun x : X => g • x = x).card : ℝ) *
          ((Finset.univ.filter fun x : X => g • x = x).card : ℝ) -
        2 * ((Finset.univ.filter fun x : X => g • x = x).card : ℝ) + 1 := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    linarith
  have hd_le : (Fintype.card Γ : ℝ) * (d : ℝ) ≤ Fintype.card Γ := by
    have hceq : (((Fintype.card Γ : ℝ) * (d : ℝ) : ℝ) : ℂ) =
        (((∑ g : Γ, (((Finset.univ.filter fun x : X => g • x = x).card : ℝ) - 1) *
          (((Finset.univ.filter fun x : X => g • x = x).card : ℝ) - 1)) : ℝ) : ℂ) := by
      rw [← hsum_real, hd_eq]; push_cast; rfl
    exact (Complex.ofReal_injective hceq).le.trans hle_real
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.mpr Fintype.card_pos
  have hd1' : (d : ℝ) ≤ 1 := le_of_mul_le_mul_left (by simpa using hd_le) hpos
  have hd_one : d = 1 := le_antisymm (by exact_mod_cast hd1') hd1
  rw [hd_eq, hd_one, Nat.cast_one, mul_one]

abbrev Line (n : ℕ) := {W : Submodule F3 (Fin n → F3) // Module.finrank F3 W = 1}

abbrev Plane3 := {W : Submodule F3 (Fin 3 → F3) // Module.finrank F3 W = 2}

abbrev Flag3 := {p : Line 3 × Plane3 // p.1.1 ≤ p.2.1}

abbrev Sub3_5 := {W : Submodule F3 (Fin 5 → F3) // Module.finrank F3 W = 3}

def glMapSub {n : ℕ} (g : GLn n F3) (W : Submodule F3 (Fin n → F3)) :
    Submodule F3 (Fin n → F3) :=
  W.map (g : SqMat n F3).mulVecLin

lemma glMapSub_inj {n : ℕ} (g : GLn n F3) :
    Function.Injective (g : SqMat n F3).mulVecLin := by
  intro x y hxy
  have h1 := congr_arg ((g⁻¹ : GLn n F3) : SqMat n F3).mulVec hxy
  change ((g⁻¹ : GLn n F3) : SqMat n F3).mulVec
      ((g : SqMat n F3).mulVec x) =
    ((g⁻¹ : GLn n F3) : SqMat n F3).mulVec
      ((g : SqMat n F3).mulVec y) at h1
  have hiv : ((g⁻¹ : GLn n F3) : SqMat n F3) *
      (g : SqMat n F3) = 1 := g.inv_val
  rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hiv, Matrix.one_mulVec, Matrix.one_mulVec] at h1

lemma glMapSub_finrank {n : ℕ} (g : GLn n F3) (W : Submodule F3 (Fin n → F3)) :
    Module.finrank F3 (glMapSub g W) = Module.finrank F3 W :=
by
  have hr : LinearMap.range ((g : SqMat n F3).mulVecLin.comp W.subtype) = glMapSub g W := by
    ext x; simp [glMapSub]
  rw [← hr]
  exact (LinearEquiv.ofInjective _ (fun _ _ h => Subtype.ext (glMapSub_inj g h))).finrank_eq.symm

lemma glMapSub_one {n : ℕ} (W : Submodule F3 (Fin n → F3)) : glMapSub 1 W = W := by
  ext x; simp [glMapSub]

lemma glMapSub_mul {n : ℕ} (g h : GLn n F3) (W : Submodule F3 (Fin n → F3)) :
    glMapSub (g * h) W = glMapSub g (glMapSub h W) := by
  ext x
  simp only [glMapSub, Submodule.mem_map, Matrix.mulVecLin_apply, Units.val_mul]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨_, ⟨y, hy, rfl⟩, Matrix.mulVec_mulVec y _ _⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, (Matrix.mulVec_mulVec y _ _).symm⟩

instance instMulActionLine (n : ℕ) : MulAction (GLn n F3) (Line n) where
  smul g L := ⟨glMapSub g L.1, (glMapSub_finrank g L.1).trans L.2⟩
  one_smul L := Subtype.ext (glMapSub_one L.1)
  mul_smul g h L := Subtype.ext (glMapSub_mul g h L.1)

instance instMulActionPlane3 : MulAction (GLn 3 F3) Plane3 where
  smul g P := ⟨glMapSub g P.1, (glMapSub_finrank g P.1).trans P.2⟩
  one_smul P := Subtype.ext (glMapSub_one P.1)
  mul_smul g h P := Subtype.ext (glMapSub_mul g h P.1)

instance instMulActionFlag3 : MulAction (GLn 3 F3) Flag3 where
  smul g F := ⟨(g • F.1.1, g • F.1.2), Submodule.map_mono F.2⟩
  one_smul F := Subtype.ext (Prod.ext (one_smul _ F.1.1) (one_smul _ F.1.2))
  mul_smul g h F := Subtype.ext (Prod.ext (mul_smul g h F.1.1) (mul_smul g h F.1.2))

def linEquivToGL {n : ℕ} (e : (Fin n → F3) ≃ₗ[F3] (Fin n → F3)) : GLn n F3 where
  val := LinearMap.toMatrix' e.toLinearMap
  inv := LinearMap.toMatrix' e.symm.toLinearMap
  val_inv := by
    rw [← LinearMap.toMatrix'_mul]
    have : e.toLinearMap * e.symm.toLinearMap = 1 := by ext x; simp
    rw [this]; exact LinearMap.toMatrix'_one
  inv_val := by
    rw [← LinearMap.toMatrix'_mul]
    have : e.symm.toLinearMap * e.toLinearMap = 1 := by ext x; simp
    rw [this]; exact LinearMap.toMatrix'_one

lemma linEquivToGL_mulVec {n : ℕ} (e : (Fin n → F3) ≃ₗ[F3] (Fin n → F3)) (x : Fin n → F3) :
    (linEquivToGL e : SqMat n F3).mulVec x = e x :=
  LinearMap.toMatrix'_mulVec e.toLinearMap x

lemma gl_map_linIndep_pair {n : ℕ} {u₀ u₁ v₀ v₁ : Fin n → F3}
    (hu : LinearIndependent F3 ![u₀, u₁]) (hv : LinearIndependent F3 ![v₀, v₁]) :
    ∃ g : GLn n F3,
      (g : SqMat n F3).mulVec u₀ = v₀ ∧
      (g : SqMat n F3).mulVec u₁ = v₁ := by
  let S1 := Submodule.span F3 (Set.range ![u₀, u₁])
  let S2 := Submodule.span F3 (Set.range ![v₀, v₁])
  let b1 := Module.Basis.span hu
  let b2 := Module.Basis.span hv
  let e12 : S1 ≃ₗ[F3] S2 := b1.equiv b2 (Equiv.refl _)
  obtain ⟨C1, hC1⟩ := S1.exists_isCompl
  obtain ⟨C2, hC2⟩ := S2.exists_isCompl
  have hfin : Module.finrank F3 C1 = Module.finrank F3 C2 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC1
    have h2 := Submodule.finrank_add_eq_of_isCompl hC2
    have h3 : Module.finrank F3 S1 = Module.finrank F3 S2 := e12.finrank_eq
    omega
  let eC : C1 ≃ₗ[F3] C2 := LinearEquiv.ofFinrankEq C1 C2 hfin
  let e : (Fin n → F3) ≃ₗ[F3] (Fin n → F3) :=
    (Submodule.prodEquivOfIsCompl S1 C1 hC1).symm.trans
      ((e12.prodCongr eC).trans (Submodule.prodEquivOfIsCompl S2 C2 hC2))
  refine ⟨linEquivToGL e, ?_, ?_⟩
  · rw [linEquivToGL_mulVec]
    have hm : u₀ ∈ S1 := Submodule.subset_span ⟨0, rfl⟩
    have hp : Submodule.prodEquivOfIsCompl S1 C1 hC1 (⟨u₀, hm⟩, 0) = u₀ := add_zero u₀
    conv_lhs => rw [← hp]
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_apply, map_zero]
    change ((e12 ⟨u₀, hm⟩ : S2) : Fin n → F3) + 0 = v₀
    rw [add_zero]
    have h0 : (⟨u₀, hm⟩ : S1) = b1 0 := Subtype.ext (by
      change u₀ = ((Module.Basis.span hu (0 : Fin 2) : S1) : Fin n → F3)
      rw [Module.Basis.span_apply]; rfl)
    have h12 : e12 ⟨u₀, hm⟩ = b2 0 := by rw [h0]; simp [e12]
    rw [h12]
    change ((Module.Basis.span hv (0 : Fin 2) : S2) : Fin n → F3) = v₀
    rw [Module.Basis.span_apply]; rfl
  · rw [linEquivToGL_mulVec]
    have hm : u₁ ∈ S1 := Submodule.subset_span ⟨1, rfl⟩
    have hp : Submodule.prodEquivOfIsCompl S1 C1 hC1 (⟨u₁, hm⟩, 0) = u₁ := add_zero u₁
    conv_lhs => rw [← hp]
    simp only [e, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_apply, map_zero]
    change ((e12 ⟨u₁, hm⟩ : S2) : Fin n → F3) + 0 = v₁
    rw [add_zero]
    have h1 : (⟨u₁, hm⟩ : S1) = b1 1 := Subtype.ext (by
      change u₁ = ((Module.Basis.span hu (1 : Fin 2) : S1) : Fin n → F3)
      rw [Module.Basis.span_apply]; rfl)
    have h12 : e12 ⟨u₁, hm⟩ = b2 1 := by rw [h1]; simp [e12]
    rw [h12]
    change ((Module.Basis.span hv (1 : Fin 2) : S2) : Fin n → F3) = v₁
    rw [Module.Basis.span_apply]; rfl

lemma line_eq_span {n : ℕ} (L : Line n) : ∃ v : Fin n → F3, v ≠ 0 ∧ L.1 = Submodule.span F3 {v} := by
  have : Nontrivial L.1 := Module.nontrivial_of_finrank_eq_succ L.2
  obtain ⟨⟨v, hvL⟩, hv0⟩ := exists_ne (0 : L.1)
  have hvnz : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  refine ⟨v, hvnz, (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
  · rw [Submodule.span_singleton_le_iff_mem]; exact hvL
  · rw [finrank_span_singleton hvnz, L.2]

lemma line_two_trans {n : ℕ} (L₀ L₁ A B : Line n) (h01 : L₀ ≠ L₁) (hAB : A ≠ B) :
    ∃ g : GLn n F3, g • L₀ = A ∧ g • L₁ = B := by
  have hpair : ∀ X Y : Line n, X ≠ Y → ∃ x y : Fin n → F3,
      X.1 = Submodule.span F3 {x} ∧ Y.1 = Submodule.span F3 {y} ∧
      LinearIndependent F3 ![x, y] := by
    intro X Y hXY
    rcases line_eq_span X with ⟨x, hx, hxX⟩
    rcases line_eq_span Y with ⟨y, hy, hyY⟩
    refine ⟨x, y, hxX, hyY, (LinearIndependent.pair_iff' hx).mpr fun c hc => ?_⟩
    have hc0 : c ≠ 0 := fun h => hy (by rw [← hc, h, zero_smul])
    apply hXY; apply Subtype.ext
    rw [hxX, hyY, ← hc]
    exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc0) x).symm
  rcases hpair L₀ L₁ h01 with ⟨u₀, u₁, hu₀, hu₁, hu⟩
  rcases hpair A B hAB with ⟨v₀, v₁, hv₀, hv₁, hv⟩
  rcases gl_map_linIndep_pair hu hv with ⟨g, hg₀, hg₁⟩
  refine ⟨g, Subtype.ext ?_, Subtype.ext ?_⟩
  · change (L₀.1).map _ = A.1; rw [hu₀, hv₀, Submodule.map_span, Set.image_singleton]; exact congr_arg _ (by simp [hg₀])
  · change (L₁.1).map _ = B.1; rw [hu₁, hv₁, Submodule.map_span, Set.image_singleton]; exact congr_arg _ (by simp [hg₁])

lemma plane3_two_trans (P₀ P₁ A B : Plane3) (h01 : P₀ ≠ P₁) (hAB : A ≠ B) :
    ∃ g : GLn 3 F3, g • P₀ = A ∧ g • P₁ = B := by
  have hbasis : ∀ X Y : Plane3, X ≠ Y → ∃ v₀ v₁ v₂ : Fin 3 → F3,
      LinearIndependent F3 ![v₀, v₁, v₂] ∧
      X.1 = Submodule.span F3 {v₀, v₁} ∧ Y.1 = Submodule.span F3 {v₀, v₂} := by
    intro X Y hXY
    have hsup : Module.finrank F3 ↥(X.1 ⊔ Y.1) = 3 := by
      have hle : Module.finrank F3 ↥(X.1 ⊔ Y.1) ≤ 3 :=
        (Submodule.finrank_le _).trans (by simp)
      have hgt : 2 < Module.finrank F3 ↥(X.1 ⊔ Y.1) := by
        by_contra hnot
        have heqX : X.1 = X.1 ⊔ Y.1 :=
          Submodule.eq_of_le_of_finrank_eq le_sup_left (by have := Submodule.finrank_mono (le_sup_left : X.1 ≤ X.1 ⊔ Y.1); rw [X.2] at *; omega)
        have heqY : Y.1 = X.1 ⊔ Y.1 :=
          Submodule.eq_of_le_of_finrank_eq le_sup_right (by have := Submodule.finrank_mono (le_sup_right : Y.1 ≤ X.1 ⊔ Y.1); rw [Y.2] at *; omega)
        exact hXY (Subtype.ext (heqX.trans heqY.symm))
      omega
    have hinf1 : Module.finrank F3 ↥(X.1 ⊓ Y.1) = 1 := by
      have := Submodule.finrank_sup_add_finrank_inf_eq X.1 Y.1
      rw [hsup, X.2, Y.2] at this; omega
    rcases line_eq_span ⟨X.1 ⊓ Y.1, hinf1⟩ with ⟨v₀, hv₀, hspan0⟩
    have hv₀X : v₀ ∈ X.1 := (hspan0 ▸ Submodule.subset_span (Set.mem_singleton v₀)).1
    have hv₀Y : v₀ ∈ Y.1 := (hspan0 ▸ Submodule.subset_span (Set.mem_singleton v₀)).2
    have hexX : ∃ v₁ ∈ X.1, v₁ ∉ X.1 ⊓ Y.1 := by
      by_contra hall; push Not at hall
      have := Submodule.finrank_mono (show X.1 ≤ X.1 ⊓ Y.1 from hall)
      rw [X.2, hinf1] at this; omega
    have hexY : ∃ v₂ ∈ Y.1, v₂ ∉ X.1 ⊓ Y.1 := by
      by_contra hall; push Not at hall
      have := Submodule.finrank_mono (show Y.1 ≤ X.1 ⊓ Y.1 from hall)
      rw [Y.2, hinf1] at this; omega
    rcases hexX with ⟨v₁, hv₁X, hv₁not⟩
    rcases hexY with ⟨v₂, hv₂Y, hv₂not⟩
    have hli01 : LinearIndependent F3 ![v₀, v₁] :=
      (LinearIndependent.pair_iff' hv₀).mpr fun c hc =>
        hv₁not (hc ▸ (X.1 ⊓ Y.1).smul_mem c ⟨hv₀X, hv₀Y⟩)
    have hli02 : LinearIndependent F3 ![v₀, v₂] :=
      (LinearIndependent.pair_iff' hv₀).mpr fun c hc =>
        hv₂not (hc ▸ (X.1 ⊓ Y.1).smul_mem c ⟨hv₀X, hv₀Y⟩)
    have hXeq : X.1 = Submodule.span F3 {v₀, v₁} := by
      refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · rw [Submodule.span_le]; rintro x (rfl | rfl); exacts [hv₀X, hv₁X]
      · have hr : ({v₀, v₁} : Set (Fin 3 → F3)) = Set.range ![v₀, v₁] := by
          ext z; simp [or_comm]
        rw [hr, finrank_span_eq_card hli01, Fintype.card_fin, X.2]
    have hYeq : Y.1 = Submodule.span F3 {v₀, v₂} := by
      refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
      · rw [Submodule.span_le]; rintro x (rfl | rfl); exacts [hv₀Y, hv₂Y]
      · have hr : ({v₀, v₂} : Set (Fin 3 → F3)) = Set.range ![v₀, v₂] := by
          ext z; simp [or_comm]
        rw [hr, finrank_span_eq_card hli02, Fintype.card_fin, Y.2]
    have hli3 : LinearIndependent F3 ![v₀, v₁, v₂] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hc
      have hc2 : c 2 = 0 := by
        by_contra hne
        have hv2X : v₂ ∈ X.1 := by
          have : c 2 • v₂ = -(c 0 • v₀ + c 1 • v₁) := eq_neg_of_add_eq_zero_right hc
          have : v₂ = (c 2)⁻¹ • (-(c 0 • v₀ + c 1 • v₁)) := by
            rw [← this, inv_smul_smul₀ hne]
          rw [this]; exact X.1.smul_mem _ (X.1.neg_mem (X.1.add_mem (X.1.smul_mem _ hv₀X) (X.1.smul_mem _ hv₁X)))
        exact hv₂not ⟨hv2X, hv₂Y⟩
      simp only [hc2, zero_smul, add_zero] at hc
      have h01' := Fintype.linearIndependent_iff.mp hli01 ![c 0, c 1]
        (by simpa [Fin.sum_univ_two] using hc)
      intro i; fin_cases i
      · exact h01' 0
      · exact h01' 1
      · exact hc2
    exact ⟨v₀, v₁, v₂, hli3, hXeq, hYeq⟩
  rcases hbasis P₀ P₁ h01 with ⟨u₀, u₁, u₂, hu, hP₀, hP₁⟩
  rcases hbasis A B hAB with ⟨v₀, v₁, v₂, hv, hA, hB⟩
  let bu := Module.Basis.mk hu
    (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hu).trans (by simp))).ge
  let bv := Module.Basis.mk hv
    (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hv).trans (by simp))).ge
  let e : (Fin 3 → F3) ≃ₗ[F3] (Fin 3 → F3) := bu.equiv bv (Equiv.refl _)
  have he0 : (linEquivToGL e : SqMat 3 F3).mulVec u₀ = v₀ := by
    rw [linEquivToGL_mulVec]
    have hbu : bu 0 = u₀ := by simp [bu]
    have hbv : bv 0 = v₀ := by simp [bv]
    rw [← hbu, ← hbv]; simp [e]
  have he1 : (linEquivToGL e : SqMat 3 F3).mulVec u₁ = v₁ := by
    rw [linEquivToGL_mulVec]
    have hbu : bu 1 = u₁ := by simp [bu]
    have hbv : bv 1 = v₁ := by simp [bv]
    rw [← hbu, ← hbv]; simp [e]
  have he2 : (linEquivToGL e : SqMat 3 F3).mulVec u₂ = v₂ := by
    rw [linEquivToGL_mulVec]
    have hbu : bu 2 = u₂ := by simp [bu]
    have hbv : bv 2 = v₂ := by simp [bv]
    rw [← hbu, ← hbv]; simp [e]
  refine ⟨linEquivToGL e, Subtype.ext ?_, Subtype.ext ?_⟩
  · change P₀.1.map _ = A.1
    rw [hP₀, hA, Submodule.map_span]
    congr 1; ext z; simp [he0, he1, eq_comm]
  · change P₁.1.map _ = B.1
    rw [hP₁, hB, Submodule.map_span]
    congr 1; ext z; simp [he0, he2, eq_comm]

lemma card_lines_le {n : ℕ} (W : Submodule F3 (Fin n → F3)) :
    open scoped Classical in
    2 * (Finset.univ.filter fun L : Line n => L.1 ≤ W).card + 1 =
      3 ^ Module.finrank F3 W := by
  classical
  let S := Finset.univ.filter fun L : Line n => L.1 ≤ W
  let fib : Line n → Finset W := fun L =>
    Finset.univ.filter fun w : W => w ≠ 0 ∧ Submodule.span F3 {w.1} = L.1
  have hfib2 : ∀ L ∈ S, (fib L).card = 2 := by
    intro L hL
    have hLW : L.1 ≤ W := (Finset.mem_filter.mp hL).2
    rcases line_eq_span L with ⟨v, hv, hvL⟩
    have hvW : v ∈ W := hLW (hvL ▸ Submodule.subset_span (Set.mem_singleton v))
    let w1 : W := ⟨v, hvW⟩
    let w2 : W := ⟨(2 : F3) • v, W.smul_mem 2 hvW⟩
    have hne : w1 ≠ w2 := by
      intro h
      have h1 : v = (2 : F3) • v := congr_arg Subtype.val h
      have h2 : ((1 : F3) - 2) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
      have h12 : (1 : F3) - 2 ≠ 0 := by decide
      exact hv ((smul_eq_zero.mp h2).resolve_left h12)
    have heq : fib L = {w1, w2} := by
      ext w
      simp only [fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hw0, hsp⟩
        have hwL : w.1 ∈ Submodule.span F3 {v} := by
          rw [← hvL, ← hsp]; exact Submodule.subset_span (Set.mem_singleton w.1)
        rcases Submodule.mem_span_singleton.mp hwL with ⟨c, hc⟩
        fin_cases c
        · exact False.elim (hw0 (Subtype.ext (by change w.1 = 0; rw [← hc]; exact zero_smul F3 v)))
        · left; exact Subtype.ext (by change w.1 = v; rw [← hc]; exact one_smul F3 v)
        · right; exact Subtype.ext (by change w.1 = (2 : F3) • v; exact hc.symm)
      · rintro (rfl | rfl)
        · exact ⟨fun h => hv (congr_arg Subtype.val h), hvL.symm⟩
        · refine ⟨fun h => hv ((smul_eq_zero.mp (congr_arg Subtype.val h)).resolve_left (by decide)), ?_⟩
          rw [hvL]; exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (2 : F3) (by decide)) v
    rw [heq, Finset.card_pair hne]
  have hdisj : (S : Set (Line n)).PairwiseDisjoint fib := fun L₁ _ L₂ _ hne =>
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (Subtype.ext (h1.2.symm.trans h2.2))
  have hunion : S.biUnion fib = Finset.univ.erase (0 : W) := by
    ext w
    simp only [Finset.mem_biUnion, fib, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, ne_eq, S]
    simp only [and_true]
    constructor
    · rintro ⟨_, _, hw0, _⟩; exact hw0
    · intro hw0
      have hwnz : w.1 ≠ 0 := fun h => hw0 (Subtype.ext h)
      let Lw : Line n := ⟨Submodule.span F3 {w.1}, finrank_span_singleton hwnz⟩
      exact ⟨Lw, (Submodule.span_singleton_le_iff_mem w.1 W).mpr w.2, hw0, rfl⟩
  have hcard_bi : (S.biUnion fib).card = 2 * S.card := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hfib2, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hcard_W : Fintype.card W = 3 ^ Module.finrank F3 W := by
    rw [Module.card_eq_pow_finrank (K := F3), ZMod.card]
  rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ] at hcard_bi
  have hpos : 1 ≤ Fintype.card W := Fintype.card_pos
  have hSc : S.card = (Finset.univ.filter fun L : Line n => L.1 ≤ W).card := rfl
  rw [hcard_W] at hcard_bi hpos; omega

lemma unip_fixes_line_iff {n : ℕ} {u : GLn n F3}
    (hunip : ∃ m : ℕ, ((u : SqMat n F3) - 1) ^ m = 0) (L : Line n) :
    u • L = L ↔ L.1 ≤ LinearMap.ker ((u : SqMat n F3) - 1).mulVecLin := by
  rcases hunip with ⟨m, hm⟩
  rcases line_eq_span L with ⟨v, hv, hvL⟩
  constructor
  · intro hfix
    have hmv : (u : SqMat n F3).mulVec v ∈ L.1 := by
      have : L.1 = glMapSub u L.1 := congr_arg Subtype.val hfix.symm
      rw [this]; exact ⟨v, hvL ▸ Submodule.subset_span (Set.mem_singleton v), rfl⟩
    rw [hvL, Submodule.mem_span_singleton] at hmv
    rcases hmv with ⟨c, hc⟩
    have hpow : ∀ k : ℕ, (((u : SqMat n F3) - 1) ^ k).mulVec v =
        (c - 1) ^ k • v := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
          Matrix.sub_mulVec, hc.symm, Matrix.one_mulVec,
          show c • v - v = (c - 1) • v by rw [sub_smul, one_smul], smul_smul, pow_succ]
    have h0 := hpow m
    rw [hm, Matrix.zero_mulVec] at h0
    have hc1 : c = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
      ((smul_eq_zero.mp h0.symm).resolve_right hv))
    rw [hvL, Submodule.span_singleton_le_iff_mem]
    change ((u : SqMat n F3) - 1).mulVec v = 0
    rw [Matrix.sub_mulVec, ← hc, hc1, one_smul, Matrix.one_mulVec, sub_self]
  · intro hker
    have hv0 : ((u : SqMat n F3) - 1).mulVec v = 0 :=
      hker (hvL ▸ Submodule.subset_span (Set.mem_singleton v))
    have huv : (u : SqMat n F3).mulVec v = v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hv0; exact sub_eq_zero.mp hv0
    apply Subtype.ext
    change L.1.map _ = L.1
    rw [hvL, Submodule.map_span, Set.image_singleton]
    simp [huv]

lemma unip3_fixes_plane_iff {u : GLn 3 F3}
    (hunip : ∃ m : ℕ, ((u : SqMat 3 F3) - 1) ^ m = 0) (P : Plane3) :
    u • P = P ↔ LinearMap.range ((u : SqMat 3 F3) - 1).mulVecLin ≤ P.1 := by
  let N := (u : SqMat 3 F3) - 1
  rcases hunip with ⟨m, hm⟩
  constructor
  · intro hfix
    have hinv : ∀ x ∈ P.1, N.mulVec x ∈ P.1 := fun x hx => by
      have hux : (u : SqMat 3 F3).mulVec x ∈ P.1 := by
        have : glMapSub u P.1 = P.1 := congr_arg Subtype.val hfix
        rw [← this]; exact ⟨x, hx, rfl⟩
      have : N.mulVec x = (u : SqMat 3 F3).mulVec x - x := by
        simp [N, Matrix.sub_mulVec]
      rw [this]; exact P.1.sub_mem hux hx
    rintro _ ⟨x, rfl⟩
    let q := P.1.mkQ
    have hq_nilp : ∃ c : F3, ∀ y : Fin 3 → F3, q (N.mulVec y) = c • q y := by
      have hfin1 : Module.finrank F3 ((Fin 3 → F3) ⧸ P.1) = 1 := by
        have := P.1.finrank_quotient_add_finrank
        rw [P.2, Module.finrank_fin_fun] at this; omega
      let bQ := Module.finBasisOfFinrankEq F3 ((Fin 3 → F3) ⧸ P.1) hfin1
      obtain ⟨y₀, hy₀⟩ := Submodule.Quotient.mk_surjective P.1 (bQ 0)
      refine ⟨bQ.repr (q (N.mulVec y₀)) 0, fun y => ?_⟩
      have hy : q y = (bQ.repr (q y) 0) • bQ 0 := by
        simpa using (bQ.sum_repr (q y)).symm
      have hdiff : y - (bQ.repr (q y) 0) • y₀ ∈ P.1 := by
        rw [← Submodule.Quotient.mk_eq_zero]
        have hqy0 : q y₀ = bQ 0 := hy₀
        change q (y - (bQ.repr (q y) 0) • y₀) = 0
        rw [map_sub, map_smul, hqy0, ← hy, sub_self]
      have hNdiff : q (N.mulVec (y - (bQ.repr (q y) 0) • y₀)) = 0 :=
        (Submodule.Quotient.mk_eq_zero P.1).mpr (hinv _ hdiff)
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, map_sub, map_smul, sub_eq_zero] at hNdiff
      rw [hNdiff]
      have h0 : q (N.mulVec y₀) = (bQ.repr (q (N.mulVec y₀)) 0) • bQ 0 := by
        simpa using (bQ.sum_repr (q (N.mulVec y₀))).symm
      conv_lhs => rw [h0, smul_smul, mul_comm, ← smul_smul, ← hy]
    rcases hq_nilp with ⟨c, hc⟩
    have hpow : ∀ k : ℕ, q ((N ^ k).mulVec x) = c ^ k • q x := by
      intro k; induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, hc, ih, smul_smul, pow_succ']
    by_cases hqx : q x = 0
    · have hxP : x ∈ P.1 := (Submodule.Quotient.mk_eq_zero P.1).mp hqx
      exact hinv x hxP
    · have h0 := hpow m
      rw [hm, Matrix.zero_mulVec, map_zero] at h0
      have hc0 : c = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0.symm).resolve_right hqx)
      have hq0 : q (N.mulVec x) = 0 := by rw [hc x, hc0, zero_smul]
      exact (Submodule.Quotient.mk_eq_zero P.1).mp hq0
  · intro hrange
    have hsub : glMapSub u P.1 ≤ P.1 := by
      rintro _ ⟨x, hx, rfl⟩
      have hNx : N.mulVec x ∈ P.1 := hrange ⟨x, rfl⟩
      have : (u : SqMat 3 F3).mulVec x = N.mulVec x + x := by
        simp [N, Matrix.sub_mulVec]
      change (u : SqMat 3 F3).mulVec x ∈ P.1
      rw [this]; exact P.1.add_mem hNx hx
    exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq hsub (glMapSub_finrank u P.1))

lemma st3_char_on_unip {u : GLn 3 F3}
    (hunip : ∃ m : ℕ, ((u : SqMat 3 F3) - 1) ^ m = 0) :
    open scoped Classical in
    (((Finset.univ.filter fun F : Flag3 => u • F = F).card : ℤ) -
      ((Finset.univ.filter fun L : Line 3 => u • L = L).card : ℤ) -
      ((Finset.univ.filter fun P : Plane3 => u • P = P).card : ℤ) + 1) =
    if u = 1 then 27 else 0 := by
  classical
  let N := (u : SqMat 3 F3) - 1
  let orth : Submodule F3 (Fin 3 → F3) → Submodule F3 (Fin 3 → F3) := fun W =>
    { carrier := {y | ∀ x ∈ W, dotProduct x y = 0}
      zero_mem' := fun _ _ => by simp
      add_mem' := fun ha hb x hx => by rw [dotProduct_add, ha x hx, hb x hx, add_zero]
      smul_mem' := fun c y hy x hx => by rw [dotProduct_smul, hy x hx, smul_zero] }
  have horth_fin : ∀ W : Submodule F3 (Fin 3 → F3),
      Module.finrank F3 W + Module.finrank F3 (orth W) = 3 := by
    intro W
    let bW := Module.finBasis F3 W
    let φ : (Fin 3 → F3) →ₗ[F3] (Fin (Module.finrank F3 W) → F3) :=
      { toFun := fun y i => dotProduct (bW i).1 y
        map_add' := fun y₁ y₂ => by ext i; simp [dotProduct_add]
        map_smul' := fun c y => by ext i; simp [dotProduct_smul] }
    have hker : LinearMap.ker φ = orth W := by
      ext y; simp only [LinearMap.mem_ker, orth, Submodule.mem_mk, funext_iff,
        Pi.zero_apply, φ, LinearMap.coe_mk, AddHom.coe_mk]
      refine ⟨fun h x hx => ?_, fun h i => h (bW i).1 (bW i).2⟩
      have hx' : (⟨x, hx⟩ : W) = ∑ i, bW.repr ⟨x, hx⟩ i • bW i := (bW.sum_repr _).symm
      have hxv : x = ∑ i, bW.repr ⟨x, hx⟩ i • (bW i).1 := by
        have := congr_arg Subtype.val hx'
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this
      rw [hxv, sum_dotProduct]; exact Finset.sum_eq_zero fun i _ => by simp [smul_dotProduct, h i]
    have hsurj : Function.Surjective φ := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      by_contra hne
      let R := LinearMap.range φ
      have hlt : Module.finrank F3 R < Module.finrank F3 W := by
        have hle : Module.finrank F3 R ≤ Module.finrank F3 (Fin (Module.finrank F3 W) → F3) :=
          Submodule.finrank_le R
        rw [Module.finrank_fin_fun] at hle hne
        exact lt_of_le_of_ne hle hne
      have hQpos : 0 < Module.finrank F3 ((Fin (Module.finrank F3 W) → F3) ⧸ R) := by
        have h1 := R.finrank_quotient_add_finrank
        rw [Module.finrank_fin_fun] at h1; omega
      have : Nontrivial (Module.Dual F3 ((Fin (Module.finrank F3 W) → F3) ⧸ R)) := by
        have : Nontrivial ((Fin (Module.finrank F3 W) → F3) ⧸ R) :=
          Module.nontrivial_of_finrank_pos hQpos
        exact inferInstance
      obtain ⟨α, hα⟩ := exists_ne (0 : Module.Dual F3 ((Fin (Module.finrank F3 W) → F3) ⧸ R))
      let β := α.comp R.mkQ
      let c : Fin (Module.finrank F3 W) → F3 := fun i => β (Pi.single i 1)
      have hc_ne : c ≠ 0 := by
        intro hc0; apply hα; apply LinearMap.ext; intro q
        obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective R q
        change β z = 0
        have hz : z = ∑ i, z i • Pi.single i 1 := by ext j; simp [Pi.single_apply]
        rw [hz, map_sum]; exact Finset.sum_eq_zero fun i _ => by
          rw [map_smul]; have : c i = 0 := congr_fun hc0 i; simp [c] at this; simp [this]
      have hvan : ∀ y : Fin 3 → F3, dotProduct (∑ i, c i • (bW i).1) y = 0 := by
        intro y
        rw [sum_dotProduct]
        have : (∑ i, dotProduct (c i • (bW i).1) y) = β (φ y) := by
          have hφ : φ y = ∑ i, (φ y i) • Pi.single i 1 := by ext j; simp [Pi.single_apply]
          conv_rhs => rw [hφ, map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [φ, c, smul_dotProduct, mul_comm]
        rw [this]
        have hq0 : R.mkQ (φ y) = 0 := (Submodule.Quotient.mk_eq_zero R).mpr ⟨y, rfl⟩
        simp [β, hq0]
      have hsum0 : (∑ i, c i • (bW i).1) = 0 := by
        ext j; simpa using hvan (Pi.single j 1)
      have hsub0 : (∑ i, c i • bW i) = 0 := Subtype.ext (by simpa using hsum0)
      exact hc_ne (funext (Fintype.linearIndependent_iff.mp bW.linearIndependent c hsub0))
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, hker, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    exact hrn
  have horth_orth : ∀ W : Submodule F3 (Fin 3 → F3), orth (orth W) = W := by
    intro W
    have hle : W ≤ orth (orth W) := fun x hx y hy => by rw [dotProduct_comm]; exact hy x hx
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have h1 := horth_fin W; have h2 := horth_fin (orth W); omega
  have horth_anti : ∀ A B : Submodule F3 (Fin 3 → F3), A ≤ B ↔ orth B ≤ orth A := by
    refine fun A B => ⟨fun h y hy x hx => hy x (h hx), fun h => ?_⟩
    rw [← horth_orth A, ← horth_orth B]; exact fun y hy x hx => hy x (h hx)
  have hcard_planes : ∀ W : Submodule F3 (Fin 3 → F3),
      2 * (Finset.univ.filter fun P : Plane3 => W ≤ P.1).card + 1 =
        3 ^ (3 - Module.finrank F3 W) := by
    intro W
    have hbij : (Finset.univ.filter fun P : Plane3 => W ≤ P.1).card =
        (Finset.univ.filter fun L : Line 3 => L.1 ≤ orth W).card := by
      refine Finset.card_bij (fun P _ => ⟨orth P.1, by have := horth_fin P.1; rw [P.2] at this; omega⟩)
        ?_ ?_ ?_
      · intro P hP
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP ⊢
        exact (horth_anti W P.1).mp hP
      · intro P₁ _ P₂ _ heq
        have h : orth P₁.1 = orth P₂.1 := congr_arg Subtype.val heq
        exact Subtype.ext (by rw [← horth_orth P₁.1, h, horth_orth])
      · intro L hL
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL ⊢
        refine ⟨⟨orth L.1, by have := horth_fin L.1; rw [L.2] at this; omega⟩, ?_, ?_⟩
        · rw [horth_anti, horth_orth]; exact hL
        · exact Subtype.ext (horth_orth L.1)
    rw [hbij, card_lines_le]
    have := horth_fin W; congr 1; omega
  have hL : (Finset.univ.filter fun L : Line 3 => u • L = L).card =
      (Finset.univ.filter fun L : Line 3 => L.1 ≤ LinearMap.ker N.mulVecLin).card := by
    congr 1; ext L; simp [unip_fixes_line_iff hunip, N]
  have hP : (Finset.univ.filter fun P : Plane3 => u • P = P).card =
      (Finset.univ.filter fun P : Plane3 => LinearMap.range N.mulVecLin ≤ P.1).card := by
    congr 1; ext P; simp [unip3_fixes_plane_iff hunip, N]
  have hF : (Finset.univ.filter fun F : Flag3 => u • F = F).card =
      ∑ L ∈ Finset.univ.filter (fun L : Line 3 => L.1 ≤ LinearMap.ker N.mulVecLin),
        (Finset.univ.filter fun P : Plane3 => L.1 ⊔ LinearMap.range N.mulVecLin ≤ P.1).card := by
    have hfeq : ∀ F : Flag3, u • F = F ↔
        F.1.1.1 ≤ LinearMap.ker N.mulVecLin ∧ LinearMap.range N.mulVecLin ≤ F.1.2.1 := fun F => by
      rw [Subtype.ext_iff, Prod.ext_iff]
      change (u • F.1.1 = F.1.1 ∧ u • F.1.2 = F.1.2) ↔ _
      rw [unip_fixes_line_iff hunip, unip3_fixes_plane_iff hunip]
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun F _ => ⟨F.1.1, F.1.2⟩) ?_ ?_ ?_
    · intro F hF'
      have hf := (hfeq F).mp (Finset.mem_filter.mp hF').2
      simp [hf.1, F.2, hf.2]
    · intro F₁ _ F₂ _ h
      rw [Sigma.mk.inj_iff] at h
      exact Subtype.ext (Prod.ext h.1 (eq_of_heq h.2))
    · rintro ⟨L, P⟩ hLP
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, sup_le_iff] at hLP
      exact ⟨⟨(L, P), hLP.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hfeq ⟨(L, P), hLP.2.1⟩).mpr ⟨hLP.1, hLP.2.2⟩⟩, rfl⟩
  rw [hL, hP, hF]
  have hrn := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hker_pos : 1 ≤ Module.finrank F3 (LinearMap.ker N.mulVecLin) := by
    by_contra h0
    have hk0 : Module.finrank F3 (LinearMap.ker N.mulVecLin) = 0 := by omega
    have hinj : Function.Injective N.mulVecLin :=
      LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk0)
    rcases hunip with ⟨m, hm⟩
    have hpow_inj : ∀ k : ℕ, Function.Injective (N ^ k).mulVecLin := by
      intro k; induction k with
      | zero => simpa using Function.injective_id
      | succ k ih =>
        intro x y hxy
        apply ih; apply hinj
        change N.mulVec ((N ^ k).mulVec x) = N.mulVec ((N ^ k).mulVec y)
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_succ']
        exact hxy
    have : (Pi.single 0 1 : Fin 3 → F3) = 0 :=
      hpow_inj m (by change (N ^ m).mulVec _ = (N ^ m).mulVec _; rw [show N = _ from rfl, hm, Matrix.zero_mulVec, Matrix.zero_mulVec])
    exact one_ne_zero (congr_fun this 0)
  have hk_le : Module.finrank F3 (LinearMap.ker N.mulVecLin) ≤ 3 := by omega
  set dk := Module.finrank F3 (LinearMap.ker N.mulVecLin) with hdk_def
  interval_cases dk
  ·
    have hu1 : u ≠ 1 := by
      rintro rfl
      have hN0 : N = 0 := sub_self 1
      have h3 : Module.finrank F3 (LinearMap.ker N.mulVecLin) = 3 := by
        have : LinearMap.ker N.mulVecLin = ⊤ := by ext x; simp [hN0]
        rw [this, finrank_top, Module.finrank_fin_fun]
      omega
    have hcL : (Finset.univ.filter fun L : Line 3 => L.1 ≤ LinearMap.ker N.mulVecLin).card = 1 := by
      have h1 := card_lines_le (LinearMap.ker N.mulVecLin); rw [← hdk_def] at h1; omega
    have hcP : (Finset.univ.filter fun P : Plane3 => LinearMap.range N.mulVecLin ≤ P.1).card = 1 := by
      have h1 := hcard_planes (LinearMap.range N.mulVecLin)
      have hr2 : Module.finrank F3 (LinearMap.range N.mulVecLin) = 2 := by omega
      rw [hr2] at h1; omega
    have hker_le_range : LinearMap.ker N.mulVecLin ≤ LinearMap.range N.mulVecLin := by
      by_contra hnot
      have hinf0 : LinearMap.ker N.mulVecLin ⊓ LinearMap.range N.mulVecLin = ⊥ := by
        by_contra hne
        have hpos : 0 < Module.finrank F3 ↥(LinearMap.ker N.mulVecLin ⊓ LinearMap.range N.mulVecLin) :=
          by by_contra h0; exact hne (Submodule.finrank_eq_zero.mp (by omega))
        have heq := Submodule.eq_of_le_of_finrank_eq
          (inf_le_left : LinearMap.ker N.mulVecLin ⊓ LinearMap.range N.mulVecLin ≤ _) (by
            have := Submodule.finrank_mono (inf_le_left : LinearMap.ker N.mulVecLin ⊓ LinearMap.range N.mulVecLin ≤ _); rw [← hdk_def] at this; omega)
        exact hnot fun x hx => (heq.symm ▸ hx).2
      have hN_inj_R : ∀ y ∈ LinearMap.range N.mulVecLin, N.mulVec y = 0 → y = 0 := fun y hy h0 => by
        have : y ∈ LinearMap.ker N.mulVecLin ⊓ LinearMap.range N.mulVecLin := ⟨h0, hy⟩
        rwa [hinf0, Submodule.mem_bot] at this
      have hR_ne : ∃ y ∈ LinearMap.range N.mulVecLin, y ≠ 0 := by
        have hpos : 0 < Module.finrank F3 (LinearMap.range N.mulVecLin) := by omega
        have : Nontrivial (LinearMap.range N.mulVecLin) := Module.nontrivial_of_finrank_pos hpos
        obtain ⟨⟨y, hy⟩, hne⟩ := exists_ne (0 : LinearMap.range N.mulVecLin)
        exact ⟨y, hy, fun h => hne (Subtype.ext h)⟩
      rcases hR_ne with ⟨y, hy, hynz⟩
      have hpow_nz : ∀ k : ℕ, (N ^ k).mulVec y ≠ 0 := by
        intro k; induction k with
        | zero => simpa using hynz
        | succ k ih =>
          intro h0
          rw [pow_succ', ← Matrix.mulVec_mulVec] at h0
          have hmem : (N ^ k).mulVec y ∈ LinearMap.range N.mulVecLin := by
            cases k with
            | zero => simpa using hy
            | succ k => exact ⟨(N ^ k).mulVec y, by change N.mulVec _ = _; rw [Matrix.mulVec_mulVec, ← pow_succ']⟩
          exact ih (hN_inj_R _ hmem h0)
      rcases hunip with ⟨m, hm⟩
      exact hpow_nz m (by rw [show N = (u : Matrix _ _ _) - 1 from rfl, hm, Matrix.zero_mulVec])
    have hsumF : (∑ L ∈ Finset.univ.filter (fun L : Line 3 => L.1 ≤ LinearMap.ker N.mulVecLin),
        (Finset.univ.filter fun P : Plane3 => L.1 ⊔ LinearMap.range N.mulVecLin ≤ P.1).card) = 1 := by
      have hterm : ∀ L ∈ Finset.univ.filter (fun L : Line 3 => L.1 ≤ LinearMap.ker N.mulVecLin),
          (Finset.univ.filter fun P : Plane3 => L.1 ⊔ LinearMap.range N.mulVecLin ≤ P.1).card = 1 := by
        intro L hL'
        have hLK : L.1 ≤ LinearMap.ker N.mulVecLin := (Finset.mem_filter.mp hL').2
        rw [sup_eq_right.mpr (hLK.trans hker_le_range)]
        exact hcP
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcL]; rfl
    rw [if_neg hu1, hsumF, hcL, hcP]; norm_num
  ·
    have hu1 : u ≠ 1 := by
      rintro rfl
      have hN0 : N = 0 := sub_self 1
      have h3 : Module.finrank F3 (LinearMap.ker N.mulVecLin) = 3 := by
        have : LinearMap.ker N.mulVecLin = ⊤ := by ext x; simp [hN0]
        rw [this, finrank_top, Module.finrank_fin_fun]
      omega
    have hcL : (Finset.univ.filter fun L : Line 3 => L.1 ≤ LinearMap.ker N.mulVecLin).card = 4 := by
      have h1 := card_lines_le (LinearMap.ker N.mulVecLin); rw [← hdk_def] at h1; omega
    have hrange1 : Module.finrank F3 (LinearMap.range N.mulVecLin) = 1 := by omega
    have hcP : (Finset.univ.filter fun P : Plane3 => LinearMap.range N.mulVecLin ≤ P.1).card = 4 := by
      have h1 := hcard_planes (LinearMap.range N.mulVecLin); rw [hrange1] at h1; omega
    let LR : Line 3 := ⟨LinearMap.range N.mulVecLin, hrange1⟩
    have hrange_le_ker : LR.1 ≤ LinearMap.ker N.mulVecLin := by
      by_contra hnot
      have hinf0 : LR.1 ⊓ LinearMap.ker N.mulVecLin = ⊥ := by
        by_contra hne
        have hpos : 0 < Module.finrank F3 ↥(LR.1 ⊓ LinearMap.ker N.mulVecLin) :=
          by by_contra h0; exact hne (Submodule.finrank_eq_zero.mp (by omega))
        have heq := Submodule.eq_of_le_of_finrank_eq
          (inf_le_left : LR.1 ⊓ LinearMap.ker N.mulVecLin ≤ LR.1) (by
            have := Submodule.finrank_mono (inf_le_left : LR.1 ⊓ LinearMap.ker N.mulVecLin ≤ LR.1)
            rw [hrange1] at *; omega)
        exact hnot fun x hx => (heq.symm ▸ hx).2
      rcases line_eq_span LR with ⟨y, hynz, hyLR⟩
      have hyR : y ∈ LR.1 := hyLR ▸ Submodule.subset_span (Set.mem_singleton y)
      have hpow_nz : ∀ k : ℕ, (N ^ k).mulVec y ≠ 0 := by
        intro k; induction k with
        | zero => simpa using hynz
        | succ k ih =>
          intro h0
          rw [pow_succ', ← Matrix.mulVec_mulVec] at h0
          have hmem : (N ^ k).mulVec y ∈ LR.1 := by
            cases k with
            | zero => simpa using hyR
            | succ k => exact ⟨(N ^ k).mulVec y, by change N.mulVec _ = _; rw [Matrix.mulVec_mulVec, ← pow_succ']⟩
          have : (N ^ k).mulVec y ∈ LR.1 ⊓ LinearMap.ker N.mulVecLin := ⟨hmem, h0⟩
          rw [hinf0, Submodule.mem_bot] at this
          exact ih this
      rcases hunip with ⟨m, hm⟩
      exact hpow_nz m (by rw [show N = (u : Matrix _ _ _) - 1 from rfl, hm, Matrix.zero_mulVec])
    let SK := Finset.univ.filter fun L : Line 3 => L.1 ≤ LinearMap.ker N.mulVecLin
    have hLR_mem : LR ∈ SK := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrange_le_ker⟩
    have hsumF : (∑ L ∈ SK,
        (Finset.univ.filter fun P : Plane3 => L.1 ⊔ LR.1 ≤ P.1).card) = 7 := by
      rw [← Finset.add_sum_erase SK _ hLR_mem]
      have hfirst : (Finset.univ.filter fun P : Plane3 => LR.1 ⊔ LR.1 ≤ P.1).card = 4 := by
        rw [sup_idem]; exact hcP
      have hrest : ∀ L ∈ SK.erase LR,
          (Finset.univ.filter fun P : Plane3 => L.1 ⊔ LR.1 ≤ P.1).card = 1 := by
        intro L hL'
        have hne : L ≠ LR := (Finset.mem_erase.mp hL').1
        have hsup2 : Module.finrank F3 ↥(L.1 ⊔ LR.1) = 2 := by
          have hle : Module.finrank F3 ↥(L.1 ⊔ LR.1) ≤ 2 :=
            (Submodule.finrank_mono (sup_le (Finset.mem_filter.mp (Finset.mem_of_mem_erase hL')).2
              hrange_le_ker)).trans (by rw [← hdk_def])
          have hgt : 1 < Module.finrank F3 ↥(L.1 ⊔ LR.1) := by
            by_contra h1
            have hL1 : L.1 = L.1 ⊔ LR.1 := Submodule.eq_of_le_of_finrank_eq le_sup_left
              (by have := Submodule.finrank_mono (le_sup_left : L.1 ≤ L.1 ⊔ LR.1); rw [L.2] at *; omega)
            have hR1 : LR.1 = L.1 ⊔ LR.1 := Submodule.eq_of_le_of_finrank_eq le_sup_right
              (by have := Submodule.finrank_mono (le_sup_right : LR.1 ≤ L.1 ⊔ LR.1); rw [LR.2] at *; omega)
            exact hne (Subtype.ext (hL1.trans hR1.symm))
          omega
        have := hcard_planes (L.1 ⊔ LR.1); rw [hsup2] at this; omega
      rw [hfirst, Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem hLR_mem, hcL]; rfl
    rw [if_neg hu1, show (∑ L ∈ Finset.univ.filter (fun L : Line 3 => L.1 ≤ LinearMap.ker N.mulVecLin), (Finset.univ.filter fun P : Plane3 => L.1 ⊔ LinearMap.range N.mulVecLin ≤ P.1).card) = 7 from hsumF, hcL, hcP]; norm_num
  ·
    have hrange0 : LinearMap.range N.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (by omega)
    have hu1 : u = 1 := by
      have hN0 : N = 0 := Matrix.ext_of_mulVec_single fun j => by
        rw [Matrix.zero_mulVec]
        have : N.mulVecLin (Pi.single j 1) ∈ (⊥ : Submodule F3 (Fin 3 → F3)) :=
          hrange0 ▸ ⟨Pi.single j 1, rfl⟩
        simpa using this
      ext i j
      exact congr_fun (congr_fun (sub_eq_zero.mp hN0) i) j
    have hcL : (Finset.univ.filter fun L : Line 3 => L.1 ≤ LinearMap.ker N.mulVecLin).card = 13 := by
      have h1 := card_lines_le (LinearMap.ker N.mulVecLin); rw [← hdk_def] at h1; omega
    have hcP : (Finset.univ.filter fun P : Plane3 => LinearMap.range N.mulVecLin ≤ P.1).card = 13 := by
      have h1 := hcard_planes (LinearMap.range N.mulVecLin)
      have hr0 : Module.finrank F3 (LinearMap.range N.mulVecLin) = 0 := by omega
      rw [hr0] at h1; omega
    have hsumF : (∑ L ∈ Finset.univ.filter (fun L : Line 3 => L.1 ≤ LinearMap.ker N.mulVecLin),
        (Finset.univ.filter fun P : Plane3 => L.1 ⊔ LinearMap.range N.mulVecLin ≤ P.1).card) = 52 := by
      have hterm : ∀ L ∈ Finset.univ.filter (fun L : Line 3 => L.1 ≤ LinearMap.ker N.mulVecLin),
          (Finset.univ.filter fun P : Plane3 => L.1 ⊔ LinearMap.range N.mulVecLin ≤ P.1).card = 4 := by
        intro L _
        rw [hrange0, sup_bot_eq]
        have := hcard_planes L.1; rw [L.2] at this; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcL]; rfl
    rw [if_pos hu1, hsumF, hcL, hcP]; norm_num

lemma subset_zariskiClosure {n : ℕ} {K : Type*} [CommRing K] (H : Subgroup (GLn n K))
    (S : Set H) : S ⊆ zariskiClosure H S :=
  fun _ hx _ hf => hf _ hx

lemma zariskiClosure_mono {n : ℕ} {K : Type*} [CommRing K] (H : Subgroup (GLn n K))
    {S T : Set H} (hST : S ⊆ zariskiClosure H T) :
    zariskiClosure H S ⊆ zariskiClosure H T :=
  fun _ hx f hf => hx f fun _ hy => hST hy f hf

lemma conj_mem_zariskiClosure {n : ℕ} {K : Type*} [CommRing K] (H : Subgroup (GLn n K))
    {S : Set H} {x : H} (hx : x ∈ zariskiClosure H S) (h : H)
    (hconjS : ∀ y ∈ S, h * y * h⁻¹ ∈ S) :
    h * x * h⁻¹ ∈ zariskiClosure H S := by
  intro f hf
  let P : (Fin n × Fin n) ⊕ Unit → MvPolynomial ((Fin n × Fin n) ⊕ Unit) K
    | Sum.inl (i, j) =>
        ∑ a : Fin n, ∑ b : Fin n,
          MvPolynomial.C ((h.1 : SqMat n K) i a *
            (((h⁻¹).1 : GLn n K) : SqMat n K) b j) *
          MvPolynomial.X (Sum.inl (a, b))
    | Sum.inr () => MvPolynomial.X (Sum.inr ())
  let f' := MvPolynomial.bind₁ P f
  have heval : ∀ z : H, MvPolynomial.eval (glCoords z.1) f' =
      MvPolynomial.eval (glCoords (h * z * h⁻¹).1) f := by
    intro z
    change MvPolynomial.eval (glCoords z.1) (MvPolynomial.eval₂ MvPolynomial.C P f) = _
    rw [MvPolynomial.eval_eval₂]
    have hcomp : (MvPolynomial.eval (glCoords z.1)).comp MvPolynomial.C = RingHom.id K := by
      ext c; simp
    rw [hcomp]
    have hfg : (fun idx => MvPolynomial.eval (glCoords z.1) (P idx)) = glCoords (h * z * h⁻¹).1 := by
      funext idx
      cases idx with
      | inl p =>
        rcases p with ⟨i, j⟩
        simp only [P, glCoords, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
        change _ = (((h.1 : SqMat n K) * (z.1 : SqMat n K) *
          (((h⁻¹).1 : GLn n K) : SqMat n K)) i j)
        simp only [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
        ring
      | inr u =>
        cases u
        simp only [P, MvPolynomial.eval_X, glCoords]
        have hinv : ((h * z * h⁻¹).1⁻¹ : GLn n K) = h.1 * z.1⁻¹ * h.1⁻¹ := by
          change (h.1 * z.1 * h.1⁻¹)⁻¹ = h.1 * z.1⁻¹ * h.1⁻¹; group
        rw [hinv]
        change ((z.1⁻¹ : GLn n K) : SqMat n K).det =
          ((h.1 : SqMat n K) * ((z.1⁻¹ : GLn n K) : SqMat n K) *
            ((h.1⁻¹ : GLn n K) : SqMat n K)).det
        simp only [Matrix.det_mul]
        have hdet1 : (h.1 : SqMat n K).det *
            ((h.1⁻¹ : GLn n K) : SqMat n K).det = 1 := by
          have hv : (h.1 : SqMat n K) * ((h.1⁻¹ : GLn n K) : SqMat n K) = 1 := h.1.val_inv
          rw [← Matrix.det_mul, hv, Matrix.det_one]
        linear_combination -(((z.1⁻¹ : GLn n K) : SqMat n K).det) * hdet1
    rw [hfg]; rfl
  rw [← heval x]
  refine hx f' fun y hy => ?_
  rw [heval y]
  exact hf _ (hconjS y hy)

lemma conjClass_subset_zariskiClosure {n : ℕ} {K : Type*} [CommRing K] (H : Subgroup (GLn n K))
    {u v : H} (hu : u ∈ zariskiClosure H (conjClass v)) :
    conjClass u ⊆ zariskiClosure H (conjClass v) := by
  rintro _ ⟨h, rfl⟩
  refine conj_mem_zariskiClosure H hu h ?_
  rintro _ ⟨g, rfl⟩
  exact ⟨h * g, by group⟩

lemma mem_zariskiClosure_of_curve {n : ℕ} {K : Type*} [Field K] [Infinite K]
    (H : Subgroup (GLn n K)) {S : Set H} (γ : K → H)
    (hmem : ∀ t : K, t ≠ 0 → γ t ∈ S)
    (hpoly : ∀ i j : Fin n, ∃ P : Polynomial K, ∀ t : K,
      ((γ t).1 : SqMat n K) i j = P.eval t)
    (hdet : ∀ t : K, (((γ t).1⁻¹ : GLn n K) : SqMat n K).det = 1) :
    γ 0 ∈ zariskiClosure H S := by
  intro f hf
  choose P hP using hpoly
  let coordP : (Fin n × Fin n) ⊕ Unit → Polynomial K
    | Sum.inl (i, j) => P i j
    | Sum.inr () => 1
  let q : Polynomial K := MvPolynomial.eval₂ Polynomial.C coordP f
  have hq : ∀ t : K, q.eval t = MvPolynomial.eval (glCoords (γ t).1) f := by
    intro t
    have hev : Polynomial.eval t = (Polynomial.evalRingHom t : Polynomial K →+* K) := rfl
    rw [hev]
    simp only [q, MvPolynomial.eval₂_eq', map_sum, map_mul, map_prod, map_pow,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun idx _ => ?_
    cases idx with
    | inl p => simp [coordP, glCoords, hP p.1 p.2 t]
    | inr u => cases u; change (Polynomial.eval t 1) ^ _ = (glCoords (γ t).1 (Sum.inr ())) ^ _; rw [Polynomial.eval_one]; simp only [glCoords, hdet t]
  have hq0 : q = 0 := by
    classical
    by_contra hne
    have hfin : (q.roots.toFinset : Set K).Finite := Finset.finite_toSet _
    have hinf : ({0}ᶜ : Set K).Infinite := Set.Finite.infinite_compl (Set.finite_singleton 0)
    have hsub : ({0}ᶜ : Set K) ⊆ (q.roots.toFinset : Set K) := by
      intro t ht
      have ht0 : t ≠ 0 := by simpa using ht
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot, hq t]
      exact hf _ (hmem t ht0)
    exact hinf (hfin.subset hsub)
  rw [← hq 0, hq0, Polynomial.eval_zero]

def unipOfCubeZero {n : ℕ} {K : Type*} [CommRing K]
    (N : SqMat n K) (hN : N ^ 3 = 0) : GLn n K where
  val := 1 + N
  inv := 1 - N + N ^ 2
  val_inv := by
    have : (1 + N) * (1 - N + N ^ 2) = 1 + N ^ 3 := by noncomm_ring
    rw [this, hN, add_zero]
  inv_val := by
    have : (1 - N + N ^ 2) * (1 + N) = 1 + N ^ 3 := by noncomm_ring
    rw [this, hN, add_zero]

lemma unipOfCubeZero_det_inv {n : ℕ} {K : Type*} [CommRing K]
    (N : SqMat n K) (hN : N ^ 3 = 0)
    (hup : ∀ i j : Fin n, j ≤ i → N i j = 0) :
    (((unipOfCubeZero N hN)⁻¹ : GLn n K) : SqMat n K).det = 1 := by
  have hdet1 : ((unipOfCubeZero N hN : GLn n K) : SqMat n K).det = 1 := by
    change (1 + N).det = 1
    have hbt : Matrix.BlockTriangular (1 + N) id := fun i j hij => by
      have hji : j < i := hij
      rw [Matrix.add_apply, Matrix.one_apply_ne (ne_of_gt hji), hup i j (le_of_lt hji), add_zero]
    rw [Matrix.det_of_isUpperTriangular hbt]
    refine Finset.prod_eq_one fun i _ => ?_
    simp [hup i i le_rfl]
  have hmul : (((unipOfCubeZero N hN)⁻¹ : GLn n K) : SqMat n K).det *
      ((unipOfCubeZero N hN : GLn n K) : SqMat n K).det = 1 := by
    have hiv : (((unipOfCubeZero N hN)⁻¹ : GLn n K) : SqMat n K) * (unipOfCubeZero N hN : SqMat n K) = 1 := (unipOfCubeZero N hN).inv_val
    rw [← Matrix.det_mul, hiv, Matrix.det_one]
  rwa [hdet1, mul_one] at hmul

def N311 (K : Type*) [CommRing K] : SqMat 5 K :=
  Matrix.single 0 1 1 + Matrix.single 1 2 1

def N32 (K : Type*) [CommRing K] : SqMat 5 K :=
  Matrix.single 0 1 1 + Matrix.single 1 2 1 + Matrix.single 3 4 1

lemma single_mul_eq {n : ℕ} {K : Type*} [CommRing K] (i j k l : Fin n) (a b : K) :
    (Matrix.single i j a : SqMat n K) * Matrix.single k l b =
      if j = k then Matrix.single i l (a * b) else 0 := by
  ext r s
  simp only [Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single j]
  · by_cases hjk : j = k
    · subst hjk
      by_cases hri : r = i <;> by_cases hsl : s = l
      · subst hri; subst hsl; simp
      · subst hri; simp [Ne.symm hsl]
      · subst hsl; simp [Ne.symm hri]
      · simp [Ne.symm hri, Ne.symm hsl]
    · simp [hjk, Ne.symm hjk]
  · intro m _ hmj; simp [hmj.symm]
  · simp

lemma N311_cube (K : Type*) [CommRing K] : (N311 K) ^ 3 = 0 := by
  have hsq : (N311 K) ^ 2 = Matrix.single 0 2 1 := by
    simp [sq, N311, add_mul, mul_add]
  rw [pow_succ, hsq]; simp [N311, mul_add]

lemma N32_cube (K : Type*) [CommRing K] : (N32 K) ^ 3 = 0 := by
  have hsq : (N32 K) ^ 2 = Matrix.single 0 2 1 := by
    simp [sq, N32, add_mul, mul_add]
  rw [pow_succ, hsq]; simp [N32, mul_add]

def u311 (K : Type*) [CommRing K] : GLn 5 K := unipOfCubeZero (N311 K) (N311_cube K)

def u32 (K : Type*) [CommRing K] : GLn 5 K := unipOfCubeZero (N32 K) (N32_cube K)

lemma isUnipotent_of_cube_zero {K : Type*} [CommRing K] (N : SqMat 5 K)
    (hN : N ^ 3 = 0) : IsUnipotent (unipOfCubeZero N hN) := by
  change ((1 + N) - 1) ^ 5 = 0
  rw [add_sub_cancel_left, pow_succ, pow_succ, hN, zero_mul, zero_mul]

lemma conj_of_basis_action {n : ℕ} {K : Type*} [Field K]
    (u v : GLn n K) (b : Module.Basis (Fin n) K (Fin n → K))
    (hact : ∀ j : Fin n, ((u : SqMat n K) - 1).mulVec (b j) =
      ∑ i : Fin n, (((v : SqMat n K) - 1) i j) • b i) :
    ∃ g : GLn n K, u = g * v * g⁻¹ := by
  let M : SqMat n K := fun i j => b j i
  let Minv : SqMat n K := fun i j => b.repr (Pi.single j 1) i
  have hM_mul : ∀ k : Fin n, M.mulVec (Pi.single k 1) = b k := fun k => by
    ext i; simp [M, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hMinv_mul : ∀ x : Fin n → K, Minv.mulVec x = b.repr x := fun x => by
    ext i
    have hx : x = ∑ j : Fin n, x j • Pi.single j 1 := by ext k; simp [Pi.single_apply]
    conv_rhs => rw [hx, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, Minv, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul, mul_comm]
  let g : GLn n K :=
    { val := M, inv := Minv,
      val_inv := Matrix.ext_of_mulVec_single fun j => by
        rw [← Matrix.mulVec_mulVec, hMinv_mul, Matrix.one_mulVec]
        ext i; have h := congr_fun (b.sum_repr (Pi.single j 1)) i
        simpa [M, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using h,
      inv_val := Matrix.ext_of_mulVec_single fun j => by
        rw [← Matrix.mulVec_mulVec, hM_mul, hMinv_mul, Module.Basis.repr_self, Matrix.one_mulVec]
        ext i; simp [Finsupp.single_apply, Pi.single_apply, eq_comm] }
  refine ⟨g, ?_⟩
  have hmul : (u : SqMat n K) * (g : SqMat n K) =
      (g : SqMat n K) * (v : SqMat n K) := by
    apply Matrix.ext_of_mulVec_single
    intro j
    simp only [← Matrix.mulVec_mulVec]
    have hgj : ∀ k : Fin n, (g : SqMat n K).mulVec (Pi.single k 1) = b k := hM_mul
    rw [hgj j]
    have hN := hact j
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at hN
    rw [hN]
    have hvj : (v : SqMat n K).mulVec (Pi.single j 1) =
        Pi.single j 1 + ∑ i : Fin n, ((v : SqMat n K) - 1) i j • Pi.single i 1 := by
      ext k
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.one_apply]
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [hkj]
    have hmsum : (g : SqMat n K).mulVec
        (∑ i : Fin n, ((v : SqMat n K) - 1) i j • Pi.single i 1) =
        ∑ i : Fin n, ((v : SqMat n K) - 1) i j • b i := by
      change (g : SqMat n K).mulVecLin _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]; change _ • (g : SqMat n K).mulVec _ = _
      rw [hgj i]
    rw [hvj, Matrix.mulVec_add, hgj j, hmsum, add_comm]
  ext i j
  have : (u : SqMat n K) =
      (g : SqMat n K) * (v : SqMat n K) *
        ((g⁻¹ : GLn n K) : SqMat n K) := by
    have hgv : (g : SqMat n K) * ((g⁻¹ : GLn n K) : SqMat n K) = 1 := g.val_inv
    rw [← hmul, mul_assoc, hgv, mul_one]
  exact congr_fun (congr_fun this i) j

lemma linIndep_nilp_chain {n : ℕ} {K : Type*} [Field K] (N : SqMat n K)
    (v : Fin n → K) (k : ℕ) (hnz : (N ^ k).mulVec v ≠ 0) (hz : (N ^ (k + 1)).mulVec v = 0) :
    LinearIndependent K (fun i : Fin (k + 1) => (N ^ i.1).mulVec v) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra hnot
  push Not at hnot
  classical
  let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i => c i ≠ 0
  have hS : S.Nonempty := by rcases hnot with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ := S.min' hS
  have hi₀ : c i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hmin : ∀ i : Fin (k + 1), i < i₀ → c i = 0 := by
    intro i hi; by_contra hne
    exact not_le.mpr hi (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
  have happ := congr_arg (N ^ (k - i₀.1)).mulVec hc
  rw [Matrix.mulVec_zero, show (N ^ (k - i₀.1)).mulVec (∑ i : Fin (k + 1), c i • (N ^ i.1).mulVec v) =
      ∑ i : Fin (k + 1), c i • (N ^ (k - i₀.1 + i.1)).mulVec v by
    change Matrix.mulVecLin (N ^ (k - i₀.1)) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]; change c i • (N ^ (k - i₀.1)).mulVec ((N ^ i.1).mulVec v) = _
    rw [Matrix.mulVec_mulVec, ← pow_add]] at happ
  rw [Finset.sum_eq_single i₀] at happ
  · have hk : k - i₀.1 + i₀.1 = k := Nat.sub_add_cancel (Nat.le_of_lt_succ i₀.2)
    rw [hk] at happ
    exact hi₀ ((smul_eq_zero.mp happ).resolve_right hnz)
  · intro i _ hii₀
    rcases lt_or_gt_of_ne hii₀ with h | h
    · rw [hmin i h, zero_smul]
    · have hge : k + 1 ≤ k - i₀.1 + i.1 := by have := i₀.2; omega
      have hpow0 : (N ^ (k - i₀.1 + i.1)).mulVec v = 0 := by
        rw [show k - i₀.1 + i.1 = (k - i₀.1 + i.1 - (k + 1)) + (k + 1) by omega,
          pow_add, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
      rw [hpow0, smul_zero]
  · simp

lemma conjClass_u311_subset_closure_u32 {K : Type*} [Field K] [Infinite K] :
    conjClass (⟨u311 K, trivial⟩ : (⊤ : Subgroup (GLn 5 K))) ⊆
      zariskiClosure ⊤ (conjClass (⟨u32 K, trivial⟩ : (⊤ : Subgroup (GLn 5 K)))) := by
  apply conjClass_subset_zariskiClosure
  let Nt : K → SqMat 5 K := fun t =>
    Matrix.single 0 1 1 + Matrix.single 1 2 1 + Matrix.single 3 4 t
  have hcube : ∀ t : K, (Nt t) ^ 3 = 0 := fun t => by
    have hsq : (Nt t) ^ 2 = Matrix.single 0 2 1 := by
      simp [sq, Nt, add_mul, mul_add]
    rw [pow_succ, hsq]; simp [Nt, mul_add]
  let γ : K → (⊤ : Subgroup (GLn 5 K)) := fun t => ⟨unipOfCubeZero (Nt t) (hcube t), trivial⟩
  have hγ0 : γ 0 = ⟨u311 K, trivial⟩ := by
    apply Subtype.ext; ext i j; simp [γ, u311, unipOfCubeZero, Nt, N311]
  rw [← hγ0]
  refine mem_zariskiClosure_of_curve ⊤ γ ?_ ?_ ?_
  · intro t ht
    let d : GLn 5 K :=
      { val := Matrix.diagonal ![1, 1, 1, t, 1]
        inv := Matrix.diagonal ![1, 1, 1, t⁻¹, 1]
        val_inv := by
          rw [Matrix.diagonal_mul_diagonal]
          convert Matrix.diagonal_one using 2; ext k; fin_cases k <;> simp [ht]
        inv_val := by
          rw [Matrix.diagonal_mul_diagonal]
          convert Matrix.diagonal_one using 2; ext k; fin_cases k <;> simp [ht] }
    refine ⟨⟨d, trivial⟩, ?_⟩
    apply Subtype.ext; ext i j
    change (1 + Nt t) i j = ((d : SqMat 5 K) * (1 + N32 K) *
      ((d⁻¹ : GLn 5 K) : SqMat 5 K)) i j
    have hdv : (d : SqMat 5 K) * ((d⁻¹ : GLn 5 K) : SqMat 5 K) = 1 := d.val_inv
    rw [mul_add, mul_one, add_mul, hdv]
    simp only [Matrix.add_apply, Nt, N32]
    congr 1
    have hmul : (d : SqMat 5 K) * N32 K * ((d⁻¹ : GLn 5 K) : SqMat 5 K) =
        Matrix.diagonal ![1, 1, 1, t, 1] * N32 K * Matrix.diagonal ![1, 1, 1, t⁻¹, 1] := rfl
    change (Nt t) i j = ((d : SqMat 5 K) * N32 K * ((d⁻¹ : GLn 5 K) : SqMat 5 K)) i j
    have hmul' : (Matrix.diagonal ![1, 1, 1, t, 1] * N32 K * Matrix.diagonal ![1, 1, 1, t⁻¹, 1]) i j =
        ![1, 1, 1, t, 1] i * N32 K i j * ![1, 1, 1, t⁻¹, 1] j := by
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [hmul, hmul']
    fin_cases i <;> fin_cases j <;> simp [Nt, N32]
  · intro i j
    refine ⟨Polynomial.C ((1 : SqMat 5 K) i j +
        (Matrix.single 0 1 (1 : K) : SqMat 5 K) i j +
        (Matrix.single 1 2 (1 : K) : SqMat 5 K) i j) +
      Polynomial.C ((Matrix.single 3 4 (1 : K) : SqMat 5 K) i j) * Polynomial.X, ?_⟩
    intro t
    simp only [γ, unipOfCubeZero, Nt, Matrix.add_apply, Matrix.single_apply,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    by_cases h : (3 : Fin 5) = i ∧ (4 : Fin 5) = j <;> simp [h, add_assoc]
  · intro t
    refine unipOfCubeZero_det_inv (Nt t) (hcube t) fun i j hji => ?_
    fin_cases i <;> fin_cases j <;> simp [Nt] at hji ⊢

lemma conj_u311_of_sq_ne_zero {K : Type*} [Field K] (w : GLn 5 K)
    (hM5 : ((w : SqMat 5 K) - 1) ^ 5 = 0)
    (hM2 : ((w : SqMat 5 K) - 1) ^ 2 ≠ 0)
    (hrkM : Module.finrank K (LinearMap.range ((w : SqMat 5 K) - 1).mulVecLin) ≤ 2) :
    (⟨w, trivial⟩ : (⊤ : Subgroup (GLn 5 K))) ∈
      conjClass (⟨u311 K, trivial⟩ : (⊤ : Subgroup (GLn 5 K))) := by
  let M : SqMat 5 K := (w : SqMat 5 K) - 1
  have hM5' : M ^ 5 = 0 := hM5; have hM2' : M ^ 2 ≠ 0 := hM2; have hrkM' : Module.finrank K (LinearMap.range M.mulVecLin) ≤ 2 := hrkM
  have hM3 : M ^ 3 = 0 := by
    by_contra hM3ne
    obtain ⟨k, hk3, hk4, hMk_ne, hMk1_z⟩ :
        ∃ k : ℕ, 3 ≤ k ∧ k ≤ 4 ∧ M ^ k ≠ 0 ∧ M ^ (k + 1) = 0 := by
      by_cases hM4 : M ^ 4 = 0
      · exact ⟨3, le_rfl, by omega, hM3ne, hM4⟩
      · exact ⟨4, by omega, le_rfl, hM4, hM5⟩
    obtain ⟨v, hv⟩ : ∃ v : Fin 5 → K, (M ^ k).mulVec v ≠ 0 := by
      by_contra hall; push Not at hall
      exact hMk_ne (Matrix.ext_of_mulVec_single fun j => by rw [Matrix.zero_mulVec]; exact hall (Pi.single j 1))
    have hli := linIndep_nilp_chain M v k hv (by rw [hMk1_z, Matrix.zero_mulVec])
    let f : Fin k → LinearMap.range M.mulVecLin := fun i =>
      ⟨(M ^ (i.1 + 1)).mulVec v, ⟨(M ^ i.1).mulVec v, by
        change M.mulVec ((M ^ i.1).mulVec v) = _; rw [Matrix.mulVec_mulVec, ← pow_succ']⟩⟩
    have hfli : LinearIndependent K f := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hval := congr_arg Subtype.val hc
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, f] at hval
      have hli' := hli.comp (Fin.succ : Fin k → Fin (k + 1)) (Fin.succ_injective k)
      exact Fintype.linearIndependent_iff.mp hli' c hval
    have hcard := hfli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  obtain ⟨v₂, hv₂⟩ : ∃ v₂ : Fin 5 → K, (M ^ 2).mulVec v₂ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hM2 (Matrix.ext_of_mulVec_single fun j => by rw [Matrix.zero_mulVec]; exact hall (Pi.single j 1))
  have hli3 := linIndep_nilp_chain M v₂ 2 hv₂ (by rw [hM3, Matrix.zero_mulVec])
  let v₀ := (M ^ 2).mulVec v₂
  let v₁ := M.mulVec v₂
  have hv₀_ker : v₀ ∈ LinearMap.ker M.mulVecLin := by
    change M.mulVec ((M ^ 2).mulVec v₂) = 0
    rw [Matrix.mulVec_mulVec, ← pow_succ', hM3, Matrix.zero_mulVec]
  have hv₀_ne : (⟨v₀, hv₀_ker⟩ : LinearMap.ker M.mulVecLin) ≠ 0 :=
    fun h => hv₂ (congr_arg Subtype.val h)
  have hrk2 : Module.finrank K (LinearMap.range M.mulVecLin) = 2 := by
    let fr : Fin 2 → LinearMap.range M.mulVecLin :=
      ![⟨v₁, ⟨v₂, rfl⟩⟩, ⟨v₀, ⟨v₁, by simp [v₀, v₁, sq, Matrix.mulVec_mulVec]⟩⟩]
    have hfr : LinearIndependent K fr := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hval := congr_arg Subtype.val hc
      simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
        ZeroMemClass.coe_zero, fr, Matrix.cons_val_zero, Matrix.cons_val_one] at hval
      have hli' := Fintype.linearIndependent_iff.mp hli3 ![0, c 0, c 1] (by
        simp [Fin.sum_univ_three, v₁, v₀, hval])
      intro i; fin_cases i
      · simpa using hli' 1
      · simpa using hli' 2
    have hge : 2 ≤ Module.finrank K (LinearMap.range M.mulVecLin) := by
      simpa using hfr.fintype_card_le_finrank
    omega
  have hker3 : Module.finrank K (LinearMap.ker M.mulVecLin) = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fin_fun] at hrn
    omega
  let L0 : Submodule K (LinearMap.ker M.mulVecLin) := Submodule.span K {⟨v₀, hv₀_ker⟩}
  obtain ⟨C, hC⟩ := L0.exists_isCompl
  have hC2 : Module.finrank K C = 2 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    have h2 : Module.finrank K L0 = 1 := finrank_span_singleton hv₀_ne
    omega
  have : Module.Free K (↥C) := Module.Free.of_divisionRing K (↥C)
  let bC : Module.Basis (Fin 2) K (↥C) := Module.finBasisOfFinrankEq K (↥C) hC2
  let v₃ : Fin 5 → K := ((bC 0 : C) : LinearMap.ker M.mulVecLin).1
  let v₄ : Fin 5 → K := ((bC 1 : C) : LinearMap.ker M.mulVecLin).1
  have hker_li : LinearIndependent K ![v₀, v₃, v₄] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hc
    have hsub : c 0 • (⟨v₀, hv₀_ker⟩ : LinearMap.ker M.mulVecLin) +
        (c 1 • (bC 0 : LinearMap.ker M.mulVecLin) + c 2 • (bC 1 : LinearMap.ker M.mulVecLin)) = 0 :=
      Subtype.ext (by simpa [v₃, v₄, add_assoc] using hc)
    have hmemL : c 0 • (⟨v₀, hv₀_ker⟩ : LinearMap.ker M.mulVecLin) ∈ L0 :=
      Submodule.mem_span_singleton.mpr ⟨c 0, rfl⟩
    have hmemC : c 1 • (bC 0 : LinearMap.ker M.mulVecLin) +
        c 2 • (bC 1 : LinearMap.ker M.mulVecLin) ∈ C :=
      C.add_mem (C.smul_mem _ (bC 0).2) (C.smul_mem _ (bC 1).2)
    have h0L : c 0 • (⟨v₀, hv₀_ker⟩ : LinearMap.ker M.mulVecLin) = 0 := by
      have hmem_inf : c 0 • (⟨v₀, hv₀_ker⟩ : LinearMap.ker M.mulVecLin) ∈ L0 ⊓ C := by
        refine ⟨hmemL, ?_⟩
        have : c 0 • (⟨v₀, hv₀_ker⟩ : LinearMap.ker M.mulVecLin) =
            -(c 1 • (bC 0 : LinearMap.ker M.mulVecLin) +
              c 2 • (bC 1 : LinearMap.ker M.mulVecLin)) := eq_neg_of_add_eq_zero_left hsub
        rw [this]; exact C.neg_mem hmemC
      rwa [hC.inf_eq_bot, Submodule.mem_bot] at hmem_inf
    have hc0 : c 0 = 0 := (smul_eq_zero.mp h0L).resolve_right hv₀_ne
    rw [hc0, zero_smul, zero_add] at hsub
    have hCeq : c 1 • bC 0 + c 2 • bC 1 = 0 := Subtype.ext hsub
    have hc1 : c 1 = 0 := by
      have h := congr_arg (fun w => bC.repr w 0) hCeq
      simpa [Module.Basis.repr_self, Finsupp.single_apply] using h
    have hc2 : c 2 = 0 := by
      have h := congr_arg (fun w => bC.repr w 1) hCeq
      simpa [Module.Basis.repr_self, Finsupp.single_apply] using h
    intro i; fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  let vec : Fin 5 → Fin 5 → K := ![v₀, v₁, v₂, v₃, v₄]
  have hli5 : LinearIndependent K vec := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hMv₃ : M.mulVec v₃ = 0 := ((bC 0 : C) : LinearMap.ker M.mulVecLin).2
    have hMv₄ : M.mulVec v₄ = 0 := ((bC 1 : C) : LinearMap.ker M.mulVecLin).2
    have hMv₀ : M.mulVec v₀ = 0 := hv₀_ker
    have hMv₁ : M.mulVec v₁ = v₀ := by simp [v₀, v₁, sq, Matrix.mulVec_mulVec]
    have hMv₂ : M.mulVec v₂ = v₁ := rfl
    have hexp : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ + c 3 • v₃ + c 4 • v₄ = 0 := by
      simpa [Fin.sum_univ_five, vec, add_assoc] using hc
    have h1 : c 1 • v₀ + c 2 • v₁ = 0 := by
      have := congr_arg M.mulVecLin hexp
      simp only [map_add, map_smul, map_zero, Matrix.mulVecLin_apply,
        hMv₀, hMv₁, hMv₂, hMv₃, hMv₄, smul_zero, add_zero, zero_add] at this
      exact this
    have h2 : c 2 • v₀ = 0 := by
      have := congr_arg M.mulVecLin h1
      simpa [map_add, map_smul, hMv₀, hMv₁] using this
    have hc2 : c 2 = 0 := (smul_eq_zero.mp h2).resolve_right hv₂
    rw [hc2, zero_smul, add_zero] at h1
    have hc1 : c 1 = 0 := (smul_eq_zero.mp h1).resolve_right hv₂
    simp only [hc1, hc2, zero_smul, add_zero] at hexp
    have hk := Fintype.linearIndependent_iff.mp hker_li ![c 0, c 3, c 4]
      (by simpa [Fin.sum_univ_three, add_assoc] using hexp)
    intro i; fin_cases i
    · exact hk 0
    · exact hc1
    · exact hc2
    · exact hk 1
    · exact hk 2
  let bas : Module.Basis (Fin 5) K (Fin 5 → K) :=
    Module.Basis.mk hli5
      (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli5).trans (by simp))).ge
  have hact : ∀ j : Fin 5, M.mulVec (bas j) =
      ∑ i : Fin 5, (((u311 K : SqMat 5 K) - 1) i j) • bas i := by
    have hMv₃ : M.mulVec v₃ = 0 := ((bC 0 : C) : LinearMap.ker M.mulVecLin).2
    have hMv₄ : M.mulVec v₄ = 0 := ((bC 1 : C) : LinearMap.ker M.mulVecLin).2
    have hMv₀ : M.mulVec v₀ = 0 := hv₀_ker
    have hMv₁ : M.mulVec v₁ = v₀ := by simp [v₀, v₁, sq, Matrix.mulVec_mulVec]
    have hN311 : ((u311 K : SqMat 5 K) - 1) = N311 K := add_sub_cancel_left _ _
    intro j
    have hbas : ∀ k : Fin 5, bas k = vec k := Module.Basis.mk_apply hli5 _
    change M.mulVec (bas j) = _
    simp only [hN311, hbas]; rw [Fin.sum_univ_five]
    fin_cases j
    · simp [vec, N311, hMv₀]
    · simp [vec, N311, hMv₁]
    · simp [vec, N311, v₁]
    · simp [vec, N311, hMv₃]
    · simp [vec, N311, hMv₄]
  rcases conj_of_basis_action w (u311 K) bas hact with ⟨g, hg⟩
  exact ⟨⟨g, trivial⟩, Subtype.ext hg⟩

lemma linIndep_five_of_sq_zero {K : Type*} [Field K] (N : SqMat 5 K)
    {v₀ v₁ v₂ v₃ v₄ : Fin 5 → K}
    (hv₁ : N.mulVec v₁ = v₀) (hv₄ : N.mulVec v₄ = v₃)
    (hk0 : N.mulVec v₀ = 0) (hk2 : N.mulVec v₂ = 0) (hk3 : N.mulVec v₃ = 0)
    (h03 : ∀ a b : K, a • v₀ + b • v₃ = 0 → a = 0 ∧ b = 0)
    (hdisj : ∀ a₀ a₃ a₂ : K, (a₀ • v₀ + a₃ • v₃) + a₂ • v₂ = 0 → a₂ = 0) :
    LinearIndependent K ![v₀, v₁, v₂, v₃, v₄] := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  rw [Fin.sum_univ_five] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
  have h1 : c 1 • v₀ + c 4 • v₃ = 0 := by
    have h := congr_arg N.mulVec hc
    simpa only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero,
      hv₁, hv₄, hk0, hk2, hk3, smul_zero, add_zero, zero_add] using h
  rcases h03 (c 1) (c 4) h1 with ⟨hc1, hc4⟩
  rw [hc1, hc4, zero_smul, zero_smul, add_zero, add_zero] at hc
  have hre : (c 0 • v₀ + c 3 • v₃) + c 2 • v₂ = 0 := by rw [← hc]; abel
  have hc2 : c 2 = 0 := hdisj _ _ _ hre
  rw [hc2, zero_smul, add_zero] at hre
  rcases h03 (c 0) (c 3) hre with ⟨hc0, hc3⟩
  intro i; fin_cases i <;> assumption

lemma mem_closure_u311_of_rank_two_sq_zero {K : Type*} [Field K] [Infinite K] (u : GLn 5 K)
    (hN2 : ((u : SqMat 5 K) - 1) ^ 2 = 0)
    (hr_def : 2 = Module.finrank K (LinearMap.range ((u : SqMat 5 K) - 1).mulVecLin)) :
    (⟨u, trivial⟩ : (⊤ : Subgroup (GLn 5 K))) ∈
      zariskiClosure ⊤ (conjClass ⟨u311 K, trivial⟩) := by
  let N : SqMat 5 K := (u : SqMat 5 K) - 1
  have hker3 : Module.finrank K (LinearMap.ker N.mulVecLin) = 3 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
    rw [Module.finrank_fin_fun, ← hr_def] at hrn; omega
  let bR := Module.finBasisOfFinrankEq K (LinearMap.range N.mulVecLin) hr_def.symm
  let v₀ : Fin 5 → K := (bR 0).1
  let v₃ : Fin 5 → K := (bR 1).1
  obtain ⟨v₁, hv₁⟩ : ∃ v₁ : Fin 5 → K, N.mulVec v₁ = v₀ := (bR 0).2
  obtain ⟨v₄, hv₄⟩ : ∃ v₄ : Fin 5 → K, N.mulVec v₄ = v₃ := (bR 1).2
  have hv₀_ker : v₀ ∈ LinearMap.ker N.mulVecLin := by
    change N.mulVec v₀ = 0; rw [← hv₁, Matrix.mulVec_mulVec, ← sq, hN2, Matrix.zero_mulVec]
  have hv₃_ker : v₃ ∈ LinearMap.ker N.mulVecLin := by
    change N.mulVec v₃ = 0; rw [← hv₄, Matrix.mulVec_mulVec, ← sq, hN2, Matrix.zero_mulVec]
  have h03_li : LinearIndependent K ![(⟨v₀, hv₀_ker⟩ : LinearMap.ker N.mulVecLin), ⟨v₃, hv₃_ker⟩] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hval := congr_arg Subtype.val hc
    simp only [Fin.sum_univ_two, Submodule.coe_add, Submodule.coe_smul_of_tower,
      ZeroMemClass.coe_zero, Matrix.cons_val_zero, Matrix.cons_val_one] at hval
    have hR : c 0 • bR 0 + c 1 • bR 1 = 0 := Subtype.ext hval
    intro a; fin_cases a
    · have h := congr_arg (fun w => bR.repr w 0) hR
      simp only [map_add, map_smul, map_zero, Module.Basis.repr_self, Finsupp.coe_add,
        Finsupp.coe_smul, Finsupp.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply] at h
      simpa using h
    · have h := congr_arg (fun w => bR.repr w 1) hR
      simp only [map_add, map_smul, map_zero, Module.Basis.repr_self, Finsupp.coe_add,
        Finsupp.coe_smul, Finsupp.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply] at h
      simpa using h
  let L0 : Submodule K (LinearMap.ker N.mulVecLin) :=
    Submodule.span K (Set.range ![(⟨v₀, hv₀_ker⟩ : LinearMap.ker N.mulVecLin), ⟨v₃, hv₃_ker⟩])
  obtain ⟨C, hC⟩ := L0.exists_isCompl
  have hC1 : Module.finrank K C = 1 := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hC
    have h2 : Module.finrank K L0 = 2 := by simpa using finrank_span_eq_card h03_li
    omega
  have : Module.Free K (↥C) := Module.Free.of_divisionRing K (↥C)
  let bC := Module.finBasisOfFinrankEq K (↥C) hC1
  let v₂ : Fin 5 → K := (bC 0).1.1
  let vec : Fin 5 → Fin 5 → K := ![v₀, v₁, v₂, v₃, v₄]
  have h03_zero : ∀ a b : K, a • v₀ + b • v₃ = 0 → a = 0 ∧ b = 0 := fun a b hab => by
    have hR : a • bR 0 + b • bR 1 = 0 := Subtype.ext hab
    have ha : a = 0 := by
      have h := congr_arg (fun w => bR.repr w 0) hR
      simp only [map_add, map_smul, map_zero, Module.Basis.repr_self, Finsupp.coe_add,
        Finsupp.coe_smul, Finsupp.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply] at h; simpa using h
    have hb : b = 0 := by
      have h := congr_arg (fun w => bR.repr w 1) hR
      simp only [map_add, map_smul, map_zero, Module.Basis.repr_self, Finsupp.coe_add,
        Finsupp.coe_smul, Finsupp.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply] at h; simpa using h
    exact ⟨ha, hb⟩
  have hli5 : LinearIndependent K vec :=
    linIndep_five_of_sq_zero N hv₁ hv₄ hv₀_ker (bC 0).1.2 hv₃_ker h03_zero fun a₀ a₃ a₂ hre => by
    have hsub : (a₀ • (⟨v₀, hv₀_ker⟩ : LinearMap.ker N.mulVecLin) +
        a₃ • ⟨v₃, hv₃_ker⟩) + a₂ • (bC 0).1 = 0 := Subtype.ext hre
    have hLmem : a₀ • (⟨v₀, hv₀_ker⟩ : LinearMap.ker N.mulVecLin) + a₃ • ⟨v₃, hv₃_ker⟩ ∈ L0 :=
      L0.add_mem (L0.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩))
        (L0.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
    have hinf : a₂ • (bC 0).1 ∈ L0 ⊓ C :=
      ⟨(eq_neg_of_add_eq_zero_right hsub).symm ▸ L0.neg_mem hLmem, C.smul_mem _ (bC 0).2⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at hinf
    exact (smul_eq_zero.mp (Subtype.ext hinf : a₂ • bC 0 = 0)).resolve_right (bC.ne_zero 0)
  let bas := Module.Basis.mk hli5
    (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli5).trans (by simp))).ge
  let N221 : SqMat 5 K := Matrix.single 0 1 1 + Matrix.single 3 4 1
  have hN221 : N221 ^ 3 = 0 := by simp [pow_succ, N221, add_mul, mul_add]
  let u221 := unipOfCubeZero N221 hN221
  have hconj : (⟨u, trivial⟩ : (⊤ : Subgroup (GLn 5 K))) ∈ conjClass ⟨u221, trivial⟩ := by
    rcases conj_of_basis_action u u221 bas (fun j => by
      have hk0 : N.mulVec v₀ = 0 := hv₀_ker
      have hk2 : N.mulVec v₂ = 0 := ((bC 0 : C) : LinearMap.ker N.mulVecLin).2
      have hk3 : N.mulVec v₃ = 0 := hv₃_ker
      have huN : ((u221 : GLn 5 K) : SqMat 5 K) - 1 = N221 := add_sub_cancel_left 1 N221
      have hbas : ∀ k : Fin 5, bas k = vec k := Module.Basis.mk_apply hli5 _
      change N.mulVec (bas j) = _
      rw [huN, hbas j]; simp only [hbas]; rw [Fin.sum_univ_five]
      fin_cases j
      · simp [vec, N221, hk0]
      · simp [vec, N221, hv₁]
      · simp [vec, N221, hk2]
      · simp [vec, N221, hk3]
      · simp [vec, N221, hv₄]) with ⟨g, hg⟩
    exact ⟨⟨g, trivial⟩, Subtype.ext hg⟩
  refine conjClass_subset_zariskiClosure ⊤ ?_ hconj
  let Nt : K → SqMat 5 K := fun t =>
    Matrix.single 0 1 1 + Matrix.single 1 4 t + Matrix.single 3 4 1
  have hc : ∀ t : K, (Nt t) ^ 3 = 0 := fun t => by
    have hsq : (Nt t) ^ 2 = Matrix.single 0 4 t := by
      simp [sq, Nt, add_mul, mul_add]
    rw [pow_succ, hsq]; simp [Nt, mul_add]
  let γ : K → (⊤ : Subgroup (GLn 5 K)) := fun t => ⟨unipOfCubeZero (Nt t) (hc t), trivial⟩
  have hγ0 : γ 0 = ⟨u221, trivial⟩ := by
    apply Subtype.ext; ext i j; simp [γ, u221, unipOfCubeZero, Nt, N221]
  rw [← hγ0]
  refine mem_zariskiClosure_of_curve ⊤ γ (fun t ht => ?_) (fun i j => ?_) (fun t => ?_)
  · refine conj_u311_of_sq_ne_zero (unipOfCubeZero (Nt t) (hc t))
      (isUnipotent_of_cube_zero (Nt t) (hc t)) ?_ ?_
    · have hun : ((unipOfCubeZero (Nt t) (hc t) : GLn 5 K) : SqMat 5 K) - 1 = Nt t := add_sub_cancel_left 1 (Nt t); rw [hun]; intro h
      have := congr_fun (congr_fun h 0) 4
      simp [sq, Nt, add_mul, mul_add, ht] at this
    · have hun : ((unipOfCubeZero (Nt t) (hc t) : GLn 5 K) : SqMat 5 K) - 1 = Nt t := add_sub_cancel_left 1 (Nt t); rw [hun]
      let w1 : Fin 5 → K := Pi.single 0 1
      let w2 : Fin 5 → K := t • Pi.single 1 1 + Pi.single 3 1
      have hsub : LinearMap.range (Nt t).mulVecLin ≤ Submodule.span K ({w1, w2} : Set (Fin 5 → K)) := by
        rintro _ ⟨x, rfl⟩
        have hx : (Nt t).mulVec x = x 1 • w1 + x 4 • w2 := by
          ext k; fin_cases k <;>
            simp [Nt, w1, w2, Matrix.mulVec, dotProduct, Matrix.single_apply, mul_comm]
        rw [Matrix.mulVecLin_apply, hx]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      have hset : ({w1, w2} : Set (Fin 5 → K)) = Set.range ![w1, w2] := by ext z; simp [or_comm]
      rw [hset] at hsub
      exact (Submodule.finrank_mono hsub).trans ((finrank_range_le_card _).trans (by simp))
  · refine ⟨Polynomial.C ((1 : SqMat 5 K) i j +
        (Matrix.single 0 1 (1 : K) : SqMat 5 K) i j +
        (Matrix.single 3 4 (1 : K) : SqMat 5 K) i j) +
      Polynomial.C ((Matrix.single 1 4 (1 : K) : SqMat 5 K) i j) * Polynomial.X, ?_⟩
    intro t; simp only [γ, unipOfCubeZero, Nt, Matrix.add_apply, Matrix.single_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; split_ifs <;> ring
  · refine unipOfCubeZero_det_inv (Nt t) (hc t) fun i j hji => ?_
    fin_cases i <;> fin_cases j <;> simp [Nt] at hji ⊢

lemma mem_closure_u311_of_rank_le_two {K : Type*} [Field K] [Infinite K]
    (u : GLn 5 K) (hu : IsUnipotent u)
    (hrk : Module.finrank K (LinearMap.range ((u : SqMat 5 K) - 1).mulVecLin) ≤ 2) :
    (⟨u, trivial⟩ : (⊤ : Subgroup (GLn 5 K))) ∈
      zariskiClosure ⊤ (conjClass (⟨u311 K, trivial⟩ : (⊤ : Subgroup (GLn 5 K)))) := by
  let N : SqMat 5 K := (u : SqMat 5 K) - 1
  have hN5 : N ^ 5 = 0 := hu
  have hrk' : Module.finrank K (LinearMap.range N.mulVecLin) ≤ 2 := hrk
  by_cases hN2 : N ^ 2 ≠ 0
  · exact subset_zariskiClosure ⊤ _ (conj_u311_of_sq_ne_zero u hN5 hN2 hrk)
  · push Not at hN2
    set r := Module.finrank K (LinearMap.range N.mulVecLin) with hr_def
    interval_cases r
    ·
      have hu1 : u = 1 := by
        have hrange0 : LinearMap.range N.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr_def.symm
        have hN0 : N = 0 := Matrix.ext_of_mulVec_single fun j => by
          have h0 : N.mulVec (Pi.single j 1) = 0 :=
            (Submodule.mem_bot K).mp (hrange0 ▸ ⟨Pi.single j 1, rfl⟩)
          simpa only [Matrix.zero_mulVec] using h0
        ext i j
        have : (u : SqMat 5 K) = 1 := sub_eq_zero.mp hN0
        exact congr_fun (congr_fun this i) j
      subst hu1
      let Nt : K → SqMat 5 K := fun t =>
        Matrix.single 0 1 t + Matrix.single 1 2 t
      have hc : ∀ t : K, (Nt t) ^ 3 = 0 := fun t => by
        have hsq : (Nt t) ^ 2 = Matrix.single 0 2 (t ^ 2) := by
          simp [sq, Nt, add_mul, mul_add]
        rw [pow_succ, hsq]; simp [Nt, mul_add]
      let γ : K → (⊤ : Subgroup (GLn 5 K)) := fun t => ⟨unipOfCubeZero (Nt t) (hc t), trivial⟩
      have hγ0 : γ 0 = ⟨1, trivial⟩ := by
        apply Subtype.ext; ext i j; simp [γ, unipOfCubeZero, Nt]
      rw [← hγ0]
      refine mem_zariskiClosure_of_curve ⊤ γ (fun t ht => ?_) (fun i j => ?_) (fun t => ?_)
      · refine conj_u311_of_sq_ne_zero (unipOfCubeZero (Nt t) (hc t))
          (isUnipotent_of_cube_zero (Nt t) (hc t)) ?_ ?_
        · have hun : ((unipOfCubeZero (Nt t) (hc t) : GLn 5 K) : SqMat 5 K) - 1 = Nt t := add_sub_cancel_left 1 (Nt t)
          rw [hun]
          intro h
          have := congr_fun (congr_fun h 0) 2
          simp [sq, Nt, add_mul, mul_add, ht] at this
        · have hun : ((unipOfCubeZero (Nt t) (hc t) : GLn 5 K) : SqMat 5 K) - 1 = Nt t := add_sub_cancel_left 1 (Nt t)
          rw [hun]
          have hsub : LinearMap.range (Nt t).mulVecLin ≤
              Submodule.span K ({Pi.single 0 1, Pi.single 1 1} : Set (Fin 5 → K)) := by
            rintro _ ⟨x, rfl⟩
            have hx : (Nt t).mulVec x = (t * x 1) • Pi.single 0 1 + (t * x 2) • Pi.single 1 1 := by
              ext k; fin_cases k <;> simp [Nt, Matrix.mulVec, dotProduct, Matrix.single_apply]
            rw [Matrix.mulVecLin_apply, hx]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          have hle2 : Module.finrank K
              (Submodule.span K ({Pi.single 0 1, Pi.single 1 1} : Set (Fin 5 → K))) ≤ 2 := by
            classical
            have hset : ({Pi.single 0 1, Pi.single 1 1} : Set (Fin 5 → K)) =
                Set.range ![Pi.single 0 (1 : K), Pi.single 1 (1 : K)] := by
              ext z; simp [or_comm]
            rw [hset]; exact (finrank_range_le_card _).trans (by simp)
          exact (Submodule.finrank_mono hsub).trans hle2
      · refine ⟨Polynomial.C ((1 : SqMat 5 K) i j) +
            Polynomial.C ((Matrix.single 0 1 (1 : K) : SqMat 5 K) i j +
              (Matrix.single 1 2 (1 : K) : SqMat 5 K) i j) * Polynomial.X, ?_⟩
        intro t
        simp only [γ, unipOfCubeZero, Nt, Matrix.add_apply, Matrix.single_apply,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, add_mul]
        by_cases h1 : (0 : Fin 5) = i ∧ (1 : Fin 5) = j <;>
          by_cases h2 : (1 : Fin 5) = i ∧ (2 : Fin 5) = j <;> simp [h1, h2]
      · refine unipOfCubeZero_det_inv (Nt t) (hc t) fun i j hji => ?_
        fin_cases i <;> fin_cases j <;> simp [Nt] at hji ⊢
    ·
      have hker4 : Module.finrank K (LinearMap.ker N.mulVecLin) = 4 := by
        have hrn := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
        rw [Module.finrank_fin_fun, ← hr_def] at hrn; omega
      let bR := Module.finBasisOfFinrankEq K (LinearMap.range N.mulVecLin) hr_def.symm
      let v₀ : Fin 5 → K := (bR 0).1
      have hv₀_ne : v₀ ≠ 0 := fun h => bR.ne_zero 0 (Subtype.ext h)
      obtain ⟨v₁, hv₁⟩ : ∃ v₁ : Fin 5 → K, N.mulVec v₁ = v₀ := (bR 0).2
      have hv₀_ker : v₀ ∈ LinearMap.ker N.mulVecLin := by
        change N.mulVec v₀ = 0; rw [← hv₁, Matrix.mulVec_mulVec, ← sq, hN2, Matrix.zero_mulVec]
      let L0 : Submodule K (LinearMap.ker N.mulVecLin) := Submodule.span K {⟨v₀, hv₀_ker⟩}
      obtain ⟨C, hC⟩ := L0.exists_isCompl
      have hC3 : Module.finrank K C = 3 := by
        have h1 := Submodule.finrank_add_eq_of_isCompl hC
        have h2 : Module.finrank K L0 = 1 :=
          finrank_span_singleton fun h => hv₀_ne (congr_arg Subtype.val h)
        omega
      have : Module.Free K (↥C) := Module.Free.of_divisionRing K (↥C)
      let bC := Module.finBasisOfFinrankEq K (↥C) hC3
      let vec : Fin 5 → Fin 5 → K :=
        ![v₀, v₁, ((bC 0 : C) : LinearMap.ker N.mulVecLin).1,
          ((bC 1 : C) : LinearMap.ker N.mulVecLin).1,
          ((bC 2 : C) : LinearMap.ker N.mulVecLin).1]
      have hli5 : LinearIndependent K vec := by
        rw [Fintype.linearIndependent_iff]; intro c hc
        have hexp : c 0 • v₀ + c 1 • v₁ + c 2 • vec 2 + c 3 • vec 3 + c 4 • vec 4 = 0 := by
          simpa [Fin.sum_univ_five, vec, add_assoc] using hc
        have h1 : c 1 • v₀ = 0 := by
          have := congr_arg N.mulVecLin hexp
          have hk0 : N.mulVec v₀ = 0 := hv₀_ker
          have hk2 : N.mulVec (vec 2) = 0 := ((bC 0 : C) : LinearMap.ker N.mulVecLin).2
          have hk3 : N.mulVec (vec 3) = 0 := ((bC 1 : C) : LinearMap.ker N.mulVecLin).2
          have hk4 : N.mulVec (vec 4) = 0 := ((bC 2 : C) : LinearMap.ker N.mulVecLin).2
          simpa [map_add, map_smul, hv₁, hk0, hk2, hk3, hk4] using this
        have hc1 : c 1 = 0 := (smul_eq_zero.mp h1).resolve_right hv₀_ne
        simp only [hc1, zero_smul, add_zero] at hexp
        have hsub : c 0 • (⟨v₀, hv₀_ker⟩ : LinearMap.ker N.mulVecLin) +
            (c 2 • (bC 0 : LinearMap.ker N.mulVecLin) +
              c 3 • (bC 1 : LinearMap.ker N.mulVecLin) +
              c 4 • (bC 2 : LinearMap.ker N.mulVecLin)) = 0 :=
          Subtype.ext (by simpa [vec, add_assoc] using hexp)
        have hCmem : c 2 • (bC 0 : LinearMap.ker N.mulVecLin) +
            c 3 • (bC 1 : LinearMap.ker N.mulVecLin) +
            c 4 • (bC 2 : LinearMap.ker N.mulVecLin) ∈ C :=
          C.add_mem (C.add_mem (C.smul_mem _ (bC 0).2) (C.smul_mem _ (bC 1).2))
            (C.smul_mem _ (bC 2).2)
        have h0L : c 0 • (⟨v₀, hv₀_ker⟩ : LinearMap.ker N.mulVecLin) = 0 := by
          have hinf : c 0 • (⟨v₀, hv₀_ker⟩ : LinearMap.ker N.mulVecLin) ∈ L0 ⊓ C :=
            ⟨Submodule.mem_span_singleton.mpr ⟨c 0, rfl⟩,
             (eq_neg_of_add_eq_zero_left hsub).symm ▸ C.neg_mem hCmem⟩
          rwa [hC.inf_eq_bot, Submodule.mem_bot] at hinf
        have hc0 : c 0 = 0 := (smul_eq_zero.mp h0L).resolve_right
          fun h => hv₀_ne (congr_arg Subtype.val h)
        rw [hc0, zero_smul, zero_add] at hsub
        have hCeq : c 2 • bC 0 + c 3 • bC 1 + c 4 • bC 2 = 0 := Subtype.ext (by
          change c 2 • (bC 0 : LinearMap.ker N.mulVecLin) + c 3 • (bC 1 : LinearMap.ker N.mulVecLin) +
            c 4 • (bC 2 : LinearMap.ker N.mulVecLin) = 0
          exact hsub)
        have hrep : ∀ a : Fin 3, bC.repr (c 2 • bC 0 + c 3 • bC 1 + c 4 • bC 2) a =
            (if (0 : Fin 3) = a then c 2 else 0) + (if (1 : Fin 3) = a then c 3 else 0) +
            (if (2 : Fin 3) = a then c 4 else 0) := fun a => by
          simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add, Finsupp.coe_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
        have hrz : ∀ a : Fin 3, bC.repr (c 2 • bC 0 + c 3 • bC 1 + c 4 • bC 2) a = 0 := fun a => by
          rw [hCeq, map_zero, Finsupp.zero_apply]
        have hc2 : c 2 = 0 := by simpa using (hrep 0).symm.trans (hrz 0)
        have hc3 : c 3 = 0 := by simpa using (hrep 1).symm.trans (hrz 1)
        have hc4 : c 4 = 0 := by simpa using (hrep 2).symm.trans (hrz 2)
        intro i; fin_cases i
        · exact hc0
        · exact hc1
        · exact hc2
        · exact hc3
        · exact hc4
      let bas := Module.Basis.mk hli5
        (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli5).trans (by simp))).ge
      let N21 : SqMat 5 K := Matrix.single 0 1 1
      have hN21 : N21 ^ 3 = 0 := by simp [pow_succ, N21]
      let u21 := unipOfCubeZero N21 hN21
      have hconj : (⟨u, trivial⟩ : (⊤ : Subgroup (GLn 5 K))) ∈ conjClass ⟨u21, trivial⟩ := by
        rcases conj_of_basis_action u u21 bas (fun j => by
          have hk0 : N.mulVec v₀ = 0 := hv₀_ker
          have hk2 : N.mulVec (vec 2) = 0 := ((bC 0 : C) : LinearMap.ker N.mulVecLin).2
          have hk3 : N.mulVec (vec 3) = 0 := ((bC 1 : C) : LinearMap.ker N.mulVecLin).2
          have hk4 : N.mulVec (vec 4) = 0 := ((bC 2 : C) : LinearMap.ker N.mulVecLin).2
          have huN : ((u21 : GLn 5 K) : SqMat 5 K) - 1 = N21 := add_sub_cancel_left 1 N21
          have hbas : ∀ k : Fin 5, bas k = vec k := Module.Basis.mk_apply hli5 _
          rw [huN, hbas j]; simp only [hbas]; rw [Fin.sum_univ_five]
          fin_cases j
          · simpa [vec, N21] using hk0
          · simpa [vec, N21] using hv₁
          · simpa [N21] using hk2
          · simpa [N21] using hk3
          · simpa [N21] using hk4) with ⟨g, hg⟩
        exact ⟨⟨g, trivial⟩, Subtype.ext hg⟩
      refine conjClass_subset_zariskiClosure ⊤ ?_ hconj
      let Nt : K → SqMat 5 K := fun t =>
        Matrix.single 0 1 1 + Matrix.single 1 2 t
      have hc : ∀ t : K, (Nt t) ^ 3 = 0 := fun t => by
        have hsq : (Nt t) ^ 2 = Matrix.single 0 2 t := by
          simp [sq, Nt, add_mul, mul_add]
        rw [pow_succ, hsq]; simp [Nt, mul_add]
      let γ : K → (⊤ : Subgroup (GLn 5 K)) := fun t => ⟨unipOfCubeZero (Nt t) (hc t), trivial⟩
      have hγ0 : γ 0 = ⟨u21, trivial⟩ := by
        apply Subtype.ext; ext i j; simp [γ, u21, unipOfCubeZero, Nt, N21]
      rw [← hγ0]
      refine mem_zariskiClosure_of_curve ⊤ γ (fun t ht => ?_) (fun i j => ?_) (fun t => ?_)
      · refine conj_u311_of_sq_ne_zero (unipOfCubeZero (Nt t) (hc t))
          (isUnipotent_of_cube_zero (Nt t) (hc t)) ?_ ?_
        · have hun : ((unipOfCubeZero (Nt t) (hc t) : GLn 5 K) : SqMat 5 K) - 1 = Nt t := add_sub_cancel_left 1 (Nt t); rw [hun]; intro h
          have := congr_fun (congr_fun h 0) 2
          simp [sq, Nt, add_mul, mul_add, ht] at this
        · have hun : ((unipOfCubeZero (Nt t) (hc t) : GLn 5 K) : SqMat 5 K) - 1 = Nt t := add_sub_cancel_left 1 (Nt t); rw [hun]
          have hsub : LinearMap.range (Nt t).mulVecLin ≤
              Submodule.span K ({Pi.single 0 1, Pi.single 1 1} : Set (Fin 5 → K)) := by
            rintro _ ⟨x, rfl⟩
            have hx : (Nt t).mulVec x = x 1 • Pi.single 0 1 + (t * x 2) • Pi.single 1 1 := by
              ext k; fin_cases k <;> simp [Nt, Matrix.mulVec, dotProduct, Matrix.single_apply]
            rw [Matrix.mulVecLin_apply, hx]
            exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          have hset : ({Pi.single 0 1, Pi.single 1 1} : Set (Fin 5 → K)) =
              Set.range ![Pi.single 0 (1 : K), Pi.single 1 (1 : K)] := by ext z; simp [or_comm]
          rw [hset] at hsub
          exact (Submodule.finrank_mono hsub).trans ((finrank_range_le_card _).trans (by simp))
      · refine ⟨Polynomial.C ((1 : SqMat 5 K) i j +
            (Matrix.single 0 1 (1 : K) : SqMat 5 K) i j) +
          Polynomial.C ((Matrix.single 1 2 (1 : K) : SqMat 5 K) i j) * Polynomial.X, ?_⟩
        intro t; simp only [γ, unipOfCubeZero, Nt, Matrix.add_apply, Matrix.single_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
        by_cases h : (1 : Fin 5) = i ∧ (2 : Fin 5) = j <;> simp [h, add_assoc]
      · refine unipOfCubeZero_det_inv (Nt t) (hc t) fun i j hji => ?_
        fin_cases i <;> fin_cases j <;> simp [Nt] at hji ⊢
    · exact mem_closure_u311_of_rank_two_sq_zero u hN2 hr_def

lemma mem_closure_u32_of_sigma_cond {K : Type*} [Field K] [Infinite K]
    (u : GLn 5 K) (hu : IsUnipotent u)
    (hrk : Module.finrank K (LinearMap.range ((u : SqMat 5 K) - 1).mulVecLin) ≤ 3)
    (hrk2 : Module.finrank K
      (LinearMap.range (((u : SqMat 5 K) - 1) ^ 2).mulVecLin) ≤ 1)
    (hcube : ((u : SqMat 5 K) - 1) ^ 3 = 0) :
    (⟨u, trivial⟩ : (⊤ : Subgroup (GLn 5 K))) ∈
      zariskiClosure ⊤ (conjClass (⟨u32 K, trivial⟩ : (⊤ : Subgroup (GLn 5 K)))) := by
  let N : SqMat 5 K := (u : SqMat 5 K) - 1
  by_cases hrk_le2 : Module.finrank K (LinearMap.range N.mulVecLin) ≤ 2
  · exact zariskiClosure_mono ⊤ conjClass_u311_subset_closure_u32
      (mem_closure_u311_of_rank_le_two u hu hrk_le2)
  · have hrk' : Module.finrank K (LinearMap.range N.mulVecLin) ≤ 3 := hrk
    have hrk3 : Module.finrank K (LinearMap.range N.mulVecLin) = 3 := by omega
    have hker2 : Module.finrank K (LinearMap.ker N.mulVecLin) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
      rw [Module.finrank_fin_fun] at hrn; omega
    have hN2_ne : N ^ 2 ≠ 0 := by
      intro h0
      have hsub : LinearMap.range N.mulVecLin ≤ LinearMap.ker N.mulVecLin := by
        rintro _ ⟨x, rfl⟩
        change N.mulVec (N.mulVec x) = 0
        rw [Matrix.mulVec_mulVec, ← sq, h0, Matrix.zero_mulVec]
      have := Submodule.finrank_mono hsub
      omega
    obtain ⟨v₂, hv₂⟩ : ∃ v₂ : Fin 5 → K, (N ^ 2).mulVec v₂ ≠ 0 := by
      by_contra hall; push Not at hall
      exact hN2_ne (Matrix.ext_of_mulVec_single fun j => by rw [Matrix.zero_mulVec]; exact hall (Pi.single j 1))
    let v₀ := (N ^ 2).mulVec v₂
    let v₁ := N.mulVec v₂
    have hv₀_ker : v₀ ∈ LinearMap.ker N.mulVecLin := by
      change N.mulVec ((N ^ 2).mulVec v₂) = 0
      rw [Matrix.mulVec_mulVec, ← pow_succ', hcube, Matrix.zero_mulVec]
    let res : LinearMap.range N.mulVecLin →ₗ[K] LinearMap.range (N ^ 2).mulVecLin :=
      { toFun := fun y => ⟨N.mulVec y.1, by
          rcases y.2 with ⟨x, hx⟩
          refine ⟨x, ?_⟩
          change (N ^ 2).mulVec x = N.mulVec y.1
          rw [sq]
          rw [← Matrix.mulVec_mulVec]; exact congr_arg N.mulVec hx⟩
        map_add' := fun a b => Subtype.ext (Matrix.mulVec_add N a.1 b.1)
        map_smul' := fun c a => Subtype.ext (Matrix.mulVec_smul N c a.1) }
    have hker_res : Module.finrank K (LinearMap.ker res) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker res
      have hle : Module.finrank K (LinearMap.range res) ≤ 1 :=
        (Submodule.finrank_le _).trans hrk2
      have hpos : 1 ≤ Module.finrank K (LinearMap.range res) := by
        have hmem : (⟨v₀, ⟨v₂, rfl⟩⟩ : LinearMap.range (N ^ 2).mulVecLin) ∈ LinearMap.range res :=
          ⟨⟨v₁, ⟨v₂, rfl⟩⟩, Subtype.ext (by change N.mulVec (N.mulVec v₂) = (N ^ 2).mulVec v₂; rw [Matrix.mulVec_mulVec, sq])⟩
        have hne : (⟨⟨v₀, ⟨v₂, rfl⟩⟩, hmem⟩ : LinearMap.range res) ≠ 0 :=
          fun h => hv₂ (congr_arg (fun z => z.1.1) h)
        have : Nontrivial (LinearMap.range res) := ⟨⟨_, 0, hne⟩⟩
        exact Nat.succ_le_of_lt (Module.finrank_pos (R := K) (M := LinearMap.range res))
      omega
    have hker_sub_range : LinearMap.ker N.mulVecLin ≤ LinearMap.range N.mulVecLin := by
      have hinf_ge : 2 ≤ Module.finrank K
          ((LinearMap.range N.mulVecLin ⊓ LinearMap.ker N.mulVecLin : Submodule K (Fin 5 → K))) := by
        let emb : LinearMap.ker res →ₗ[K]
            ↥(LinearMap.range N.mulVecLin ⊓ LinearMap.ker N.mulVecLin) :=
          { toFun := fun z => ⟨z.1.1, z.1.2, congr_arg Subtype.val z.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hinj : Function.Injective emb := fun a b h =>
          Subtype.ext (Subtype.ext (by have hv : (emb a).1 = (emb b).1 := congr_arg Subtype.val h; exact hv))
        rw [← hker_res]
        exact LinearMap.finrank_le_finrank_of_injective hinj
      have hinf_le : Module.finrank K
          ↥(LinearMap.range N.mulVecLin ⊓ LinearMap.ker N.mulVecLin) ≤
          Module.finrank K (LinearMap.ker N.mulVecLin) :=
        Submodule.finrank_mono inf_le_right
      have heq : (LinearMap.range N.mulVecLin ⊓ LinearMap.ker N.mulVecLin) =
          LinearMap.ker N.mulVecLin :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
      exact fun x hx => (heq ▸ hx).1
    let L0 : Submodule K (LinearMap.ker N.mulVecLin) := Submodule.span K {⟨v₀, hv₀_ker⟩}
    obtain ⟨C, hC⟩ := L0.exists_isCompl
    have hC1 : Module.finrank K C = 1 := by
      have h1 := Submodule.finrank_add_eq_of_isCompl hC
      have h2 : Module.finrank K L0 = 1 :=
        finrank_span_singleton fun h => hv₂ (congr_arg Subtype.val h)
      omega
    have : Module.Free K (↥C) := Module.Free.of_divisionRing K (↥C)
    let bC := Module.finBasisOfFinrankEq K (↥C) hC1
    let v₃ : Fin 5 → K := ((bC 0 : C) : LinearMap.ker N.mulVecLin).1
    have hv₃_ker : v₃ ∈ LinearMap.ker N.mulVecLin := ((bC 0 : C) : LinearMap.ker N.mulVecLin).2
    obtain ⟨v₄, hv₄⟩ : ∃ v₄ : Fin 5 → K, N.mulVec v₄ = v₃ := hker_sub_range hv₃_ker
    have h03_li : LinearIndependent K ![v₀, v₃] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hsub : c 0 • (⟨v₀, hv₀_ker⟩ : LinearMap.ker N.mulVecLin) +
          c 1 • (bC 0 : LinearMap.ker N.mulVecLin) = 0 :=
        Subtype.ext (by simpa [Fin.sum_univ_two, v₃] using hc)
      have h0L : c 0 • (⟨v₀, hv₀_ker⟩ : LinearMap.ker N.mulVecLin) = 0 := by
        have hinf : c 0 • (⟨v₀, hv₀_ker⟩ : LinearMap.ker N.mulVecLin) ∈ L0 ⊓ C :=
          ⟨Submodule.mem_span_singleton.mpr ⟨c 0, rfl⟩,
           (eq_neg_of_add_eq_zero_left hsub).symm ▸ C.neg_mem (C.smul_mem _ (bC 0).2)⟩
        rwa [hC.inf_eq_bot, Submodule.mem_bot] at hinf
      have hc0 : c 0 = 0 := (smul_eq_zero.mp h0L).resolve_right
        fun h => hv₂ (congr_arg Subtype.val h)
      rw [hc0, zero_smul, zero_add] at hsub
      have hc1 : c 1 = 0 := (smul_eq_zero.mp (Subtype.ext hsub : c 1 • bC 0 = 0)).resolve_right
        (bC.ne_zero 0)
      intro i; fin_cases i
      · exact hc0
      · exact hc1
    let vec : Fin 5 → Fin 5 → K := ![v₀, v₁, v₂, v₃, v₄]
    have hMv₁ : N.mulVec v₁ = v₀ := by simp [v₀, v₁, sq, Matrix.mulVec_mulVec]
    have hli5 : LinearIndependent K vec := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hexp : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ + c 3 • v₃ + c 4 • v₄ = 0 := by
        simpa [Fin.sum_univ_five, vec, add_assoc] using hc
      have hk0 : N.mulVec v₀ = 0 := hv₀_ker
      have hk3 : N.mulVec v₃ = 0 := hv₃_ker
      have h1 : c 1 • v₀ + c 2 • v₁ + c 4 • v₃ = 0 := by
        have := congr_arg N.mulVecLin hexp
        simpa [map_add, map_smul, hMv₁, hv₄, hk0, hk3, v₁, add_assoc] using this
      have h2 : c 2 • v₀ = 0 := by
        have := congr_arg N.mulVecLin h1
        simpa [map_add, map_smul, hMv₁, hk0, hk3] using this
      have hc2 : c 2 = 0 := (smul_eq_zero.mp h2).resolve_right hv₂
      simp only [hc2, zero_smul, add_zero] at h1
      have hc14 := Fintype.linearIndependent_iff.mp h03_li ![c 1, c 4]
        (by simpa [Fin.sum_univ_two] using h1)
      have hc1 : c 1 = 0 := hc14 0
      have hc4 : c 4 = 0 := hc14 1
      simp only [hc1, hc2, hc4, zero_smul, add_zero] at hexp
      have hc03 := Fintype.linearIndependent_iff.mp h03_li ![c 0, c 3]
        (by simpa [Fin.sum_univ_two] using hexp)
      intro i; fin_cases i
      · exact hc03 0
      · exact hc1
      · exact hc2
      · exact hc03 1
      · exact hc4
    let bas := Module.Basis.mk hli5
      (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli5).trans (by simp))).ge
    apply subset_zariskiClosure
    rcases conj_of_basis_action u (u32 K) bas (fun j => by
      have hk0 : N.mulVec v₀ = 0 := hv₀_ker
      have hk3 : N.mulVec v₃ = 0 := hv₃_ker
      have huN : ((u32 K : GLn 5 K) : SqMat 5 K) - 1 = N32 K := add_sub_cancel_left 1 (N32 K)
      have hbas : ∀ k : Fin 5, bas k = vec k := Module.Basis.mk_apply hli5 _
      change N.mulVec (bas j) = _
      simp only [huN, hbas]
      rw [Fin.sum_univ_five]
      fin_cases j
      · simp [vec, N32, hk0]
      · simp [vec, N32, hMv₁]
      · simp [vec, N32, v₁]
      · simp [vec, N32, hk3]
      · simp [vec, N32, hv₄]) with ⟨g, hg⟩
    exact ⟨⟨g, trivial⟩, Subtype.ext hg⟩

def indSub {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (φ : Representation ℂ H W) :
    Submodule ℂ (Γ → W) where
  carrier := {f | ∀ (h : H) (x : Γ), f (h.1 * x) = φ h (f x)}
  zero_mem' := fun _ _ => by simp
  add_mem' := fun {a b} ha hb h x => by simp [ha h x, hb h x]
  smul_mem' := fun c a ha h x => by simp [ha h x]

def indRep {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (φ : Representation ℂ H W) :
    Representation ℂ Γ (indSub H φ) where
  toFun g :=
    { toFun := fun f => ⟨fun x => f.1 (x * g), fun h x => by
        dsimp only; rw [mul_assoc]; exact f.2 h (x * g)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by apply LinearMap.ext; intro f; apply Subtype.ext; funext x; simp
  map_mul' g₁ g₂ := by
    apply LinearMap.ext; intro f; apply Subtype.ext; funext x
    exact congr_arg f.1 (mul_assoc x g₁ g₂).symm

lemma indSub_nontrivial {Γ : Type*} [Group Γ] (H : Subgroup Γ)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [Nontrivial W] (φ : Representation ℂ H W) :
    Nontrivial (indSub H φ) := by
  classical
  obtain ⟨w₀, hw₀⟩ := exists_ne (0 : W)
  let f : Γ → W := fun x => if hx : x ∈ H then φ ⟨x, hx⟩ w₀ else 0
  have hf : f ∈ indSub H φ := fun h x => by
    dsimp only [f]
    by_cases hx : x ∈ H
    · have hhx : h.1 * x ∈ H := H.mul_mem h.2 hx
      rw [dif_pos hhx, dif_pos hx]
      have : (⟨h.1 * x, hhx⟩ : H) = h * ⟨x, hx⟩ := rfl
      rw [this, map_mul, Module.End.mul_apply]
    · have hhx : h.1 * x ∉ H := fun hm => hx (by simpa using H.mul_mem (H.inv_mem h.2) hm)
      rw [dif_neg hhx, dif_neg hx, map_zero]
  refine ⟨⟨⟨f, hf⟩, 0, fun h0 => hw₀ ?_⟩⟩
  have h1 : f 1 = 0 := congr_fun (congr_arg Subtype.val h0) 1
  dsimp only [f] at h1
  rw [dif_pos H.one_mem, show (⟨1, H.one_mem⟩ : H) = 1 from rfl, map_one,
    Module.End.one_apply] at h1
  exact h1

lemma trace_indRep {Γ : Type*} [Group Γ] [Fintype Γ] (H : Subgroup Γ) [Fintype H]
    {W : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (φ : Representation ℂ H W) (g : Γ) :
    open scoped Classical in
    LinearMap.trace ℂ (indSub H φ) (indRep H φ g) =
      (Fintype.card H : ℂ)⁻¹ *
        ∑ x : Γ, if hx : x * g * x⁻¹ ∈ H then
          LinearMap.trace ℂ W (φ ⟨x * g * x⁻¹, hx⟩) else 0 := by
  classical
  have hcard : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let proj : (Γ → W) →ₗ[ℂ] (Γ → W) :=
    { toFun := fun f x => (Fintype.card H : ℂ)⁻¹ • ∑ h : H, φ h⁻¹ (f (h.1 * x))
      map_add' := fun f₁ f₂ => by ext x; simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by ext x; simp [Finset.smul_sum, smul_comm c] }
  have hproj_mem : ∀ f : Γ → W, proj f ∈ indSub H φ := fun f k x => by
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulRight k) _ _ fun h => ?_
    symm
    change φ k (φ (h * k)⁻¹ (f ((h * k : H).1 * x))) = φ h⁻¹ (f (h.1 * (k.1 * x)))
    have hmul : (h * k : H).1 * x = h.1 * (k.1 * x) := mul_assoc h.1 k.1 x
    rw [hmul, mul_inv_rev, map_mul, Module.End.mul_apply]
    change (φ k * φ k⁻¹) _ = _
    rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hproj_id : ∀ f ∈ indSub H φ, proj f = f := fun f hf => by
    funext x
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk]
    have hterm : ∀ h : H, φ h⁻¹ (f (h.1 * x)) = f x := fun h => by
      rw [hf h x]; change (φ h⁻¹ * φ h) (f x) = f x
      rw [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ hcard, one_smul]
  let Rg : (Γ → W) →ₗ[ℂ] (Γ → W) :=
    { toFun := fun f x => f (x * g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcompl : IsCompl (indSub H φ) (LinearMap.ker proj) := by
    refine IsCompl.of_eq ?_ ?_
    · ext f; simp only [Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_bot]
      exact ⟨fun ⟨hf, h0⟩ => (hproj_id f hf).symm.trans h0,
        fun h => by subst h; exact ⟨(indSub H φ).zero_mem, map_zero proj⟩⟩
    · rw [eq_top_iff]; intro f _
      have h1 : proj f ∈ indSub H φ := hproj_mem f
      have h2 : f - proj f ∈ LinearMap.ker proj := by
        rw [LinearMap.mem_ker, map_sub, hproj_id _ h1, sub_self]
      simpa using Submodule.add_mem_sup h1 h2
  let eqv := Submodule.prodEquivOfIsCompl (indSub H φ) (LinearMap.ker proj) hcompl
  have hconj : Rg ∘ₗ proj =
      eqv.toLinearMap ∘ₗ LinearMap.prodMap (indRep H φ g) 0 ∘ₗ eqv.symm.toLinearMap := by
    apply LinearMap.ext; intro f
    obtain ⟨⟨a, b⟩, rfl⟩ := eqv.surjective f
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply,
      LinearMap.prodMap_apply, LinearMap.zero_apply]
    have heqv : eqv (a, b) = a.1 + b.1 := rfl
    have heqv2 : eqv (indRep H φ g a, 0) = (indRep H φ g a).1 := add_zero _
    rw [heqv, heqv2, map_add, hproj_id a.1 a.2, LinearMap.mem_ker.mp b.2, add_zero]; rfl
  have htr1 : LinearMap.trace ℂ _ (Rg ∘ₗ proj) = LinearMap.trace ℂ _ (indRep H φ g) := by
    rw [hconj]
    have hc : LinearMap.trace ℂ _
        (eqv.toLinearMap ∘ₗ LinearMap.prodMap (indRep H φ g) 0 ∘ₗ eqv.symm.toLinearMap) =
        LinearMap.trace ℂ _ (LinearMap.prodMap (indRep H φ g) (0 : LinearMap.ker proj →ₗ[ℂ] LinearMap.ker proj)) := by
      simpa [LinearEquiv.conj_apply, LinearMap.comp_assoc] using
        LinearMap.trace_conj' (LinearMap.prodMap (indRep H φ g) (0 : LinearMap.ker proj →ₗ[ℂ] LinearMap.ker proj)) eqv
    rw [hc, LinearMap.trace_prodMap', map_zero, add_zero]
  rw [← htr1]
  let bW := Module.finBasis ℂ W
  let bPi : Module.Basis (Γ × Fin (Module.finrank ℂ W)) ℂ (Γ → W) :=
    Module.Basis.reindex (Pi.basis fun _ : Γ => bW) (Equiv.sigmaEquivProd Γ _)
  have hbPi_apply : ∀ (x : Γ) (i : Fin (Module.finrank ℂ W)),
      bPi (x, i) = Pi.single x (bW i) := fun x i => by
    simp [bPi, Pi.basis_apply]
  have hbPi_repr : ∀ (f : Γ → W) (x : Γ) (i : Fin (Module.finrank ℂ W)),
      bPi.repr f (x, i) = bW.repr (f x) i := fun f x i => by
    have hf := congr_fun (bPi.sum_repr f) x
    simp only [Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, hbPi_apply] at hf
    rw [Finset.sum_eq_single x] at hf
    · simp only [Pi.single_eq_same] at hf
      have := congr_arg (fun w => bW.repr w i) hf
      simpa [map_sum, Module.Basis.repr_self, Finsupp.single_apply] using this
    · intro y _ hy
      exact Finset.sum_eq_zero fun j _ => by simp [Pi.single_eq_of_ne hy.symm]
    · simp
  rw [LinearMap.trace_eq_matrix_trace ℂ bPi, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hrow : ∀ i : Fin (Module.finrank ℂ W),
      bPi.repr ((Rg ∘ₗ proj) (bPi (x, i))) (x, i) =
        (Fintype.card H : ℂ)⁻¹ *
          if hx : x * g * x⁻¹ ∈ H then bW.repr (φ ⟨x * g * x⁻¹, hx⟩ (bW i)) i else 0 := by
    intro i
    rw [hbPi_repr, hbPi_apply]
    simp only [LinearMap.comp_apply, Rg, proj, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
      map_sum, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.coe_finsetSum,
      Finset.sum_apply]
    congr 1
    by_cases hx : x * g * x⁻¹ ∈ H
    · rw [dif_pos hx]
      let h₀ : H := ⟨x * g * x⁻¹, hx⟩
      rw [Finset.sum_eq_single h₀⁻¹]
      · have heq : (h₀⁻¹ : H).1 * (x * g) = x := by change (x * g * x⁻¹)⁻¹ * (x * g) = x; group
        rw [heq, inv_inv, Pi.single_eq_same]
      · intro h _ hne
        have hne' : h.1 * (x * g) ≠ x := fun heq => hne <| Subtype.ext <| by
          change h.1 = (x * g * x⁻¹)⁻¹
          calc h.1 = (h.1 * (x * g)) * (x * g)⁻¹ := by group
            _ = x * (x * g)⁻¹ := by rw [heq]
            _ = (x * g * x⁻¹)⁻¹ := by group
        rw [Pi.single_eq_of_ne hne', map_zero, map_zero, Finsupp.zero_apply]
      · simp
    · rw [dif_neg hx]
      refine Finset.sum_eq_zero fun h _ => ?_
      have hne' : h.1 * (x * g) ≠ x := fun heq => hx <| by
        have : x * g * x⁻¹ = h.1⁻¹ := by
          calc x * g * x⁻¹ = (h.1⁻¹ * (h.1 * (x * g))) * x⁻¹ := by group
            _ = h.1⁻¹ * x * x⁻¹ := by rw [heq, mul_assoc]
            _ = h.1⁻¹ := by group
        rw [this]; exact H.inv_mem h.2
      rw [Pi.single_eq_of_ne hne', map_zero, map_zero, Finsupp.zero_apply]
  simp_rw [hrow, ← Finset.mul_sum]
  congr 1
  by_cases hx : x * g * x⁻¹ ∈ H
  · simp only [dif_pos hx]
    rw [LinearMap.trace_eq_matrix_trace ℂ bW, Matrix.trace]
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  · simp [dif_neg hx]

noncomputable def extProdRep {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    (π₁ : Representation ℂ Γ₁ V₁) (π₂ : Representation ℂ Γ₂ V₂) :
    Representation ℂ (Γ₁ × Γ₂)
      (Matrix (Fin (Module.finrank ℂ V₁)) (Fin (Module.finrank ℂ V₂)) ℂ) :=
  let b₁ := Module.finBasis ℂ V₁
  let b₂ := Module.finBasis ℂ V₂
  { toFun := fun g =>
      { toFun := fun M =>
          LinearMap.toMatrix b₁ b₁ (π₁ g.1) * M * (LinearMap.toMatrix b₂ b₂ (π₂ g.2)).transpose
        map_add' := fun M₁ M₂ => by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M => by simp }
    map_one' := by
      apply LinearMap.ext; intro M
      change LinearMap.toMatrix b₁ b₁ (π₁ 1) * M * (LinearMap.toMatrix b₂ b₂ (π₂ 1)).transpose = M
      have h1 : LinearMap.toMatrix b₁ b₁ (π₁ 1) = 1 := by
        rw [map_one]; exact LinearMap.toMatrix_one b₁
      have h2 : LinearMap.toMatrix b₂ b₂ (π₂ 1) = 1 := by
        rw [map_one]; exact LinearMap.toMatrix_one b₂
      rw [h1, h2, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    map_mul' := fun g h => by
      apply LinearMap.ext; intro M
      have h1 : LinearMap.toMatrix b₁ b₁ (π₁ (g.1 * h.1)) =
          LinearMap.toMatrix b₁ b₁ (π₁ g.1) * LinearMap.toMatrix b₁ b₁ (π₁ h.1) := by
        rw [map_mul]; exact LinearMap.toMatrix_comp b₁ b₁ b₁ (π₁ g.1) (π₁ h.1)
      have h2 : LinearMap.toMatrix b₂ b₂ (π₂ (g.2 * h.2)) =
          LinearMap.toMatrix b₂ b₂ (π₂ g.2) * LinearMap.toMatrix b₂ b₂ (π₂ h.2) := by
        rw [map_mul]; exact LinearMap.toMatrix_comp b₂ b₂ b₂ (π₂ g.2) (π₂ h.2)
      change LinearMap.toMatrix b₁ b₁ (π₁ (g.1 * h.1)) * M *
          (LinearMap.toMatrix b₂ b₂ (π₂ (g.2 * h.2))).transpose =
        LinearMap.toMatrix b₁ b₁ (π₁ g.1) *
          (LinearMap.toMatrix b₁ b₁ (π₁ h.1) * M * (LinearMap.toMatrix b₂ b₂ (π₂ h.2)).transpose) *
          (LinearMap.toMatrix b₂ b₂ (π₂ g.2)).transpose
      rw [h1, h2, Matrix.transpose_mul]; simp only [Matrix.mul_assoc] }

lemma trace_extProdRep {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    (π₁ : Representation ℂ Γ₁ V₁) (π₂ : Representation ℂ Γ₂ V₂) (g : Γ₁ × Γ₂) :
    LinearMap.trace ℂ _ (extProdRep π₁ π₂ g) =
      LinearMap.trace ℂ V₁ (π₁ g.1) * LinearMap.trace ℂ V₂ (π₂ g.2) := by
  let b₁ := Module.finBasis ℂ V₁
  let b₂ := Module.finBasis ℂ V₂
  let mA := LinearMap.toMatrix b₁ b₁ (π₁ g.1)
  let mB := (LinearMap.toMatrix b₂ b₂ (π₂ g.2)).transpose
  let bMat := Matrix.stdBasis ℂ (Fin (Module.finrank ℂ V₁)) (Fin (Module.finrank ℂ V₂))
  rw [LinearMap.trace_eq_matrix_trace ℂ bMat, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hentry : ∀ p : Fin (Module.finrank ℂ V₁) × Fin (Module.finrank ℂ V₂),
      bMat.repr (extProdRep π₁ π₂ g (bMat p)) p = mA p.1 p.1 * mB p.2 p.2 := by
    rintro ⟨i, j⟩
    have hbval : ∀ a b, bMat (a, b) = Matrix.single a b 1 := fun a b => by
      ext r s; simp only [bMat, Matrix.stdBasis, Matrix.single_apply]
      by_cases h1 : r = a <;> by_cases h2 : s = b
      · simp [h1, h2]
      · simp [h1, h2, Ne.symm h2]
      · simp [h1, Ne.symm h1]
      · simp [h1, Ne.symm h1]
    have hr : ∀ M, bMat.repr M (i, j) = M i j := fun M => by
      have hM := congr_fun (congr_fun (bMat.sum_repr M) i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, Fintype.sum_prod_type, hbval,
        Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at hM
      rw [Finset.sum_eq_single i] at hM
      · rw [Finset.sum_eq_single j] at hM
        · simpa using hM
        · intro s _ hs; simp [hs]
        · simp
      · intro r _ hr; exact Finset.sum_eq_zero fun s _ => by simp [hr]
      · simp
    rw [hr]
    change (mA * bMat (i, j) * mB) i j = mA i i * mB j j
    rw [hbval i j, Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · simp
    · intro k _ hkj; rw [Matrix.mul_apply]
      have hz : (∑ l, mA i l * (Matrix.single i j (1 : ℂ) : Matrix _ _ ℂ) l k) = 0 :=
        Finset.sum_eq_zero fun l _ => by simp [hkj.symm]
      rw [hz, zero_mul]
    · simp
  simp_rw [hentry]; rw [Fintype.sum_prod_type]
  have hprod : (∑ i, ∑ j, mA i i * mB j j) = (∑ i, mA i i) * (∑ j, mB j j) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [hprod, LinearMap.trace_eq_matrix_trace ℂ b₁, LinearMap.trace_eq_matrix_trace ℂ b₂,
    Matrix.trace, Matrix.trace]
  rfl

def twistRep {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (θ : Γ →* ℂˣ) (π : Representation ℂ Γ V) : Representation ℂ Γ V where
  toFun g := (θ g : ℂ) • π g
  map_one' := by simp
  map_mul' g h := by apply LinearMap.ext; intro v; simp [smul_smul, mul_comm]

lemma trace_twistRep {Γ : Type*} [Group Γ] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (θ : Γ →* ℂˣ) (π : Representation ℂ Γ V) (g : Γ) :
    LinearMap.trace ℂ V (twistRep θ π g) = (θ g : ℂ) * LinearMap.trace ℂ V (π g) := by
  simp [twistRep]

lemma norm_one_of_decomp_bound {Γ : Type*} [Group Γ] [Fintype Γ] {k : ℕ}
    (m : Fin k → ℕ) (χ : Fin k → Γ → ℂ) (Φ : Γ → ℂ)
    (hsum : ∀ g : Γ, Φ g = ∑ i : Fin k, (m i : ℂ) * χ i g)
    (hself : ∀ i : Fin k, ∃ d : ℕ, 1 ≤ d ∧
      (∑ g : Γ, χ i g * χ i g⁻¹) = (Fintype.card Γ : ℂ) * (d : ℂ))
    (hcross : ∀ i j : Fin k, ∃ c : ℕ,
      (∑ g : Γ, χ i g * χ j g⁻¹) = (Fintype.card Γ : ℂ) * (c : ℂ))
    (hub : ∃ B : ℝ, (∑ g : Γ, Φ g * Φ g⁻¹) = (B : ℂ) ∧
      B ≤ (Fintype.card Γ : ℝ) * (∑ i : Fin k, ((m i ^ 2 : ℕ) : ℝ)))
    (i₀ : Fin k) (hm₀ : 1 ≤ m i₀) :
    (∑ g : Γ, χ i₀ g * χ i₀ g⁻¹) = (Fintype.card Γ : ℂ) := by
  choose d hd1 hd_eq using hself
  choose c hc_eq using hcross
  have hcd : ∀ i, c i i = d i := fun i => by
    have h := (hc_eq i i).symm.trans (hd_eq i)
    have hcard : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    exact Nat.cast_injective (mul_left_cancel₀ hcard h)
  have hexp : (∑ g : Γ, Φ g * Φ g⁻¹) =
      (Fintype.card Γ : ℂ) *
        ((∑ i : Fin k, ∑ j : Fin k, m i * m j * c i j : ℕ) : ℂ) := by
    simp_rw [hsum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : (∑ i : Fin k, ∑ g : Γ, ∑ j : Fin k,
        (m i : ℂ) * χ i g * ((m j : ℂ) * χ j g⁻¹)) =
        ∑ i : Fin k, ∑ j : Fin k, (m i : ℂ) * (m j : ℂ) * (∑ g : Γ, χ i g * χ j g⁻¹) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun g _ => by ring
    rw [hswap]
    simp_rw [hc_eq]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rcases hub with ⟨B, hB, hBle⟩
  have hBeq : B = (Fintype.card Γ : ℝ) * ((∑ i : Fin k, ∑ j : Fin k, m i * m j * c i j : ℕ) : ℝ) := by
    apply Complex.ofReal_injective
    rw [← hB, hexp]; push_cast; rfl
  rw [hBeq] at hBle
  have hpos : (0 : ℝ) < Fintype.card Γ := Nat.cast_pos.mpr Fintype.card_pos
  have hnat_le : (∑ i : Fin k, ∑ j : Fin k, m i * m j * c i j) ≤ ∑ i : Fin k, m i ^ 2 := by
    have hreal : ((∑ i : Fin k, ∑ j : Fin k, m i * m j * c i j : ℕ) : ℝ) ≤
        ((∑ i : Fin k, m i ^ 2 : ℕ) : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hpos
      simpa using hBle
    exact_mod_cast hreal
  have hdiag_le : (∑ i : Fin k, m i ^ 2 * d i) ≤
      ∑ i : Fin k, ∑ j : Fin k, m i * m j * c i j := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : m i * m i * c i i ≤ ∑ j : Fin k, m i * m j * c i j :=
      Finset.single_le_sum (f := fun j => m i * m j * c i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rwa [← sq, hcd i] at h1
  have htot : (∑ i : Fin k, m i ^ 2 * d i) ≤ ∑ i : Fin k, m i ^ 2 * 1 := by
    simpa using hdiag_le.trans hnat_le
  have hterm_ge : ∀ i ∈ (Finset.univ : Finset (Fin k)), m i ^ 2 * 1 ≤ m i ^ 2 * d i :=
    fun i _ => Nat.mul_le_mul_left _ (hd1 i)
  have heq_all : ∀ i : Fin k, m i ^ 2 * d i = m i ^ 2 * 1 := by
    intro i
    by_contra hne
    have hlt : m i ^ 2 * 1 < m i ^ 2 * d i := lt_of_le_of_ne (hterm_ge i (Finset.mem_univ i)) (Ne.symm hne)
    have hsum_lt : (∑ j : Fin k, m j ^ 2 * 1) < ∑ j : Fin k, m j ^ 2 * d j :=
      Finset.sum_lt_sum hterm_ge ⟨i, Finset.mem_univ i, hlt⟩
    omega
  have hi₀ := heq_all i₀
  have hm2_pos : 0 < m i₀ ^ 2 := pow_pos (by omega) 2
  have hd_one : d i₀ = 1 := Nat.eq_of_mul_eq_mul_left hm2_pos (by simpa using hi₀)
  rw [hd_eq i₀, hd_one, Nat.cast_one, mul_one]

lemma norm_ind_linear_le_of_bruhat {Γ : Type*} [Group Γ] [Fintype Γ]
    (B : Subgroup Γ) [Fintype B] (φ : B →* ℂˣ)
    (hφ_real : ∀ b : B, ∃ r : ℝ, (φ b : ℂ) = (r : ℂ) ∧ r ^ 2 = 1)
    (hφ_conj : ∀ b h : B, φ (b * h * b⁻¹) = φ h)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (w : ι → Γ) (W₀ : Finset ι)
    (hbruhat : ∀ g : Γ, ∃ s : ι, ∃ b₁ ∈ B, ∃ b₂ ∈ B, g = b₁ * w s * b₂)
    (hkill : ∀ s : ι, s ∉ W₀ → ∃ (t : B) (hwt : w s * t.1⁻¹ * (w s)⁻¹ ∈ B),
      (φ t : ℂ) * (φ ⟨w s * t.1⁻¹ * (w s)⁻¹, hwt⟩ : ℂ) = -1) :
    let πB : Representation ℂ B ℂ :=
      { toFun := fun b => (φ b : ℂ) • LinearMap.id
        map_one' := by apply LinearMap.ext; intro x; simp
        map_mul' := fun a b => by apply LinearMap.ext; intro x; simp; ring }
    ∃ R : ℝ,
      (∑ g : Γ, LinearMap.trace ℂ _ (indRep B πB g) *
        LinearMap.trace ℂ _ (indRep B πB g⁻¹)) = (R : ℂ) ∧
      R ≤ (Fintype.card Γ : ℝ) * (W₀.card : ℝ) := by
  classical
  intro πB
  have htr_πB : ∀ b : B, LinearMap.trace ℂ ℂ (πB b) = (φ b : ℂ) := fun b => by
    simp [πB]
  let f : Γ → ℂ := fun g => if hg : g ∈ B then (φ ⟨g, hg⟩ : ℂ) else 0
  have hf_real : ∀ g : Γ, ∃ r : ℝ, f g = (r : ℂ) ∧ |r| ≤ 1 := fun g => by
    dsimp only [f]
    by_cases hg : g ∈ B
    · rcases hφ_real ⟨g, hg⟩ with ⟨r, hr, hr2⟩
      have habs : |r| = 1 := by
        have : |r| ^ 2 = 1 := by simpa using hr2
        nlinarith [abs_nonneg r]
      exact ⟨r, by rw [dif_pos hg, hr], habs.le⟩
    · exact ⟨0, by simp [dif_neg hg], by norm_num⟩
  choose rf hrf hrf_abs using hf_real
  have hf_conj : ∀ (b : B) (g : Γ), f (b.1 * g * b.1⁻¹) = f g := fun b g => by
    dsimp only [f]
    by_cases hg : g ∈ B
    · have hbg : b.1 * g * b.1⁻¹ ∈ B := B.mul_mem (B.mul_mem b.2 hg) (B.inv_mem b.2)
      rw [dif_pos hbg, dif_pos hg]
      exact congr_arg Units.val (hφ_conj b ⟨g, hg⟩)
    · have hbg : b.1 * g * b.1⁻¹ ∉ B := fun h => hg (by
        have := B.mul_mem (B.mul_mem (B.inv_mem b.2) h) b.2
        simpa [mul_assoc] using this)
      rw [dif_neg hbg, dif_neg hg]
  have htr : ∀ g : Γ, LinearMap.trace ℂ _ (indRep B πB g) =
      (Fintype.card B : ℂ)⁻¹ * ∑ x : Γ, f (x * g * x⁻¹) := fun g => by
    rw [trace_indRep]; congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x * g * x⁻¹ ∈ B <;> simp [f, hx, htr_πB]
  let S : Γ → ℝ := fun z => ∑ h : B, rf h.1 * rf (z * h.1⁻¹ * z⁻¹)
  have hSC : ∀ z : Γ, ((S z : ℝ) : ℂ) = ∑ h : B, f h.1 * f (z * h.1⁻¹ * z⁻¹) := fun z => by
    simp [S, ← hrf]
  have hsum_eq : (∑ g : Γ, LinearMap.trace ℂ _ (indRep B πB g) *
      LinearMap.trace ℂ _ (indRep B πB g⁻¹)) =
      (((Fintype.card Γ : ℝ) * ((Fintype.card B : ℝ)⁻¹ ^ 2) * ∑ z : Γ, S z : ℝ) : ℂ) := by
    have hstep1 : (∑ g : Γ, LinearMap.trace ℂ _ (indRep B πB g) *
        LinearMap.trace ℂ _ (indRep B πB g⁻¹)) =
        ((Fintype.card B : ℂ)⁻¹ ^ 2) *
          ∑ x : Γ, ∑ y : Γ, ∑ g : Γ, f (x * g * x⁻¹) * f (y * g⁻¹ * y⁻¹) := by
      simp_rw [htr]
      have hpull : ∀ g : Γ,
          ((Fintype.card B : ℂ)⁻¹ * ∑ x : Γ, f (x * g * x⁻¹)) *
            ((Fintype.card B : ℂ)⁻¹ * ∑ y : Γ, f (y * g⁻¹ * y⁻¹)) =
          ((Fintype.card B : ℂ)⁻¹ ^ 2) *
            ∑ x : Γ, ∑ y : Γ, f (x * g * x⁻¹) * f (y * g⁻¹ * y⁻¹) := fun g => by
        have h1 : (∑ x : Γ, f (x * g * x⁻¹)) * (∑ y : Γ, f (y * g⁻¹ * y⁻¹)) =
            ∑ x : Γ, ∑ y : Γ, f (x * g * x⁻¹) * f (y * g⁻¹ * y⁻¹) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
        rw [← h1]; ring
      simp_rw [hpull]; rw [← Finset.mul_sum]
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
    have hstep2 : ∀ x y : Γ,
        (∑ g : Γ, f (x * g * x⁻¹) * f (y * g⁻¹ * y⁻¹)) = ((S (y * x⁻¹) : ℝ) : ℂ) := fun x y => by
      rw [hSC]
      have hbij : (∑ g : Γ, f (x * g * x⁻¹) * f (y * g⁻¹ * y⁻¹)) =
          ∑ k : Γ, f k * f ((y * x⁻¹) * k⁻¹ * (y * x⁻¹)⁻¹) := by
        refine Fintype.sum_equiv (Equiv.mk (fun g => x * g * x⁻¹) (fun k => x⁻¹ * k * x)
          (fun g => by group) (fun k => by group)) _ _ fun g => ?_
        dsimp only [Equiv.coe_fn_mk]; congr 2; group
      rw [hbij, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun k : Γ => k ∈ B))]
      · refine (Finset.sum_bij (fun (h : B) _ => h.1)
          (fun h _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun k hk => ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)).symm
      · intro k _ hk
        have hkB : k ∉ B := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp [f, dif_neg hkB]
    have hstep3 : ∀ x : Γ, (∑ y : Γ, ((S (y * x⁻¹) : ℝ) : ℂ)) = ∑ z : Γ, ((S z : ℝ) : ℂ) :=
      fun x => Fintype.sum_equiv (Equiv.mulRight x⁻¹) _ _ fun _ => rfl
    rw [hstep1]; simp_rw [hstep2, hstep3, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_eq_mul]
    push_cast; ring
  refine ⟨(Fintype.card Γ : ℝ) * ((Fintype.card B : ℝ)⁻¹ ^ 2) * ∑ z : Γ, S z, hsum_eq, ?_⟩
  have hS_inv : ∀ (b₁ b₂ : B) (u : Γ), S (b₁.1 * u * b₂.1) = S u := fun b₁ b₂ u => by
    apply Complex.ofReal_injective; rw [hSC, hSC]
    refine Fintype.sum_equiv (Equiv.mk (fun h : B => b₂ * h * b₂⁻¹) (fun h : B => b₂⁻¹ * h * b₂)
      (fun h => by group) (fun h => by group)) _ _ fun h => ?_
    have h1 : f (b₂ * h * b₂⁻¹ : B).1 = f h.1 := hf_conj b₂ h.1
    have h2 : f ((b₁.1 * u * b₂.1) * h.1⁻¹ * (b₁.1 * u * b₂.1)⁻¹) =
        f (u * (b₂ * h * b₂⁻¹ : B).1⁻¹ * u⁻¹) := by
      have hgrp : (b₁.1 * u * b₂.1) * h.1⁻¹ * (b₁.1 * u * b₂.1)⁻¹ =
          b₁.1 * (u * (b₂ * h * b₂⁻¹ : B).1⁻¹ * u⁻¹) * b₁.1⁻¹ := by
        change _ = b₁.1 * (u * (b₂.1 * h.1 * b₂.1⁻¹)⁻¹ * u⁻¹) * b₁.1⁻¹; group
      rw [hgrp, hf_conj b₁]
    exact congr_arg₂ (· * ·) h1.symm h2
  have hS_kill : ∀ s : ι, s ∉ W₀ → S (w s) = 0 := fun s hs => by
    rcases hkill s hs with ⟨t, hwt, hneg⟩
    have hdouble : ((S (w s) : ℝ) : ℂ) = -((S (w s) : ℝ) : ℂ) := by
      rw [hSC]
      have hshift : (∑ h : B, f h.1 * f (w s * h.1⁻¹ * (w s)⁻¹)) =
          ∑ h : B, f (h * t : B).1 * f (w s * (h * t : B).1⁻¹ * (w s)⁻¹) :=
        (Fintype.sum_equiv (Equiv.mulRight t) _ _ fun _ => rfl).symm
      conv_lhs => rw [hshift]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun h _ => ?_
      have h1 : f (h * t : B).1 = f h.1 * (φ t : ℂ) := by
        simp only [f, dif_pos (h * t).2, dif_pos h.2, ← Units.val_mul, ← map_mul]
      have h2 : f (w s * (h * t : B).1⁻¹ * (w s)⁻¹) =
          (φ ⟨w s * t.1⁻¹ * (w s)⁻¹, hwt⟩ : ℂ) *
            f (w s * h.1⁻¹ * (w s)⁻¹) := by
        have hgrp : w s * (h * t : B).1⁻¹ * (w s)⁻¹ =
            (w s * t.1⁻¹ * (w s)⁻¹) * (w s * h.1⁻¹ * (w s)⁻¹) := by
          change w s * (h.1 * t.1)⁻¹ * (w s)⁻¹ = _; group
        have htB : w s * t.1⁻¹ * (w s)⁻¹ ∈ B := hwt
        rw [hgrp]; dsimp only [f]
        by_cases hh : w s * h.1⁻¹ * (w s)⁻¹ ∈ B
        · rw [dif_pos (B.mul_mem htB hh), dif_pos hh, ← Units.val_mul, ← map_mul]; rfl
        · have hnot : (w s * t.1⁻¹ * (w s)⁻¹) * (w s * h.1⁻¹ * (w s)⁻¹) ∉ B :=
            fun hm => hh (by simpa [mul_assoc] using B.mul_mem (B.inv_mem htB) hm)
          rw [dif_neg hnot, dif_neg hh, mul_zero]
      rw [h1, h2]
      calc f h.1 * (φ t : ℂ) *
            ((φ ⟨w s * t.1⁻¹ * (w s)⁻¹, _⟩ : ℂ) * f (w s * h.1⁻¹ * (w s)⁻¹))
          = ((φ t : ℂ) * (φ ⟨w s * t.1⁻¹ * (w s)⁻¹, _⟩ : ℂ)) *
              (f h.1 * f (w s * h.1⁻¹ * (w s)⁻¹)) := by ring
        _ = -(f h.1 * f (w s * h.1⁻¹ * (w s)⁻¹)) := by rw [hneg, neg_one_mul]
    have hr : S (w s) = -S (w s) := Complex.ofReal_injective (by simpa using hdouble)
    linarith
  let cell : ι → Finset Γ := fun s =>
    Finset.univ.filter fun z : Γ => ∃ b₁ ∈ B, ∃ b₂ ∈ B, z = b₁ * w s * b₂
  have hS_nonneg_sum : (∑ z : Γ, S z) ≤ ∑ s ∈ W₀, (Fintype.card B : ℝ) ^ 2 := by
    have hcell_bound : ∀ s ∈ W₀, (∑ z ∈ cell s, S z) ≤ (Fintype.card B : ℝ) ^ 2 := fun s _ => by
      let Hs : Finset B := Finset.univ.filter fun h : B => w s * h.1⁻¹ * (w s)⁻¹ ∈ B
      have hSle : S (w s) ≤ (Hs.card : ℝ) := by
        dsimp only [S]
        have hsub : (∑ h : B, rf h.1 * rf (w s * h.1⁻¹ * (w s)⁻¹)) =
            ∑ h ∈ Hs, rf h.1 * rf (w s * h.1⁻¹ * (w s)⁻¹) := by
          refine (Finset.sum_subset (Finset.subset_univ Hs) fun h _ hh => ?_).symm
          have hnot : w s * h.1⁻¹ * (w s)⁻¹ ∉ B :=
            fun hm => hh (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
          have h0 : rf (w s * h.1⁻¹ * (w s)⁻¹) = 0 :=
            Complex.ofReal_injective (by rw [← hrf]; simp [f, dif_neg hnot])
          rw [h0, mul_zero]
        rw [hsub]
        calc (∑ h ∈ Hs, rf h.1 * rf (w s * h.1⁻¹ * (w s)⁻¹))
            ≤ ∑ _h ∈ Hs, (1 : ℝ) := Finset.sum_le_sum fun h _ => by
                have h1 := hrf_abs h.1
                have h2 := hrf_abs (w s * h.1⁻¹ * (w s)⁻¹)
                have habs : |rf h.1 * rf (w s * h.1⁻¹ * (w s)⁻¹)| ≤ 1 := by
                  rw [abs_mul]; nlinarith [abs_nonneg (rf h.1), abs_nonneg (rf (w s * h.1⁻¹ * (w s)⁻¹))]
                exact (le_abs_self _).trans habs
          _ = (Hs.card : ℝ) := by simp
      have hconst : ∀ z ∈ cell s, S z = S (w s) := fun z hz => by
        rcases (Finset.mem_filter.mp hz).2 with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
        exact hS_inv ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ (w s)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      by_cases hSpos : S (w s) ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hSpos).trans (sq_nonneg _)
      · push Not at hSpos
        have hcard_eq : (cell s).card * Hs.card = Fintype.card B * Fintype.card B := by
          let act : B × B → Γ := fun p => p.1.1 * w s * p.2.1
          have hfib : ∀ z ∈ cell s, (Finset.univ.filter fun p : B × B => act p = z).card = Hs.card := by
            intro z hz
            rcases (Finset.mem_filter.mp hz).2 with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
            refine Finset.card_bij
              (fun (p : B × B) _ => ⟨p.2.1 * b₂⁻¹, B.mul_mem p.2.2 (B.inv_mem hb₂)⟩)
              (fun p hp => by
                have heq : p.1.1 * w s * p.2.1 = b₁ * w s * b₂ := (Finset.mem_filter.mp hp).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have hgrp : w s * (p.2.1 * b₂⁻¹)⁻¹ * (w s)⁻¹ = b₁⁻¹ * p.1.1 := by
                  calc w s * (p.2.1 * b₂⁻¹)⁻¹ * (w s)⁻¹
                      = b₁⁻¹ * (b₁ * w s * b₂) * p.2.1⁻¹ * (w s)⁻¹ := by group
                    _ = b₁⁻¹ * (p.1.1 * w s * p.2.1) * p.2.1⁻¹ * (w s)⁻¹ := by rw [← heq]
                    _ = b₁⁻¹ * p.1.1 := by group
                rw [hgrp]; exact B.mul_mem (B.inv_mem hb₁) p.1.2)
              (fun p₁ hp₁ p₂ hp₂ hh => by
                have h2 : p₁.2 = p₂.2 := Subtype.ext (mul_right_cancel (congr_arg Subtype.val hh))
                have he1 : p₁.1.1 * w s * p₁.2.1 = b₁ * w s * b₂ := (Finset.mem_filter.mp hp₁).2
                have he2 : p₂.1.1 * w s * p₂.2.1 = b₁ * w s * b₂ := (Finset.mem_filter.mp hp₂).2
                rw [h2] at he1
                have h1 : p₁.1 = p₂.1 := Subtype.ext (mul_right_cancel (mul_right_cancel (he1.trans he2.symm)))
                exact Prod.ext h1 h2)
              (fun h hh => by
                have hwh : w s * h.1⁻¹ * (w s)⁻¹ ∈ B := (Finset.mem_filter.mp hh).2
                refine ⟨(⟨b₁ * (w s * h.1⁻¹ * (w s)⁻¹), B.mul_mem hb₁ hwh⟩,
                  ⟨h.1 * b₂, B.mul_mem h.2 hb₂⟩), ?_, ?_⟩
                · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  dsimp only [act]; group
                · apply Subtype.ext; dsimp only; group)
          have hpart : Fintype.card (B × B) =
              ∑ z ∈ cell s, (Finset.univ.filter fun p : B × B => act p = z).card := by
            rw [← Finset.card_univ, ← Finset.card_biUnion]
            · congr 1; ext p
              simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
              exact ⟨act p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩, rfl⟩
            · intro z₁ _ z₂ _ hne
              exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)
          rw [Fintype.card_prod, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hpart
          exact hpart.symm
        calc ((cell s).card : ℝ) * S (w s)
            ≤ ((cell s).card : ℝ) * (Hs.card : ℝ) :=
              mul_le_mul_of_nonneg_left hSle (Nat.cast_nonneg _)
          _ = (Fintype.card B : ℝ) ^ 2 := by
              rw [sq]; exact_mod_cast hcard_eq
    let pick : Γ → Option ι := fun z =>
      if hz : ∃ s ∈ W₀, z ∈ cell s then some (Classical.choose hz) else none
    have hsplit : (∑ z : Γ, S z) = ∑ s ∈ W₀, ∑ z ∈ Finset.univ.filter (fun z => pick z = some s), S z := by
      have hzero : (∑ z : Γ, S z) = ∑ z ∈ Finset.univ.filter (fun z => ∃ s ∈ W₀, z ∈ cell s), S z := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
        rcases hbruhat z with ⟨s, b₁, hb₁, b₂, hb₂, rfl⟩
        have hs : s ∉ W₀ := fun hW => hz (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, s, hW, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b₁, hb₁, b₂, hb₂, rfl⟩⟩)
        rw [hS_inv ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ (w s), hS_kill s hs]
      rw [hzero, ← Finset.sum_biUnion]
      · congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, pick]
        constructor
        · intro hz; exact ⟨Classical.choose hz, (Classical.choose_spec hz).1, by simp [dif_pos hz]⟩
        · rintro ⟨s, _, hs⟩; by_cases hz : ∃ s ∈ W₀, z ∈ cell s
          · exact hz
          · simp [dif_neg hz] at hs
      · intro s₁ _ s₂ _ hne
        exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (Option.some.inj (h1.symm.trans h2))
    rw [hsplit]
    refine Finset.sum_le_sum fun s hs => ?_
    have hsub : Finset.univ.filter (fun z => pick z = some s) ⊆ cell s := fun z hz => by
      have hp : pick z = some s := (Finset.mem_filter.mp hz).2
      dsimp only [pick] at hp
      split_ifs at hp with hex
      · have heq : Classical.choose hex = s := Option.some.inj hp
        exact heq ▸ (Classical.choose_spec hex).2
    have hconst : ∀ z ∈ cell s, S z = S (w s) := fun z hz => by
      rcases (Finset.mem_filter.mp hz).2 with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      exact hS_inv ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ (w s)
    by_cases hS0 : S (w s) ≤ 0
    · calc (∑ z ∈ Finset.univ.filter (fun z => pick z = some s), S z)
          = ∑ _z ∈ Finset.univ.filter (fun z => pick z = some s), S (w s) :=
            Finset.sum_congr rfl fun z hz => hconst z (hsub hz)
        _ ≤ 0 := Finset.sum_nonpos fun _ _ => hS0
        _ ≤ (Fintype.card B : ℝ) ^ 2 := sq_nonneg _
    · push Not at hS0
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun z hz _ => (hconst z hz).symm ▸ hS0.le)).trans (hcell_bound s hs)
  have hBpos : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  calc (Fintype.card Γ : ℝ) * ((Fintype.card B : ℝ)⁻¹ ^ 2) * ∑ z : Γ, S z
      ≤ (Fintype.card Γ : ℝ) * ((Fintype.card B : ℝ)⁻¹ ^ 2) *
          ∑ _s ∈ W₀, (Fintype.card B : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hS_nonneg_sum
          (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    _ = (Fintype.card Γ : ℝ) * (W₀.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        have hBne : (Fintype.card B : ℝ) ≠ 0 := hBpos.ne'
        field_simp [hBne]

open scoped Classical

def permGL {n : ℕ} {K : Type*} [CommRing K] (σ : Equiv.Perm (Fin n)) : GLn n K where
  val := Matrix.of fun i j => if i = σ j then 1 else 0
  inv := Matrix.of fun i j => if j = σ i then 1 else 0
  val_inv := by
    ext i j; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (σ.symm i)]
    · by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    · intro k _ hk; by_cases h1 : i = σ k
      · exact absurd (by rw [h1, σ.symm_apply_apply]) hk
      · simp [h1]
    · simp
  inv_val := by
    ext i j; simp [Matrix.mul_apply, Matrix.one_apply, σ.injective.eq_iff, eq_comm]

lemma bruhat_permGL {n : ℕ} {K : Type*} [Field K] (g : GLn n K) :
    ∃ (σ : Equiv.Perm (Fin n)) (b₁ b₂ : GLn n K),
      b₁ ∈ upperTri n K ∧ b₂ ∈ upperTri n K ∧
      g = b₁ * permGL (K := K) σ * b₂ := by
  rcases bruhat_decomp g with ⟨b₁, b₂, σ, h₁, h₂, hm⟩
  have h : b₁ * g * b₂ = permGL (K := K) σ := by ext i j; exact congr_fun (congr_fun hm i) j
  refine ⟨σ, b₁⁻¹, b₂⁻¹, (upperTri n K).inv_mem h₁, (upperTri n K).inv_mem h₂, ?_⟩
  rw [← h]; group

def orth3 (W : Submodule F3 (Fin 3 → F3)) : Submodule F3 (Fin 3 → F3) where
  carrier := {y | ∀ x ∈ W, dotProduct x y = 0}
  zero_mem' := fun _ _ => dotProduct_zero _
  add_mem' := fun {a b} ha hb x hx => by rw [dotProduct_add, ha x hx, hb x hx, add_zero]
  smul_mem' := fun c a ha x hx => by rw [dotProduct_smul, ha x hx, smul_eq_mul, mul_zero]

lemma orth3_finrank (W : Submodule F3 (Fin 3 → F3)) :
    Module.finrank F3 W + Module.finrank F3 (orth3 W) = 3 := by
  let bW := Module.finBasis F3 W
  let φ : (Fin 3 → F3) →ₗ[F3] (Fin (Module.finrank F3 W) → F3) :=
    { toFun := fun y i => dotProduct (bW i).1 y
      map_add' := fun y₁ y₂ => by ext i; simp [dotProduct_add]
      map_smul' := fun c y => by ext i; simp [dotProduct_smul] }
  have hker : LinearMap.ker φ = orth3 W := by
    ext y; simp only [LinearMap.mem_ker, orth3, Submodule.mem_mk, funext_iff,
      Pi.zero_apply, φ, LinearMap.coe_mk, AddHom.coe_mk]
    refine ⟨fun h x hx => ?_, fun h i => h (bW i).1 (bW i).2⟩
    have hx' : (⟨x, hx⟩ : W) = ∑ i, bW.repr ⟨x, hx⟩ i • bW i := (bW.sum_repr _).symm
    have hxv : x = ∑ i, bW.repr ⟨x, hx⟩ i • (bW i).1 := by
      simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using congr_arg Subtype.val hx'
    rw [hxv, sum_dotProduct]; exact Finset.sum_eq_zero fun i _ => by simp [smul_dotProduct, h i]
  have hsurj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]; apply Submodule.eq_top_of_finrank_eq
    by_contra hne
    let R := LinearMap.range φ
    have hlt : Module.finrank F3 R < Module.finrank F3 W := by
      have hle := Submodule.finrank_le R
      rw [Module.finrank_fin_fun] at hle hne; exact lt_of_le_of_ne hle hne
    have hQpos : 0 < Module.finrank F3 ((Fin (Module.finrank F3 W) → F3) ⧸ R) := by
      have h1 := R.finrank_quotient_add_finrank; rw [Module.finrank_fin_fun] at h1; omega
    have : Nontrivial ((Fin (Module.finrank F3 W) → F3) ⧸ R) :=
      Module.nontrivial_of_finrank_pos hQpos
    obtain ⟨α, hα⟩ := exists_ne (0 : Module.Dual F3 ((Fin (Module.finrank F3 W) → F3) ⧸ R))
    let β := α.comp R.mkQ
    let c : Fin (Module.finrank F3 W) → F3 := fun i => β (Pi.single i 1)
    have hc_ne : c ≠ 0 := fun hc0 => hα <| LinearMap.ext fun q => by
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective R q
      change β z = 0
      have hz : z = ∑ i, z i • Pi.single i 1 := by ext j; simp [Pi.single_apply]
      rw [hz, map_sum]; exact Finset.sum_eq_zero fun i _ => by
        rw [map_smul]; have : c i = 0 := congr_fun hc0 i; simp [c] at this; simp [this]
    have hvan : ∀ y : Fin 3 → F3, dotProduct (∑ i, c i • (bW i).1) y = 0 := fun y => by
      rw [sum_dotProduct]
      have he : (∑ i, dotProduct (c i • (bW i).1) y) = β (φ y) := by
        have hφ : φ y = ∑ i, φ y i • Pi.single i 1 := by ext j; simp [Pi.single_apply]
        conv_rhs => rw [hφ, map_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [φ, c, smul_dotProduct, mul_comm]
      rw [he]; have hq0 : R.mkQ (φ y) = 0 := (Submodule.Quotient.mk_eq_zero R).mpr ⟨y, rfl⟩
      simp [β, hq0]
    have hsum0 : (∑ i, c i • (bW i).1) = 0 := by ext j; simpa using hvan (Pi.single j 1)
    have hsub0 : (∑ i, c i • bW i) = 0 := by
      apply Subtype.ext; rw [Submodule.coe_sum]; exact hsum0
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp bW.linearIndependent c hsub0))
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun, hker] at hrn
  exact hrn

lemma orth3_orth3 (W : Submodule F3 (Fin 3 → F3)) : orth3 (orth3 W) = W := by
  refine (Submodule.eq_of_le_of_finrank_eq (fun x hx y hy => by rw [dotProduct_comm]; exact hy x hx) ?_).symm
  have h1 := orth3_finrank W; have h2 := orth3_finrank (orth3 W); omega

lemma card_planes3_ge (W : Submodule F3 (Fin 3 → F3)) :
    open scoped Classical in
    2 * (Finset.univ.filter fun P : Plane3 => W ≤ P.1).card + 1 =
      3 ^ (3 - Module.finrank F3 W) := by
  classical
  have hbij : (Finset.univ.filter fun P : Plane3 => W ≤ P.1).card =
      (Finset.univ.filter fun L : Line 3 => L.1 ≤ orth3 W).card := by
    refine Finset.card_bij
      (fun (P : Plane3) _ => ⟨orth3 P.1, by have := orth3_finrank P.1; rw [P.2] at this; omega⟩)
      (fun P hP => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun y hy x hx => hy x ((Finset.mem_filter.mp hP).2 hx)⟩)
      (fun P₁ _ P₂ _ h => Subtype.ext (by
        have := congr_arg orth3 (congr_arg Subtype.val h)
        rwa [orth3_orth3, orth3_orth3] at this))
      (fun L hL => ⟨⟨orth3 L.1, by have := orth3_finrank L.1; rw [L.2] at this; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx y hy => by
          rw [dotProduct_comm]; exact ((Finset.mem_filter.mp hL).2 hy) x hx⟩,
        Subtype.ext (orth3_orth3 L.1)⟩)
  rw [hbij, card_lines_le (orth3 W)]
  have := orth3_finrank W; congr 1; omega

lemma card_line3 : Fintype.card (Line 3) = 13 := by
  classical
  have h := card_lines_le (⊤ : Submodule F3 (Fin 3 → F3))
  rw [finrank_top, Module.finrank_fin_fun] at h
  have hall : (Finset.univ.filter fun L : Line 3 => L.1 ≤ ⊤) = Finset.univ := by ext L; simp
  rw [hall, Finset.card_univ] at h; omega

lemma card_plane3 : Fintype.card Plane3 = 13 := by
  classical
  have h := card_planes3_ge (⊥ : Submodule F3 (Fin 3 → F3))
  rw [finrank_bot] at h
  have hall : (Finset.univ.filter fun P : Plane3 => (⊥ : Submodule F3 (Fin 3 → F3)) ≤ P.1) = Finset.univ := by
    ext P; simp
  rw [hall, Finset.card_univ] at h; omega

def stdLine (n : ℕ) [NeZero n] : Line n :=
  ⟨Submodule.span F3 {(Pi.single (0 : Fin n) (1 : F3) : Fin n → F3)},
    finrank_span_singleton fun h => (one_ne_zero : (1 : F3) ≠ 0) (by simpa using congr_fun h 0)⟩

def altLine (n : ℕ) (hn : 2 ≤ n) : Line n :=
  ⟨Submodule.span F3 {(Pi.single (⟨1, by omega⟩ : Fin n) (1 : F3) : Fin n → F3)},
    finrank_span_singleton fun h => (one_ne_zero : (1 : F3) ≠ 0) (by simpa using congr_fun h ⟨1, by omega⟩)⟩

lemma stdLine_ne_altLine (n : ℕ) [NeZero n] (hn : 2 ≤ n) : stdLine n ≠ altLine n hn := by
  intro heq
  have hmem : (Pi.single ⟨1, by omega⟩ (1 : F3) : Fin n → F3) ∈ (stdLine n).1 := by
    rw [heq]; exact Submodule.subset_span rfl
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have h0 := congr_fun hc 0
  have h1 := congr_fun hc ⟨1, by omega⟩
  simp [Fin.ext_iff] at h0 h1

def stdPlane3 : Plane3 :=
  ⟨Submodule.span F3 (Set.range ![(Pi.single 0 (1 : F3) : Fin 3 → F3), Pi.single 1 (1 : F3)]), by
    have hli : LinearIndependent F3 ![(Pi.single 0 (1 : F3) : Fin 3 → F3), Pi.single 1 (1 : F3)] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0 : c 0 = 0 := by simpa [Fin.sum_univ_two] using congr_fun hc 0
      have h1 : c 1 = 0 := by simpa [Fin.sum_univ_two] using congr_fun hc 1
      intro i; fin_cases i; exacts [h0, h1]
    exact (finrank_span_eq_card hli).trans (Fintype.card_fin 2)⟩

def altPlane3 : Plane3 :=
  ⟨Submodule.span F3 (Set.range ![(Pi.single 0 (1 : F3) : Fin 3 → F3), Pi.single 2 (1 : F3)]), by
    have hli : LinearIndependent F3 ![(Pi.single 0 (1 : F3) : Fin 3 → F3), Pi.single 2 (1 : F3)] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have h0 : c 0 = 0 := by simpa [Fin.sum_univ_two, Pi.single_apply] using congr_fun hc 0
      have h2 : c 1 = 0 := by simpa [Fin.sum_univ_two, Pi.single_apply] using congr_fun hc 2
      intro i; fin_cases i; exacts [h0, h2]
    exact (finrank_span_eq_card hli).trans (Fintype.card_fin 2)⟩

lemma stdPlane3_ne_altPlane3 : stdPlane3 ≠ altPlane3 := by
  intro heq
  have hmem : (Pi.single 1 (1 : F3) : Fin 3 → F3) ∈ altPlane3.1 := by
    rw [← heq]; exact Submodule.subset_span ⟨1, rfl⟩
  have hvan : ∀ x ∈ altPlane3.1, x 1 = 0 := fun x hx =>
    Submodule.span_induction (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp)
      rfl (fun _ _ _ _ h1 h2 => by simp [h1, h2]) (fun c _ _ h1 => by simp [h1]) hx
  exact (one_ne_zero : (1 : F3) ≠ 0) (by simpa using hvan _ hmem)

def stdFlag3 : Flag3 :=
  ⟨(stdLine 3, stdPlane3), by
    change (stdLine 3).1 ≤ stdPlane3.1
    rw [stdLine, Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨0, rfl⟩⟩

local instance instNonemptyLine (n : ℕ) [NeZero n] : Nonempty (Line n) := ⟨stdLine n⟩

local instance instNonemptyPlane3 : Nonempty Plane3 := ⟨stdPlane3⟩

local instance instNonemptyFlag3 : Nonempty Flag3 := ⟨stdFlag3⟩

local instance instFintypeFrobGL (n : ℕ) :
    Fintype (frobFixed (p := 3) 1 (⊤ : Subgroup (GLn n K3))) :=
  @Fintype.ofFinite _ (Finite.of_equiv (GLn n F3) (glFrobEquiv n).symm.toEquiv)

local instance instFintypeFrobL5 : Fintype (frobFixed (p := 3) 1 (L5 K3)) :=
  @Fintype.ofFinite _ (Finite.of_equiv (GLn 3 F3 × GLn 2 F3) l5FrobEquiv.symm.toEquiv)

abbrev v21Rep : Representation ℂ (GLn 3 F3) (zeroSumSub (Line 3)) :=
  zeroSumRep (GLn 3 F3) (Line 3)

abbrev v21PRep : Representation ℂ (GLn 3 F3) (zeroSumSub Plane3) :=
  zeroSumRep (GLn 3 F3) Plane3

abbrev st2Rep : Representation ℂ (GLn 2 F3) (zeroSumSub (Line 2)) :=
  zeroSumRep (GLn 2 F3) (Line 2)

def trivRep (Γ : Type*) [Group Γ] : Representation ℂ Γ ℂ := 1

lemma trace_trivRep {Γ : Type*} [Group Γ] (g : Γ) :
    LinearMap.trace ℂ ℂ (trivRep Γ g) = 1 := by
  change LinearMap.trace ℂ ℂ (LinearMap.id : ℂ →ₗ[ℂ] ℂ) = 1; simp

lemma norm_trivRep (Γ : Type*) [Group Γ] [Fintype Γ] :
    (∑ g : Γ, LinearMap.trace ℂ ℂ (trivRep Γ g) * LinearMap.trace ℂ ℂ (trivRep Γ g⁻¹)) =
      (Fintype.card Γ : ℂ) := by
  simp [trivRep]

lemma norm_v21Rep :
    (∑ g : GLn 3 F3, LinearMap.trace ℂ _ (v21Rep g) * LinearMap.trace ℂ _ (v21Rep g⁻¹)) =
      (Fintype.card (GLn 3 F3) : ℂ) :=
  norm_zeroSumRep_of_two_trans (stdLine 3) (altLine 3 (by omega))
    (stdLine_ne_altLine 3 (by omega)) (fun A B hAB => line_two_trans _ _ A B (stdLine_ne_altLine 3 (by omega)) hAB)

lemma norm_v21PRep :
    (∑ g : GLn 3 F3, LinearMap.trace ℂ _ (v21PRep g) * LinearMap.trace ℂ _ (v21PRep g⁻¹)) =
      (Fintype.card (GLn 3 F3) : ℂ) :=
  norm_zeroSumRep_of_two_trans stdPlane3 altPlane3 stdPlane3_ne_altPlane3
    (fun A B hAB => plane3_two_trans _ _ A B stdPlane3_ne_altPlane3 hAB)

lemma norm_st2Rep :
    (∑ g : GLn 2 F3, LinearMap.trace ℂ _ (st2Rep g) * LinearMap.trace ℂ _ (st2Rep g⁻¹)) =
      (Fintype.card (GLn 2 F3) : ℂ) :=
  norm_zeroSumRep_of_two_trans (stdLine 2) (altLine 2 le_rfl)
    (stdLine_ne_altLine 2 le_rfl) (fun A B hAB => line_two_trans _ _ A B (stdLine_ne_altLine 2 le_rfl) hAB)

lemma finrank_zeroSumSub (X : Type*) [Fintype X] [Nonempty X] :
    Module.finrank ℂ (zeroSumSub X) + 1 = Fintype.card X := by
  classical
  let sumL : (X → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∑ x : X, f x
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun c f => by simp [Finset.mul_sum] }
  have hker : LinearMap.ker sumL = zeroSumSub X := rfl
  have hsurj : LinearMap.range sumL = ⊤ := by
    rw [eq_top_iff]; intro c _
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact ⟨Pi.single x₀ c, by simp [sumL, Pi.single_apply]⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker sumL
  rw [hker, hsurj, finrank_top, Module.finrank_self, Module.finrank_pi, add_comm] at hrn
  exact hrn

lemma trace_v21PRep_eq (g : GLn 3 F3) :
    LinearMap.trace ℂ _ (v21PRep g) = LinearMap.trace ℂ _ (v21Rep g) := by
  classical
  have h4 : ∀ L : Line 3, (Finset.univ.filter fun P : Plane3 => L.1 ≤ P.1).card = 4 := fun L => by
    have h := card_planes3_ge L.1; rw [L.2] at h; omega
  let inc : zeroSumSub (Line 3) →ₗ[ℂ] zeroSumSub Plane3 :=
    { toFun := fun f => ⟨fun P => ∑ L ∈ Finset.univ.filter (fun L : Line 3 => L.1 ≤ P.1), f.1 L, by
        have hswap : (∑ P : Plane3, ∑ L ∈ Finset.univ.filter (fun L : Line 3 => L.1 ≤ P.1), f.1 L) =
            ∑ L : Line 3, (Finset.univ.filter fun P : Plane3 => L.1 ≤ P.1).card • f.1 L := by
          simp_rw [Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const]
        change (∑ P : Plane3, ∑ L ∈ Finset.univ.filter (fun L : Line 3 => L.1 ≤ P.1), f.1 L) = 0
        rw [hswap]; simp_rw [h4, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul]; rw [← Finset.mul_sum]
        have hf0 : (∑ L : Line 3, f.1 L) = 0 := f.2
        rw [hf0, mul_zero]⟩
      map_add' := fun a b => Subtype.ext (funext fun P => Finset.sum_add_distrib)
      map_smul' := fun c a => Subtype.ext (funext fun P => by simp [Finset.mul_sum]) }
  have hequiv : ∀ (h : GLn 3 F3) (f : zeroSumSub (Line 3)),
      inc (v21Rep h f) = v21PRep h (inc f) := fun h f => by
    apply Subtype.ext; funext P
    change (∑ L ∈ Finset.univ.filter (fun L : Line 3 => L.1 ≤ P.1), f.1 (h⁻¹ • L)) =
      ∑ L' ∈ Finset.univ.filter (fun L' : Line 3 => L'.1 ≤ (h⁻¹ • P).1), f.1 L'
    refine Finset.sum_bij (fun L _ => h⁻¹ • L)
      (fun L hL => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Submodule.map_mono (Finset.mem_filter.mp hL).2⟩)
      (fun L₁ _ L₂ _ he => by simpa using congr_arg (h • ·) he)
      (fun L' hL' => ⟨h • L', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hle : L'.1 ≤ (h⁻¹ • P).1 := (Finset.mem_filter.mp hL').2
        have hm : (h • L').1 ≤ (h • (h⁻¹ • P)).1 := Submodule.map_mono hle
        rwa [smul_inv_smul] at hm⟩, inv_smul_smul h L'⟩)
      (fun _ _ => rfl)
  have hsimple := isIrreducible_of_norm_one v21Rep norm_v21Rep
  let incI : v21Rep.asModule →ₗ[MonoidAlgebra ℂ (GLn 3 F3)] v21PRep.asModule :=
    { toFun := fun x => v21PRep.asModuleEquiv.symm (inc (v21Rep.asModuleEquiv x))
      map_add' := fun a b => by simp
      map_smul' := fun r x => by
        change v21PRep.asModuleEquiv.symm (inc (v21Rep.asModuleEquiv (r • x))) =
          r • v21PRep.asModuleEquiv.symm (inc (v21Rep.asModuleEquiv x))
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add r₁ r₂ h₁ h₂ => simp only [add_smul, map_add, h₁, h₂]
        | single h c =>
          have hsm : ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GLn 3 F3) W)
              (w : W), MonoidAlgebra.single h c • π.asModuleEquiv.symm w =
                c • π.asModuleEquiv.symm (π h w) := fun π w => by
            have hs : (MonoidAlgebra.single h c : MonoidAlgebra ℂ (GLn 3 F3)) =
                c • MonoidAlgebra.of ℂ (GLn 3 F3) h := by ext; simp [MonoidAlgebra.of_apply]
            rw [hs, smul_assoc]; congr 1; exact (π.asModuleEquiv_symm_map_rho h w).symm
          have h1 : v21Rep.asModuleEquiv (MonoidAlgebra.single h c • x) =
              c • v21Rep h (v21Rep.asModuleEquiv x) := by
            conv_lhs => rw [← v21Rep.asModuleEquiv.symm_apply_apply x]
            rw [hsm v21Rep, map_smul, LinearEquiv.apply_symm_apply]
          have h2 := hsm v21PRep (inc (v21Rep.asModuleEquiv x))
          rw [h1, h2, map_smul, map_smul, hequiv] }
  let Kmod : Submodule (MonoidAlgebra ℂ (GLn 3 F3)) v21Rep.asModule := LinearMap.ker incI
  have hKne_top : Kmod ≠ ⊤ := by
    let L2 : Line 3 := ⟨Submodule.span F3 {Pi.single 2 (1 : F3)},
      finrank_span_singleton fun h => (one_ne_zero : (1 : F3) ≠ 0) (by simpa using congr_fun h 2)⟩
    have hL0_le : (stdLine 3).1 ≤ stdPlane3.1 := stdFlag3.2
    have hL2_not : ¬ (L2.1 ≤ stdPlane3.1) := fun hle => by
      have hm : (Pi.single 2 (1 : F3) : Fin 3 → F3) ∈ stdPlane3.1 := hle (Submodule.subset_span rfl)
      have hv : ∀ x ∈ stdPlane3.1, x 2 = 0 := fun x hx =>
        Submodule.span_induction (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp)
          rfl (fun _ _ _ _ a b => by simp [a, b]) (fun c _ _ a => by simp [a]) hx
      exact (one_ne_zero : (1 : F3) ≠ 0) (by simpa using hv _ hm)
    have hne02 : stdLine 3 ≠ L2 := fun h => hL2_not (h ▸ hL0_le)
    let f0 : Line 3 → ℂ := fun L => if L = stdLine 3 then 1 else if L = L2 then -1 else 0
    have hf0 : f0 ∈ zeroSumSub (Line 3) := by
      change (∑ L : Line 3, f0 L) = 0
      rw [← Finset.sum_subset (Finset.subset_univ {stdLine 3, L2}), Finset.sum_pair hne02]
      · simp [f0, hne02.symm]
      · intro L _ hL; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hL
        simp [f0, hL.1, hL.2]
    intro htop
    have hmem : v21Rep.asModuleEquiv.symm ⟨f0, hf0⟩ ∈ Kmod := htop ▸ Submodule.mem_top
    have h0 : (inc ⟨f0, hf0⟩).1 stdPlane3 = 0 := by
      have hk : inc ⟨f0, hf0⟩ = 0 := by simpa [Kmod, incI] using hmem
      rw [hk]; rfl
    have h1 : (inc ⟨f0, hf0⟩).1 stdPlane3 = 1 := by
      change (∑ L ∈ Finset.univ.filter (fun L : Line 3 => L.1 ≤ stdPlane3.1), f0 L) = 1
      rw [Finset.sum_eq_single (stdLine 3)]
      · simp [f0]
      · intro L hL hne; have hne2 : L ≠ L2 := fun h => hL2_not (h ▸ (Finset.mem_filter.mp hL).2)
        simp [f0, hne, hne2]
      · intro hn; exact absurd hL0_le (by simpa using hn)
    exact one_ne_zero (h1.symm.trans h0)
  have hKbot : Kmod = ⊥ := (hsimple.eq_bot_or_eq_top Kmod).resolve_right hKne_top
  have hinj : Function.Injective inc := LinearMap.ker_eq_bot.mp <| le_bot_iff.mp fun f hf => by
    have hm : v21Rep.asModuleEquiv.symm f ∈ Kmod := by simpa [Kmod, incI] using hf
    rw [hKbot, Submodule.mem_bot] at hm
    exact v21Rep.asModuleEquiv.symm.injective (hm.trans (map_zero _).symm)
  have : Nonempty (Line 3) := ⟨stdLine 3⟩
  have : Nonempty Plane3 := ⟨stdPlane3⟩
  have hfeq : Module.finrank ℂ (zeroSumSub (Line 3)) = Module.finrank ℂ (zeroSumSub Plane3) := by
    have : Nonempty (Line 3) := ⟨stdLine 3⟩; have : Nonempty Plane3 := ⟨stdPlane3⟩
    have h1 := finrank_zeroSumSub (Line 3); have h2 := finrank_zeroSumSub Plane3
    rw [card_line3] at h1; rw [card_plane3] at h2; omega
  let eInc : zeroSumSub (Line 3) ≃ₗ[ℂ] zeroSumSub Plane3 :=
    LinearEquiv.ofBijective inc
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfeq).mp hinj⟩
  have hconj : v21PRep g = eInc.toLinearMap ∘ₗ v21Rep g ∘ₗ eInc.symm.toLinearMap := by
    apply LinearMap.ext; intro f
    obtain ⟨f', rfl⟩ := eInc.surjective f
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
    exact (hequiv g f').symm
  rw [hconj]
  simpa [LinearEquiv.conj_apply, LinearMap.comp_assoc] using LinearMap.trace_conj' (v21Rep g) eInc

noncomputable def v12Embed :
    (ℂ × zeroSumSub (Line 3) × zeroSumSub Plane3) →ₗ[ℂ] (Flag3 → ℂ) where
  toFun t F := t.1 + t.2.1.1 F.1.1 + t.2.2.1 F.1.2
  map_add' a b := by ext F; simp; ring
  map_smul' c a := by ext F; simp; ring

lemma v12Embed_injective : Function.Injective v12Embed := by
  classical
  have hinject_zero : ∀ t, v12Embed t = 0 → t = 0 := by
    rintro ⟨c, fL, fP⟩ h0
    have hrel : ∀ (L : Line 3) (P : Plane3), L.1 ≤ P.1 → c + fL.1 L + fP.1 P = 0 :=
      fun L P hLP => congr_fun h0 ⟨(L, P), hLP⟩
    have hfL_const : ∀ L₁ L₂ : Line 3, fL.1 L₁ = fL.1 L₂ := fun L₁ L₂ => by
      have hle2 : Module.finrank F3 ↥(L₁.1 ⊔ L₂.1) ≤ 2 := by
        have := Submodule.finrank_sup_add_finrank_inf_eq L₁.1 L₂.1
        rw [L₁.2, L₂.2] at this; omega
      have hPpos : 0 < (Finset.univ.filter fun P : Plane3 => L₁.1 ⊔ L₂.1 ≤ P.1).card := by
        have hc := card_planes3_ge (L₁.1 ⊔ L₂.1)
        have hge : 1 ≤ 3 - Module.finrank F3 ↥(L₁.1 ⊔ L₂.1) := by omega
        have hp3 : 3 ≤ 3 ^ (3 - Module.finrank F3 ↥(L₁.1 ⊔ L₂.1)) :=
          le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hge)
        omega
      obtain ⟨P, hP⟩ := Finset.card_pos.mp hPpos
      have hsup : L₁.1 ⊔ L₂.1 ≤ P.1 := (Finset.mem_filter.mp hP).2
      have h1 := hrel L₁ P (le_sup_left.trans hsup)
      have h2 := hrel L₂ P (le_sup_right.trans hsup)
      linear_combination h1 - h2
    have hfL0 : fL = 0 := by
      apply Subtype.ext; funext L
      have hs : (∑ L' : Line 3, fL.1 L') = 0 := fL.2
      have heq : ∀ L' : Line 3, fL.1 L' = fL.1 L := fun L' => hfL_const L' L
      simp_rw [heq, Finset.sum_const, Finset.card_univ, card_line3, nsmul_eq_mul] at hs
      exact (mul_eq_zero.mp hs).resolve_left (by norm_num)
    have hfP_const : ∀ P : Plane3, fP.1 P = -c := fun P => by
      have hLpos : 0 < (Finset.univ.filter fun L : Line 3 => L.1 ≤ P.1).card := by
        have hc := card_lines_le P.1; rw [P.2] at hc; omega
      obtain ⟨L, hL⟩ := Finset.card_pos.mp hLpos
      have h1 := hrel L P (Finset.mem_filter.mp hL).2
      rw [hfL0] at h1; change c + 0 + fP.1 P = 0 at h1
      linear_combination h1
    have hc0 : c = 0 := by
      have hs : (∑ P : Plane3, fP.1 P) = 0 := fP.2
      simp_rw [hfP_const, Finset.sum_const, Finset.card_univ, card_plane3, nsmul_eq_mul] at hs
      have := (mul_eq_zero.mp hs).resolve_left (by norm_num)
      exact neg_eq_zero.mp this
    have hfP0 : fP = 0 := Subtype.ext (funext fun P => by rw [hfP_const P, hc0, neg_zero]; rfl)
    subst hc0; subst hfL0; subst hfP0; rfl
  intro a b hab
  exact sub_eq_zero.mp (hinject_zero (a - b) (by rw [map_sub, hab, sub_self]))

lemma exists_complement_rep {Γ V U : Type} [Group Γ] [Fintype Γ]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (πV : Representation ℂ Γ V) (πU : Representation ℂ Γ U)
    (ι : U →ₗ[ℂ] V) (hι : Function.Injective ι)
    (hequiv : ∀ (g : Γ) (u : U), ι (πU g u) = πV g (ι u)) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (πW : Representation ℂ Γ W),
      ∀ g : Γ, LinearMap.trace ℂ V (πV g) =
        LinearMap.trace ℂ U (πU g) + LinearMap.trace ℂ W (πW g) := by
  classical
  let Usub : Submodule ℂ V := LinearMap.range ι
  obtain ⟨C, hC⟩ := Usub.exists_isCompl
  let eU : U ≃ₗ[ℂ] Usub := LinearEquiv.ofInjective ι hι
  let p₀ : V →ₗ[ℂ] V := ι ∘ₗ eU.symm.toLinearMap ∘ₗ Usub.projectionOnto C hC
  have hp₀_on : ∀ x ∈ Usub, p₀ x = x := by
    rintro _ ⟨u, rfl⟩
    have hproj : Usub.projectionOnto C hC (ι u) = ⟨ι u, ⟨u, rfl⟩⟩ := by
      exact Subtype.ext (Submodule.projection_apply_left hC ⟨ι u, ⟨u, rfl⟩⟩)
    change ι (eU.symm (Usub.projectionOnto C hC (ι u))) = ι u
    rw [hproj]; exact congr_arg ι (eU.symm_apply_apply u)
  have hU_inv : ∀ (g : Γ) (x : V), x ∈ Usub → πV g x ∈ Usub := by
    rintro g _ ⟨u, rfl⟩; exact ⟨πU g u, hequiv g u⟩
  have hcard : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let p : V →ₗ[ℂ] V := (Fintype.card Γ : ℂ)⁻¹ • ∑ h : Γ, πV h ∘ₗ p₀ ∘ₗ πV h⁻¹
  have hp_on : ∀ x ∈ Usub, p x = x := fun x hx => by
    have hterm : ∀ h : Γ, πV h (p₀ (πV h⁻¹ x)) = x := fun h => by
      rw [hp₀_on _ (hU_inv h⁻¹ x hx), ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
        map_one, Module.End.one_apply]
    simp only [p, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, hterm,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ hcard, one_smul]
  have hp_mem : ∀ v : V, p v ∈ Usub := fun v =>
    by simp only [p, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]; exact Usub.smul_mem _ (Usub.sum_mem fun h _ => hU_inv h _ ⟨_, rfl⟩)
  have hp_idem : ∀ v : V, p (p v) = p v := fun v => hp_on _ (hp_mem v)
  have hp_comm : ∀ (g : Γ) (v : V), p (πV g v) = πV g (p v) := fun g v => by
    simp only [p, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul, map_sum]
    congr 1
    refine Finset.sum_bij (fun h _ => g⁻¹ * h) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => mul_left_cancel hab)
      (fun h' _ => ⟨g * h', Finset.mem_univ _, inv_mul_cancel_left g h'⟩) fun h _ => ?_
    have h1 : πV (g⁻¹ * h)⁻¹ v = πV h⁻¹ (πV g v) :=
      LinearMap.congr_fun (by rw [mul_inv_rev, inv_inv, map_mul] :
        πV (g⁻¹ * h)⁻¹ = πV h⁻¹ * πV g) v
    have h2 : πV g (πV (g⁻¹ * h) (p₀ (πV h⁻¹ (πV g v)))) = πV h (p₀ (πV h⁻¹ (πV g v))) :=
      LinearMap.congr_fun (by rw [← map_mul, mul_inv_cancel_left] :
        πV g * πV (g⁻¹ * h) = πV h) _
    change πV h (p₀ (πV h⁻¹ (πV g v))) = πV g (πV (g⁻¹ * h) (p₀ (πV (g⁻¹ * h)⁻¹ v)))
    rw [h1, h2]
  have hcompl : IsCompl Usub (LinearMap.ker p) := by
    refine IsCompl.of_eq ?_ ?_
    · rw [eq_bot_iff]; rintro x ⟨hxU, hxK⟩
      have : p x = 0 := hxK; rwa [hp_on x hxU] at this
    · rw [eq_top_iff]; intro v _
      have hvp : v - p v ∈ LinearMap.ker p := by
        change p (v - p v) = 0; rw [map_sub, hp_idem, sub_self]
      simpa using Submodule.add_mem_sup (hp_mem v) hvp
  let πW : Representation ℂ Γ (LinearMap.ker p) :=
    { toFun := fun g => (πV g).restrict fun v hv => by
        change p (πV g v) = 0; rw [hp_comm, (hv : p v = 0), map_zero]
      map_one' := by apply LinearMap.ext; intro v; apply Subtype.ext; change πV 1 v.1 = v.1; simp
      map_mul' := fun g h => by
        apply LinearMap.ext; intro v; apply Subtype.ext
        change πV (g * h) v.1 = πV g (πV h v.1); simp [map_mul] }
  refine ⟨LinearMap.ker p, inferInstance, inferInstance, inferInstance, πW, fun g => ?_⟩
  let πU' : Γ → (Usub →ₗ[ℂ] Usub) := fun g => (πV g).restrict (hU_inv g)
  let eqv : (Usub × LinearMap.ker p) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl Usub _ hcompl
  have hconj : eqv.symm.toLinearMap ∘ₗ πV g ∘ₗ eqv.toLinearMap = (πU' g).prodMap (πW g) := by
    apply LinearMap.ext; rintro ⟨u, w⟩; apply eqv.injective
    have heqv : eqv (u, w) = u.1 + w.1 := rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]; change πV g (u.1 + w.1) = (πU' g u).1 + (πW g w).1; rw [map_add]; rfl
  have htrV : LinearMap.trace ℂ V (πV g) =
      LinearMap.trace ℂ Usub (πU' g) + LinearMap.trace ℂ _ (πW g) := by
    rw [← LinearMap.trace_conj' (πV g) eqv.symm]
    change LinearMap.trace ℂ _ (eqv.symm.toLinearMap ∘ₗ πV g ∘ₗ eqv.toLinearMap) = _
    rw [hconj, LinearMap.trace_prodMap']
  have htrU : LinearMap.trace ℂ Usub (πU' g) = LinearMap.trace ℂ U (πU g) := by
    rw [← LinearMap.trace_conj' (πU' g) eU.symm]
    congr 1; apply LinearMap.ext; intro u; apply eU.injective
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    exact Subtype.ext (hequiv g u).symm
  rw [htrV, htrU]

lemma exists_st3Rep :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (_ : Nontrivial W) (πW : Representation ℂ (GLn 3 F3) W),
      (∀ g : GLn 3 F3, LinearMap.trace ℂ W (πW g) =
        LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 g) -
          (1 + 2 * LinearMap.trace ℂ _ (v21Rep g))) ∧
      (∀ g : GLn 3 F3, LinearMap.trace ℂ W (πW g) =
        LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 g) -
          LinearMap.trace ℂ _ (permRep (GLn 3 F3) (Line 3) g) -
          LinearMap.trace ℂ _ (permRep (GLn 3 F3) Plane3 g) + 1) := by
  let πF := permRep (GLn 3 F3) Flag3
  let π12 : Representation ℂ (GLn 3 F3)
      (ℂ × zeroSumSub (Line 3) × zeroSumSub Plane3) :=
    { toFun := fun g => (trivRep (GLn 3 F3) g).prodMap ((v21Rep g).prodMap (v21PRep g))
      map_one' := by apply LinearMap.ext; rintro ⟨c, fL, fP⟩; simp [trivRep]
      map_mul' := fun g h => by apply LinearMap.ext; rintro ⟨c, fL, fP⟩; simp [map_mul] }
  obtain ⟨W, iA, iM, iF, πW, htr_split⟩ :=
    exists_complement_rep πF π12 v12Embed v12Embed_injective (fun _ _ => rfl)
  have htr12 : ∀ g : GLn 3 F3, LinearMap.trace ℂ _ (π12 g) =
      1 + LinearMap.trace ℂ _ (v21Rep g) + LinearMap.trace ℂ _ (v21PRep g) := fun g => by
    change LinearMap.trace ℂ _ ((trivRep (GLn 3 F3) g).prodMap ((v21Rep g).prodMap (v21PRep g))) = _
    rw [LinearMap.trace_prodMap', LinearMap.trace_prodMap', trace_trivRep, add_assoc]
  have hform2 : ∀ g : GLn 3 F3, LinearMap.trace ℂ W (πW g) =
      LinearMap.trace ℂ _ (πF g) - LinearMap.trace ℂ _ (permRep (GLn 3 F3) (Line 3) g) -
        LinearMap.trace ℂ _ (permRep (GLn 3 F3) Plane3 g) + 1 := fun g => by
    have : Nonempty (Line 3) := ⟨stdLine 3⟩
    have : Nonempty Plane3 := ⟨stdPlane3⟩
    have hs := htr_split g
    rw [htr12 g, trace_zeroSumRep, trace_zeroSumRep] at hs
    rw [hs, ← trace_permRep (X := Line 3) g, ← trace_permRep (X := Plane3) g]; ring
  have hform1 : ∀ g : GLn 3 F3, LinearMap.trace ℂ W (πW g) =
      LinearMap.trace ℂ _ (πF g) - (1 + 2 * LinearMap.trace ℂ _ (v21Rep g)) := fun g => by
    have hs := htr_split g
    rw [htr12 g, trace_v21PRep_eq g] at hs
    calc LinearMap.trace ℂ W (πW g)
        = LinearMap.trace ℂ _ (πF g) - (1 + (LinearMap.trace ℂ _ (v21Rep g) +
            LinearMap.trace ℂ _ (v21Rep g))) := by rw [hs]; ring
      _ = _ := by ring
  have hWnt : Nontrivial W := by
    by_contra hnot
    have : Subsingleton W := not_nontrivial_iff_subsingleton.mp hnot
    have h0 : LinearMap.trace ℂ W (πW 1) = 0 := Subsingleton.elim (πW 1) 0 ▸ map_zero _
    have h27 : LinearMap.trace ℂ W (πW 1) = 27 := by
      rw [hform2 1, trace_permRep, trace_permRep, trace_permRep]
      have hst := st3_char_on_unip (u := (1 : GLn 3 F3)) ⟨1, by simp⟩
      rw [if_pos rfl] at hst
      have h1 : ((Finset.univ.filter fun x : Flag3 => (1 : GLn 3 F3) • x = x).card : ℂ) -
          ((Finset.univ.filter fun x : Line 3 => (1 : GLn 3 F3) • x = x).card : ℂ) -
          ((Finset.univ.filter fun x : Plane3 => (1 : GLn 3 F3) • x = x).card : ℂ) + 1 =
          (((Finset.univ.filter fun x : Flag3 => (1 : GLn 3 F3) • x = x).card : ℤ) -
          ((Finset.univ.filter fun x : Line 3 => (1 : GLn 3 F3) • x = x).card : ℤ) -
          ((Finset.univ.filter fun x : Plane3 => (1 : GLn 3 F3) • x = x).card : ℤ) + 1 : ℤ) := by
        push_cast; ring
      rw [h1, hst]; norm_num
    rw [h0] at h27; norm_num at h27
  exact ⟨W, iA, iM, iF, hWnt, πW, hform1, hform2⟩

lemma flag3_trans (F : Flag3) : ∃ g : GLn 3 F3, g • stdFlag3 = F := by
  rcases line_eq_span F.1.1 with ⟨v₀, hv₀_ne, hv₀L⟩
  have hv₀P : v₀ ∈ F.1.2.1 := F.2 (hv₀L ▸ Submodule.subset_span rfl)
  obtain ⟨v₁, hv₁P, hv₁notL⟩ : ∃ v₁ ∈ F.1.2.1, v₁ ∉ F.1.1.1 := by
    by_contra hall; push Not at hall
    have hle : Module.finrank F3 F.1.2.1 ≤ Module.finrank F3 F.1.1.1 := Submodule.finrank_mono hall
    rw [F.1.1.2, F.1.2.2] at hle; omega
  obtain ⟨v₂, hv₂notP⟩ : ∃ v₂ : Fin 3 → F3, v₂ ∉ F.1.2.1 := by
    by_contra hall; push Not at hall
    have htop : F.1.2.1 = ⊤ := top_le_iff.mp fun x _ => hall x
    have := F.1.2.2; rw [htop, finrank_top, Module.finrank_fin_fun] at this; omega
  have hli01 : LinearIndependent F3 ![v₀, v₁] := by
    rw [LinearIndependent.pair_iff]; intro a b hab
    by_cases hb : b = 0
    · subst hb; simp only [zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.mp hab).resolve_right hv₀_ne, rfl⟩
    · exfalso; apply hv₁notL
      have : v₁ = (-b⁻¹ * a) • v₀ := by
        have h1 : b • v₁ = -(a • v₀) := eq_neg_of_add_eq_zero_right hab
        have h2 := congr_arg (b⁻¹ • ·) h1
        simpa [smul_smul, inv_mul_cancel₀ hb, neg_mul] using h2
      rw [this, hv₀L]; exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩
  have hPeq : F.1.2.1 = Submodule.span F3 (Set.range ![v₀, v₁]) := by
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i; exacts [hv₀P, hv₁P]
    · rw [finrank_span_eq_card hli01, Fintype.card_fin, F.1.2.2]
  have hli3 : LinearIndependent F3 ![v₀, v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hexp : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ = 0 := by
      simpa [Fin.sum_univ_three, add_assoc] using hc
    have hc2 : c 2 = 0 := by
      by_contra hne; apply hv₂notP
      have h1 : c 2 • v₂ = -(c 0 • v₀ + c 1 • v₁) := eq_neg_of_add_eq_zero_right hexp
      have h2 : v₂ = (c 2)⁻¹ • -(c 0 • v₀ + c 1 • v₁) := by
        simpa [smul_smul, inv_mul_cancel₀ hne] using congr_arg ((c 2)⁻¹ • ·) h1
      rw [h2]; exact F.1.2.1.smul_mem _ (F.1.2.1.neg_mem
        (F.1.2.1.add_mem (F.1.2.1.smul_mem _ hv₀P) (F.1.2.1.smul_mem _ hv₁P)))
    rw [hc2, zero_smul, add_zero] at hexp
    have h01 := LinearIndependent.pair_iff.mp hli01 (c 0) (c 1) hexp
    intro i; fin_cases i; exacts [h01.1, h01.2, hc2]
  let b := Module.Basis.mk hli3
    (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli3).trans (by simp))).ge
  let e := (Pi.basisFun F3 (Fin 3)).equiv b (Equiv.refl _)
  let g := linEquivToGL e
  have hg_app : ∀ i : Fin 3, (g : SqMat 3 F3).mulVec (Pi.single i 1) = ![v₀, v₁, v₂] i :=
    fun i => by
      rw [linEquivToGL_mulVec, ← Pi.basisFun_apply F3 (Fin 3) i, Module.Basis.equiv_apply]; simp [b]
  refine ⟨g, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
  · change (stdLine 3).1.map (g : SqMat 3 F3).mulVecLin = F.1.1.1
    rw [stdLine, hv₀L, Submodule.map_span]; congr 1; ext z; simp [hg_app 0]
  · change stdPlane3.1.map (g : SqMat 3 F3).mulVecLin = F.1.2.1
    rw [stdPlane3, hPeq, Submodule.map_span]; congr 1; ext z
    simp only [Set.mem_image, Set.mem_range, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; fin_cases i
      · exact ⟨0, (hg_app 0).symm⟩
      · exact ⟨1, (hg_app 1).symm⟩
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact ⟨Pi.single 0 (1 : F3), ⟨0, rfl⟩, hg_app 0⟩
      · exact ⟨Pi.single 1 (1 : F3), ⟨1, rfl⟩, hg_app 1⟩

lemma flag3_stab_iff (g : GLn 3 F3) : g • stdFlag3 = stdFlag3 ↔ g ∈ upperTri 3 F3 := by
  have hcol : ∀ (j i : Fin 3), (g : SqMat 3 F3).mulVec (Pi.single j 1) i =
      (g : SqMat 3 F3) i j := fun j i => by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  constructor
  · intro hfix
    have hL : glMapSub g (stdLine 3).1 = (stdLine 3).1 :=
      congr_arg Subtype.val (congr_arg Prod.fst (congr_arg Subtype.val hfix))
    have hP : glMapSub g stdPlane3.1 = stdPlane3.1 :=
      congr_arg Subtype.val (congr_arg Prod.snd (congr_arg Subtype.val hfix))
    have he0 : (g : SqMat 3 F3).mulVec (Pi.single 0 (1 : F3)) ∈ (stdLine 3).1 :=
      hL ▸ ⟨Pi.single 0 (1 : F3), Submodule.subset_span rfl, rfl⟩
    have he1 : (g : SqMat 3 F3).mulVec (Pi.single 1 (1 : F3)) ∈ stdPlane3.1 :=
      hP ▸ ⟨Pi.single 1 (1 : F3), Submodule.subset_span ⟨1, rfl⟩, rfl⟩
    rcases Submodule.mem_span_singleton.mp he0 with ⟨c, hc⟩
    have hvP : ∀ x ∈ stdPlane3.1, x 2 = 0 := fun x hx =>
      Submodule.span_induction (by rintro _ ⟨i, rfl⟩; fin_cases i <;> simp)
        rfl (fun _ _ _ _ a b => by simp [a, b]) (fun d _ _ a => by simp [a]) hx
    intro i j hji
    fin_cases i <;> fin_cases j <;> simp at hji
    · have h1 := (congr_fun hc 1).symm; rw [hcol 0 1] at h1; simpa [Pi.single_apply] using h1
    · have h2 := (congr_fun hc 2).symm; rw [hcol 0 2] at h2; simpa [Pi.single_apply] using h2
    · have h3 := hvP _ he1; rwa [hcol 1 2] at h3
  · intro hup
    have hLsub : glMapSub g (stdLine 3).1 ≤ (stdLine 3).1 := by
      rintro _ ⟨x, hx, rfl⟩
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      rw [map_smul]; refine (stdLine 3).1.smul_mem c ?_
      refine Submodule.mem_span_singleton.mpr ⟨(g : SqMat 3 F3) 0 0, ?_⟩
      ext i; rw [Matrix.mulVecLin_apply, hcol 0 i]
      fin_cases i
      · simp
      · simpa using (hup 1 0 (by omega)).symm
      · simpa using (hup 2 0 (by omega)).symm
    have hPsub : glMapSub g stdPlane3.1 ≤ stdPlane3.1 := by
      rw [glMapSub, stdPlane3, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      have hmem2 : ∀ v : Fin 3 → F3, v 2 = 0 →
          v ∈ Submodule.span F3 (Set.range ![(Pi.single 0 (1 : F3) : Fin 3 → F3), Pi.single 1 (1 : F3)]) :=
        fun v hv2 => by
          have hv : v = v 0 • Pi.single 0 (1 : F3) + v 1 • Pi.single 1 (1 : F3) := by
            ext i; fin_cases i <;> simp [hv2]
          rw [hv]; exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
            (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      refine hmem2 _ ?_
      fin_cases k <;> [exact (hcol 0 2).trans (hup 2 0 (by decide)); exact (hcol 1 2).trans (hup 2 1 (by decide))]
    exact Subtype.ext (Prod.ext
      (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hLsub (glMapSub_finrank g _)))
      (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hPsub (glMapSub_finrank g _))))

lemma line2_trans (L : Line 2) : ∃ g : GLn 2 F3, g • stdLine 2 = L := by
  by_cases h : L = stdLine 2
  · exact ⟨1, by rw [one_smul, h]⟩
  · rcases line_two_trans (stdLine 2) (altLine 2 le_rfl) L (stdLine 2)
      (stdLine_ne_altLine 2 le_rfl) h with ⟨g, hg, _⟩
    exact ⟨g, hg⟩

lemma line2_stab_iff (g : GLn 2 F3) : g • stdLine 2 = stdLine 2 ↔ g ∈ upperTri 2 F3 := by
  have hcol : ∀ i : Fin 2, (g : SqMat 2 F3).mulVec (Pi.single 0 (1 : F3)) i =
      (g : SqMat 2 F3) i 0 := fun i => by simp [Matrix.mulVec, dotProduct]
  constructor
  · intro hfix i j hji
    have he0 : (g : SqMat 2 F3).mulVec (Pi.single 0 (1 : F3)) ∈ (stdLine 2).1 :=
      (congr_arg Subtype.val hfix) ▸ ⟨Pi.single 0 (1 : F3), Submodule.subset_span rfl, rfl⟩
    rcases Submodule.mem_span_singleton.mp he0 with ⟨c, hc⟩
    fin_cases i <;> fin_cases j <;> simp at hji
    have h1 := (congr_fun hc 1).symm; rw [hcol 1] at h1; simpa using h1
  · intro hup
    have hsub : glMapSub g (stdLine 2).1 ≤ (stdLine 2).1 := by
      rintro _ ⟨x, hx, rfl⟩
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      rw [map_smul]; refine (stdLine 2).1.smul_mem c ?_
      refine Submodule.mem_span_singleton.mpr ⟨(g : SqMat 2 F3) 0 0, ?_⟩
      ext i; rw [Matrix.mulVecLin_apply, hcol i]
      fin_cases i
      · simp
      · simpa using (hup 1 0 (by omega)).symm
    exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq hsub (glMapSub_finrank g _))

lemma trace_permRep_eq_ind {Γ X : Type*} [Group Γ] [Fintype Γ] [MulAction Γ X] [Fintype X]
    (B : Subgroup Γ) [Fintype B] (x₀ : X)
    (htrans : ∀ y : X, ∃ g : Γ, g • x₀ = y)
    (hstab : ∀ g : Γ, g • x₀ = x₀ ↔ g ∈ B) (g : Γ) :
    open scoped Classical in
    (Fintype.card B : ℂ) * LinearMap.trace ℂ _ (permRep Γ X g) =
      ∑ x : Γ, if x * g * x⁻¹ ∈ B then (1 : ℂ) else 0 := by
  classical
  rw [trace_permRep]
  have hcount : Fintype.card B * (Finset.univ.filter fun y : X => g • y = y).card =
      (Finset.univ.filter fun x : Γ => x * g * x⁻¹ ∈ B).card := by
    have hinv_bij : (Finset.univ.filter fun x : Γ => x * g * x⁻¹ ∈ B).card =
        (Finset.univ.filter fun z : Γ => g • (z • x₀) = z • x₀).card :=
      Finset.card_bij (fun x _ => x⁻¹)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hm : x * g * x⁻¹ ∈ B := (Finset.mem_filter.mp hx).2
          have hs := (hstab (x * g * x⁻¹)).mpr hm
          rw [mul_smul, mul_smul] at hs
          simpa using congr_arg (x⁻¹ • ·) hs⟩)
        (fun _ _ _ _ h => inv_injective h)
        (fun z hz => ⟨z⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hstab _).mp (by
          have hs : g • (z • x₀) = z • x₀ := (Finset.mem_filter.mp hz).2
          rw [inv_inv, mul_smul, mul_smul, hs, inv_smul_smul])⟩, inv_inv z⟩)
    rw [hinv_bij]
    have hfib : ∀ y ∈ Finset.univ.filter (fun y : X => g • y = y),
        (Finset.univ.filter fun z : Γ => z • x₀ = y).card = Fintype.card B := fun y _ => by
      rcases htrans y with ⟨z₀, rfl⟩
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun z hz => ⟨z₀⁻¹ * z, (hstab _).mp
          (by rw [mul_smul, (Finset.mem_filter.mp hz).2, inv_smul_smul])⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => mul_left_cancel (congr_arg Subtype.val h))
        (fun b _ => ⟨z₀ * b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [mul_smul, (hstab b.1).mpr b.2]⟩, Subtype.ext (by group)⟩)
    have hbi : (Finset.univ.filter fun z : Γ => g • (z • x₀) = z • x₀) =
        (Finset.univ.filter fun y : X => g • y = y).biUnion
          (fun y => Finset.univ.filter fun z : Γ => z • x₀ = y) := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      exact ⟨fun h => ⟨z • x₀, h, rfl⟩, fun ⟨_, hy, hz⟩ => hz.symm ▸ hy⟩
    rw [hbi, Finset.card_biUnion (fun _ _ _ _ hne =>
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2)),
      Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcast := congr_arg (Nat.cast : ℕ → ℂ) hcount
  rw [Nat.cast_mul] at hcast
  rw [Finset.sum_boole]
  convert hcast using 3

lemma norm_permRep_flag3_le :
    ∃ B : ℝ,
      (∑ g : GLn 3 F3, LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 g) *
        LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 g⁻¹)) = (B : ℂ) ∧
      B ≤ (Fintype.card (GLn 3 F3) : ℝ) * 6 := by
  classical
  let reps : Finset (Flag3 × Flag3) :=
    Finset.univ.image fun π : Equiv.Perm (Fin 3) => (stdFlag3, permGL (K := F3) π • stdFlag3)
  have hcover : ∀ p : Flag3 × Flag3, ∃ r ∈ reps, ∃ g : GLn 3 F3, (g • r.1, g • r.2) = p := by
    rintro ⟨F₁, F₂⟩
    rcases flag3_trans F₁ with ⟨g₁, rfl⟩
    rcases flag3_trans F₂ with ⟨g₂, rfl⟩
    rcases bruhat_permGL (g₁⁻¹ * g₂) with ⟨π, b₁, b₂, hb₁, hb₂, hbr⟩
    refine ⟨(stdFlag3, permGL (K := F3) π • stdFlag3), Finset.mem_image_of_mem _ (Finset.mem_univ π),
      g₁ * b₁, Prod.ext ?_ ?_⟩
    · rw [mul_smul, (flag3_stab_iff b₁).mpr hb₁]
    · have hg₂ : g₂ = g₁ * b₁ * permGL (K := F3) π * b₂ := by
        calc g₂ = g₁ * (g₁⁻¹ * g₂) := by group
          _ = g₁ * b₁ * permGL (K := F3) π * b₂ := by rw [hbr]; group
      have hg₂' : g₂ = (g₁ * b₁) * (permGL (K := F3) π * b₂) := hg₂.trans (by group)
      rw [hg₂', mul_smul (g₁ * b₁), mul_smul (permGL (K := F3) π), (flag3_stab_iff b₂).mpr hb₂]
  have hnat := sum_trace_permRep_mul (Γ := GLn 3 F3) reps hcover
  have hcard6 : reps.card ≤ 6 :=
    Finset.card_image_le.trans (by change Fintype.card (Equiv.Perm (Fin 3)) ≤ 6; decide)
  refine ⟨∑ g : GLn 3 F3, ((Finset.univ.filter fun F : Flag3 => g • F = F).card : ℝ) *
      ((Finset.univ.filter fun F : Flag3 => g • F = F).card : ℝ), ?_, ?_⟩
  · push_cast; refine Finset.sum_congr rfl fun g _ => ?_
    rw [trace_permRep, trace_permRep_inv, trace_permRep]
  · calc _ ≤ (Fintype.card (GLn 3 F3) : ℝ) * (reps.card : ℝ) := hnat
      _ ≤ (Fintype.card (GLn 3 F3) : ℝ) * 6 :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcard6) (Nat.cast_nonneg _)

lemma memP5_mul_tl {K : Type*} [Field K] {A B : SqMat 5 K}
    (hB : ∀ i j : Fin 5, 3 ≤ i.1 → j.1 < 3 → B i j = 0) (a b : Fin 3) :
    (A * B) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ =
      ∑ k : Fin 3, A ⟨a.1, by omega⟩ ⟨k.1, by omega⟩ * B ⟨k.1, by omega⟩ ⟨b.1, by omega⟩ := by
  rw [Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_three,
    hB 3 ⟨b.1, by omega⟩ (by omega) b.2, hB 4 ⟨b.1, by omega⟩ (by omega) b.2,
    mul_zero, mul_zero, add_zero, add_zero]; rfl

lemma memP5_mul_br {K : Type*} [Field K] {A B : SqMat 5 K}
    (hA : ∀ i j : Fin 5, 3 ≤ i.1 → j.1 < 3 → A i j = 0) (a b : Fin 2) :
    (A * B) ⟨a.1 + 3, by omega⟩ ⟨b.1 + 3, by omega⟩ =
      ∑ k : Fin 2, A ⟨a.1 + 3, by omega⟩ ⟨k.1 + 3, by omega⟩ *
        B ⟨k.1 + 3, by omega⟩ ⟨b.1 + 3, by omega⟩ := by
  rw [Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_two,
    hA ⟨a.1 + 3, by omega⟩ 0 (by dsimp; omega) (by omega),
    hA ⟨a.1 + 3, by omega⟩ 1 (by dsimp; omega) (by omega),
    hA ⟨a.1 + 3, by omega⟩ 2 (by dsimp; omega) (by omega),
    zero_mul, zero_mul, zero_mul, zero_add, zero_add, zero_add]; rfl

def projP5F3 : P5 F3 →* GLn 3 F3 × GLn 2 F3 where
  toFun p :=
    ({ val := fun a b => (p.1 : SqMat 5 F3) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
       inv := fun a b => ((p.1⁻¹ : GLn 5 F3) : SqMat 5 F3) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
       val_inv := by
         ext a b; have h := (memP5_mul_tl (A := (p.1 : SqMat 5 F3)) ((P5 F3).inv_mem p.2) a b).symm
         have hv : (p.1 : SqMat 5 F3) * ((p.1⁻¹ : GLn 5 F3) : SqMat 5 F3) = 1 := p.1.val_inv
         refine (show _ = ∑ k, _ from rfl).trans (h.trans ?_); rw [hv]
         by_cases hab : a = b
         · subst hab; simp
         · have hne : (⟨a.1, by omega⟩ : Fin 5) ≠ ⟨b.1, by omega⟩ := fun he => hab (Fin.ext (by have := congr_arg Fin.val he; dsimp at this; omega))
           exact (Matrix.one_apply_ne (α := F3) hne).trans (Matrix.one_apply_ne (α := F3) hab).symm
       inv_val := by
         ext a b; have h := (memP5_mul_tl (A := ((p.1⁻¹ : GLn 5 F3) : SqMat 5 F3)) p.2 a b).symm
         have hv : ((p.1⁻¹ : GLn 5 F3) : SqMat 5 F3) * (p.1 : SqMat 5 F3) = 1 := p.1.inv_val
         refine (show _ = ∑ k, _ from rfl).trans (h.trans ?_); rw [hv]
         by_cases hab : a = b
         · subst hab; simp
         · have hne : (⟨a.1, by omega⟩ : Fin 5) ≠ ⟨b.1, by omega⟩ := fun he => hab (Fin.ext (by have := congr_arg Fin.val he; dsimp at this; omega))
           exact (Matrix.one_apply_ne (α := F3) hne).trans (Matrix.one_apply_ne (α := F3) hab).symm },
     { val := fun a b => (p.1 : SqMat 5 F3) ⟨a.1 + 3, by omega⟩ ⟨b.1 + 3, by omega⟩
       inv := fun a b => ((p.1⁻¹ : GLn 5 F3) : SqMat 5 F3) ⟨a.1 + 3, by omega⟩ ⟨b.1 + 3, by omega⟩
       val_inv := by
         ext a b; have h := (memP5_mul_br (B := ((p.1⁻¹ : GLn 5 F3) : SqMat 5 F3)) p.2 a b).symm
         have hv : (p.1 : SqMat 5 F3) * ((p.1⁻¹ : GLn 5 F3) : SqMat 5 F3) = 1 := p.1.val_inv
         refine (show _ = ∑ k, _ from rfl).trans (h.trans ?_); rw [hv]
         by_cases hab : a = b
         · subst hab; simp
         · rw [Matrix.one_apply_ne (fun he => hab (Fin.ext (by have := congr_arg Fin.val he; dsimp at this; omega))),
             Matrix.one_apply_ne hab]
       inv_val := by
         ext a b; have h := (memP5_mul_br (B := (p.1 : SqMat 5 F3)) ((P5 F3).inv_mem p.2) a b).symm
         have hv : ((p.1⁻¹ : GLn 5 F3) : SqMat 5 F3) * (p.1 : SqMat 5 F3) = 1 := p.1.inv_val
         refine (show _ = ∑ k, _ from rfl).trans (h.trans ?_); rw [hv]
         by_cases hab : a = b
         · subst hab; simp
         · rw [Matrix.one_apply_ne (fun he => hab (Fin.ext (by have := congr_arg Fin.val he; dsimp at this; omega))),
             Matrix.one_apply_ne hab] })
  map_one' := by
    refine Prod.ext (Units.ext (Matrix.ext fun a b => ?_)) (Units.ext (Matrix.ext fun a b => ?_))
    · by_cases h : a = b
      · subst h; exact (Matrix.one_apply_eq _).trans (Matrix.one_apply_eq _).symm
      · exact (Matrix.one_apply_ne (α := F3) fun he => h (Fin.ext (by have := congr_arg Fin.val he; dsimp at this; omega))).trans (Matrix.one_apply_ne (α := F3) h).symm
    · by_cases h : a = b
      · subst h; exact (Matrix.one_apply_eq _).trans (Matrix.one_apply_eq _).symm
      · exact (Matrix.one_apply_ne fun he => h (Fin.ext (by have := congr_arg Fin.val he; dsimp at this; omega))).trans (Matrix.one_apply_ne h).symm
  map_mul' x y := Prod.ext
    (Units.ext (Matrix.ext fun a b => memP5_mul_tl (A := (x.1 : SqMat 5 F3)) y.2 a b))
    (Units.ext (Matrix.ext fun a b => memP5_mul_br (B := (y.1 : SqMat 5 F3)) x.2 a b))

lemma p5F3_levi_mul (p : P5 F3) :
    ((blockEquivL5 F3 (projP5F3 p)).1⁻¹ * p.1) ∈ U5 F3 := by
  let l := (blockEquivL5 F3 (projP5F3 p)).1
  have hlP : l ∈ P5 F3 := fun i j hi hj => (blockEquivL5 F3 (projP5F3 p)).2 i j (by omega)
  have hli : ∀ i j : Fin 5, (i.1 < 3 ↔ j.1 < 3) →
      ((l⁻¹ : GLn 5 F3) : SqMat 5 F3) i j =
        ((p.1⁻¹ : GLn 5 F3) : SqMat 5 F3) i j := fun i j h => by
    have hlinv : l⁻¹ = (blockEquivL5 F3 (projP5F3 p)⁻¹).1 := by
      change ((blockEquivL5 F3 (projP5F3 p))⁻¹ : L5 F3).1 = _; rw [← map_inv]
    rw [hlinv]
    change Matrix.fromBlocks (((projP5F3 p).1⁻¹ : GLn 3 F3) : SqMat 3 F3) 0 0
        (((projP5F3 p).2⁻¹ : GLn 2 F3) : SqMat 2 F3) (split5 i) (split5 j) = _
    by_cases hi : i.1 < 3
    · have hj : j.1 < 3 := h.mp hi
      rw [show split5 i = Sum.inl ⟨i.1, hi⟩ from dif_pos hi,
        show split5 j = Sum.inl ⟨j.1, hj⟩ from dif_pos hj, Matrix.fromBlocks_apply₁₁]; rfl
    · have hj : ¬ j.1 < 3 := fun h2 => hi (h.mpr h2)
      rw [show split5 i = Sum.inr ⟨i.1 - 3, by omega⟩ from dif_neg hi,
        show split5 j = Sum.inr ⟨j.1 - 3, by omega⟩ from dif_neg hj, Matrix.fromBlocks_apply₂₂]
      change ((p.1⁻¹ : GLn 5 F3) : SqMat 5 F3) ⟨i.1 - 3 + 3, by omega⟩ ⟨j.1 - 3 + 3, by omega⟩ = _
      have hi' : (⟨i.1 - 3 + 3, by omega⟩ : Fin 5) = i := Fin.ext (by dsimp; omega)
      have hj' : (⟨j.1 - 3 + 3, by omega⟩ : Fin 5) = j := Fin.ext (by dsimp; omega)
      rw [hi', hj']
  have hent : ∀ i j : Fin 5, ¬ (i.1 < 3 ∧ 3 ≤ j.1) →
      ((l⁻¹ * p.1 : GLn 5 F3) : SqMat 5 F3) i j =
        (1 : SqMat 5 F3) i j := fun i j hnot => by
    by_cases h : (i.1 < 3 ↔ j.1 < 3)
    · have hpiv : ((p.1⁻¹ : GLn 5 F3) : SqMat 5 F3) *
          (p.1 : SqMat 5 F3) = 1 := p.1.inv_val
      rw [← hpiv]; change (((l⁻¹ : GLn 5 F3) : SqMat 5 F3) * (p.1 : SqMat 5 F3)) i j = _
      simp only [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hik : (i.1 < 3 ↔ k.1 < 3)
      · rw [hli i k hik]
      · have hl0 : ((l⁻¹ : GLn 5 F3) : SqMat 5 F3) i k = 0 :=
          ((L5 F3).inv_mem (blockEquivL5 F3 (projP5F3 p)).2) i k (by tauto)
        rw [hl0, zero_mul]
        by_cases hi : i.1 < 3
        · have hp0 : (p.1 : SqMat 5 F3) k j = 0 := p.2 k j (by omega) (h.mp hi)
          rw [hp0, mul_zero]
        · have hpinv0 : ((p.1⁻¹ : GLn 5 F3) : SqMat 5 F3) i k = 0 :=
            ((P5 F3).inv_mem p.2) i k (by omega) (by tauto)
          rw [hpinv0, zero_mul]
    · rw [Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))]
      exact ((P5 F3).mul_mem ((P5 F3).inv_mem hlP) p.2) i j (by omega) (by omega)
  exact ⟨fun i => (hent i i (by omega)).trans (Matrix.one_apply_eq i),
    fun i j hij hnot => (hent i j hnot).trans (Matrix.one_apply_ne hij)⟩

lemma p5F3_equiv_card :
    Fintype.card (P5 F3) = Fintype.card (GLn 3 F3) * Fintype.card (GLn 2 F3) * Fintype.card (U5 F3) := by
  have h1 : Fintype.card (P5 F3) = Fintype.card ((GLn 3 F3 × GLn 2 F3) × U5 F3) :=
    Fintype.card_congr
      { toFun := fun p => (projP5F3 p, ⟨(blockEquivL5 F3 (projP5F3 p)).1⁻¹ * p.1, p5F3_levi_mul p⟩)
        invFun := fun qu => ⟨(blockEquivL5 F3 qu.1).1 * qu.2.1,
          (P5 F3).mul_mem (fun i j hi hj => (blockEquivL5 F3 qu.1).2 i j (by omega))
            (fun i j hi hj => qu.2.2.2 i j (Fin.ne_of_val_ne (by omega)) (by omega))⟩
        left_inv := fun p => Subtype.ext (by dsimp only; group)
        right_inv := fun ⟨q, u⟩ => by
          have hpu : projP5F3 ⟨u.1, fun i j hi hj => u.2.2 i j (Fin.ne_of_val_ne (by omega)) (by omega)⟩ = 1 := by
            apply Prod.ext <;> ext a b
            · change (u.1 : SqMat 5 F3) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ =
                (1 : SqMat 3 F3) a b
              by_cases h : a = b
              · subst h; rw [Matrix.one_apply_eq]; exact u.2.1 ⟨a.1, by omega⟩
              · rw [Matrix.one_apply_ne h]; exact u.2.2 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
                  (fun he => h (Fin.ext (by have := congr_arg Fin.val he; dsimp at this; omega))) (by dsimp; omega)
            · change (u.1 : SqMat 5 F3) ⟨a.1 + 3, by omega⟩ ⟨b.1 + 3, by omega⟩ =
                (1 : SqMat 2 F3) a b
              by_cases h : a = b
              · subst h; rw [Matrix.one_apply_eq]; exact u.2.1 ⟨a.1 + 3, by omega⟩
              · rw [Matrix.one_apply_ne h]; exact u.2.2 ⟨a.1 + 3, by omega⟩ ⟨b.1 + 3, by omega⟩
                  (fun he => h (Fin.ext (by have := congr_arg Fin.val he; dsimp at this; omega))) (by dsimp; omega)
          have hpl : projP5F3 ⟨(blockEquivL5 F3 q).1, fun i j hi hj => (blockEquivL5 F3 q).2 i j (by omega)⟩ = q := by
            apply Prod.ext <;> apply Units.ext <;> ext a b
            · change Matrix.fromBlocks (q.1 : SqMat 3 F3) 0 0 (q.2 : SqMat 2 F3) (split5 ⟨a.1, by omega⟩) (split5 ⟨b.1, by omega⟩) = _
              rw [show split5 ⟨a.1, by omega⟩ = Sum.inl a from dif_pos a.2, show split5 ⟨b.1, by omega⟩ = Sum.inl b from dif_pos b.2, Matrix.fromBlocks_apply₁₁]
            · change Matrix.fromBlocks (q.1 : SqMat 3 F3) 0 0 (q.2 : SqMat 2 F3) (split5 ⟨a.1 + 3, by omega⟩) (split5 ⟨b.1 + 3, by omega⟩) = _
              have hsa : split5 ⟨a.1 + 3, by omega⟩ = Sum.inr a := split5.apply_symm_apply (Sum.inr a)
              have hsb : split5 ⟨b.1 + 3, by omega⟩ = Sum.inr b := split5.apply_symm_apply (Sum.inr b)
              rw [hsa, hsb, Matrix.fromBlocks_apply₂₂]
          have hlP' : (blockEquivL5 F3 q).1 ∈ P5 F3 := fun i j hi hj => (blockEquivL5 F3 q).2 i j (by omega)
          have huP' : u.1 ∈ P5 F3 := fun i j hi hj => u.2.2 i j (Fin.ne_of_val_ne (by omega)) (by omega)
          have hp : projP5F3 ⟨(blockEquivL5 F3 q).1 * u.1, (P5 F3).mul_mem hlP' huP'⟩ = q := by
            change projP5F3 (⟨(blockEquivL5 F3 q).1, hlP'⟩ * ⟨u.1, huP'⟩) = q
            rw [map_mul, hpl, hpu, mul_one]
          ext1
          · exact hp
          · apply Subtype.ext; dsimp only; rw [hp]; group }
  rw [h1, Fintype.card_prod, Fintype.card_prod]

lemma b5F3_equiv_card :
    Fintype.card (upperTri 5 F3) =
      Fintype.card (upperTri 3 F3) * Fintype.card (upperTri 2 F3) * Fintype.card (U5 F3) := by
  have hbP : ∀ b : upperTri 5 F3, b.1 ∈ P5 F3 := fun b i j hi hj => b.2 i j (Fin.lt_def.mpr (by omega))
  have huB : ∀ u : U5 F3, u.1 ∈ upperTri 5 F3 := fun u i j hji =>
    u.2.2 i j (ne_of_gt hji) (by have : j.1 < i.1 := hji; omega)
  have h1 : Fintype.card (upperTri 5 F3) =
      Fintype.card ((upperTri 3 F3 × upperTri 2 F3) × U5 F3) :=
    Fintype.card_congr
      { toFun := fun b =>
          let q := projP5F3 ⟨b.1, hbP b⟩
          have hq1 : q.1 ∈ upperTri 3 F3 := fun r s hrs => b.2 ⟨r.1, by omega⟩ ⟨s.1, by omega⟩ (Fin.lt_def.mpr hrs)
          have hq2 : q.2 ∈ upperTri 2 F3 := fun r s hrs =>
            b.2 ⟨r.1 + 3, by omega⟩ ⟨s.1 + 3, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
          ((⟨q.1, hq1⟩, ⟨q.2, hq2⟩),
           ⟨(blockEquivL5 F3 q).1⁻¹ * b.1, p5F3_levi_mul ⟨b.1, hbP b⟩⟩)
        invFun := fun qu =>
          have hlB : (blockEquivL5 F3 (qu.1.1.1, qu.1.2.1)).1 ∈ upperTri 5 F3 := fun i j hji => by
            have hlt : j.1 < i.1 := hji
            change Matrix.fromBlocks (qu.1.1.1 : SqMat 3 F3) 0 0
                (qu.1.2.1 : SqMat 2 F3) (split5 i) (split5 j) = 0
            by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
            · rw [show split5 i = Sum.inl ⟨i.1, hi⟩ from dif_pos hi,
                show split5 j = Sum.inl ⟨j.1, hj⟩ from dif_pos hj, Matrix.fromBlocks_apply₁₁]
              exact qu.1.1.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (Fin.lt_def.mpr hlt)
            · omega
            · simp [split5, hi, hj]
            · rw [show split5 i = Sum.inr ⟨i.1 - 3, by omega⟩ from dif_neg hi,
                show split5 j = Sum.inr ⟨j.1 - 3, by omega⟩ from dif_neg hj, Matrix.fromBlocks_apply₂₂]
              exact qu.1.2.2 ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩
                (Fin.lt_def.mpr (by dsimp; omega))
          ⟨(blockEquivL5 F3 (qu.1.1.1, qu.1.2.1)).1 * qu.2.1, (upperTri 5 F3).mul_mem hlB (huB qu.2)⟩
        left_inv := fun b => Subtype.ext (by dsimp only; group)
        right_inv := fun ⟨⟨b1, b2⟩, u⟩ => by
          have hpu : projP5F3 ⟨u.1, hbP ⟨u.1, huB u⟩⟩ = 1 := by
            apply Prod.ext <;> ext a b
            · change (u.1 : SqMat 5 F3) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ =
                (1 : SqMat 3 F3) a b
              by_cases h : a = b
              · subst h; rw [Matrix.one_apply_eq]; exact u.2.1 ⟨a.1, by omega⟩
              · rw [Matrix.one_apply_ne h]; exact u.2.2 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
                  (fun he => h (Fin.ext (by have := congr_arg Fin.val he; dsimp at this; omega))) (by dsimp; omega)
            · change (u.1 : SqMat 5 F3) ⟨a.1 + 3, by omega⟩ ⟨b.1 + 3, by omega⟩ =
                (1 : SqMat 2 F3) a b
              by_cases h : a = b
              · subst h; rw [Matrix.one_apply_eq]; exact u.2.1 ⟨a.1 + 3, by omega⟩
              · rw [Matrix.one_apply_ne h]; exact u.2.2 ⟨a.1 + 3, by omega⟩ ⟨b.1 + 3, by omega⟩
                  (fun he => h (Fin.ext (by have := congr_arg Fin.val he; dsimp at this; omega))) (by dsimp; omega)
          have hpl : projP5F3 ⟨(blockEquivL5 F3 (b1.1, b2.1)).1, fun i j hi hj => (blockEquivL5 F3 (b1.1, b2.1)).2 i j (by omega)⟩ = (b1.1, b2.1) :=
            by
            apply Prod.ext <;> apply Units.ext <;> ext a b
            · change Matrix.fromBlocks (b1.1 : SqMat 3 F3) 0 0 (b2.1 : SqMat 2 F3) (split5 ⟨a.1, by omega⟩) (split5 ⟨b.1, by omega⟩) = _
              rw [show split5 ⟨a.1, by omega⟩ = Sum.inl a from dif_pos a.2, show split5 ⟨b.1, by omega⟩ = Sum.inl b from dif_pos b.2, Matrix.fromBlocks_apply₁₁]
            · change Matrix.fromBlocks (b1.1 : SqMat 3 F3) 0 0 (b2.1 : SqMat 2 F3) (split5 ⟨a.1 + 3, by omega⟩) (split5 ⟨b.1 + 3, by omega⟩) = _
              have hsa : split5 ⟨a.1 + 3, by omega⟩ = Sum.inr a := split5.apply_symm_apply (Sum.inr a)
              have hsb : split5 ⟨b.1 + 3, by omega⟩ = Sum.inr b := split5.apply_symm_apply (Sum.inr b)
              rw [hsa, hsb, Matrix.fromBlocks_apply₂₂]
          have hlP' : (blockEquivL5 F3 (b1.1, b2.1)).1 ∈ P5 F3 := fun i j hi hj => (blockEquivL5 F3 (b1.1, b2.1)).2 i j (by omega)
          have huP' : u.1 ∈ P5 F3 := hbP ⟨u.1, huB u⟩
          have hp : projP5F3 ⟨(blockEquivL5 F3 (b1.1, b2.1)).1 * u.1, (P5 F3).mul_mem hlP' huP'⟩ = (b1.1, b2.1) := by
            change projP5F3 (⟨(blockEquivL5 F3 (b1.1, b2.1)).1, hlP'⟩ * ⟨u.1, huP'⟩) = _
            rw [map_mul, hpl, hpu, mul_one]
          have hp1 : (projP5F3 ⟨(blockEquivL5 F3 (b1.1, b2.1)).1 * u.1, _⟩).1 = b1.1 := congr_arg Prod.fst hp
          have hp2 : (projP5F3 ⟨(blockEquivL5 F3 (b1.1, b2.1)).1 * u.1, _⟩).2 = b2.1 := congr_arg Prod.snd hp
          refine Prod.ext (Prod.ext (Subtype.ext hp1) (Subtype.ext hp2)) (Subtype.ext ?_)
          dsimp only; rw [hp]; group }
  rw [h1, Fintype.card_prod, Fintype.card_prod]

noncomputable def thetaF3 : GLn 3 F3 × GLn 2 F3 →* ℂˣ :=
  f3Sign.comp (GeneralLinearGroup.det.comp (MonoidHom.snd _ _))

noncomputable def phiB5 : upperTri 5 F3 →* ℂˣ where
  toFun b :=
    have hne : (b.1 : SqMat 5 F3) 3 3 * (b.1 : SqMat 5 F3) 4 4 ≠ 0 := by
      have hd : (b.1 : SqMat 5 F3).det = ∏ i, (b.1 : SqMat 5 F3) i i :=
        Matrix.det_of_isUpperTriangular b.2
      have hnz : ∀ i, (b.1 : SqMat 5 F3) i i ≠ 0 := fun i h0 =>
        b.1.det.ne_zero (hd.trans (Finset.prod_eq_zero (Finset.mem_univ i) h0))
      exact mul_ne_zero (hnz 3) (hnz 4)
    f3Sign (Units.mk0 _ hne)
  map_one' := by simp
  map_mul' a b := by
    have hdiag : ∀ i : Fin 5, ((a * b : upperTri 5 F3).1 : SqMat 5 F3) i i =
        (a.1 : SqMat 5 F3) i i * (b.1 : SqMat 5 F3) i i := fun i => by
      change ((a.1 : SqMat 5 F3) * (b.1 : SqMat 5 F3)) i i = _
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_single i (fun k _ hki => ?_) (by simp)
      rcases lt_or_gt_of_ne hki with h | h
      · rw [a.2 i k h, zero_mul]
      · rw [b.2 k i h, mul_zero]
    rw [← map_mul]; refine congr_arg f3Sign (Units.ext ?_); change ((a * b : upperTri 5 F3).1 : SqMat 5 F3) 3 3 * ((a * b : upperTri 5 F3).1 : SqMat 5 F3) 4 4 = ((a.1 : SqMat 5 F3) 3 3 * (a.1 : SqMat 5 F3) 4 4) * ((b.1 : SqMat 5 F3) 3 3 * (b.1 : SqMat 5 F3) 4 4); rw [hdiag 3, hdiag 4]; ring

lemma card_W0_le_12 :
    open scoped Classical in
    (Finset.univ.filter fun s : Equiv.Perm (Fin 5) =>
      ∀ i : Fin 5, 3 ≤ i.1 ↔ 3 ≤ (s i).1).card ≤ 12 := by
  classical
  let W₀ := Finset.univ.filter fun s : Equiv.Perm (Fin 5) => ∀ i : Fin 5, 3 ≤ i.1 ↔ 3 ≤ (s i).1
  have h12 : Fintype.card (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 2)) = 12 := by
    decide
  rw [← h12, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun s =>
      if hs : ∀ i : Fin 5, 3 ≤ i.1 ↔ 3 ≤ (s i).1 then
        have hlt : ∀ i : Fin 5, i.1 < 3 ↔ (s i).1 < 3 := fun i => by have := hs i; omega
        have hltI : ∀ i : Fin 5, i.1 < 3 ↔ (s.symm i).1 < 3 := fun i => by
          have h1 := hlt (s.symm i); rw [s.apply_symm_apply] at h1; exact h1.symm
        ({ toFun := fun a => ⟨(s ⟨a.1, by omega⟩).1, (hlt ⟨a.1, by omega⟩).mp a.2⟩
           invFun := fun a => ⟨(s.symm ⟨a.1, by omega⟩).1, (hltI ⟨a.1, by omega⟩).mp a.2⟩
           left_inv := fun a => by ext; simp
           right_inv := fun a => by ext; simp },
         { toFun := fun b => ⟨(s ⟨b.1 + 3, by omega⟩).1 - 3, by
             have := (hs ⟨b.1 + 3, by omega⟩).mp (by dsimp; omega)
             have := (s ⟨b.1 + 3, by omega⟩).2; omega⟩
           invFun := fun b => ⟨(s.symm ⟨b.1 + 3, by omega⟩).1 - 3, by
             have h1 := hltI ⟨b.1 + 3, by omega⟩; dsimp at h1; omega
⟩
           left_inv := fun b => by
             ext; dsimp
             have he : (⟨(s ⟨b.1 + 3, by omega⟩).1 - 3 + 3, by omega⟩ : Fin 5) = s ⟨b.1 + 3, by omega⟩ := by
               ext; dsimp; have := (hs ⟨b.1 + 3, by omega⟩).mp (by dsimp; omega); omega
             rw [he, s.symm_apply_apply]; dsimp; omega
           right_inv := fun b => by
             ext; dsimp
             have he : (⟨(s.symm ⟨b.1 + 3, by omega⟩).1 - 3 + 3, by omega⟩ : Fin 5) = s.symm ⟨b.1 + 3, by omega⟩ := by
               ext; dsimp; have h1 := hltI ⟨b.1 + 3, by omega⟩; dsimp at h1; omega
             rw [he, s.apply_symm_apply]; dsimp; omega })
      else 1)
    (fun _ _ => Finset.mem_univ _)
    (fun s₁ h₁ s₂ h₂ heq => by
      have hs₁ := (Finset.mem_filter.mp h₁).2
      have hs₂ := (Finset.mem_filter.mp h₂).2
      change (if hs : _ then _ else _) = (if hs : _ then _ else _) at heq; rw [dif_pos hs₁, dif_pos hs₂] at heq
      ext i
      by_cases hi : i.1 < 3
      · have := congr_arg Fin.val (Equiv.congr_fun (congr_arg Prod.fst heq) ⟨i.1, hi⟩)
        exact this
      · have := congr_arg Fin.val (Equiv.congr_fun (congr_arg Prod.snd heq) ⟨i.1 - 3, by omega⟩)
        dsimp only at this
        have he1 : (⟨i.1 - 3 + 3, by omega⟩ : Fin 5) = i := Fin.ext (by dsimp; omega)
        have h12 : (s₁ ⟨i.1 - 3 + 3, by omega⟩).1 - 3 = (s₂ ⟨i.1 - 3 + 3, by omega⟩).1 - 3 :=
          congr_arg Fin.val (Equiv.congr_fun (congr_arg Prod.snd heq) ⟨i.1 - 3, by omega⟩)
        rw [he1] at h12; have h31 := (hs₁ i).mp (by omega); have h32 := (hs₂ i).mp (by omega)
        omega)

lemma finrank_range_map_le {m : ℕ} {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (f : K₁ →+* K₂) (M : SqMat m K₁) :
    Module.finrank K₂ (LinearMap.range (M.map f).mulVecLin) ≤
      Module.finrank K₁ (LinearMap.range M.mulVecLin) := by
  let b := Module.finBasis K₁ (LinearMap.range M.mulVecLin)
  let v : Fin (Module.finrank K₁ (LinearMap.range M.mulVecLin)) → Fin m → K₂ :=
    fun k i => f ((b k).1 i)
  have hsub : LinearMap.range (M.map f).mulVecLin ≤ Submodule.span K₂ (Set.range v) := by
    rintro _ ⟨y, rfl⟩
    have hy : y = ∑ j : Fin m, y j • Pi.single j 1 := by ext i; simp [Pi.single_apply]
    rw [hy, map_sum]; refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    have hcj : M.mulVec (Pi.single j 1) ∈ LinearMap.range M.mulVecLin := ⟨Pi.single j 1, rfl⟩
    have hrep := (b.sum_repr ⟨M.mulVec (Pi.single j 1), hcj⟩).symm
    have hvec : (M.map f).mulVec (Pi.single j 1) =
        ∑ k, f (b.repr ⟨M.mulVec (Pi.single j 1), hcj⟩ k) • v k := by
      ext i
      have hi := congr_arg (fun z : LinearMap.range M.mulVecLin => f (z.1 i)) hrep
      simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, SetLike.val_smul,
        Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at hi
      have hlhs : f (M.mulVec (Pi.single j 1) i) = (M.map f).mulVec (Pi.single j 1) i := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [← hlhs, hi]; simp [v]
    change (M.map f).mulVec (Pi.single j 1) ∈ _
    rw [hvec]; exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact (Submodule.finrank_mono hsub).trans ((finrank_range_le_card v).trans (by simp))

lemma finrank_range_conj {m : ℕ} {K : Type*} [Field K]
    (g : GLn m K) (M : SqMat m K) :
    Module.finrank K (LinearMap.range ((g : SqMat m K) * M *
        ((g⁻¹ : GLn m K) : SqMat m K)).mulVecLin) =
      Module.finrank K (LinearMap.range M.mulVecLin) := by
  have hgv : (g : SqMat m K) * ((g⁻¹ : GLn m K) : SqMat m K) = 1 := g.val_inv
  have hgiv : ((g⁻¹ : GLn m K) : SqMat m K) * (g : SqMat m K) = 1 := g.inv_val
  have heq : LinearMap.range ((g : SqMat m K) * M *
      ((g⁻¹ : GLn m K) : SqMat m K)).mulVecLin =
      LinearMap.range ((g : SqMat m K).mulVecLin.comp
        (LinearMap.range M.mulVecLin).subtype) := by
    ext z; simp only [LinearMap.mem_range, LinearMap.comp_apply, Submodule.coe_subtype,
      Subtype.exists, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨M.mulVec (((g⁻¹ : GLn m K) : Matrix _ _ K).mulVec x), ⟨_, rfl⟩, by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨(g : Matrix _ _ K).mulVec y, by
        simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]⟩
  rw [heq]
  refine (LinearEquiv.ofInjective _ fun a b h => Subtype.ext ?_).finrank_eq.symm
  have h1 := congr_arg ((g⁻¹ : GLn m K) : SqMat m K).mulVec h
  simpa [Matrix.mulVec_mulVec] using h1

lemma gl2_unip_in_closure (u : GLn 2 K3)
    (hN2 : ((u : SqMat 2 K3) - 1) ^ 2 = 0) :
    (blockEquivL5 K3 (1, u)) ∈
      zariskiClosure (L5 K3) (conjClass (blockEquivL5 K3 (1, transv 0 1 (by decide) 1))) := by
  let N : SqMat 2 K3 := (u : SqMat 2 K3) - 1
  by_cases hN0 : N = 0
  · have hu1 : u = 1 := by ext a b; exact congr_fun (congr_fun (sub_eq_zero.mp hN0) a) b
    subst hu1
    let γ : K3 → L5 K3 := fun t => blockEquivL5 K3 (1, transv 0 1 (by decide) t)
    have hγ0 : γ 0 = blockEquivL5 K3 (1, 1) := by
      refine congr_arg (blockEquivL5 K3) (Prod.ext rfl ?_); apply Units.ext; ext a b; simp [transv]
    rw [← hγ0]
    refine mem_zariskiClosure_of_curve (L5 K3) γ (fun t ht => ?_) (fun i j => ?_) (fun t => ?_)
    · let d : GLn 2 K3 := diagGL ![Units.mk0 t ht, 1]
      refine ⟨blockEquivL5 K3 (1, d), ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul]; refine congr_arg (blockEquivL5 K3) (Prod.ext (by simp) ?_)
      ext a b
      let u2 : Fin 2 → K3ˣ := ![Units.mk0 t ht, 1]
      let M2 : SqMat 2 K3 := 1 + Matrix.single 0 1 1
      have hM : ((d * transv 0 1 (by decide) 1 * d⁻¹ : GLn 2 K3) : SqMat 2 K3) =
          Matrix.diagonal (fun k => (u2 k : K3)) * M2 * Matrix.diagonal (fun k => (((u2 k)⁻¹ : K3ˣ) : K3)) := rfl
      dsimp only [Prod.mk_mul_mk, Prod.inv_mk]; rw [hM, Matrix.mul_diagonal, Matrix.diagonal_mul]
      change (1 : SqMat 2 K3) a b + (Matrix.single (0 : Fin 2) 1 t : SqMat 2 K3) a b = _
      fin_cases a <;> fin_cases b <;> simp [u2, M2, ht]
    · refine ⟨Polynomial.C ((blockEquivL5 K3 (1, 1)).1 i j) +
          Polynomial.C ((if i = 3 ∧ j = 4 then (1 : K3) else 0)) * Polynomial.X, fun t => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [γ, blockEquivL5, blockMat, split5, transv]
    · have hinv : (γ t).1⁻¹ = (blockEquivL5 K3 (1, transv 0 1 (by decide) (-t))).1 := by
        change ((γ t)⁻¹ : L5 K3).1 = _
        have hti : (transv (0 : Fin 2) 1 (by decide) t)⁻¹ = transv 0 1 (by decide) (-t) := by apply Units.ext; rfl
        have h1 : (γ t)⁻¹ = blockEquivL5 K3 (1, transv 0 1 (by decide) (-t)) := by
          change (blockEquivL5 K3 (1, transv 0 1 (by decide) t))⁻¹ = _; rw [← map_inv]; exact congr_arg (blockEquivL5 K3) (Prod.ext inv_one hti)
        exact congr_arg (fun z : L5 K3 => z.1) h1
      rw [hinv]
      have hup : ((blockEquivL5 K3 (1, transv 0 1 (by decide) (-t))).1 :
          SqMat 5 K3).BlockTriangular id := fun i j hji => by
        fin_cases i <;> fin_cases j <;> simp at hji <;>
          simp [blockEquivL5, blockMat, split5, transv]
      rw [Matrix.det_of_isUpperTriangular hup]
      exact Finset.prod_eq_one fun i _ => by
        fin_cases i <;> simp [blockEquivL5, blockMat, split5, transv]
  · refine subset_zariskiClosure (L5 K3) _ ?_
    obtain ⟨v₁, hv₁⟩ : ∃ v₁ : Fin 2 → K3, N.mulVec v₁ ≠ 0 := by
      by_contra hall; push Not at hall
      apply hN0; ext i j; have h := congr_fun (hall (Pi.single j (1 : K3))) i; simpa [Matrix.mulVec_single] using h
    let v₀ := N.mulVec v₁
    have hk0 : N.mulVec v₀ = 0 := by dsimp [v₀]; rw [Matrix.mulVec_mulVec, ← sq, hN2, Matrix.zero_mulVec]
    have hli : LinearIndependent K3 ![v₀, v₁] := by
      rw [LinearIndependent.pair_iff]; intro a b hab
      have h1 : b • v₀ = 0 := by
        have := congr_arg N.mulVec hab
        rwa [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hk0, smul_zero, zero_add, Matrix.mulVec_zero] at this
      have hb : b = 0 := (smul_eq_zero.mp h1).resolve_right hv₁
      rw [hb, zero_smul, add_zero] at hab
      exact ⟨(smul_eq_zero.mp hab).resolve_right hv₁, hb⟩
    let bas := Module.Basis.mk hli
      (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli).trans (by simp))).ge
    rcases conj_of_basis_action u (transv 0 1 (by decide) 1) bas (fun j => by
      have hbas : ∀ k, bas k = ![v₀, v₁] k := Module.Basis.mk_apply hli _
      have ht : ((transv 0 1 (by decide) (1 : K3) : GLn 2 K3) : SqMat 2 K3) - 1 =
          Matrix.single 0 1 1 := add_sub_cancel_left _ _
      change N.mulVec (bas j) = _
      rw [ht, hbas j]; simp only [hbas]; rw [Fin.sum_univ_two]
      fin_cases j
      · simp [hk0]
      · simp [v₀]) with ⟨g, hg⟩
    exact ⟨blockEquivL5 K3 (1, g), by rw [← map_inv, ← map_mul, ← map_mul]; refine congr_arg (blockEquivL5 K3) (Prod.ext (by simp) hg)⟩

lemma gl3_unip_rk1_in_closure (u : GLn 3 K3)
    (hrk1 : Module.finrank K3 (LinearMap.range ((u : SqMat 3 K3) - 1).mulVecLin) ≤ 1)
    (hN2 : ((u : SqMat 3 K3) - 1) ^ 2 = 0) :
    (blockEquivL5 K3 (u, 1)) ∈
      zariskiClosure (L5 K3) (conjClass (blockEquivL5 K3 (transv 0 1 (by decide) 1, 1))) := by
  let N : SqMat 3 K3 := (u : SqMat 3 K3) - 1
  by_cases hN0 : N = 0
  · have hu1 : u = 1 := by ext a b; exact congr_fun (congr_fun (sub_eq_zero.mp hN0) a) b
    subst hu1
    let γ : K3 → L5 K3 := fun t => blockEquivL5 K3 (transv 0 1 (by decide) t, 1)
    have hγ0 : γ 0 = blockEquivL5 K3 (1, 1) := by
      refine congr_arg (blockEquivL5 K3) (Prod.ext ?_ rfl); apply Units.ext; ext a b; simp [transv]
    rw [← hγ0]
    refine mem_zariskiClosure_of_curve (L5 K3) γ (fun t ht => ?_) (fun i j => ?_) (fun t => ?_)
    · let d : GLn 3 K3 := diagGL ![Units.mk0 t ht, 1, 1]
      refine ⟨blockEquivL5 K3 (d, 1), ?_⟩
      rw [← map_inv, ← map_mul, ← map_mul]; refine congr_arg (blockEquivL5 K3) (Prod.ext ?_ (by simp))
      ext a b
      let u3 : Fin 3 → K3ˣ := ![Units.mk0 t ht, 1, 1]
      let M3 : SqMat 3 K3 := 1 + Matrix.single 0 1 1
      have hM : ((d * transv 0 1 (by decide) 1 * d⁻¹ : GLn 3 K3) : SqMat 3 K3) =
          Matrix.diagonal (fun k => (u3 k : K3)) * M3 * Matrix.diagonal (fun k => (((u3 k)⁻¹ : K3ˣ) : K3)) := rfl
      dsimp only [Prod.mk_mul_mk, Prod.inv_mk]; rw [hM, Matrix.mul_diagonal, Matrix.diagonal_mul]
      change (1 : SqMat 3 K3) a b + (Matrix.single (0 : Fin 3) 1 t : SqMat 3 K3) a b = _
      fin_cases a <;> fin_cases b <;> simp [u3, M3, ht]
    · refine ⟨Polynomial.C ((blockEquivL5 K3 (1, 1)).1 i j) +
          Polynomial.C ((if i = 0 ∧ j = 1 then (1 : K3) else 0)) * Polynomial.X, fun t => ?_⟩
      fin_cases i <;> fin_cases j <;> simp [γ, blockEquivL5, blockMat, split5, transv]
    · have hinv : (γ t).1⁻¹ = (blockEquivL5 K3 (transv 0 1 (by decide) (-t), 1)).1 := by
        change ((γ t)⁻¹ : L5 K3).1 = _
        have hti : (transv (0 : Fin 3) 1 (by decide) t)⁻¹ = transv 0 1 (by decide) (-t) := by apply Units.ext; rfl
        have h1 : (γ t)⁻¹ = blockEquivL5 K3 (transv 0 1 (by decide) (-t), 1) := by
          change (blockEquivL5 K3 (transv 0 1 (by decide) t, 1))⁻¹ = _; rw [← map_inv]; exact congr_arg (blockEquivL5 K3) (Prod.ext hti inv_one)
        exact congr_arg (fun z : L5 K3 => z.1) h1
      have hup : ((blockEquivL5 K3 (transv 0 1 (by decide) (-t), 1)).1 :
          SqMat 5 K3).BlockTriangular id := fun i j hji => by
        fin_cases i <;> fin_cases j <;> simp at hji <;>
          simp [blockEquivL5, blockMat, split5, transv]
      rw [hinv, Matrix.det_of_isUpperTriangular hup]
      exact Finset.prod_eq_one fun i _ => by
        fin_cases i <;> simp [blockEquivL5, blockMat, split5, transv]
  · refine subset_zariskiClosure (L5 K3) _ ?_
    obtain ⟨v₁, hv₁⟩ : ∃ v₁ : Fin 3 → K3, N.mulVec v₁ ≠ 0 := by
      by_contra hall; push Not at hall
      apply hN0; ext i j; have h := congr_fun (hall (Pi.single j (1 : K3))) i; simpa [Matrix.mulVec_single] using h
    let v₀ := N.mulVec v₁
    have hrk_eq : Module.finrank K3 (LinearMap.range N.mulVecLin) = 1 := by
      have : Nontrivial (LinearMap.range N.mulVecLin) :=
        ⟨⟨⟨v₀, v₁, rfl⟩, 0, fun h => hv₁ (congr_arg Subtype.val h)⟩⟩
      have : Nontrivial (LinearMap.range N.mulVecLin) := ⟨⟨0, ⟨v₀, v₁, rfl⟩, fun h => hv₁ (congr_arg Subtype.val h).symm⟩⟩
      have hpos : 0 < Module.finrank K3 (LinearMap.range N.mulVecLin) := Module.finrank_pos
      exact le_antisymm hrk1 hpos
    have hker2 : Module.finrank K3 (LinearMap.ker N.mulVecLin) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
      rw [Module.finrank_fin_fun] at hrn; omega
    have hk0 : v₀ ∈ LinearMap.ker N.mulVecLin := by
      change N.mulVec v₀ = 0; dsimp [v₀]; rw [Matrix.mulVec_mulVec, ← sq, hN2, Matrix.zero_mulVec]
    let L0 : Submodule K3 (LinearMap.ker N.mulVecLin) := Submodule.span K3 {⟨v₀, hk0⟩}
    obtain ⟨v₂k, hv₂k_ker, hv₂k_not⟩ : ∃ (v₂ : Fin 3 → K3) (hv : v₂ ∈ LinearMap.ker N.mulVecLin), (⟨v₂, hv⟩ : LinearMap.ker N.mulVecLin) ∉ L0 := by
      by_contra hall; push Not at hall
      have htop : L0 = ⊤ := top_le_iff.mp fun x _ => hall x.1 x.2
      have h1 : Module.finrank K3 L0 = 1 := finrank_span_singleton fun h => hv₁ (congr_arg Subtype.val h)
      rw [htop, finrank_top, hker2] at h1; omega
    have hRspan : LinearMap.range N.mulVecLin = Submodule.span K3 {v₀} :=
      (Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr (⟨v₁, rfl⟩ : v₀ ∈ LinearMap.range N.mulVecLin))
        ((finrank_span_singleton hv₁).trans hrk_eq.symm)).symm
    have hli3 : LinearIndependent K3 ![v₀, v₁, v₂k] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hexp : c 0 • v₀ + c 1 • v₁ + c 2 • v₂k = 0 := by
        simpa [Fin.sum_univ_three, add_assoc] using hc
      have h1 : c 1 • v₀ = 0 := by
        have := congr_arg N.mulVec hexp
        have hk0' : N.mulVec v₀ = 0 := hk0; have hk2' : N.mulVec v₂k = 0 := hv₂k_ker
        simpa [Matrix.mulVec_add, Matrix.mulVec_smul, hk0', hk2', v₀] using this
      have hc1 : c 1 = 0 := (smul_eq_zero.mp h1).resolve_right hv₁
      rw [hc1, zero_smul, add_zero] at hexp
      have hc2 : c 2 = 0 := by
        by_contra hne; apply hv₂k_not
        refine Submodule.mem_span_singleton.mpr ⟨-(c 2)⁻¹ * c 0, Subtype.ext ?_⟩
        have he : c 2 • v₂k = -(c 0 • v₀) := eq_neg_of_add_eq_zero_right hexp
        have := congr_arg ((c 2)⁻¹ • ·) he
        simpa [smul_smul, inv_mul_cancel₀ hne, neg_mul] using this.symm
      rw [hc2, zero_smul, add_zero] at hexp
      have hc0 : c 0 = 0 := (smul_eq_zero.mp hexp).resolve_right hv₁
      intro i; fin_cases i; exacts [hc0, hc1, hc2]
    let bas := Module.Basis.mk hli3
      (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hli3).trans (by simp))).ge
    rcases conj_of_basis_action u (transv 0 1 (by decide) 1) bas (fun j => by
      have hbas : ∀ k, bas k = ![v₀, v₁, v₂k] k := Module.Basis.mk_apply hli3 _
      have ht : ((transv 0 1 (by decide) (1 : K3) : GLn 3 K3) : SqMat 3 K3) - 1 =
          Matrix.single 0 1 1 := add_sub_cancel_left _ _
      have hk0' : N.mulVec v₀ = 0 := hk0; have hk2' : N.mulVec v₂k = 0 := hv₂k_ker
      change N.mulVec (bas j) = _
      rw [ht, hbas j]; simp only [hbas]; rw [Fin.sum_univ_three]
      fin_cases j
      · simp [hk0']
      · simp [v₀]
      · simp [hk2']) with ⟨g, hg⟩
    exact ⟨blockEquivL5 K3 (g, 1), by rw [← map_inv, ← map_mul, ← map_mul]; refine congr_arg (blockEquivL5 K3) (Prod.ext hg (by simp))⟩

noncomputable def WSt3 : Type := exists_st3Rep.choose

local instance : AddCommGroup WSt3 := exists_st3Rep.choose_spec.choose

local instance : Module ℂ WSt3 := exists_st3Rep.choose_spec.choose_spec.choose

local instance : FiniteDimensional ℂ WSt3 := exists_st3Rep.choose_spec.choose_spec.choose_spec.choose

local instance : Nontrivial WSt3 := exists_st3Rep.choose_spec.choose_spec.choose_spec.choose_spec.choose

noncomputable def st3Rep : Representation ℂ (GLn 3 F3) WSt3 :=
  exists_st3Rep.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose

lemma st3Rep_form1 (g : GLn 3 F3) :
    LinearMap.trace ℂ WSt3 (st3Rep g) =
      LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 g) -
        (1 + 2 * LinearMap.trace ℂ _ (v21Rep g)) :=
  exists_st3Rep.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1 g

lemma st3Rep_form2 (g : GLn 3 F3) :
    LinearMap.trace ℂ WSt3 (st3Rep g) =
      LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 g) -
        LinearMap.trace ℂ _ (permRep (GLn 3 F3) (Line 3) g) -
        LinearMap.trace ℂ _ (permRep (GLn 3 F3) Plane3 g) + 1 :=
  exists_st3Rep.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2 g

lemma norm_st3Rep :
    (∑ g : GLn 3 F3, LinearMap.trace ℂ WSt3 (st3Rep g) *
      LinearMap.trace ℂ WSt3 (st3Rep g⁻¹)) = (Fintype.card (GLn 3 F3) : ℂ) := by
  let m3 : Fin 3 → ℕ := ![1, 2, 1]
  let χ3 : Fin 3 → GLn 3 F3 → ℂ :=
    ![fun g => LinearMap.trace ℂ ℂ (trivRep (GLn 3 F3) g),
      fun g => LinearMap.trace ℂ _ (v21Rep g),
      fun g => LinearMap.trace ℂ WSt3 (st3Rep g)]
  have hsum : ∀ g : GLn 3 F3,
      LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 g) = ∑ i : Fin 3, (m3 i : ℂ) * χ3 i g := fun g => by
    rw [Fin.sum_univ_three]
    change _ = (1 : ℕ) * LinearMap.trace ℂ ℂ (trivRep (GLn 3 F3) g) +
      (2 : ℕ) * LinearMap.trace ℂ _ (v21Rep g) + (1 : ℕ) * LinearMap.trace ℂ WSt3 (st3Rep g)
    rw [trace_trivRep, st3Rep_form1 g]; push_cast; ring
  have hself : ∀ i : Fin 3, ∃ n : ℕ, 1 ≤ n ∧
      (∑ g : GLn 3 F3, χ3 i g * χ3 i g⁻¹) = (Fintype.card (GLn 3 F3) : ℂ) * (n : ℂ) := fun i => by
    match i with
    | ⟨0, _⟩ => exact ⟨1, le_rfl, by rw [Nat.cast_one, mul_one]; exact norm_trivRep (GLn 3 F3)⟩
    | ⟨1, _⟩ => exact ⟨1, le_rfl, by rw [Nat.cast_one, mul_one]; exact norm_v21Rep⟩
    | ⟨2, _⟩ => exact finrank_intertwiners_pos (V := WSt3) st3Rep
  have hcross : ∀ i j : Fin 3, ∃ c : ℕ,
      (∑ g : GLn 3 F3, χ3 i g * χ3 j g⁻¹) = (Fintype.card (GLn 3 F3) : ℂ) * (c : ℂ) := fun i j => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact sum_trace_mul_inv_nonneg_nat (trivRep (GLn 3 F3)) (trivRep (GLn 3 F3))
    | ⟨0, _⟩, ⟨1, _⟩ => exact sum_trace_mul_inv_nonneg_nat (trivRep (GLn 3 F3)) v21Rep
    | ⟨0, _⟩, ⟨2, _⟩ => exact sum_trace_mul_inv_nonneg_nat (trivRep (GLn 3 F3)) st3Rep
    | ⟨1, _⟩, ⟨0, _⟩ => exact sum_trace_mul_inv_nonneg_nat v21Rep (trivRep (GLn 3 F3))
    | ⟨1, _⟩, ⟨1, _⟩ => exact sum_trace_mul_inv_nonneg_nat v21Rep v21Rep
    | ⟨1, _⟩, ⟨2, _⟩ => exact sum_trace_mul_inv_nonneg_nat v21Rep st3Rep
    | ⟨2, _⟩, ⟨0, _⟩ => exact sum_trace_mul_inv_nonneg_nat st3Rep (trivRep (GLn 3 F3))
    | ⟨2, _⟩, ⟨1, _⟩ => exact sum_trace_mul_inv_nonneg_nat st3Rep v21Rep
    | ⟨2, _⟩, ⟨2, _⟩ => exact sum_trace_mul_inv_nonneg_nat st3Rep st3Rep
  have hub : ∃ B : ℝ,
      (∑ g : GLn 3 F3, LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 g) *
        LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 g⁻¹)) = (B : ℂ) ∧
      B ≤ (Fintype.card (GLn 3 F3) : ℝ) * (∑ i : Fin 3, ((m3 i ^ 2 : ℕ) : ℝ)) := by
    rcases norm_permRep_flag3_le with ⟨B, hB, hBle⟩
    refine ⟨B, hB, hBle.trans (le_of_eq ?_)⟩
    have h6 : (∑ i : Fin 3, ((m3 i ^ 2 : ℕ) : ℝ)) = 6 := by
      rw [Fin.sum_univ_three]; dsimp [m3]; norm_num
    rw [h6]
  exact @norm_one_of_decomp_bound (GLn 3 F3) _ _ 3 m3 χ3
    (fun g => LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 g)) hsum hself hcross hub 2 (by dsimp [m3]; omega)

local instance instNontrivialZS3 : Nontrivial (zeroSumSub (Line 3)) := by
  have : Nonempty (Line 3) := ⟨stdLine 3⟩
  have hd : Module.finrank ℂ (zeroSumSub (Line 3)) = 12 := by
    have := finrank_zeroSumSub (Line 3); rw [card_line3] at this; omega
  exact Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)

local instance instNontrivialZS2 : Nontrivial (zeroSumSub (Line 2)) := by
  refine ⟨⟨0, ⟨fun L => if L = stdLine 2 then 1 else if L = altLine 2 le_rfl then -1 else 0, ?_⟩, ?_⟩⟩
  · have hne : stdLine 2 ≠ altLine 2 le_rfl := stdLine_ne_altLine 2 le_rfl
    have hsub : ({stdLine 2, altLine 2 le_rfl} : Finset (Line 2)) ⊆ Finset.univ := Finset.subset_univ _
    change (∑ x : Line 2, (if x = stdLine 2 then (1 : ℂ) else if x = altLine 2 le_rfl then -1 else 0)) = 0
    rw [← Finset.sum_subset hsub, Finset.sum_pair hne]
    · simp [hne.symm]
    · intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx; simp [hx.1, hx.2]
  · intro h; have := congr_fun (congr_arg Subtype.val h) (stdLine 2); norm_num at this

lemma nontrivial_mat_of_pos {d₁ d₂ : ℕ} (h₁ : 0 < d₁) (h₂ : 0 < d₂) :
    Nontrivial (Matrix (Fin d₁) (Fin d₂) ℂ) :=
  ⟨⟨0, Matrix.single ⟨0, h₁⟩ ⟨0, h₂⟩ 1, fun h =>
    (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using (congr_fun (congr_fun h ⟨0, h₁⟩) ⟨0, h₂⟩).symm)⟩⟩
noncomputable abbrev l0Rep := extProdRep (trivRep (GLn 3 F3)) (trivRep (GLn 2 F3))
noncomputable abbrev l1Rep := extProdRep v21Rep (trivRep (GLn 2 F3))
noncomputable abbrev l2Rep := extProdRep st3Rep (trivRep (GLn 2 F3))
noncomputable abbrev l3Rep := extProdRep (trivRep (GLn 3 F3)) st2Rep
noncomputable abbrev l4Rep := extProdRep v21Rep st2Rep
noncomputable abbrev l5Rep := extProdRep st3Rep st2Rep

noncomputable def piB5 : Representation ℂ (upperTri 5 F3) ℂ where
  toFun b := (phiB5 b : ℂ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_comm]

def m6Vec : Fin 6 → ℕ := ![1, 2, 1, 1, 2, 1]

noncomputable def chi6Vec : Fin 6 → GLn 5 F3 → ℂ :=
  ![fun g => LinearMap.trace ℂ _ (indRep (P5 F3) ((twistRep thetaF3 l0Rep).comp projP5F3) g),
    fun g => LinearMap.trace ℂ _ (indRep (P5 F3) ((twistRep thetaF3 l1Rep).comp projP5F3) g),
    fun g => LinearMap.trace ℂ _ (indRep (P5 F3) ((twistRep thetaF3 l2Rep).comp projP5F3) g),
    fun g => LinearMap.trace ℂ _ (indRep (P5 F3) ((twistRep thetaF3 l3Rep).comp projP5F3) g),
    fun g => LinearMap.trace ℂ _ (indRep (P5 F3) ((twistRep thetaF3 l4Rep).comp projP5F3) g),
    fun g => LinearMap.trace ℂ _ (indRep (P5 F3) ((twistRep thetaF3 l5Rep).comp projP5F3) g)]

lemma indB5_key (g : GLn 5 F3) (y : GLn 3 F3 × GLn 2 F3) (x : GLn 5 F3) :
    (if hx : x * g * x⁻¹ ∈ P5 F3 then
        if y.1 * (projP5F3 ⟨x * g * x⁻¹, hx⟩).1 * y.1⁻¹ ∈ upperTri 3 F3 ∧
           y.2 * (projP5F3 ⟨x * g * x⁻¹, hx⟩).2 * y.2⁻¹ ∈ upperTri 2 F3 then
          (thetaF3 (projP5F3 ⟨x * g * x⁻¹, hx⟩) : ℂ)
        else 0
      else 0) =
      (if hb : ((blockEquivL5 F3 y).1 * x) * g * ((blockEquivL5 F3 y).1 * x)⁻¹ ∈ upperTri 5 F3 then
        (phiB5 ⟨_, hb⟩ : ℂ)
      else 0)  := by
    let ly := (blockEquivL5 F3 y).1
    have hlyP : ly ∈ P5 F3 := fun i j hi hj => (blockEquivL5 F3 y).2 i j (by omega)
    have hgrp : (ly * x) * g * (ly * x)⁻¹ = ly * (x * g * x⁻¹) * ly⁻¹ := by group
    have hPiff : x * g * x⁻¹ ∈ P5 F3 ↔ (ly * x) * g * (ly * x)⁻¹ ∈ P5 F3 := by
      rw [hgrp]; exact ⟨fun h => (P5 F3).mul_mem ((P5 F3).mul_mem hlyP h) ((P5 F3).inv_mem hlyP),
        fun h => by simpa [mul_assoc] using (P5 F3).mul_mem ((P5 F3).mul_mem ((P5 F3).inv_mem hlyP) h) hlyP⟩
    have hproj_ly : projP5F3 ⟨ly, hlyP⟩ = y := (blockEquivL5 F3).left_inv y
    by_cases hx : x * g * x⁻¹ ∈ P5 F3
    · rw [dif_pos hx]
      have hx' : (ly * x) * g * (ly * x)⁻¹ ∈ P5 F3 := hPiff.mp hx
      have hpr : projP5F3 ⟨(ly * x) * g * (ly * x)⁻¹, hx'⟩ =
          y * projP5F3 ⟨x * g * x⁻¹, hx⟩ * y⁻¹ := by
        have : (⟨(ly * x) * g * (ly * x)⁻¹, hx'⟩ : P5 F3) =
            ⟨ly, hlyP⟩ * ⟨x * g * x⁻¹, hx⟩ * ⟨ly, hlyP⟩⁻¹ := Subtype.ext hgrp
        rw [this, map_mul, map_mul, map_inv, hproj_ly]
      have hBiff : (y.1 * (projP5F3 ⟨x * g * x⁻¹, hx⟩).1 * y.1⁻¹ ∈ upperTri 3 F3 ∧
          y.2 * (projP5F3 ⟨x * g * x⁻¹, hx⟩).2 * y.2⁻¹ ∈ upperTri 2 F3) ↔
          (ly * x) * g * (ly * x)⁻¹ ∈ upperTri 5 F3 := by
        change ((y * projP5F3 ⟨x * g * x⁻¹, hx⟩ * y⁻¹).1 ∈ upperTri 3 F3 ∧
          (y * projP5F3 ⟨x * g * x⁻¹, hx⟩ * y⁻¹).2 ∈ upperTri 2 F3) ↔ _
        rw [← hpr]
        set z := (ly * x) * g * (ly * x)⁻¹
        constructor
        · rintro ⟨h1, h2⟩ i j hji
          have hlt : j.1 < i.1 := hji
          by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
          · exact h1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (Fin.lt_def.mpr hlt)
          · omega
          · exact hx' i j (by omega) hj
          · have := h2 ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
            change (z : SqMat 5 F3) ⟨i.1 - 3 + 3, by omega⟩ ⟨j.1 - 3 + 3, by omega⟩ = 0 at this
            have hi' : (⟨i.1 - 3 + 3, by omega⟩ : Fin 5) = i := Fin.ext (by dsimp; omega)
            have hj' : (⟨j.1 - 3 + 3, by omega⟩ : Fin 5) = j := Fin.ext (by dsimp; omega)
            rwa [hi', hj'] at this
        · intro hB; exact ⟨fun r s hrs => hB ⟨r.1, by omega⟩ ⟨s.1, by omega⟩ (Fin.lt_def.mpr hrs),
            fun r s hrs => hB ⟨r.1 + 3, by omega⟩ ⟨s.1 + 3, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))⟩
      by_cases hcond : y.1 * (projP5F3 ⟨x * g * x⁻¹, hx⟩).1 * y.1⁻¹ ∈ upperTri 3 F3 ∧
          y.2 * (projP5F3 ⟨x * g * x⁻¹, hx⟩).2 * y.2⁻¹ ∈ upperTri 2 F3
      · have hb := hBiff.mp hcond
        rw [if_pos hcond, dif_pos hb]; apply congr_arg (fun z : ℂˣ => (z : ℂ))
        have hdet_eq : GeneralLinearGroup.det (projP5F3 ⟨x * g * x⁻¹, hx⟩).2 =
            GeneralLinearGroup.det (projP5F3 ⟨_, hx'⟩).2 := by
          have hpr2 : (projP5F3 ⟨_, hx'⟩).2 = y.2 * (projP5F3 ⟨x * g * x⁻¹, hx⟩).2 * y.2⁻¹ := congr_arg Prod.snd hpr
          rw [hpr2, map_mul, map_mul, map_inv]
          have hcomm : ∀ (a b : F3ˣ), b = a * b * a⁻¹ := fun a b => by rw [mul_comm a b, mul_assoc, mul_inv_cancel, mul_one]
          exact hcomm _ _
        change f3Sign (GeneralLinearGroup.det (projP5F3 ⟨x * g * x⁻¹, hx⟩).2) = phiB5 ⟨_, hb⟩
        rw [hdet_eq]; apply congr_arg f3Sign; apply Units.ext
        have hup2 : ((projP5F3 ⟨_, hx'⟩).2 : SqMat 2 F3).BlockTriangular id :=
          fun r s hrs => by have hlt : s.1 < r.1 := hrs; exact hb ⟨r.1 + 3, by omega⟩ ⟨s.1 + 3, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
        change ((projP5F3 ⟨_, hx'⟩).2 : SqMat 2 F3).det = _
        rw [Matrix.det_of_isUpperTriangular hup2, Fin.prod_univ_two]; rfl
      · rw [if_neg hcond, dif_neg (mt hBiff.mpr hcond)]
    · have hnb : (ly * x) * g * (ly * x)⁻¹ ∉ upperTri 5 F3 := fun hb =>
        hx (hPiff.mpr fun i j hi hj => hb i j (Fin.lt_def.mpr (by omega)))
      rw [dif_neg hx, dif_neg hnb]

lemma indB5_trace_decomp (g : GLn 5 F3) :
    LinearMap.trace ℂ _ (indRep (upperTri 5 F3) piB5 g) =
      ∑ i : Fin 6, (m6Vec i : ℂ) * chi6Vec i g := by
  have hst3_f1 := st3Rep_form1
  let l0 := l0Rep; let l1 := l1Rep; let l2 := l2Rep; let l3 := l3Rep; let l4 := l4Rep; let l5 := l5Rep
  let pRep0 := (twistRep thetaF3 l0).comp projP5F3
  let pRep1 := (twistRep thetaF3 l1).comp projP5F3
  let pRep2 := (twistRep thetaF3 l2).comp projP5F3
  let pRep3 := (twistRep thetaF3 l3).comp projP5F3
  let pRep4 := (twistRep thetaF3 l4).comp projP5F3
  let pRep5 := (twistRep thetaF3 l5).comp projP5F3
  let R0 := indRep (P5 F3) pRep0; let R1 := indRep (P5 F3) pRep1; let R2 := indRep (P5 F3) pRep2
  let R3 := indRep (P5 F3) pRep3; let R4 := indRep (P5 F3) pRep4; let R5 := indRep (P5 F3) pRep5
  let πB5 := piB5; let m6 := m6Vec; let χ6 := chi6Vec
  have hLsum : ∀ q : GLn 3 F3 × GLn 2 F3,
      1 * LinearMap.trace ℂ _ (l0 q) + 2 * LinearMap.trace ℂ _ (l1 q) +
      1 * LinearMap.trace ℂ _ (l2 q) + 1 * LinearMap.trace ℂ _ (l3 q) +
      2 * LinearMap.trace ℂ _ (l4 q) + 1 * LinearMap.trace ℂ _ (l5 q) =
      LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 q.1) *
        LinearMap.trace ℂ _ (permRep (GLn 2 F3) (Line 2) q.2) := fun q => by
    simp only [l0, l1, l2, l3, l4, l5, l0Rep, l1Rep, l2Rep, l3Rep, l4Rep, l5Rep, trace_extProdRep, trace_trivRep, hst3_f1 q.1,
      st2Rep, trace_zeroSumRep (Γ := GLn 2 F3), ← trace_permRep (X := Line 2) q.2]
    ring
  have hB3ne : (Fintype.card (upperTri 3 F3) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hB2ne : (Fintype.card (upperTri 2 F3) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hP5ne : (Fintype.card (P5 F3) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hB5ne : (Fintype.card (upperTri 5 F3) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hUne : (Fintype.card (U5 F3) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hL3ne : (Fintype.card (GLn 3 F3) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hL2ne : (Fintype.card (GLn 2 F3) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [Fin.sum_univ_six, m6Vec, chi6Vec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    trace_indRep]
  change _ = ((1 : ℕ) : ℂ) * _ + ((2 : ℕ) : ℂ) * _ + ((1 : ℕ) : ℂ) * _ + ((1 : ℕ) : ℂ) * _ + ((2 : ℕ) : ℂ) * _ + ((1 : ℕ) : ℂ) * _
  push_cast
  have hrhs1 : (Fintype.card (P5 F3) : ℂ)⁻¹ *
      ∑ x : GLn 5 F3,
        (if hx : x * g * x⁻¹ ∈ P5 F3 then
          (thetaF3 (projP5F3 ⟨x * g * x⁻¹, hx⟩) : ℂ) *
            (LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 (projP5F3 ⟨x * g * x⁻¹, hx⟩).1) *
             LinearMap.trace ℂ _ (permRep (GLn 2 F3) (Line 2) (projP5F3 ⟨x * g * x⁻¹, hx⟩).2))
        else 0) =
      1 * ((Fintype.card (P5 F3) : ℂ)⁻¹ * ∑ x, if hx : x * g * x⁻¹ ∈ P5 F3 then LinearMap.trace ℂ _ (pRep0 ⟨_, hx⟩) else 0) +
      2 * ((Fintype.card (P5 F3) : ℂ)⁻¹ * ∑ x, if hx : x * g * x⁻¹ ∈ P5 F3 then LinearMap.trace ℂ _ (pRep1 ⟨_, hx⟩) else 0) +
      1 * ((Fintype.card (P5 F3) : ℂ)⁻¹ * ∑ x, if hx : x * g * x⁻¹ ∈ P5 F3 then LinearMap.trace ℂ _ (pRep2 ⟨_, hx⟩) else 0) +
      1 * ((Fintype.card (P5 F3) : ℂ)⁻¹ * ∑ x, if hx : x * g * x⁻¹ ∈ P5 F3 then LinearMap.trace ℂ _ (pRep3 ⟨_, hx⟩) else 0) +
      2 * ((Fintype.card (P5 F3) : ℂ)⁻¹ * ∑ x, if hx : x * g * x⁻¹ ∈ P5 F3 then LinearMap.trace ℂ _ (pRep4 ⟨_, hx⟩) else 0) +
      1 * ((Fintype.card (P5 F3) : ℂ)⁻¹ * ∑ x, if hx : x * g * x⁻¹ ∈ P5 F3 then LinearMap.trace ℂ _ (pRep5 ⟨_, hx⟩) else 0) := by
    have hfact : ∀ (s0 s1 s2 s3 s4 s5 c : ℂ),
        1 * (c * s0) + 2 * (c * s1) + 1 * (c * s2) + 1 * (c * s3) + 2 * (c * s4) + 1 * (c * s5) =
        c * (1 * s0 + 2 * s1 + 1 * s2 + 1 * s3 + 2 * s4 + 1 * s5) := fun _ _ _ _ _ _ _ => by ring
    rw [hfact]; apply congr_arg ((Fintype.card (P5 F3) : ℂ)⁻¹ * ·)
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x * g * x⁻¹ ∈ P5 F3
    · simp only [hx, ↓reduceDIte, pRep0, pRep1, pRep2, pRep3, pRep4, pRep5, MonoidHom.comp_apply, trace_twistRep]
      linear_combination -(thetaF3 (projP5F3 ⟨_, hx⟩) : ℂ) * hLsum (projP5F3 ⟨_, hx⟩)
    · simp only [hx, ↓reduceDIte, mul_zero, add_zero]
  rw [← hrhs1]
  have hkey := indB5_key g
  have hinner : ∀ x : GLn 5 F3,
      (if hx : x * g * x⁻¹ ∈ P5 F3 then
        (thetaF3 (projP5F3 ⟨x * g * x⁻¹, hx⟩) : ℂ) *
          (LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 (projP5F3 ⟨x * g * x⁻¹, hx⟩).1) *
           LinearMap.trace ℂ _ (permRep (GLn 2 F3) (Line 2) (projP5F3 ⟨x * g * x⁻¹, hx⟩).2))
      else 0) =
      ((Fintype.card (upperTri 3 F3) : ℂ)⁻¹ * (Fintype.card (upperTri 2 F3) : ℂ)⁻¹) *
        ∑ y : GLn 3 F3 × GLn 2 F3,
          if hb : ((blockEquivL5 F3 y).1 * x) * g * ((blockEquivL5 F3 y).1 * x)⁻¹ ∈ upperTri 5 F3
          then (phiB5 ⟨_, hb⟩ : ℂ) else 0 := fun x => by
    simp_rw [← hkey]
    by_cases hx : x * g * x⁻¹ ∈ P5 F3
    · simp only [dif_pos hx]
      let q := projP5F3 ⟨x * g * x⁻¹, hx⟩
      have h1 : LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 q.1) =
          (Fintype.card (upperTri 3 F3) : ℂ)⁻¹ *
            ∑ y₁ : GLn 3 F3, if y₁ * q.1 * y₁⁻¹ ∈ upperTri 3 F3 then 1 else 0 := by
        rw [← trace_permRep_eq_ind (upperTri 3 F3) stdFlag3 flag3_trans flag3_stab_iff q.1,
          ← mul_assoc, inv_mul_cancel₀ hB3ne, one_mul]
      have h2 : LinearMap.trace ℂ _ (permRep (GLn 2 F3) (Line 2) q.2) =
          (Fintype.card (upperTri 2 F3) : ℂ)⁻¹ *
            ∑ y₂ : GLn 2 F3, if y₂ * q.2 * y₂⁻¹ ∈ upperTri 2 F3 then 1 else 0 := by
        rw [← trace_permRep_eq_ind (upperTri 2 F3) (stdLine 2) line2_trans line2_stab_iff q.2,
          ← mul_assoc, inv_mul_cancel₀ hB2ne, one_mul]
      change (thetaF3 q : ℂ) * (LinearMap.trace ℂ _ (permRep _ Flag3 q.1) *
          LinearMap.trace ℂ _ (permRep _ (Line 2) q.2)) = _
      rw [h1, h2, Fintype.sum_prod_type]
      have hprod : (∑ y₁ : GLn 3 F3, ∑ y₂ : GLn 2 F3,
          if y₁ * q.1 * y₁⁻¹ ∈ upperTri 3 F3 ∧ y₂ * q.2 * y₂⁻¹ ∈ upperTri 2 F3
          then (thetaF3 q : ℂ) else 0) =
          (thetaF3 q : ℂ) *
            ((∑ y₁ : GLn 3 F3, if y₁ * q.1 * y₁⁻¹ ∈ upperTri 3 F3 then (1 : ℂ) else 0) *
             (∑ y₂ : GLn 2 F3, if y₂ * q.2 * y₂⁻¹ ∈ upperTri 2 F3 then (1 : ℂ) else 0)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun y₂ _ => ?_
        by_cases a : y₁ * q.1 * y₁⁻¹ ∈ upperTri 3 F3 <;>
          by_cases b : y₂ * q.2 * y₂⁻¹ ∈ upperTri 2 F3 <;> simp [a, b]
      rw [hprod]; ring
    · rw [dif_neg hx, Finset.sum_eq_zero (fun _ _ => dif_neg hx), mul_zero]
  simp_rw [hinner, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hshift : ∀ y : GLn 3 F3 × GLn 2 F3,
      (∑ x : GLn 5 F3,
        if hb : ((blockEquivL5 F3 y).1 * x) * g * ((blockEquivL5 F3 y).1 * x)⁻¹ ∈ upperTri 5 F3
        then (phiB5 ⟨_, hb⟩ : ℂ) else 0) =
      ∑ z : GLn 5 F3, if hb : z * g * z⁻¹ ∈ upperTri 5 F3 then (phiB5 ⟨_, hb⟩ : ℂ) else 0 :=
    fun y => Fintype.sum_equiv (Equiv.mulLeft (blockEquivL5 F3 y).1) _ _ fun _ => rfl
  have htr_πB5 : ∀ b : upperTri 5 F3, LinearMap.trace ℂ ℂ (piB5 b) = (phiB5 b : ℂ) :=
    fun b => by simp [piB5]
  simp_rw [hshift, htr_πB5]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ← Nat.cast_smul_eq_nsmul ℂ, smul_eq_mul]
  have hP5c : (Fintype.card (P5 F3) : ℂ) =
      (Fintype.card (GLn 3 F3) : ℂ) * (Fintype.card (GLn 2 F3) : ℂ) * (Fintype.card (U5 F3) : ℂ) := by
    exact_mod_cast p5F3_equiv_card
  have hB5c : (Fintype.card (upperTri 5 F3) : ℂ) =
      (Fintype.card (upperTri 3 F3) : ℂ) * (Fintype.card (upperTri 2 F3) : ℂ) * (Fintype.card (U5 F3) : ℂ) := by
    exact_mod_cast b5F3_equiv_card
  rw [hP5c, hB5c]; field_simp [hB3ne, hB2ne, hUne, hL3ne, hL2ne]
  exact (mul_assoc _ _ _).trans (congr_arg₂ (· * ·) rfl (Nat.cast_mul _ _).symm)

lemma indB5_bruhat_bound :
    ∃ B : ℝ,
      (∑ g : GLn 5 F3, LinearMap.trace ℂ _ (indRep (upperTri 5 F3) piB5 g) *
        LinearMap.trace ℂ _ (indRep (upperTri 5 F3) piB5 g⁻¹)) = (B : ℂ) ∧
      B ≤ (Fintype.card (GLn 5 F3) : ℝ) * (∑ i : Fin 6, ((m6Vec i ^ 2 : ℕ) : ℝ)) := by
  let πB5 := piB5; let m6 := m6Vec
  let W₀ : Finset (Equiv.Perm (Fin 5)) :=
    Finset.univ.filter fun s => ∀ i : Fin 5, 3 ≤ i.1 ↔ 3 ≤ (s i).1
  have hphi_real : ∀ b : upperTri 5 F3, ∃ r : ℝ, (phiB5 b : ℂ) = (r : ℂ) ∧ r ^ 2 = 1 := fun b => by
    have h : ∀ u : F3ˣ, ∃ r : ℝ, (f3Sign u : ℂ) = (r : ℂ) ∧ r ^ 2 = 1 := fun u => by
      by_cases hu : u = 1
      · exact ⟨1, by simp [f3Sign, hu], by norm_num⟩
      · exact ⟨-1, by simp [f3Sign, hu, omegaC], by norm_num⟩
    exact h _
  have hphi_conj : ∀ b h : upperTri 5 F3, phiB5 (b * h * b⁻¹) = phiB5 h := fun b h => by
    rw [map_mul, map_mul, map_inv, mul_comm (phiB5 b), mul_assoc, mul_inv_cancel, mul_one]
  have hkill : ∀ s : Equiv.Perm (Fin 5), s ∉ W₀ →
      ∃ (t : upperTri 5 F3) (hwt : permGL (K := F3) s * t.1⁻¹ * (permGL (K := F3) s)⁻¹ ∈ upperTri 5 F3),
        (phiB5 t : ℂ) * (phiB5 ⟨_, hwt⟩ : ℂ) = -1 := fun s hs => by
    have hnot : ¬ ∀ i : Fin 5, 3 ≤ i.1 ↔ 3 ≤ (s i).1 :=
      fun h => hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    push Not at hnot
    rcases hnot with ⟨i₀, hi₀⟩
    let u_neg : F3ˣ := Units.mk0 (-1 : F3) (by decide)
    let tf : Fin 5 → GLn 5 F3 := fun k => diagGL fun j => if j = k then u_neg else 1
    have htf_B : ∀ k : Fin 5, tf k ∈ upperTri 5 F3 := fun k a b hba =>
      Matrix.diagonal_apply_ne _ (ne_of_gt hba)
    have htf_inv : (tf i₀)⁻¹ = tf i₀ := by
      apply inv_eq_of_mul_eq_one_right; rw [← map_mul]; convert map_one diagGL
      funext j; apply Units.ext; by_cases h : j = i₀ <;> simp [h, u_neg]
    have htf_conj : permGL (K := F3) s * (tf i₀)⁻¹ * (permGL (K := F3) s)⁻¹ = tf (s i₀) := by
      rw [htf_inv]; ext a b
      have hp : ∀ (σ : Equiv.Perm (Fin 5)) (p q : Fin 5),
          (permGL (K := F3) σ : SqMat 5 F3) p q = if p = σ q then 1 else 0 :=
        fun _ _ _ => rfl
      have hpinv : ((permGL (K := F3) s)⁻¹ : GLn 5 F3) = permGL (K := F3) s.symm := by
        ext p q; change (if q = s p then (1 : F3) else 0) = (if p = s.symm q then 1 else 0)
        simp [Equiv.eq_symm_apply, eq_comm]
      rw [hpinv]
      change ((permGL (K := F3) s : SqMat 5 F3) *
        Matrix.diagonal (fun j => ((if j = i₀ then u_neg else 1 : F3ˣ) : F3)) *
        (permGL (K := F3) s.symm : SqMat 5 F3)) a b =
        Matrix.diagonal (fun j => ((if j = s i₀ then u_neg else 1 : F3ˣ) : F3)) a b
      rw [Matrix.mul_apply, Finset.sum_eq_single (s.symm b)]
      · rw [Matrix.mul_diagonal, hp, hp, if_pos rfl, mul_one]
        by_cases hab : a = b
        · subst hab; simp [Equiv.symm_apply_eq]
        · simp [hab]
      · intro k _ hk; rw [Matrix.mul_diagonal, hp, hp]
        rw [if_neg (show ¬(k = s.symm b) from hk), mul_zero]
      · simp
    have htf_phi : ∀ k : Fin 5, (phiB5 ⟨tf k, htf_B k⟩ : ℂ) = if 3 ≤ k.1 then -1 else 1 := fun k => by
      have hne1 : ((-1 : F3)) ≠ 1 := by decide
      have hval : ∀ c : F3ˣ, (c : F3) = -1 → f3Sign c = omegaC := fun c hc => if_neg (fun h : (c : F3) = 1 => hne1 (hc.symm.trans h))
      have hval1 : ∀ c : F3ˣ, (c : F3) = 1 → f3Sign c = 1 := fun c hc => if_pos hc
      fin_cases k
      · change (f3Sign _ : ℂ) = if 3 ≤ 0 then -1 else 1; rw [hval1 _ (by change (1 : F3) * 1 = 1; norm_num)]; norm_num
      · change (f3Sign _ : ℂ) = if 3 ≤ 1 then -1 else 1; rw [hval1 _ (by change (1 : F3) * 1 = 1; norm_num)]; norm_num
      · change (f3Sign _ : ℂ) = if 3 ≤ 2 then -1 else 1; rw [hval1 _ (by change (1 : F3) * 1 = 1; norm_num)]; norm_num
      · change (f3Sign _ : ℂ) = if 3 ≤ 3 then -1 else 1; rw [hval _ (by change (-1 : F3) * 1 = -1; norm_num)]; simp [omegaC]
      · change (f3Sign _ : ℂ) = if 3 ≤ 4 then -1 else 1; rw [hval _ (by change (1 : F3) * (-1) = -1; norm_num)]; simp [omegaC]
    refine ⟨⟨tf i₀, htf_B i₀⟩, htf_conj.symm ▸ htf_B (s i₀), ?_⟩
    have h2eq : (phiB5 ⟨_, htf_conj.symm ▸ htf_B (s i₀)⟩ : ℂ) =
        (phiB5 ⟨tf (s i₀), htf_B (s i₀)⟩ : ℂ) := congr_arg (fun z : upperTri 5 F3 => (phiB5 z : ℂ)) (Subtype.ext htf_conj)
    rw [h2eq, htf_phi i₀, htf_phi (s i₀)]
    by_cases h1 : 3 ≤ i₀.1 <;> by_cases h2 : 3 ≤ (s i₀).1 <;> (simp [h1, h2] at hi₀ ⊢; try omega)
  rcases norm_ind_linear_le_of_bruhat (upperTri 5 F3) phiB5 hphi_real hphi_conj
    (permGL (K := F3)) W₀ (fun g => let ⟨σ, b₁, b₂, h₁, h₂, hg⟩ := bruhat_permGL g; ⟨σ, b₁, h₁, b₂, h₂, hg⟩) hkill with ⟨R, hR, hRle⟩
  refine ⟨R, hR, hRle.trans ?_⟩
  have hm12 : (∑ i : Fin 6, ((m6 i ^ 2 : ℕ) : ℝ)) = 12 := by rw [Fin.sum_univ_six]; dsimp [m6, m6Vec]; norm_num
  rw [hm12]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_W0_le_12) (Nat.cast_nonneg _)

lemma norm_chi6Vec (i₀ : Fin 6) :
    (∑ g : GLn 5 F3, chi6Vec i₀ g * chi6Vec i₀ g⁻¹) = (Fintype.card (GLn 5 F3) : ℂ) := by
  have : Nontrivial (Matrix (Fin (Module.finrank ℂ ℂ)) (Fin (Module.finrank ℂ ℂ)) ℂ) :=
    nontrivial_mat_of_pos Module.finrank_pos Module.finrank_pos
  have : Nontrivial (Matrix (Fin (Module.finrank ℂ (zeroSumSub (Line 3)))) (Fin (Module.finrank ℂ ℂ)) ℂ) :=
    nontrivial_mat_of_pos Module.finrank_pos Module.finrank_pos
  have : Nontrivial (Matrix (Fin (Module.finrank ℂ WSt3)) (Fin (Module.finrank ℂ ℂ)) ℂ) :=
    nontrivial_mat_of_pos Module.finrank_pos Module.finrank_pos
  have : Nontrivial (Matrix (Fin (Module.finrank ℂ ℂ)) (Fin (Module.finrank ℂ (zeroSumSub (Line 2)))) ℂ) :=
    nontrivial_mat_of_pos Module.finrank_pos Module.finrank_pos
  have : Nontrivial (Matrix (Fin (Module.finrank ℂ (zeroSumSub (Line 3)))) (Fin (Module.finrank ℂ (zeroSumSub (Line 2)))) ℂ) :=
    nontrivial_mat_of_pos Module.finrank_pos Module.finrank_pos
  have : Nontrivial (Matrix (Fin (Module.finrank ℂ WSt3)) (Fin (Module.finrank ℂ (zeroSumSub (Line 2)))) ℂ) :=
    nontrivial_mat_of_pos Module.finrank_pos Module.finrank_pos
  let pRep0 := (twistRep thetaF3 l0Rep).comp projP5F3
  let pRep1 := (twistRep thetaF3 l1Rep).comp projP5F3
  let pRep2 := (twistRep thetaF3 l2Rep).comp projP5F3
  let pRep3 := (twistRep thetaF3 l3Rep).comp projP5F3
  let pRep4 := (twistRep thetaF3 l4Rep).comp projP5F3
  let pRep5 := (twistRep thetaF3 l5Rep).comp projP5F3
  let R0 := indRep (P5 F3) pRep0; let R1 := indRep (P5 F3) pRep1; let R2 := indRep (P5 F3) pRep2
  let R3 := indRep (P5 F3) pRep3; let R4 := indRep (P5 F3) pRep4; let R5 := indRep (P5 F3) pRep5
  let πB5 := piB5; let m6 := m6Vec; let χ6 := chi6Vec
  have hsum6 := indB5_trace_decomp
  have hub12 := indB5_bruhat_bound
  have : Nontrivial (indSub (P5 F3) pRep0) := indSub_nontrivial _ _
  have : Nontrivial (indSub (P5 F3) pRep1) := indSub_nontrivial _ _
  have : Nontrivial (indSub (P5 F3) pRep2) := indSub_nontrivial _ _
  have : Nontrivial (indSub (P5 F3) pRep3) := indSub_nontrivial _ _
  have : Nontrivial (indSub (P5 F3) pRep4) := indSub_nontrivial _ _
  have : Nontrivial (indSub (P5 F3) pRep5) := indSub_nontrivial _ _
  refine norm_one_of_decomp_bound m6 χ6
    (fun g => LinearMap.trace ℂ _ (indRep (upperTri 5 F3) πB5 g)) hsum6
    (fun i => by
      fin_cases i
      exacts [finrank_intertwiners_pos R0, finrank_intertwiners_pos R1,
        finrank_intertwiners_pos R2, finrank_intertwiners_pos R3,
        finrank_intertwiners_pos R4, finrank_intertwiners_pos R5])
    (fun i j => by
      fin_cases i <;> fin_cases j <;> exact sum_trace_mul_inv_nonneg_nat _ _)
    hub12 i₀ (by fin_cases i₀ <;> decide)

lemma harishChandraInd_eq_indP5 (φF : GLn 3 F3 × GLn 2 F3 → ℂ)
    (g : frobFixed (p := 3) 1 (⊤ : Subgroup (GLn 5 K3))) :
    harishChandraInd (p := 3) 1 (⊤ : Subgroup (GLn 5 K3))
      (P5 K3) (L5 K3) (U5 K3) (fun l => (theta5 l : ℂ) * φF (l5FrobEquiv l)) g =
    (Fintype.card (P5 F3) : ℂ)⁻¹ *
      ∑ x : GLn 5 F3, if hx : x * glFrobEquiv 5 g * x⁻¹ ∈ P5 F3 then
        (thetaF3 (projP5F3 ⟨_, hx⟩) : ℂ) * φF (projP5F3 ⟨_, hx⟩) else 0 := by
  have hP5_frob_equiv : frobFixed (p := 3) 1 (P5 K3) ≃ P5 F3 :=
    { toFun := fun p => ⟨glFrobEquiv 5 ⟨⟨p.1.1, trivial⟩, p.2⟩, fun i j hi hj => by
        apply (algebraMap F3 K3).injective; rw [map_zero]
        have he := congr_arg (fun z => (z.1.1 : SqMat 5 K3) i j)
          ((glFrobEquiv 5).symm_apply_apply ⟨⟨p.1.1, trivial⟩, p.2⟩)
        exact he.trans (p.1.2 i j hi hj)⟩
      invFun := fun q =>
        let g := (glFrobEquiv 5).symm q.1
        ⟨⟨g.1.1, fun i j hi hj => by
          change algebraMap F3 K3 ((q.1 : SqMat 5 F3) i j) = 0
          rw [q.2 i j hi hj, map_zero]⟩, g.2⟩
      left_inv := fun p => by
        apply Subtype.ext; apply Subtype.ext
        exact congr_arg (fun z => z.1.1) ((glFrobEquiv 5).symm_apply_apply ⟨⟨p.1.1, trivial⟩, p.2⟩)
      right_inv := fun q => Subtype.ext ((glFrobEquiv 5).apply_symm_apply q.1) }
  let : Fintype (frobFixed (p := 3) 1 (P5 K3)) := Fintype.ofEquiv (P5 F3) hP5_frob_equiv.symm
  exact (by
  dsimp only [harishChandraInd]
  rw [Nat.card_eq_fintype_card, Fintype.card_congr hP5_frob_equiv, finsum_eq_sum_of_fintype]
  refine congr_arg ((Fintype.card (P5 F3) : ℂ)⁻¹ * ·) ?_
  refine Fintype.sum_equiv (glFrobEquiv 5) _ _ fun x => ?_
  rw [finsum_eq_sum_of_fintype]
  let z : GLn 5 F3 := glFrobEquiv 5 x * glFrobEquiv 5 g * (glFrobEquiv 5 x)⁻¹
  have hzK : x.1.1 * g.1.1 * x.1.1⁻¹ = ((glFrobEquiv 5).symm z).1.1 := by
    have : x * g * x⁻¹ = (glFrobEquiv 5).symm z := by
      apply (glFrobEquiv 5).injective; simp [z, map_mul, map_inv]
    exact congr_arg (fun w => w.1.1) this
  have hmap_block : ∀ q : GLn 3 F3 × GLn 2 F3,
      (l5FrobEquiv.symm q).1.1 =
        GeneralLinearGroup.map (algebraMap F3 K3) (blockEquivL5 F3 q).1 := fun q => by
    ext i j
    dsimp only [l5FrobEquiv, MulEquiv.symm_mk, MulEquiv.coe_mk, Equiv.coe_fn_symm_mk,
      blockEquivL5, Equiv.coe_fn_mk, blockMat, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, split5, GeneralLinearGroup.map_apply]
    by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3 <;> simp [hi, hj, glFrobEquiv_symm_val]
  by_cases hz : z ∈ P5 F3
  · split_ifs with hzx; swap; · exact absurd hz hzx
    let l₀ : frobFixed (p := 3) 1 (L5 K3) := l5FrobEquiv.symm (projP5F3 ⟨z, hz⟩)
    rw [Finset.sum_eq_single l₀]
    · have huF : (blockEquivL5 F3 (projP5F3 ⟨z, hz⟩)).1⁻¹ * z ∈ U5 F3 := p5F3_levi_mul ⟨z, hz⟩
      let uK := (glFrobEquiv 5).symm ((blockEquivL5 F3 (projP5F3 ⟨z, hz⟩)).1⁻¹ * z)
      have huU : uK.1.1 ∈ U5 K3 := ⟨fun i => by
          change algebraMap F3 K3 _ = 1; rw [huF.1 i, map_one],
        fun i j hij hn => by
          change algebraMap F3 K3 _ = 0; rw [huF.2 i j hij hn, map_zero]⟩
      have hex : ∃ u : frobFixed (p := 3) 1 (U5 K3), x.1.1 * g.1.1 * x.1.1⁻¹ = l₀.1.1 * u.1.1 := by
        refine ⟨⟨⟨uK.1.1, huU⟩, uK.2⟩, ?_⟩
        rw [hzK, hmap_block]; change GeneralLinearGroup.map (algebraMap F3 K3) z =
          GeneralLinearGroup.map (algebraMap F3 K3) _ *
          GeneralLinearGroup.map (algebraMap F3 K3) _
        rw [← map_mul]; exact congr_arg (GeneralLinearGroup.map (algebraMap F3 K3)) (mul_inv_cancel_left _ _).symm
      rw [if_pos hex]
      have hl₀q : l5FrobEquiv l₀ = projP5F3 ⟨z, hz⟩ := l5FrobEquiv.apply_symm_apply _
      have hθ : theta5 l₀ = thetaF3 (projP5F3 ⟨z, hz⟩) := by change thetaF3 (l5FrobEquiv l₀) = _; rw [hl₀q]
      rw [hθ, hl₀q]; rfl
    · intro l _ hne
      refine if_neg ?_; rintro ⟨u, hu⟩; apply hne
      have hu1 : l₀.1.1⁻¹ * l.1.1 ∈ L5 K3 ⊓ U5 K3 := by
        refine ⟨(L5 K3).mul_mem ((L5 K3).inv_mem l₀.1.2) l.1.2, ?_⟩
        have huF : (blockEquivL5 F3 (projP5F3 ⟨z, hz⟩)).1⁻¹ * z ∈ U5 F3 := p5F3_levi_mul ⟨z, hz⟩
        let u₀ : GLn 5 K3 := GeneralLinearGroup.map (algebraMap F3 K3)
          ((blockEquivL5 F3 (projP5F3 ⟨z, hz⟩)).1⁻¹ * z)
        have hu₀U : u₀ ∈ U5 K3 := ⟨fun i => by change algebraMap F3 K3 _ = 1; rw [huF.1 i, map_one],
          fun i j hij hn => by change algebraMap F3 K3 _ = 0; rw [huF.2 i j hij hn, map_zero]⟩
        have hlu : l₀.1.1 * u₀ = l.1.1 * u.1.1 := by
          rw [← hu, hzK]; dsimp only [l₀, u₀]; rw [hmap_block, ← map_mul]
          exact congr_arg (GeneralLinearGroup.map (algebraMap F3 K3)) (mul_inv_cancel_left _ _)
        have heq : l₀.1.1⁻¹ * l.1.1 = u₀ * u.1.1⁻¹ := by
          have h1' : l₀.1.1⁻¹ * (l.1.1 * u.1.1) = u₀ := by rw [← hlu, inv_mul_cancel_left]
          rw [← h1', ← mul_assoc, mul_assoc (l₀.1.1⁻¹ * l.1.1), mul_inv_cancel, mul_one]
        rw [heq]; exact (U5 K3).mul_mem hu₀U ((U5 K3).inv_mem u.1.2)
      have h1 : l₀.1.1⁻¹ * l.1.1 = 1 := by
        rcases hu1 with ⟨hL, hUd, hUo⟩; ext i j
        change _ = (1 : SqMat 5 K3) i j
        by_cases hij : i = j
        · subst hij; rw [Matrix.one_apply_eq]; exact hUd i
        · rw [Matrix.one_apply_ne hij]
          by_cases h : i.1 < 3 ∧ 3 ≤ j.1
          · exact hL i j (by omega)
          · exact hUo i j hij h
      apply Subtype.ext; apply Subtype.ext; exact (inv_mul_eq_one.mp h1).symm
    · intro hnot; exact absurd (Finset.mem_univ l₀) hnot
  · split_ifs with hzx; · exact absurd hzx hz
    refine Finset.sum_eq_zero fun l _ => if_neg ?_
    rintro ⟨u, hu⟩; apply hz; intro i j hi hj
    apply (algebraMap F3 K3).injective; rw [map_zero]
    have hP : x.1.1 * g.1.1 * x.1.1⁻¹ ∈ P5 K3 := by
      rw [hu]; exact (P5 K3).mul_mem (fun r s hr hs => l.1.2 r s (by omega))
        (fun r s hr hs => u.1.2.2 r s (Fin.ne_of_val_ne (by omega)) (by omega))
    rw [hzK] at hP; exact hP i j hi hj)

noncomputable def psiRho : frobFixed (p := 3) 1 (L5 K3) → ℂ :=
  fun l => LinearMap.trace ℂ _ (l2Rep (l5FrobEquiv l))

noncomputable def psiSigma : frobFixed (p := 3) 1 (L5 K3) → ℂ :=
  fun l => LinearMap.trace ℂ _ (l4Rep (l5FrobEquiv l))

noncomputable def rhoChar : frobFixed (p := 3) 1 (⊤ : Subgroup (GLn 5 K3)) → ℂ :=
  harishChandraInd (p := 3) 1 (⊤ : Subgroup (GLn 5 K3))
    (P5 K3) (L5 K3) (U5 K3) (fun l => (theta5 l : ℂ) * psiRho l)

noncomputable def sigmaChar : frobFixed (p := 3) 1 (⊤ : Subgroup (GLn 5 K3)) → ℂ :=
  harishChandraInd (p := 3) 1 (⊤ : Subgroup (GLn 5 K3))
    (P5 K3) (L5 K3) (U5 K3) (fun l => (theta5 l : ℂ) * psiSigma l)

lemma isIrreducibleCharacter_pullback {Γ₁ Γ₂ : Type*} [Group Γ₁] [Group Γ₂]
    [Fintype Γ₁] [Fintype Γ₂] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (e : Γ₁ ≃* Γ₂) (π : Representation ℂ Γ₂ V) {χ : Γ₁ → ℂ}
    (hχ : ∀ g, χ g = LinearMap.trace ℂ V (π (e g)))
    (hnorm : (∑ g : Γ₂, LinearMap.trace ℂ V (π g) * LinearMap.trace ℂ V (π g⁻¹)) =
      (Fintype.card Γ₂ : ℂ)) :
    IsIrreducibleCharacter χ := by
  have heq : χ = fun g => LinearMap.trace ℂ V ((π.comp e.toMonoidHom) g) := funext hχ
  rw [heq]
  refine isIrreducibleCharacter_of_norm_one (π.comp e.toMonoidHom) ?_
  rw [Fintype.card_congr e.toEquiv, ← hnorm]
  exact Fintype.sum_equiv e.toEquiv _ _ fun g => by simp [MonoidHom.comp_apply, map_inv]

lemma isPrincipal_extProd {V₁ V₂ : Type} [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [Nontrivial V₁] [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂] [Nontrivial V₂]
    (π₁ : Representation ℂ (GLn 3 F3) V₁) (π₂ : Representation ℂ (GLn 2 F3) V₂)
    (hn1 : (∑ g, LinearMap.trace ℂ V₁ (π₁ g) * LinearMap.trace ℂ V₁ (π₁ g⁻¹)) = Fintype.card (GLn 3 F3))
    (hn2 : (∑ g, LinearMap.trace ℂ V₂ (π₂ g) * LinearMap.trace ℂ V₂ (π₂ g⁻¹)) = Fintype.card (GLn 2 F3))
    (hreal : ∀ q, starRingEnd ℂ (LinearMap.trace ℂ _ (extProdRep π₁ π₂ q)) =
      LinearMap.trace ℂ V₁ (π₁ q.1) * LinearMap.trace ℂ V₂ (π₂ q.2))
    (hm1 : (∑ g : GLn 3 F3, LinearMap.trace ℂ V₁ (π₁ g) *
        LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 g⁻¹)) ≠ 0)
    (hm2 : (∑ g : GLn 2 F3, LinearMap.trace ℂ V₂ (π₂ g) *
        LinearMap.trace ℂ _ (permRep (GLn 2 F3) (Line 2) g⁻¹)) ≠ 0) :
    IsPrincipalUnipotentCharacter (p := 3) 1 (L5 K3)
      (upperTri 5 K3 ⊓ L5 K3) (fun l => LinearMap.trace ℂ _ (extProdRep π₁ π₂ (l5FrobEquiv l))) := by
  have : Nontrivial (Matrix (Fin (Module.finrank ℂ V₁)) (Fin (Module.finrank ℂ V₂)) ℂ) :=
    nontrivial_mat_of_pos Module.finrank_pos Module.finrank_pos
  refine ⟨isIrreducibleCharacter_pullback l5FrobEquiv (extProdRep π₁ π₂) (fun _ => rfl) ?_, ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul, ← hn1, ← hn2, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g₂ _ => ?_
    change LinearMap.trace ℂ _ (extProdRep π₁ π₂ (g₁, g₂)) *
      LinearMap.trace ℂ _ (extProdRep π₁ π₂ (g₁⁻¹, g₂⁻¹)) = _
    rw [trace_extProdRep, trace_extProdRep]; ring
  · simp_rw [finsum_eq_sum_of_fintype]
    have hBL_iff : ∀ q : GLn 3 F3 × GLn 2 F3,
        (l5FrobEquiv.symm q).1.1 ∈ upperTri 5 K3 ⊓ L5 K3 ↔
          q.1 ∈ upperTri 3 F3 ∧ q.2 ∈ upperTri 2 F3 := fun q => by
      refine ⟨fun ⟨hB, _⟩ => ⟨fun r s hrs => ?_, fun r s hrs => ?_⟩,
        fun ⟨hb1, hb2⟩ => ⟨fun i j hji => ?_, (l5FrobEquiv.symm q).1.2⟩⟩
      · apply (algebraMap F3 K3).injective; rw [map_zero]
        simpa [l5FrobEquiv, blockEquivL5, blockMat, split5, glFrobEquiv_symm_val] using
          hB ⟨r.1, by omega⟩ ⟨s.1, by omega⟩ (Fin.lt_def.mpr hrs)
      · apply (algebraMap F3 K3).injective; rw [map_zero]
        simpa [l5FrobEquiv, blockEquivL5, blockMat, split5, glFrobEquiv_symm_val] using
          hB ⟨r.1 + 3, by omega⟩ ⟨s.1 + 3, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
      · have hlt : j.1 < i.1 := hji
        dsimp only [l5FrobEquiv, MulEquiv.symm_mk, MulEquiv.coe_mk, Equiv.coe_fn_symm_mk,
          blockEquivL5, Equiv.coe_fn_mk, blockMat, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm, split5]
        have hlt : j.1 < i.1 := hji
        change Matrix.fromBlocks (GeneralLinearGroup.map (algebraMap F3 K3) q.1 : SqMat 3 K3) 0 0
            (GeneralLinearGroup.map (algebraMap F3 K3) q.2 : SqMat 2 K3) (split5 i) (split5 j) = 0
        by_cases hi : i.1 < 3 <;> by_cases hj : j.1 < 3
        · rw [show split5 i = Sum.inl ⟨i.1, hi⟩ from dif_pos hi,
            show split5 j = Sum.inl ⟨j.1, hj⟩ from dif_pos hj, Matrix.fromBlocks_apply₁₁]
          change algebraMap F3 K3 ((q.1 : SqMat 3 F3) ⟨i.1, hi⟩ ⟨j.1, hj⟩) = 0
          exact (map_eq_zero_iff _ (algebraMap F3 K3).injective).mpr (hb1 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (Fin.lt_def.mpr hlt))
        · omega
        · simp [split5, hi, hj]
        · rw [show split5 i = Sum.inr ⟨i.1 - 3, by omega⟩ from dif_neg hi,
            show split5 j = Sum.inr ⟨j.1 - 3, by omega⟩ from dif_neg hj, Matrix.fromBlocks_apply₂₂]
          change algebraMap F3 K3 ((q.2 : SqMat 2 F3) ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩) = 0
          exact (map_eq_zero_iff _ (algebraMap F3 K3).injective).mpr (hb2 ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega)))
    have hrew : (∑ l : frobFixed (p := 3) 1 (L5 K3),
        starRingEnd ℂ (LinearMap.trace ℂ _ (extProdRep π₁ π₂ (l5FrobEquiv l))) *
          ∑ x : frobFixed (p := 3) 1 (L5 K3),
            if x.1.1 * l.1.1 * x.1.1⁻¹ ∈ upperTri 5 K3 ⊓ L5 K3 then (1 : ℂ) else 0) =
        ((Fintype.card (upperTri 3 F3) : ℂ) *
          ∑ g₁ : GLn 3 F3, LinearMap.trace ℂ V₁ (π₁ g₁) *
            LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 g₁⁻¹)) *
        ((Fintype.card (upperTri 2 F3) : ℂ) *
          ∑ g₂ : GLn 2 F3, LinearMap.trace ℂ V₂ (π₂ g₂) *
            LinearMap.trace ℂ _ (permRep (GLn 2 F3) (Line 2) g₂⁻¹)) := by
      have hs1 := Fintype.sum_equiv l5FrobEquiv.toEquiv
        (fun l : frobFixed (p := 3) 1 (L5 K3) =>
          starRingEnd ℂ (LinearMap.trace ℂ _ (extProdRep π₁ π₂ (l5FrobEquiv l))) *
          ∑ x : frobFixed (p := 3) 1 (L5 K3),
            if x.1.1 * l.1.1 * x.1.1⁻¹ ∈ upperTri 5 K3 ⊓ L5 K3 then (1 : ℂ) else 0)
        (fun q : GLn 3 F3 × GLn 2 F3 => (LinearMap.trace ℂ V₁ (π₁ q.1) * LinearMap.trace ℂ V₂ (π₂ q.2)) *
          ((∑ y₁ : GLn 3 F3, if y₁ * q.1⁻¹ * y₁⁻¹ ∈ upperTri 3 F3 then (1 : ℂ) else 0) *
           (∑ y₂ : GLn 2 F3, if y₂ * q.2⁻¹ * y₂⁻¹ ∈ upperTri 2 F3 then (1 : ℂ) else 0)))
        (fun l => by
          refine congr_arg₂ (· * ·) (hreal (l5FrobEquiv l)) ?_
          have hsx := Fintype.sum_equiv l5FrobEquiv.toEquiv
            (fun x : frobFixed (p := 3) 1 (L5 K3) =>
              if x.1.1 * l.1.1 * x.1.1⁻¹ ∈ upperTri 5 K3 ⊓ L5 K3 then (1 : ℂ) else 0)
            (fun y : GLn 3 F3 × GLn 2 F3 =>
              (if y.1 * (l5FrobEquiv l).1⁻¹ * y.1⁻¹ ∈ upperTri 3 F3 then (1 : ℂ) else 0) *
              (if y.2 * (l5FrobEquiv l).2⁻¹ * y.2⁻¹ ∈ upperTri 2 F3 then (1 : ℂ) else 0))
            (fun x => by
              have hc : x.1.1 * l.1.1 * x.1.1⁻¹ =
                  (l5FrobEquiv.symm (l5FrobEquiv x * l5FrobEquiv l * (l5FrobEquiv x)⁻¹)).1.1 := by
                simp only [map_mul, map_inv, MulEquiv.symm_apply_apply]; rfl
              have hinvB : ∀ {m : ℕ} (z : GLn m F3), z ∈ upperTri m F3 ↔ z⁻¹ ∈ upperTri m F3 :=
                fun {m} z => ⟨fun hz => (upperTri m F3).inv_mem hz,
                  fun hz => inv_inv z ▸ (upperTri m F3).inv_mem hz⟩
              have hconj_inv : ∀ {Γ : Type} [Group Γ] (a b : Γ), (a * b * a⁻¹)⁻¹ = a * b⁻¹ * a⁻¹ :=
                fun a b => by rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
              have hi1 : (l5FrobEquiv x).1 * (l5FrobEquiv l).1 * (l5FrobEquiv x).1⁻¹ ∈ upperTri 3 F3 ↔
                  (l5FrobEquiv x).1 * (l5FrobEquiv l).1⁻¹ * (l5FrobEquiv x).1⁻¹ ∈ upperTri 3 F3 := by
                rw [hinvB, hconj_inv]
              have hi2 : (l5FrobEquiv x).2 * (l5FrobEquiv l).2 * (l5FrobEquiv x).2⁻¹ ∈ upperTri 2 F3 ↔
                  (l5FrobEquiv x).2 * (l5FrobEquiv l).2⁻¹ * (l5FrobEquiv x).2⁻¹ ∈ upperTri 2 F3 := by
                rw [hinvB, hconj_inv]
              have hiff : (l5FrobEquiv.symm (l5FrobEquiv x * l5FrobEquiv l * (l5FrobEquiv x)⁻¹)).1.1 ∈
                  upperTri 5 K3 ⊓ L5 K3 ↔
                  (l5FrobEquiv x).1 * (l5FrobEquiv l).1⁻¹ * (l5FrobEquiv x).1⁻¹ ∈ upperTri 3 F3 ∧
                  (l5FrobEquiv x).2 * (l5FrobEquiv l).2⁻¹ * (l5FrobEquiv x).2⁻¹ ∈ upperTri 2 F3 :=
                (hBL_iff _).trans (and_congr hi1 hi2)
              have hxe : l5FrobEquiv.toEquiv x = l5FrobEquiv x := rfl
              rw [hc, hxe]
              by_cases h1 : (l5FrobEquiv x).1 * (l5FrobEquiv l).1⁻¹ * (l5FrobEquiv x).1⁻¹ ∈ upperTri 3 F3 <;>
                by_cases h2 : (l5FrobEquiv x).2 * (l5FrobEquiv l).2⁻¹ * (l5FrobEquiv x).2⁻¹ ∈ upperTri 2 F3
              · rw [if_pos (hiff.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2, mul_one]
              · rw [if_neg (fun h => h2 (hiff.mp h).2), if_pos h1, if_neg h2, mul_zero]
              · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1, zero_mul]
              · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1, zero_mul])
          rw [hsx, Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y₂ _ =>
            congr_arg₂ (· * ·) (if_congr (by rfl) rfl rfl) (if_congr (by rfl) rfl rfl))
      rw [hs1, Fintype.sum_prod_type]
      have hf1 : ∀ g₁ : GLn 3 F3, (∑ y₁ : GLn 3 F3, if y₁ * g₁⁻¹ * y₁⁻¹ ∈ upperTri 3 F3 then (1 : ℂ) else 0) =
          (Fintype.card (upperTri 3 F3) : ℂ) * LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 g₁⁻¹) := fun g₁ =>
        (Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl).trans
          (trace_permRep_eq_ind (upperTri 3 F3) stdFlag3 flag3_trans flag3_stab_iff g₁⁻¹).symm
      have hf2 : ∀ g₂ : GLn 2 F3, (∑ y₂ : GLn 2 F3, if y₂ * g₂⁻¹ * y₂⁻¹ ∈ upperTri 2 F3 then (1 : ℂ) else 0) =
          (Fintype.card (upperTri 2 F3) : ℂ) * LinearMap.trace ℂ _ (permRep (GLn 2 F3) (Line 2) g₂⁻¹) := fun g₂ =>
        (Finset.sum_congr rfl fun _ _ => if_congr Iff.rfl rfl rfl).trans
          (trace_permRep_eq_ind (upperTri 2 F3) (stdLine 2) line2_trans line2_stab_iff g₂⁻¹).symm
      simp_rw [hf1, hf2]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun g₂ _ => by ring
    rw [hrew]
    exact mul_ne_zero
      (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') hm1)
      (mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') hm2)

lemma isPrincipal_psiRho_psiSigma :
    IsPrincipalUnipotentCharacter (p := 3) 1 (L5 K3)
      (upperTri 5 K3 ⊓ L5 K3) psiRho ∧
    IsPrincipalUnipotentCharacter (p := 3) 1 (L5 K3)
      (upperTri 5 K3 ⊓ L5 K3) psiSigma := by
  let hprinc := @isPrincipal_extProd
  let ψρ := psiRho; let ψσ := psiSigma
  have hnorm_st3 := norm_st3Rep; have hst3_f1 := st3Rep_form1; have hst3_f2 := st3Rep_form2
  have hmul_pos : ∀ {Γ : Type} [Group Γ] [Fintype Γ] (a b c : Γ → ℂ) (m : ℕ), 1 ≤ m →
      (∑ g : Γ, a g * a g⁻¹) = (Fintype.card Γ : ℂ) →
      (∃ k₁ : ℕ, (∑ g : Γ, a g * b g⁻¹) = (Fintype.card Γ : ℂ) * (k₁ : ℂ)) →
      (∃ k₂ : ℕ, (∑ g : Γ, a g * c g⁻¹) = (Fintype.card Γ : ℂ) * (k₂ : ℂ)) →
      (∑ g : Γ, a g * (((m : ℕ) : ℂ) * a g⁻¹ + b g⁻¹ + c g⁻¹)) ≠ 0 := by
    rintro Γ _ _ a b c m hm ha ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    have hexp : (∑ g : Γ, a g * (((m : ℕ) : ℂ) * a g⁻¹ + b g⁻¹ + c g⁻¹)) =
        (Fintype.card Γ : ℂ) * ((m + k₁ + k₂ : ℕ) : ℂ) := by
      have : ∀ g, a g * ((m : ℂ) * a g⁻¹ + b g⁻¹ + c g⁻¹) =
          (m : ℂ) * (a g * a g⁻¹) + a g * b g⁻¹ + a g * c g⁻¹ := fun _ => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, ha, hk₁, hk₂]; push_cast; ring
    rw [hexp]; exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
      (Nat.cast_ne_zero.mpr (by omega))
  have hψρ_princ : IsPrincipalUnipotentCharacter (p := 3) 1 (L5 K3)
      (upperTri 5 K3 ⊓ L5 K3) ψρ :=
    hprinc st3Rep (trivRep (GLn 2 F3)) hnorm_st3 (norm_trivRep _)
      (fun q => by simp [trace_extProdRep, trace_trivRep, hst3_f2, trace_permRep])
      (by
        let v21x2 : Representation ℂ (GLn 3 F3) (zeroSumSub (Line 3) × zeroSumSub (Line 3)) :=
          { toFun := fun g => LinearMap.prodMap (v21Rep g) (v21Rep g)
            map_one' := by ext <;> simp
            map_mul' := fun _ _ => by apply LinearMap.ext; rintro ⟨_, _⟩; simp [map_mul] }
        have hF : ∀ g : GLn 3 F3, LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 g⁻¹) =
            ((1 : ℕ) : ℂ) * LinearMap.trace ℂ WSt3 (st3Rep g⁻¹) +
            LinearMap.trace ℂ ℂ (trivRep (GLn 3 F3) g⁻¹) +
            LinearMap.trace ℂ _ (v21x2 g⁻¹) := fun g => by
          change _ = _ + _ + LinearMap.trace ℂ _ (LinearMap.prodMap (v21Rep g⁻¹) (v21Rep g⁻¹))
          rw [hst3_f1, trace_trivRep, LinearMap.trace_prodMap']; push_cast; ring
        refine ne_of_eq_of_ne (Finset.sum_congr rfl fun g _ => by rw [hF g]) ?_
        exact @hmul_pos (GLn 3 F3) _ _
          (fun g => LinearMap.trace ℂ WSt3 (st3Rep g))
          (fun g => LinearMap.trace ℂ ℂ (trivRep (GLn 3 F3) g))
          (fun g => LinearMap.trace ℂ _ (v21x2 g)) 1 le_rfl hnorm_st3
          (sum_trace_mul_inv_nonneg_nat st3Rep (trivRep _))
          (sum_trace_mul_inv_nonneg_nat st3Rep v21x2))
      (by
        have hL : ∀ g : GLn 2 F3, LinearMap.trace ℂ _ (permRep (GLn 2 F3) (Line 2) g⁻¹) =
            ((1 : ℕ) : ℂ) * LinearMap.trace ℂ ℂ (trivRep (GLn 2 F3) g⁻¹) +
            LinearMap.trace ℂ _ (st2Rep g⁻¹) + 0 := fun g => by
          rw [trace_trivRep, st2Rep, trace_zeroSumRep, ← trace_permRep (X := Line 2)]; push_cast; ring
        refine ne_of_eq_of_ne (Finset.sum_congr rfl fun g _ => by rw [hL g]) ?_
        exact @hmul_pos (GLn 2 F3) _ _
          (fun g => LinearMap.trace ℂ ℂ (trivRep (GLn 2 F3) g))
          (fun g => LinearMap.trace ℂ _ (st2Rep g))
          (fun _ => 0) 1 le_rfl (norm_trivRep _)
          (sum_trace_mul_inv_nonneg_nat (trivRep _) st2Rep) ⟨0, by rw [Nat.cast_zero, mul_zero]; exact Finset.sum_eq_zero fun _ _ => mul_zero _⟩)
  have hψσ_princ : IsPrincipalUnipotentCharacter (p := 3) 1 (L5 K3)
      (upperTri 5 K3 ⊓ L5 K3) ψσ :=
    hprinc v21Rep st2Rep norm_v21Rep norm_st2Rep
      (fun q => by simp [trace_extProdRep, st2Rep, trace_zeroSumRep])
      (by
        have hF : ∀ g : GLn 3 F3, LinearMap.trace ℂ _ (permRep (GLn 3 F3) Flag3 g⁻¹) =
            ((2 : ℕ) : ℂ) * LinearMap.trace ℂ _ (v21Rep g⁻¹) +
            LinearMap.trace ℂ ℂ (trivRep (GLn 3 F3) g⁻¹) +
            LinearMap.trace ℂ WSt3 (st3Rep g⁻¹) := fun g => by
          rw [hst3_f1, trace_trivRep]; push_cast; ring
        refine ne_of_eq_of_ne (Finset.sum_congr rfl fun g _ => by rw [hF g]) ?_
        exact @hmul_pos (GLn 3 F3) _ _
          (fun g => LinearMap.trace ℂ _ (v21Rep g))
          (fun g => LinearMap.trace ℂ ℂ (trivRep (GLn 3 F3) g))
          (fun g => LinearMap.trace ℂ WSt3 (st3Rep g)) 2 (by omega) norm_v21Rep
          (sum_trace_mul_inv_nonneg_nat v21Rep (trivRep _))
          (sum_trace_mul_inv_nonneg_nat v21Rep st3Rep))
      (by
        have hL : ∀ g : GLn 2 F3, LinearMap.trace ℂ _ (permRep (GLn 2 F3) (Line 2) g⁻¹) =
            ((1 : ℕ) : ℂ) * LinearMap.trace ℂ _ (st2Rep g⁻¹) +
            LinearMap.trace ℂ ℂ (trivRep (GLn 2 F3) g⁻¹) + 0 := fun g => by
          rw [trace_trivRep, st2Rep, trace_zeroSumRep, ← trace_permRep (X := Line 2)]; push_cast; ring
        refine ne_of_eq_of_ne (Finset.sum_congr rfl fun g _ => by rw [hL g]) ?_
        exact @hmul_pos (GLn 2 F3) _ _
          (fun g => LinearMap.trace ℂ _ (st2Rep g))
          (fun g => LinearMap.trace ℂ ℂ (trivRep (GLn 2 F3) g))
          (fun _ => 0) 1 le_rfl norm_st2Rep
          (sum_trace_mul_inv_nonneg_nat st2Rep (trivRep _)) ⟨0, by rw [Nat.cast_zero, mul_zero]; exact Finset.sum_eq_zero fun _ _ => mul_zero _⟩)
  exact ⟨hψρ_princ, hψσ_princ⟩

lemma unip_char_pack :
    (∀ u₁ : GLn 3 F3, ((u₁ : SqMat 3 F3) - 1) ^ 5 = 0 →
      LinearMap.trace ℂ WSt3 (st3Rep u₁) = if u₁ = 1 then 27 else 0) ∧
    (∀ u₂ : GLn 2 F3, ((u₂ : SqMat 2 F3) - 1) ^ 5 = 0 →
      LinearMap.trace ℂ _ (st2Rep u₂) = if u₂ = 1 then 3 else 0) ∧
    (∀ u₁ : GLn 3 F3, ((u₁ : SqMat 3 F3) - 1) ^ 5 = 0 →
      ∃ k : ℕ, LinearMap.trace ℂ _ (v21Rep u₁) = (k : ℂ) ∧
        (k ≠ 0 ↔ Module.finrank F3 (LinearMap.range ((u₁ : SqMat 3 F3) - 1).mulVecLin) ≤ 1)) ∧
    (∀ q : GLn 3 F3 × GLn 2 F3, ((q.2 : SqMat 2 F3) - 1) ^ 5 = 0 → thetaF3 q = 1) ∧
    (∀ p : P5 F3, ((p.1 : SqMat 5 F3) - 1) ^ 5 = 0 →
      (((projP5F3 p).1 : SqMat 3 F3) - 1) ^ 5 = 0 ∧
      (((projP5F3 p).2 : SqMat 2 F3) - 1) ^ 5 = 0) ∧
    (∀ g : frobFixed (p := 3) 1 (⊤ : Subgroup (GLn 5 K3)), IsUnipotent g.1.1 →
      ((glFrobEquiv 5 g : SqMat 5 F3) - 1) ^ 5 = 0) ∧
    (∀ l : frobFixed (p := 3) 1 (L5 K3), IsUnipotent l.1.1 →
      (((l5FrobEquiv l).1 : SqMat 3 F3) - 1) ^ 5 = 0 ∧
      (((l5FrobEquiv l).2 : SqMat 2 F3) - 1) ^ 5 = 0) := by
  have hst3_f2 := st3Rep_form2
  have hst3_unip : ∀ u₁ : GLn 3 F3, ((u₁ : SqMat 3 F3) - 1) ^ 5 = 0 →
      LinearMap.trace ℂ WSt3 (st3Rep u₁) = if u₁ = 1 then 27 else 0 := fun u₁ hu => by
    rw [hst3_f2, trace_permRep, trace_permRep, trace_permRep]
    have h := congr_arg (Int.cast : ℤ → ℂ) (st3_char_on_unip (u := u₁) ⟨5, hu⟩)
    push_cast at h
    by_cases h1 : u₁ = 1 <;> simp [h1] at h ⊢ <;> exact h
  have hst2_unip : ∀ u₂ : GLn 2 F3, ((u₂ : SqMat 2 F3) - 1) ^ 5 = 0 →
      LinearMap.trace ℂ _ (st2Rep u₂) = if u₂ = 1 then 3 else 0 := fun u₂ hu => by
    rw [trace_zeroSumRep]
    have hfix : (Finset.univ.filter fun L : Line 2 => u₂ • L = L).card =
        (Finset.univ.filter fun L : Line 2 =>
          L.1 ≤ LinearMap.ker ((u₂ : SqMat 2 F3) - 1).mulVecLin).card := by
      congr 1; ext L; simp [unip_fixes_line_iff ⟨5, hu⟩]
    rw [hfix]
    have hcl := card_lines_le (LinearMap.ker ((u₂ : SqMat 2 F3) - 1).mulVecLin)
    by_cases hu1 : u₂ = 1
    · subst hu1
      have htop : LinearMap.ker (((1 : GLn 2 F3) : SqMat 2 F3) - 1).mulVecLin = ⊤ := by ext x; simp
      rw [htop, finrank_top, Module.finrank_fin_fun] at hcl
      have hc4 : (Finset.univ.filter fun L : Line 2 => L.1 ≤ LinearMap.ker (((1 : GLn 2 F3) : SqMat 2 F3) - 1).mulVecLin).card = 4 := by
        rw [htop]; omega
      rw [if_pos rfl, hc4]; norm_num
    · rw [if_neg hu1]
      have hlt2 : Module.finrank F3 (LinearMap.ker ((u₂ : SqMat 2 F3) - 1).mulVecLin) < 2 := by
        by_contra hge
        have htop : LinearMap.ker ((u₂ : SqMat 2 F3) - 1).mulVecLin = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by
            have h1 := Submodule.finrank_le (LinearMap.ker ((u₂ : SqMat 2 F3) - 1).mulVecLin)
            rw [Module.finrank_fin_fun] at h1 ⊢; omega)
        apply hu1; ext a b
        have h0 : ((u₂ : SqMat 2 F3) - 1) = 0 :=
          Matrix.ext_of_mulVec_single fun s => by
            have hm : Pi.single s (1 : F3) ∈ LinearMap.ker ((u₂ : SqMat 2 F3) - 1).mulVecLin :=
              htop ▸ Submodule.mem_top
            change ((u₂ : SqMat 2 F3) - 1).mulVec (Pi.single s 1) = 0 at hm
            exact hm.trans (Matrix.zero_mulVec _).symm
        exact congr_fun (congr_fun (sub_eq_zero.mp h0) a) b
      have hpos : 1 ≤ Module.finrank F3 (LinearMap.ker ((u₂ : SqMat 2 F3) - 1).mulVecLin) := by
        by_contra h0
        have hinj : Function.Injective ((u₂ : SqMat 2 F3) - 1).mulVecLin :=
          LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
        have hN2 : ((u₂ : SqMat 2 F3) - 1) ^ 2 = 0 := nilp_pow_dim_eq_zero _ hu
        have h0v : (Pi.single 0 (1 : F3) : Fin 2 → F3) = 0 := hinj (hinj (by
          change ((u₂ : SqMat 2 F3) - 1).mulVec (((u₂ : SqMat 2 F3) - 1).mulVec _) = _
          rw [Matrix.mulVec_mulVec, ← sq, hN2, Matrix.zero_mulVec]; rfl))
        exact (one_ne_zero : (1 : F3) ≠ 0) (by simpa using congr_fun h0v 0)
      have hk1 : Module.finrank F3 (LinearMap.ker ((u₂ : SqMat 2 F3) - 1).mulVecLin) = 1 := by omega
      rw [hk1] at hcl
      have hc1 : (Finset.univ.filter fun L : Line 2 =>
          L.1 ≤ LinearMap.ker ((u₂ : SqMat 2 F3) - 1).mulVecLin).card = 1 := by omega
      rw [hc1]; norm_num
  have hv21_unip : ∀ u₁ : GLn 3 F3, ((u₁ : SqMat 3 F3) - 1) ^ 5 = 0 →
      ∃ k : ℕ, LinearMap.trace ℂ _ (v21Rep u₁) = (k : ℂ) ∧
        (k ≠ 0 ↔ Module.finrank F3 (LinearMap.range ((u₁ : SqMat 3 F3) - 1).mulVecLin) ≤ 1) :=
    fun u₁ hu => by
      rw [trace_zeroSumRep]
      let N := (u₁ : SqMat 3 F3) - 1
      have hfix : (Finset.univ.filter fun L : Line 3 => u₁ • L = L).card =
          (Finset.univ.filter fun L : Line 3 => L.1 ≤ LinearMap.ker N.mulVecLin).card := by
        congr 1; ext L; simp [unip_fixes_line_iff ⟨5, hu⟩, N]
      rw [hfix]
      have hcl := card_lines_le (LinearMap.ker N.mulVecLin)
      have hrn := LinearMap.finrank_range_add_finrank_ker N.mulVecLin
      rw [Module.finrank_fin_fun] at hrn
      have hpos : 1 ≤ Module.finrank F3 (LinearMap.ker N.mulVecLin) := by
        by_contra h0
        have hinj : Function.Injective N.mulVecLin :=
          LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
        have hN3 : N ^ 3 = 0 := nilp_pow_dim_eq_zero N hu
        have h0v : (Pi.single 0 (1 : F3) : Fin 3 → F3) = 0 := hinj (hinj (hinj (by
          change N.mulVec (N.mulVec (N.mulVec _)) = _
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, show N * N * N = N ^ 3 by simp [pow_succ], hN3, Matrix.zero_mulVec]; rfl)))
        exact (one_ne_zero : (1 : F3) ≠ 0) (by simpa using congr_fun h0v 0)
      set dk := Module.finrank F3 (LinearMap.ker N.mulVecLin) with hdk
      have hle3 : dk ≤ 3 := by omega
      interval_cases dk
      · have hc1 : (Finset.univ.filter fun L : Line 3 => L.1 ≤ LinearMap.ker N.mulVecLin).card = 1 := by
          omega
        exact ⟨0, by rw [hc1]; norm_num, by change _ ↔ Module.finrank F3 (LinearMap.range N.mulVecLin) ≤ 1; omega⟩
      · have hc4 : (Finset.univ.filter fun L : Line 3 => L.1 ≤ LinearMap.ker N.mulVecLin).card = 4 := by
          omega
        exact ⟨3, by rw [hc4]; norm_num, by change _ ↔ Module.finrank F3 (LinearMap.range N.mulVecLin) ≤ 1; omega⟩
      · have hc13 : (Finset.univ.filter fun L : Line 3 => L.1 ≤ LinearMap.ker N.mulVecLin).card = 13 := by
          omega
        exact ⟨12, by rw [hc13]; norm_num, by change _ ↔ Module.finrank F3 (LinearMap.range N.mulVecLin) ≤ 1; omega⟩
  have htheta_unip : ∀ q : GLn 3 F3 × GLn 2 F3,
      ((q.2 : SqMat 2 F3) - 1) ^ 5 = 0 → thetaF3 q = 1 := fun q hq2 => by
    have hq9 : q.2 ^ 9 = 1 := by
      ext a b; let N := (q.2 : SqMat 2 F3) - 1
      have hN9 : N ^ 9 = 0 := by show N ^ (5 + 4) = 0; rw [pow_add, hq2, zero_mul]
      have hadd3 : ∀ M : SqMat 2 F3, (1 + M) ^ 3 = 1 + M ^ 3 := fun M => by
        have h3 : (3 : F3) = 0 := rfl
        have he : (1 + M) ^ 3 = 1 + (3 : F3) • M + (3 : F3) • M ^ 2 + M ^ 3 := by
          ext r s; simp [pow_succ, mul_add, add_mul]; ring
        rw [he, h3]; simp
      have hp : (q.2 : SqMat 2 F3) ^ 9 = 1 := by
        rw [show (q.2 : SqMat 2 F3) = 1 + N by simp [N], show (9 : ℕ) = 3 * 3 from rfl,
          pow_mul, hadd3 N, hadd3 (N ^ 3), ← pow_mul, hN9, add_zero]
      exact congr_fun (congr_fun hp a) b
    have h9 : thetaF3 q ^ 9 = 1 := by
      change (f3Sign (GeneralLinearGroup.det q.2)) ^ 9 = 1
      rw [← map_pow, ← map_pow, hq9, map_one, map_one]
    have h2 : thetaF3 q ^ 2 = 1 := by
      change (if _ then (1 : ℂˣ) else omegaC) ^ 2 = 1; split_ifs <;> (ext; simp [omegaC])
    calc thetaF3 q = thetaF3 q ^ 9 * (thetaF3 q ^ 2)⁻¹ ^ 4 := by group
      _ = 1 := by rw [h9, h2]; simp
  have hunip_p5_blocks : ∀ p : P5 F3, ((p.1 : SqMat 5 F3) - 1) ^ 5 = 0 →
      (((projP5F3 p).1 : SqMat 3 F3) - 1) ^ 5 = 0 ∧
      (((projP5F3 p).2 : SqMat 2 F3) - 1) ^ 5 = 0 := fun p hp => by
    let M : P5 F3 → SqMat 5 F3 := fun x => (x.1 : SqMat 5 F3) - 1
    let A1 : SqMat 3 F3 := ((projP5F3 p).1 : SqMat 3 F3) - 1
    let A2 : SqMat 2 F3 := ((projP5F3 p).2 : SqMat 2 F3) - 1
    have hlow : ∀ i j : Fin 5, 3 ≤ i.1 → j.1 < 3 → (M p) i j = 0 := fun i j hi hj => by
      have hne : i ≠ j := Fin.ne_of_val_ne (by omega); simp [M, p.2 i j hi hj, Matrix.one_apply_ne hne]
    have hpow : ∀ k : ℕ,
        (∀ i j : Fin 5, 3 ≤ i.1 → j.1 < 3 → ((M p) ^ k) i j = 0) ∧
        (∀ a b : Fin 3, ((M p) ^ k) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = (A1 ^ k) a b) ∧
        (∀ a b : Fin 2, ((M p) ^ k) ⟨a.1 + 3, by omega⟩ ⟨b.1 + 3, by omega⟩ = (A2 ^ k) a b) := by
      intro k; induction k with
      | zero =>
        refine ⟨fun i j hi hj => Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega)),
          fun a b => by simp [Matrix.one_apply, Fin.ext_iff],
          fun a b => by simp [Matrix.one_apply, Fin.ext_iff]⟩
      | succ k ih =>
        rcases ih with ⟨hkl, hk1, hk2⟩
        refine ⟨fun i j hi hj => ?_, fun a b => ?_, fun a b => ?_⟩
        · rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hr : r.1 < 3
          · rw [hkl i r hi hr, zero_mul]
          · rw [hlow r j (by omega) hj, mul_zero]
        · rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_five, Matrix.mul_apply, Fin.sum_univ_three]
          rw [hlow 3 _ (by omega) b.2, hlow 4 _ (by omega) b.2, mul_zero, mul_zero, add_zero, add_zero]
          change _ = (A1 ^ k) a 0 * A1 0 b + (A1 ^ k) a 1 * A1 1 b + (A1 ^ k) a 2 * A1 2 b
          have he1 : ∀ r : Fin 3, M p ⟨r.1, by omega⟩ ⟨b.1, by omega⟩ = A1 r b := fun r => by
            dsimp only [A1, M, projP5F3, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.sub_apply, Matrix.one_apply]
            exact congr_arg₂ (· - ·) rfl (if_congr (by simp [Fin.ext_iff]) rfl rfl)
          rw [← hk1 a 0, ← hk1 a 1, ← hk1 a 2, ← he1 0, ← he1 1, ← he1 2]; rfl
        · rw [pow_succ, pow_succ, Matrix.mul_apply, Fin.sum_univ_five, Matrix.mul_apply, Fin.sum_univ_two]
          rw [hkl _ 0 (by dsimp; omega) (by omega), hkl _ 1 (by dsimp; omega) (by omega),
            hkl _ 2 (by dsimp; omega) (by omega), zero_mul, zero_mul, zero_mul, zero_add, zero_add, zero_add]
          change _ = (A2 ^ k) a 0 * A2 0 b + (A2 ^ k) a 1 * A2 1 b
          have he2 : ∀ r : Fin 2, M p ⟨r.1 + 3, by omega⟩ ⟨b.1 + 3, by omega⟩ = A2 r b := fun r => by
            dsimp only [A2, M, projP5F3, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.sub_apply, Matrix.one_apply]
            exact congr_arg₂ (· - ·) rfl (if_congr (by simp [Fin.ext_iff]) rfl rfl)
          rw [← hk2 a 0, ← hk2 a 1, ← he2 0, ← he2 1]; rfl
    rcases hpow 5 with ⟨_, h1, h2⟩
    exact ⟨Matrix.ext fun a b => (h1 a b).symm.trans (congr_fun (congr_fun hp _) _),
      Matrix.ext fun a b => (h2 a b).symm.trans (congr_fun (congr_fun hp _) _)⟩
  have hunip_K_to_F : ∀ g : frobFixed (p := 3) 1 (⊤ : Subgroup (GLn 5 K3)),
      IsUnipotent g.1.1 → (((glFrobEquiv 5 g) : SqMat 5 F3) - 1) ^ 5 = 0 :=
    fun g hU => by
      have hg : g.1.1 = GeneralLinearGroup.map (algebraMap F3 K3) (glFrobEquiv 5 g) :=
        congr_arg (fun z => z.1.1) ((glFrobEquiv 5).symm_apply_apply g).symm
      rw [hg] at hU
      ext i j; apply (algebraMap F3 K3).injective; change _ = (algebraMap F3 K3) 0; rw [map_zero]
      have hmap : (((glFrobEquiv 5 g : SqMat 5 F3) - 1) ^ 5).map (algebraMap F3 K3) =
          (((GeneralLinearGroup.map (algebraMap F3 K3) (glFrobEquiv 5 g) : GLn 5 K3) :
            SqMat 5 K3) - 1) ^ 5 := by
        have hp := (RingHom.mapMatrix (m := Fin 5) (algebraMap F3 K3)).map_pow
          ((glFrobEquiv 5 g : SqMat 5 F3) - 1) 5
        have hsub : (RingHom.mapMatrix (m := Fin 5) (algebraMap F3 K3))
            ((glFrobEquiv 5 g : SqMat 5 F3) - 1) =
            ((GeneralLinearGroup.map (algebraMap F3 K3) (glFrobEquiv 5 g) : GLn 5 K3) :
              SqMat 5 K3) - 1 := by
          ext r s; simp [RingHom.mapMatrix_apply, Matrix.one_apply]
        rw [hsub] at hp; exact hp
      exact (congr_fun (congr_fun hmap i) j).trans (congr_fun (congr_fun hU i) j)
  have hunip_L_to_F : ∀ l : frobFixed (p := 3) 1 (L5 K3), IsUnipotent l.1.1 →
      (((l5FrobEquiv l).1 : SqMat 3 F3) - 1) ^ 5 = 0 ∧
      (((l5FrobEquiv l).2 : SqMat 2 F3) - 1) ^ 5 = 0 := fun l hU => by
    let g5 : frobFixed (p := 3) 1 (⊤ : Subgroup (GLn 5 K3)) := ⟨⟨l.1.1, trivial⟩, l.2⟩
    have h5 := hunip_K_to_F g5 hU
    have hp : glFrobEquiv 5 g5 ∈ P5 F3 := fun i j hi hj => by
      apply (algebraMap F3 K3).injective; rw [map_zero]
      have he : algebraMap F3 K3 ((glFrobEquiv 5 g5 : SqMat 5 F3) i j) =
          (l.1.1 : SqMat 5 K3) i j :=
        congr_arg (fun z => (z.1.1 : SqMat 5 K3) i j) ((glFrobEquiv 5).symm_apply_apply g5)
      exact he.trans (l.1.2 i j (by omega))
    have hpr : projP5F3 ⟨glFrobEquiv 5 g5, hp⟩ = l5FrobEquiv l := by
      have he : ∀ i j, algebraMap F3 K3 ((glFrobEquiv 5 g5 : SqMat 5 F3) i j) =
          (l.1.1 : SqMat 5 K3) i j := fun i j =>
        congr_arg (fun z => (z.1.1 : SqMat 5 K3) i j) ((glFrobEquiv 5).symm_apply_apply g5)
      have hl : l = l5FrobEquiv.symm (l5FrobEquiv l) := (l5FrobEquiv.symm_apply_apply l).symm
      apply Prod.ext <;> ext a b <;> apply (algebraMap F3 K3).injective
      · change algebraMap F3 K3 ((glFrobEquiv 5 g5 : SqMat 5 F3) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩) = _
        rw [he, congr_arg (fun z : frobFixed 1 (L5 K3) => (z.1.1 : SqMat 5 K3) _ _) hl]
        simp [l5FrobEquiv, blockEquivL5, blockMat, split5, glFrobEquiv_symm_val]
      · change algebraMap F3 K3 ((glFrobEquiv 5 g5 : SqMat 5 F3) ⟨a.1 + 3, by omega⟩ ⟨b.1 + 3, by omega⟩) = _
        rw [he, congr_arg (fun z : frobFixed 1 (L5 K3) => (z.1.1 : SqMat 5 K3) _ _) hl]
        simp [l5FrobEquiv, blockEquivL5, blockMat, split5, glFrobEquiv_symm_val]
    simpa [hpr] using hunip_p5_blocks ⟨glFrobEquiv 5 g5, hp⟩ h5
  exact ⟨hst3_unip, hst2_unip, hv21_unip, htheta_unip, hunip_p5_blocks, hunip_K_to_F, hunip_L_to_F⟩

lemma sum_pos_of_nonneg {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (f : α → ℂ) (a₀ : α) (ha₀ : P a₀)
    (hnn : ∀ a, P a → ∃ r : ℝ, 0 ≤ r ∧ f a = (r : ℂ))
    (hpos : ∃ r₀ : ℝ, 0 < r₀ ∧ f a₀ = (r₀ : ℂ)) :
    (∑ a : α, if P a then f a else 0) ≠ 0 := by
  intro h0
  have hre := congr_arg Complex.re h0
  simp only [Complex.re_sum, Complex.zero_re] at hre
  have hall : ∀ a ∈ (Finset.univ : Finset α), 0 ≤ (if P a then f a else 0).re := fun a _ => by
    by_cases h : P a
    · rcases hnn a h with ⟨r, hr, hfr⟩; simp [h, hfr, hr]
    · simp [h]
  rcases hpos with ⟨r₀, hr₀, hfr₀⟩
  have hlt : 0 < (if P a₀ then f a₀ else 0).re := by simp [ha₀, hfr₀, hr₀]
  linarith [Finset.single_le_sum hall (Finset.mem_univ a₀)]

noncomputable def uLrho : L5 K3 := blockEquivL5 K3 (1, transv 0 1 (by decide) 1)

noncomputable def uLsigma : L5 K3 := blockEquivL5 K3 (transv 0 1 (by decide) 1, 1)

lemma isUnipotent_conj {H : Subgroup (GLn 5 K3)} {u v : H}
    (hu : IsUnipotent u.1) (hv : v ∈ conjClass u) : IsUnipotent v.1 := by
  rcases hv with ⟨g, rfl⟩
  change (((g.1 : SqMat 5 K3) * (u.1 : SqMat 5 K3) *
    ((g.1⁻¹ : GLn 5 K3) : SqMat 5 K3)) - 1) ^ 5 = 0
  have hval : (g.1 : SqMat 5 K3) * ((g.1⁻¹ : GLn 5 K3) : SqMat 5 K3) = 1 := g.1.val_inv
  have hinv : ((g.1⁻¹ : GLn 5 K3) : SqMat 5 K3) * (g.1 : SqMat 5 K3) = 1 := g.1.inv_val
  have h1 : (g.1 : SqMat 5 K3) * (u.1 : SqMat 5 K3) *
      ((g.1⁻¹ : GLn 5 K3) : SqMat 5 K3) - 1 =
      (g.1 : SqMat 5 K3) * ((u.1 : SqMat 5 K3) - 1) *
      ((g.1⁻¹ : GLn 5 K3) : SqMat 5 K3) := by
    calc (g.1 : SqMat 5 K3) * (u.1 : SqMat 5 K3) * ((g.1⁻¹ : GLn 5 K3) : SqMat 5 K3) - 1
        = (g.1 : SqMat 5 K3) * (u.1 : SqMat 5 K3) * ((g.1⁻¹ : GLn 5 K3) : SqMat 5 K3) - (g.1 : SqMat 5 K3) * ((g.1⁻¹ : GLn 5 K3) : SqMat 5 K3) := by rw [hval]
      _ = _ := by rw [← sub_mul]; congr 1; rw [mul_sub, mul_one]
  have hpow : ∀ m : ℕ, ((g.1 : SqMat 5 K3) * ((u.1 : SqMat 5 K3) - 1) *
      ((g.1⁻¹ : GLn 5 K3) : SqMat 5 K3)) ^ m =
      (g.1 : SqMat 5 K3) * ((u.1 : SqMat 5 K3) - 1) ^ m *
      ((g.1⁻¹ : GLn 5 K3) : SqMat 5 K3) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc _ = (g.1 : SqMat 5 K3) * ((u.1 : SqMat 5 K3) - 1) ^ m *
          (((g.1⁻¹ : GLn 5 K3) : SqMat 5 K3) * (g.1 : SqMat 5 K3)) *
          ((u.1 : SqMat 5 K3) - 1) * ((g.1⁻¹ : GLn 5 K3) : SqMat 5 K3) := by
            simp only [mul_assoc]
        _ = _ := by rw [hinv, mul_one]; simp only [mul_assoc]
  have hu5 : ((u.1 : SqMat 5 K3) - 1) ^ 5 = 0 := hu
  rw [h1, hpow 5, hu5, mul_zero, zero_mul]

lemma isZariskiConnected_of_ratParam {m : ℕ} {ι : Type} [Fintype ι] (H : Subgroup (GLn m K3))
    (P : Fin m → Fin m → MvPolynomial ι K3) (hpoly Q : MvPolynomial ι K3)
    (hh : hpoly ≠ 0)
    (h1 : ∀ x : ι → K3, MvPolynomial.eval x hpoly ≠ 0 →
      ∃ g ∈ H, (∀ i j, (g : SqMat m K3) i j = MvPolynomial.eval x (P i j)) ∧
        ((g⁻¹ : GLn m K3) : SqMat m K3).det =
          MvPolynomial.eval x Q * (MvPolynomial.eval x hpoly)⁻¹)
    (h2 : ∀ g ∈ H, ∃ x : ι → K3, MvPolynomial.eval x hpoly ≠ 0 ∧
      (∀ i j, (g : SqMat m K3) i j = MvPolynomial.eval x (P i j)) ∧
      ((g⁻¹ : GLn m K3) : SqMat m K3).det =
        MvPolynomial.eval x Q * (MvPolynomial.eval x hpoly)⁻¹) :
    IsZariskiConnected H := by
  rintro C₁ C₂ ⟨S₁, rfl⟩ ⟨S₂, rfl⟩ hcov hdisj
  by_contra hboth; rw [not_or] at hboth
  rcases Set.nonempty_iff_ne_empty.mpr hboth.1 with ⟨g₁, hm₁⟩
  rcases Set.nonempty_iff_ne_empty.mpr hboth.2 with ⟨g₂, hm₂⟩
  have hg₁H : g₁ ∈ H := hm₁.1; have hg₁ : ∀ f ∈ S₁, MvPolynomial.eval (glCoords g₁) f = 0 := hm₁.2
  have hg₂H : g₂ ∈ H := hm₂.1; have hg₂ : ∀ f ∈ S₂, MvPolynomial.eval (glCoords g₂) f = 0 := hm₂.2
  have hnot : ¬ (∀ f ∈ S₁, ∀ x : ι → K3, MvPolynomial.eval x hpoly ≠ 0 →
      ∀ g ∈ H, (∀ i j, (g : SqMat m K3) i j = MvPolynomial.eval x (P i j)) →
        ((g⁻¹ : GLn m K3) : SqMat m K3).det =
          MvPolynomial.eval x Q * (MvPolynomial.eval x hpoly)⁻¹ →
        MvPolynomial.eval (glCoords g) f = 0) ∨
      ¬ (∀ f ∈ S₂, ∀ x : ι → K3, MvPolynomial.eval x hpoly ≠ 0 →
      ∀ g ∈ H, (∀ i j, (g : SqMat m K3) i j = MvPolynomial.eval x (P i j)) →
        ((g⁻¹ : GLn m K3) : SqMat m K3).det =
          MvPolynomial.eval x Q * (MvPolynomial.eval x hpoly)⁻¹ →
        MvPolynomial.eval (glCoords g) f = 0) := by
    left; intro hall
    rcases h2 g₂ hg₂H with ⟨x, hx, hij, hdet⟩
    exact Set.not_nonempty_iff_eq_empty.mpr hdisj
      ⟨g₂, hg₂H, fun f hf => hall f hf x hx g₂ hg₂H hij hdet, hg₂⟩
  have lift : ∀ f : MvPolynomial ((Fin m × Fin m) ⊕ Unit) K3,
      ∃ (k : ℕ) (F : MvPolynomial ι K3), ∀ (x : ι → K3) (g : GLn m K3),
        MvPolynomial.eval x hpoly ≠ 0 →
        (∀ i j, (g : SqMat m K3) i j = MvPolynomial.eval x (P i j)) →
        ((g⁻¹ : GLn m K3) : SqMat m K3).det =
          MvPolynomial.eval x Q * (MvPolynomial.eval x hpoly)⁻¹ →
        (MvPolynomial.eval x hpoly) ^ k * MvPolynomial.eval (glCoords g) f =
          MvPolynomial.eval x F := fun f => by
    refine ⟨f.totalDegree, ∑ d ∈ f.support, MvPolynomial.C (f.coeff d) *
        hpoly ^ (f.totalDegree - d (Sum.inr ())) *
        (∏ p : Fin m × Fin m, (P p.1 p.2) ^ d (Sum.inl p)) * Q ^ d (Sum.inr ()), ?_⟩
    intro x g hx hij hdet
    have hevf : MvPolynomial.eval (glCoords g) f = ∑ d ∈ f.support, f.coeff d * ∏ i, glCoords g i ^ d i := MvPolynomial.eval_eq' _ _
    rw [hevf, Finset.mul_sum, map_sum (MvPolynomial.eval x)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hle' : d (Sum.inr ()) ≤ f.totalDegree := by
      refine le_trans ?_ (Finset.le_sup hd)
      change d (Sum.inr ()) ≤ ∑ v ∈ d.support, d v
      by_cases h0 : d (Sum.inr ()) = 0
      · omega
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
    have hhk : (MvPolynomial.eval x hpoly) ^ f.totalDegree =
        (MvPolynomial.eval x hpoly) ^ (f.totalDegree - d (Sum.inr ())) *
        (MvPolynomial.eval x hpoly) ^ d (Sum.inr ()) := by rw [← pow_add, Nat.sub_add_cancel hle']
    have hprod : (∏ v : (Fin m × Fin m) ⊕ Unit, glCoords g v ^ d v) =
        (∏ p : Fin m × Fin m, (MvPolynomial.eval x (P p.1 p.2)) ^ d (Sum.inl p)) *
        ((MvPolynomial.eval x Q) ^ d (Sum.inr ()) * ((MvPolynomial.eval x hpoly) ^ d (Sum.inr ()))⁻¹) := by
      rw [Fintype.prod_sum_type, show (∏ u : Unit, glCoords g (Sum.inr u) ^ d (Sum.inr u)) =
        glCoords g (Sum.inr ()) ^ d (Sum.inr ()) from Fintype.prod_unique _]
      simp only [glCoords, hij, hdet, mul_pow, inv_pow]
    rw [hprod, hhk]
    simp only [map_mul, map_pow, map_prod, MvPolynomial.eval_C]
    have hne : (MvPolynomial.eval x hpoly) ^ d (Sum.inr ()) ≠ 0 := pow_ne_zero _ hx
    calc (MvPolynomial.eval x hpoly) ^ (f.totalDegree - d (Sum.inr ())) *
          (MvPolynomial.eval x hpoly) ^ d (Sum.inr ()) *
          (f.coeff d * ((∏ p, MvPolynomial.eval x (P p.1 p.2) ^ d (Sum.inl p)) *
            (MvPolynomial.eval x Q ^ d (Sum.inr ()) * ((MvPolynomial.eval x hpoly) ^ d (Sum.inr ()))⁻¹)))
        = f.coeff d * (MvPolynomial.eval x hpoly) ^ (f.totalDegree - d (Sum.inr ())) *
          (∏ p, MvPolynomial.eval x (P p.1 p.2) ^ d (Sum.inl p)) *
          MvPolynomial.eval x Q ^ d (Sum.inr ()) *
          ((MvPolynomial.eval x hpoly) ^ d (Sum.inr ()) * ((MvPolynomial.eval x hpoly) ^ d (Sum.inr ()))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hne, mul_one]
  have h1not : ∃ f₁ ∈ S₁, ∃ k₁ F₁, F₁ ≠ 0 ∧ ∀ (x : ι → K3) (g : GLn m K3),
      MvPolynomial.eval x hpoly ≠ 0 →
      (∀ i j, (g : SqMat m K3) i j = MvPolynomial.eval x (P i j)) →
      ((g⁻¹ : GLn m K3) : SqMat m K3).det =
        MvPolynomial.eval x Q * (MvPolynomial.eval x hpoly)⁻¹ →
      (MvPolynomial.eval x hpoly) ^ k₁ * MvPolynomial.eval (glCoords g) f₁ = MvPolynomial.eval x F₁ := by
    by_contra hall; push Not at hall
    rcases h2 g₂ hg₂H with ⟨x, hx, hij, hdet⟩
    refine Set.not_nonempty_iff_eq_empty.mpr hdisj ⟨g₂, hg₂H, fun f hf => ?_, hg₂⟩
    rcases lift f with ⟨k, F, hF⟩
    have hF0 : F = 0 := by by_contra hne; rcases hall f hf k F hne with ⟨x', g', hx2, hij', hdet', hne'⟩; exact hne' (hF x' g' hx2 hij' hdet')
    have := hF x g₂ hx hij hdet; rw [hF0, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hx)
  have h2not : ∃ f₂ ∈ S₂, ∃ k₂ F₂, F₂ ≠ 0 ∧ ∀ (x : ι → K3) (g : GLn m K3),
      MvPolynomial.eval x hpoly ≠ 0 →
      (∀ i j, (g : SqMat m K3) i j = MvPolynomial.eval x (P i j)) →
      ((g⁻¹ : GLn m K3) : SqMat m K3).det =
        MvPolynomial.eval x Q * (MvPolynomial.eval x hpoly)⁻¹ →
      (MvPolynomial.eval x hpoly) ^ k₂ * MvPolynomial.eval (glCoords g) f₂ = MvPolynomial.eval x F₂ := by
    by_contra hall; push Not at hall
    rcases h2 g₁ hg₁H with ⟨x, hx, hij, hdet⟩
    refine Set.not_nonempty_iff_eq_empty.mpr hdisj ⟨g₁, hg₁H, hg₁, fun f hf => ?_⟩
    rcases lift f with ⟨k, F, hF⟩
    have hF0 : F = 0 := by by_contra hne; rcases hall f hf k F hne with ⟨x', g', hx2, hij', hdet', hne'⟩; exact hne' (hF x' g' hx2 hij' hdet')
    have := hF x g₁ hx hij hdet; rw [hF0, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hx)
  clear hnot
  rcases h1not with ⟨f₁, hf₁, k₁, F₁, hF₁, hE₁⟩
  rcases h2not with ⟨f₂, hf₂, k₂, F₂, hF₂, hE₂⟩
  have hprod_ne : hpoly * F₁ * F₂ ≠ 0 := mul_ne_zero (mul_ne_zero hh hF₁) hF₂
  have hzero : ∀ x : ι → K3, MvPolynomial.eval x (hpoly * F₁ * F₂) = 0 := fun x => by
    by_cases hx : MvPolynomial.eval x hpoly = 0
    · simp [hx]
    · rcases h1 x hx with ⟨g, hgH, hij, hdet⟩
      rcases hcov hgH with hC1 | hC2
      · have := hE₁ x g hx hij hdet; rw [hC1 f₁ hf₁, mul_zero] at this; simp [← this]
      · have := hE₂ x g hx hij hdet; rw [hC2 f₂ hf₂, mul_zero] at this; simp [← this]
  exact hprod_ne (MvPolynomial.funext fun x => by simpa using hzero x)

lemma unip_uLrho : IsUnipotent uLrho.1 := by
  have hsq : ((uLrho.1 : SqMat 5 K3) - 1) ^ 2 = 0 := by
    rw [sq]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp [uLrho, blockEquivL5, blockMat, split5, transv]
  show ((uLrho.1 : SqMat 5 K3) - 1) ^ (2 + 3) = 0; rw [pow_add, hsq, zero_mul]

lemma unip_uLsigma : IsUnipotent uLsigma.1 := by
  have hsq : ((uLsigma.1 : SqMat 5 K3) - 1) ^ 2 = 0 := by
    rw [sq]; ext i j; rw [Matrix.mul_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp [uLsigma, blockEquivL5, blockMat, split5, transv]
  show ((uLsigma.1 : SqMat 5 K3) - 1) ^ (2 + 3) = 0; rw [pow_add, hsq, zero_mul]

lemma unipSupport_Lrho :
    IsUnipotentSupport (p := 3) 1 (L5 K3) psiRho (conjClass uLrho) := by
  have hst3_unip := unip_char_pack.1
  have hunip_L_to_F := unip_char_pack.2.2.2.2.2.2
  have hsum_pos_of_nonneg := @sum_pos_of_nonneg
  have hunip_uLρ := unip_uLrho
  let l2 := l2Rep; let ψρ := psiRho; let uLρ := uLrho; let OLρ : Set (L5 K3) := conjClass uLρ
  have hsupp_Lρ : IsUnipotentSupport (p := 3) 1 (L5 K3) ψρ OLρ := by
    refine ⟨⟨uLρ, hunip_uLρ, rfl⟩, ?_, fun O' ⟨w, hwU, hO'⟩ ⟨u, huO', hu_ne⟩ => ?_⟩
    · rw [finsum_eq_sum_of_fintype]
      let l₀ := l5FrobEquiv.symm (1, transv 0 1 (by decide) 1)
      have hl₀ : (l₀ : L5 K3) = uLρ := by
        apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [l₀, uLρ, uLrho, l5FrobEquiv, blockEquivL5, blockMat, split5, glFrobEquiv_symm_val, transv]
      refine hsum_pos_of_nonneg (fun l : frobFixed 1 (L5 K3) => l.1 ∈ OLρ) ψρ l₀
        (hl₀ ▸ ⟨1, by group⟩)
        (fun l hl => by
          rcases hunip_L_to_F l (isUnipotent_conj (u := uLrho) (v := l.1) hunip_uLρ hl) with ⟨h1, _⟩
          rw [show ψρ l = LinearMap.trace ℂ _ (l2Rep (l5FrobEquiv l)) from rfl, trace_extProdRep, trace_trivRep, mul_one, hst3_unip _ h1]
          by_cases h1e : (l5FrobEquiv l).1 = 1
          · rw [if_pos h1e]; exact ⟨27, by norm_num, by norm_num⟩
          · rw [if_neg h1e]; exact ⟨0, le_rfl, by norm_num⟩)
        ⟨27, by norm_num, by
          change LinearMap.trace ℂ _ (l2Rep (l5FrobEquiv l₀)) = _
          rw [MulEquiv.apply_symm_apply, trace_extProdRep, trace_trivRep, mul_one, hst3_unip 1 (by simp), if_pos rfl]; norm_num⟩
    · subst hO'
      rcases hunip_L_to_F u (isUnipotent_conj hwU huO') with ⟨h1, h2⟩
      rw [show ψρ u = LinearMap.trace ℂ _ (l2Rep (l5FrobEquiv u)) from rfl, trace_extProdRep, trace_trivRep, mul_one, hst3_unip _ h1] at hu_ne
      have hu1 : (l5FrobEquiv u).1 = 1 := by by_contra h; simp [h] at hu_ne
      have hcw : conjClass w = conjClass (u : L5 K3) := by
        rcases huO' with ⟨g, hg⟩; ext z; simp only [conjClass, Set.mem_ofPred]
        exact ⟨fun ⟨k, hk⟩ => ⟨k * g⁻¹, by rw [hk, hg]; group⟩,
          fun ⟨k, hk⟩ => ⟨k * g, by rw [hk, hg]; group⟩⟩
      rw [hcw]; refine conjClass_subset_zariskiClosure (L5 K3) ?_
      have hueq : (u : L5 K3) = blockEquivL5 K3 (1, ((glFrobEquiv 2).symm (l5FrobEquiv u).2).1.1) := by
        set q := l5FrobEquiv u
        have h := congr_arg Subtype.val (l5FrobEquiv.symm_apply_apply u).symm
        change (u : L5 K3) = (l5FrobEquiv.symm q).1 at h
        rw [h, show q = (1, q.2) from Prod.ext hu1 rfl]
        change blockEquivL5 K3 (((glFrobEquiv 3).symm 1).1.1, ((glFrobEquiv 2).symm q.2).1.1) = _
        rw [map_one]; rfl
      rw [hueq]; refine gl2_unip_in_closure _ (nilp_pow_dim_eq_zero (k := 5) _ ?_)
      have hmap := (RingHom.mapMatrix (m := Fin 2) (algebraMap F3 K3)).map_pow
        (((l5FrobEquiv u).2 : SqMat 2 F3) - 1) 5
      have hsub : (RingHom.mapMatrix (m := Fin 2) (algebraMap F3 K3))
          (((l5FrobEquiv u).2 : SqMat 2 F3) - 1) =
          ((((glFrobEquiv 2).symm (l5FrobEquiv u).2).1.1 : SqMat 2 K3) - 1) := by
        ext r s; simp [RingHom.mapMatrix_apply, glFrobEquiv_symm_val, Matrix.one_apply]
      rw [h2, map_zero, hsub] at hmap; exact hmap.symm
  exact hsupp_Lρ

lemma unipSupport_Lsigma :
    IsUnipotentSupport (p := 3) 1 (L5 K3) psiSigma (conjClass uLsigma) := by
  have hst2_unip := unip_char_pack.2.1
  have hv21_unip := unip_char_pack.2.2.1
  have hunip_L_to_F := unip_char_pack.2.2.2.2.2.2
  have hsum_pos_of_nonneg := @sum_pos_of_nonneg
  have hunip_uLσ := unip_uLsigma
  let l4 := l4Rep; let ψσ := psiSigma; let uLσ := uLsigma; let OLσ : Set (L5 K3) := conjClass uLσ
  have hsupp_Lσ : IsUnipotentSupport (p := 3) 1 (L5 K3) ψσ OLσ := by
    refine ⟨⟨uLσ, hunip_uLσ, rfl⟩, ?_, fun O' ⟨w, hwU, hO'⟩ ⟨u, huO', hu_ne⟩ => ?_⟩
    · rw [finsum_eq_sum_of_fintype]
      let l₀ := l5FrobEquiv.symm (transv 0 1 (by decide) 1, 1)
      have hl₀ : (l₀ : L5 K3) = uLσ := by
        apply Subtype.ext; ext i j
        fin_cases i <;> fin_cases j <;> simp [l₀, uLσ, uLsigma, l5FrobEquiv, blockEquivL5, blockMat, split5, glFrobEquiv_symm_val, transv]
      refine hsum_pos_of_nonneg (fun l : frobFixed 1 (L5 K3) => l.1 ∈ OLσ) ψσ l₀
        (hl₀ ▸ ⟨1, by group⟩)
        (fun l hl => by
          rcases hunip_L_to_F l (isUnipotent_conj (u := uLsigma) (v := l.1) hunip_uLσ hl) with ⟨h1, h2⟩
          rcases hv21_unip _ h1 with ⟨k, hk, _⟩
          rw [show ψσ l = LinearMap.trace ℂ _ (l4Rep (l5FrobEquiv l)) from rfl, show l4Rep = extProdRep v21Rep st2Rep from rfl, trace_extProdRep, hk, hst2_unip _ h2]
          split_ifs; exacts [⟨3 * k, by positivity, by push_cast; ring⟩, ⟨0, le_rfl, by simp⟩])
        (by
          have ht5 : (((transv 0 1 (by decide) (1 : F3) : GLn 3 F3) : SqMat 3 F3) - 1) ^ 5 = 0 := by
            simp [transv, pow_succ]
          rcases hv21_unip _ ht5 with ⟨k, hk, hk_iff⟩
          have hrk1 : Module.finrank F3
              (LinearMap.range (((transv 0 1 (by decide) (1 : F3) : GLn 3 F3) : SqMat 3 F3) - 1).mulVecLin) ≤ 1 := by
            have hsub : LinearMap.range (((transv 0 1 (by decide) (1 : F3) : GLn 3 F3) : SqMat 3 F3) - 1).mulVecLin ≤
                Submodule.span F3 {(Pi.single (0 : Fin 3) (1 : F3) : Fin 3 → F3)} := by
              rintro _ ⟨x, rfl⟩; refine Submodule.mem_span_singleton.mpr ⟨x 1, ?_⟩
              ext a; change x 1 * ((Pi.single (0 : Fin 3) (1 : F3) : Fin 3 → F3) a) =
                (((1 : SqMat 3 F3) + Matrix.single 0 1 1 - 1).mulVec x) a
              fin_cases a <;> simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
            exact (Submodule.finrank_mono hsub).trans (finrank_span_le_card _ |>.trans (by simp))
          have hkpos : 0 < k := Nat.pos_of_ne_zero (hk_iff.mpr hrk1)
          refine ⟨3 * k, by positivity, ?_⟩
          rw [show ψσ l₀ = LinearMap.trace ℂ _ (extProdRep v21Rep st2Rep (l5FrobEquiv l₀)) from rfl]
          simp only [l₀, MulEquiv.apply_symm_apply, trace_extProdRep, hk,
            hst2_unip 1 (by simp), ↓reduceIte]; push_cast; ring)
    · subst hO'
      rcases hunip_L_to_F u (isUnipotent_conj hwU huO') with ⟨h1, h2⟩
      rcases hv21_unip _ h1 with ⟨k, hk, hk_iff⟩
      rw [show ψσ u = LinearMap.trace ℂ _ (extProdRep v21Rep st2Rep (l5FrobEquiv u)) from rfl, trace_extProdRep, hk, hst2_unip _ h2] at hu_ne
      have hu2 : (l5FrobEquiv u).2 = 1 := by by_contra h; simp [h] at hu_ne
      have hk_ne : k ≠ 0 := fun h0 => hu_ne (by simp [h0])
      have hrk1F : Module.finrank F3 (LinearMap.range (((l5FrobEquiv u).1 : SqMat 3 F3) - 1).mulVecLin) ≤ 1 :=
        hk_iff.mp hk_ne
      have hN1_sq : (((l5FrobEquiv u).1 : SqMat 3 F3) - 1) ^ 2 = 0 := by
        let N1 := ((l5FrobEquiv u).1 : SqMat 3 F3) - 1
        have hN1_3 : N1 ^ 3 = 0 := nilp_pow_dim_eq_zero N1 h1
        by_contra hne
        obtain ⟨v, hv⟩ : ∃ v : Fin 3 → F3, (N1 ^ 2).mulVec v ≠ 0 := by
          by_contra ha; push Not at ha
          exact hne (Matrix.ext_of_mulVec_single fun j => (ha (Pi.single j 1)).trans (Matrix.zero_mulVec _).symm)
        have hli : LinearIndependent F3 ![(⟨(N1 ^ 2).mulVec v, N1.mulVec v, by
            change N1.mulVec (N1.mulVec v) = _; rw [Matrix.mulVec_mulVec, ← sq]⟩ :
              LinearMap.range N1.mulVecLin), ⟨N1.mulVec v, v, rfl⟩] := by
          rw [LinearIndependent.pair_iff]; intro a b hab
          have hval : a • (N1 ^ 2).mulVec v + b • N1.mulVec v = 0 := congr_arg Subtype.val hab
          have hb0 : b = 0 := by
            have := congr_arg N1.mulVec hval
            have h30 : N1.mulVec ((N1 ^ 2).mulVec v) = 0 := by
              rw [Matrix.mulVec_mulVec, ← pow_succ', hN1_3, Matrix.zero_mulVec]
            have h2v : N1.mulVec (N1.mulVec v) = (N1 ^ 2).mulVec v := by rw [Matrix.mulVec_mulVec, ← sq]
            simp only [Matrix.mulVec_add, Matrix.mulVec_smul, h30, h2v, smul_zero, zero_add] at this
            exact (smul_eq_zero.mp this).resolve_right hv
          rw [hb0, zero_smul, add_zero] at hval
          exact ⟨(smul_eq_zero.mp hval).resolve_right hv, hb0⟩
        have h2le := LinearIndependent.fintype_card_le_finrank hli
        rw [Fintype.card_fin] at h2le; change Module.finrank F3 (LinearMap.range N1.mulVecLin) ≤ 1 at hrk1F; omega
      have hcw : conjClass w = conjClass (u : L5 K3) := by
        rcases huO' with ⟨g, hg⟩; ext z; simp only [conjClass, Set.mem_ofPred]
        exact ⟨fun ⟨k, hk⟩ => ⟨k * g⁻¹, by rw [hk, hg]; group⟩,
          fun ⟨k, hk⟩ => ⟨k * g, by rw [hk, hg]; group⟩⟩
      rw [hcw]; refine conjClass_subset_zariskiClosure (L5 K3) ?_
      have hueq : (u : L5 K3) = blockEquivL5 K3 (((glFrobEquiv 3).symm (l5FrobEquiv u).1).1.1, 1) := by
        set q := l5FrobEquiv u
        have h := congr_arg Subtype.val (l5FrobEquiv.symm_apply_apply u).symm
        change (u : L5 K3) = (l5FrobEquiv.symm q).1 at h
        rw [h, show q = (q.1, 1) from Prod.ext rfl hu2]
        change blockEquivL5 K3 (((glFrobEquiv 3).symm q.1).1.1, ((glFrobEquiv 2).symm 1).1.1) = _
        rw [map_one]; rfl
      rw [hueq]
      have hmap_sub : ((((glFrobEquiv 3).symm (l5FrobEquiv u).1).1.1 : SqMat 3 K3) - 1) =
          (((l5FrobEquiv u).1 : SqMat 3 F3) - 1).map (algebraMap F3 K3) := by
        ext a b; simp [glFrobEquiv_symm_val, Matrix.one_apply]
      refine gl3_unip_rk1_in_closure _ ?_ ?_
      · rw [hmap_sub]; exact (finrank_range_map_le _ _).trans hrk1F
      · have hm := (RingHom.mapMatrix (m := Fin 3) (algebraMap F3 K3)).map_pow
          (((l5FrobEquiv u).1 : SqMat 3 F3) - 1) 2
        have hsub : (RingHom.mapMatrix (m := Fin 3) (algebraMap F3 K3))
            (((l5FrobEquiv u).1 : SqMat 3 F3) - 1) =
            ((((glFrobEquiv 3).symm (l5FrobEquiv u).1).1.1 : SqMat 3 K3) - 1) := hmap_sub.symm
        rw [hN1_sq, map_zero, hsub] at hm; exact hm.symm
  exact hsupp_Lσ

lemma unipSupport_G5_rho :
    IsUnipotentSupport (p := 3) 1 (⊤ : Subgroup (GLn 5 K3))
      rhoChar (conjClass ⟨u311 K3, trivial⟩) := by
  have hst3_unip := unip_char_pack.1; have htheta_unip := unip_char_pack.2.2.2.1; have hunip_p5_blocks := unip_char_pack.2.2.2.2.1; have hunip_K_to_F := unip_char_pack.2.2.2.2.2.1
  have hsum_pos_of_nonneg := fun {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] => @sum_pos_of_nonneg α _ P _
  let l2 := l2Rep
  have hHC_eq := harishChandraInd_eq_indP5 (fun q => LinearMap.trace ℂ _ (l2 q)); let ψρ := psiRho; let ρ := rhoChar
  let Oρ : Set (⊤ : Subgroup (GLn 5 K3)) := conjClass ⟨u311 K3, trivial⟩
  have hunip_u311 : IsUnipotent (u311 K3) := isUnipotent_of_cube_zero _ (by simp [pow_succ, N311, add_mul, mul_add])
  have hconj5 : ∀ (x u : GLn 5 F3), ((u : SqMat 5 F3) - 1) ^ 5 = 0 →
      (((x * u * x⁻¹ : GLn 5 F3) : SqMat 5 F3) - 1) ^ 5 = 0 := fun x u hu => by
    have hxv : (x : SqMat 5 F3) * ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) = 1 := x.val_inv
    have hxiv : ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) * (x : SqMat 5 F3) = 1 := x.inv_val
    have hsub : ((x * u * x⁻¹ : GLn 5 F3) : SqMat 5 F3) - 1 =
        (x : SqMat 5 F3) * ((u : SqMat 5 F3) - 1) * ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) := by
      change (x : SqMat 5 F3) * (u : SqMat 5 F3) * ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) - 1 = _
      rw [mul_sub, mul_one, sub_mul, hxv]
    have hpow : ∀ k : ℕ, ((x : SqMat 5 F3) * ((u : SqMat 5 F3) - 1) *
        ((x⁻¹ : GLn 5 F3) : SqMat 5 F3)) ^ k =
        (x : SqMat 5 F3) * ((u : SqMat 5 F3) - 1) ^ k * ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        calc _ = (x : SqMat 5 F3) * ((u : SqMat 5 F3) - 1) ^ k *
              (((x⁻¹ : GLn 5 F3) : SqMat 5 F3) * (x : SqMat 5 F3)) *
              ((u : SqMat 5 F3) - 1) * ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) := by
                simp only [Matrix.mul_assoc]
          _ = _ := by rw [hxiv]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hsub, hpow 5, hu]; simp
  exact (by
  have hρ_term : ∀ (u x : GLn 5 F3), ((u : SqMat 5 F3) - 1) ^ 5 = 0 →
      (if hx : x * u * x⁻¹ ∈ P5 F3 then
        (thetaF3 (projP5F3 ⟨_, hx⟩) : ℂ) * LinearMap.trace ℂ _ (l2 (projP5F3 ⟨_, hx⟩))
      else 0) =
      if hx : x * u * x⁻¹ ∈ P5 F3 then
        if (projP5F3 ⟨_, hx⟩).1 = 1 then 27 else 0
      else 0 := fun u x hu => by
    by_cases hx : x * u * x⁻¹ ∈ P5 F3
    · rcases hunip_p5_blocks ⟨_, hx⟩ (hconj5 x u hu) with ⟨h1, h2⟩
      simp [dif_pos hx, htheta_unip _ h2, l2, trace_extProdRep, trace_trivRep, hst3_unip _ h1]
    · simp [dif_neg hx]
  refine ⟨⟨⟨u311 K3, trivial⟩, hunip_u311, rfl⟩, ?_, fun O' ⟨w, hwU, hO'⟩ ⟨u, huO', hu_ne⟩ => ?_⟩
  · rw [finsum_eq_sum_of_fintype]
    let g₀ := (glFrobEquiv 5).symm (u311 F3)
    have hg₀ : (g₀ : (⊤ : Subgroup (GLn 5 K3))) = ⟨u311 K3, trivial⟩ := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [g₀, glFrobEquiv_symm_val, u311, unipOfCubeZero, N311]
    refine hsum_pos_of_nonneg (fun g : frobFixed 1 (⊤ : Subgroup (GLn 5 K3)) => g.1 ∈ Oρ)
      ρ g₀ (hg₀ ▸ ⟨1, by group⟩)
      (fun g hg => by
        have hu := hunip_K_to_F g (isUnipotent_conj (H := ⊤) (u := ⟨u311 K3, trivial⟩) (v := g.1) hunip_u311 hg)
        have heq := hHC_eq g
        simp_rw [hρ_term _ _ hu] at heq
        refine ⟨(Fintype.card (P5 F3) : ℝ)⁻¹ *
          ∑ x : GLn 5 F3, if hx : x * glFrobEquiv 5 g * x⁻¹ ∈ P5 F3 then
            if (projP5F3 ⟨_, hx⟩).1 = 1 then (27 : ℝ) else 0 else 0,
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num), ?_⟩
        exact heq.trans (by rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]; apply congr_arg ((Fintype.card (P5 F3) : ℂ)⁻¹ * ·); exact Finset.sum_congr rfl fun x _ => by by_cases hx : x * glFrobEquiv 5 g * x⁻¹ ∈ P5 F3; (rw [dif_pos hx, dif_pos hx]; by_cases h1 : (projP5F3 ⟨_, hx⟩).1 = 1 <;> simp [h1]); (rw [dif_neg hx, dif_neg hx, Complex.ofReal_zero])))
      (by
        have hu : ((u311 F3 : SqMat 5 F3) - 1) ^ 5 = 0 :=
          isUnipotent_of_cube_zero _ (by simp [pow_succ, N311, add_mul, mul_add])
        have heq := hHC_eq g₀
        simp only [g₀, MulEquiv.apply_symm_apply] at heq
        simp_rw [hρ_term _ _ hu] at heq
        let σ₀ : Equiv.Perm (Fin 5) := Equiv.swap 1 3 * Equiv.swap 2 4
        let x₀ : GLn 5 F3 := permGL (K := F3) σ₀
        have hconj_ent : ((x₀ * u311 F3 * x₀⁻¹ : GLn 5 F3) : SqMat 5 F3) =
            1 + Matrix.single 0 3 1 + Matrix.single 3 4 1 := by
          have hmul : (x₀ : SqMat 5 F3) * (u311 F3 : SqMat 5 F3) =
              (1 + Matrix.single 0 3 1 + Matrix.single 3 4 1) * (x₀ : SqMat 5 F3) := by
            ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_five]
            fin_cases i <;> fin_cases j <;> decide
          calc (x₀ : SqMat 5 F3) * (u311 F3 : SqMat 5 F3) * ((x₀⁻¹ : GLn 5 F3) : SqMat 5 F3)
              = (1 + Matrix.single 0 3 1 + Matrix.single 3 4 1) *
                  ((x₀ : SqMat 5 F3) * ((x₀⁻¹ : GLn 5 F3) : SqMat 5 F3)) := by
                rw [hmul, Matrix.mul_assoc]
            _ = _ := by
                have hv : (x₀ : SqMat 5 F3) * ((x₀⁻¹ : GLn 5 F3) : SqMat 5 F3) = 1 := x₀.val_inv
                rw [hv, Matrix.mul_one]
        have hx₀P : x₀ * u311 F3 * x₀⁻¹ ∈ P5 F3 := fun i j hi hj => by
          rw [hconj_ent]; fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
        have hx₀1 : (projP5F3 ⟨x₀ * u311 F3 * x₀⁻¹, hx₀P⟩).1 = 1 := by
          ext a b; change ((x₀ * u311 F3 * x₀⁻¹ : GLn 5 F3) : SqMat 5 F3) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = _
          rw [hconj_ent]; fin_cases a <;> fin_cases b <;> decide
        let R : ℝ := (Fintype.card (P5 F3) : ℝ)⁻¹ *
          ∑ x : GLn 5 F3, if hx : x * u311 F3 * x⁻¹ ∈ P5 F3 then
            if (projP5F3 ⟨_, hx⟩).1 = 1 then (27 : ℝ) else 0 else 0
        have hsum_pos : (27 : ℝ) ≤ ∑ x : GLn 5 F3, if hx : x * u311 F3 * x⁻¹ ∈ P5 F3 then
            if (projP5F3 ⟨_, hx⟩).1 = 1 then (27 : ℝ) else 0 else 0 := by
          have := Finset.single_le_sum
            (f := fun x : GLn 5 F3 => if hx : x * u311 F3 * x⁻¹ ∈ P5 F3 then
              if (projP5F3 ⟨_, hx⟩).1 = 1 then (27 : ℝ) else 0 else 0)
            (fun x _ => by split_ifs <;> norm_num) (Finset.mem_univ x₀)
          simpa [dif_pos hx₀P, if_pos hx₀1] using this
        refine ⟨R, mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) (by linarith), ?_⟩
        exact heq.trans (by dsimp only [R]; rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]; apply congr_arg ((Fintype.card (P5 F3) : ℂ)⁻¹ * ·); exact Finset.sum_congr rfl fun x _ => by by_cases hx : x * u311 F3 * x⁻¹ ∈ P5 F3; (rw [dif_pos hx, dif_pos hx]; by_cases h1 : (projP5F3 ⟨_, hx⟩).1 = 1 <;> simp [h1]); (rw [dif_neg hx, dif_neg hx, Complex.ofReal_zero])))
  · subst hO'
    have huU : IsUnipotent u.1.1 := isUnipotent_conj hwU huO'
    have huF := hunip_K_to_F u huU
    have heq := hHC_eq u
    simp_rw [hρ_term _ _ huF] at heq
    rw [show rhoChar u = _ from heq] at hu_ne
    obtain ⟨x, hxP, hx1⟩ : ∃ (x : GLn 5 F3) (hx : x * glFrobEquiv 5 u * x⁻¹ ∈ P5 F3),
        (projP5F3 ⟨_, hx⟩).1 = 1 := by
      by_contra hall; push Not at hall; apply hu_ne
      suffices (∑ x : GLn 5 F3, if hx : x * glFrobEquiv 5 u * x⁻¹ ∈ P5 F3 then
          if (projP5F3 ⟨_, hx⟩).1 = 1 then (27 : ℂ) else 0 else 0) = 0 by rw [this, mul_zero]
      exact Finset.sum_eq_zero fun x _ => by
        by_cases hx : x * glFrobEquiv 5 u * x⁻¹ ∈ P5 F3
        · simp [dif_pos hx, hall x hx]
        · simp [dif_neg hx]
    have hrk2F : Module.finrank F3 (LinearMap.range ((glFrobEquiv 5 u : SqMat 5 F3) - 1).mulVecLin) ≤ 2 := by
      let M := ((x * glFrobEquiv 5 u * x⁻¹ : GLn 5 F3) : SqMat 5 F3) - 1
      have hcol0 : ∀ (j : Fin 5), j.1 < 3 → ∀ i : Fin 5, M i j = 0 := fun j hj i => by
        by_cases hi : i.1 < 3
        · have h1 := congr_arg (fun g : GLn 3 F3 => (g : SqMat 3 F3) ⟨i.1, hi⟩ ⟨j.1, hj⟩) hx1
          change ((x * glFrobEquiv 5 u * x⁻¹ : GLn 5 F3) : SqMat 5 F3) i j =
            (1 : SqMat 3 F3) ⟨i.1, hi⟩ ⟨j.1, hj⟩ at h1
          have hone : (1 : SqMat 3 F3) ⟨i.1, hi⟩ ⟨j.1, hj⟩ =
              (1 : SqMat 5 F3) i j := by simp [Matrix.one_apply, Fin.ext_iff]
          exact sub_eq_zero.mpr (h1.trans hone)
        · change ((x * glFrobEquiv 5 u * x⁻¹ : GLn 5 F3) : SqMat 5 F3) i j - (1 : SqMat 5 F3) i j = 0
          rw [hxP i j (by omega) hj, Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega)), sub_zero]
      have hsub : LinearMap.range M.mulVecLin ≤
          Submodule.span F3 (Set.range ![M.mulVec (Pi.single 3 1), M.mulVec (Pi.single 4 1)]) := by
        rintro _ ⟨y, rfl⟩
        have he : M.mulVec y = y 3 • M.mulVec (Pi.single 3 1) + y 4 • M.mulVec (Pi.single 4 1) := by
          ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five,
            hcol0 0 (by omega) i, hcol0 1 (by omega) i, hcol0 2 (by omega) i, mul_comm]
        change M.mulVec y ∈ _; rw [he]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      have hM_eq : M = (x : SqMat 5 F3) * ((glFrobEquiv 5 u : SqMat 5 F3) - 1) *
          ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) := by
        have hv : (x : SqMat 5 F3) * ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) = 1 := x.val_inv
        change (x : SqMat 5 F3) * _ * _ - 1 = _; rw [mul_sub, mul_one, sub_mul, hv]
      rw [← finrank_range_conj x, ← hM_eq]
      exact (Submodule.finrank_mono hsub).trans ((finrank_range_le_card _).trans (by simp))
    have hrk2K : Module.finrank K3 (LinearMap.range ((u.1.1 : SqMat 5 K3) - 1).mulVecLin) ≤ 2 := by
      have hg : u.1.1 = GeneralLinearGroup.map (algebraMap F3 K3) (glFrobEquiv 5 u) :=
        congr_arg (fun z => z.1.1) ((glFrobEquiv 5).symm_apply_apply u).symm
      have hms : ((u.1.1 : SqMat 5 K3) - 1) =
          ((glFrobEquiv 5 u : SqMat 5 F3) - 1).map (algebraMap F3 K3) := by
        rw [hg]; ext i j; simp [Matrix.one_apply]
      rw [hms]; exact (finrank_range_map_le _ _).trans hrk2F
    have hcw : conjClass w = conjClass (u : ↥(⊤ : Subgroup (GLn 5 K3))) := by
      rcases huO' with ⟨g, hg⟩; ext z; simp only [conjClass, Set.mem_ofPred]
      exact ⟨fun ⟨k, hk⟩ => ⟨k * g⁻¹, by rw [hk, hg]; simp [mul_assoc, mul_inv_rev]⟩,
        fun ⟨k, hk⟩ => ⟨k * g, by rw [hk, hg]; simp [mul_assoc, mul_inv_rev]⟩⟩
    rw [hcw]; exact conjClass_subset_zariskiClosure _ (mem_closure_u311_of_rank_le_two u.1.1 huU hrk2K))

lemma unipSupport_G5_sigma :
    IsUnipotentSupport (p := 3) 1 (⊤ : Subgroup (GLn 5 K3))
      sigmaChar (conjClass ⟨u32 K3, trivial⟩) := by
  have hst2_unip := unip_char_pack.2.1; have hv21_unip := unip_char_pack.2.2.1; have htheta_unip := unip_char_pack.2.2.2.1; have hunip_p5_blocks := unip_char_pack.2.2.2.2.1; have hunip_K_to_F := unip_char_pack.2.2.2.2.2.1
  have hsum_pos_of_nonneg := fun {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] => @sum_pos_of_nonneg α _ P _
  let l4 := l4Rep
  have hHC_eq := harishChandraInd_eq_indP5 (fun q => LinearMap.trace ℂ _ (l4 q)); let ψσ := psiSigma; let σ := sigmaChar
  let Oσ : Set (⊤ : Subgroup (GLn 5 K3)) := conjClass ⟨u32 K3, trivial⟩
  have hunip_u32 : IsUnipotent (u32 K3) := isUnipotent_of_cube_zero _ (by simp [pow_succ, N32, add_mul, mul_add])
  have hconj5 : ∀ (x u : GLn 5 F3), ((u : SqMat 5 F3) - 1) ^ 5 = 0 →
      (((x * u * x⁻¹ : GLn 5 F3) : SqMat 5 F3) - 1) ^ 5 = 0 := fun x u hu => by
    have hxv : (x : SqMat 5 F3) * ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) = 1 := x.val_inv
    have hxiv : ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) * (x : SqMat 5 F3) = 1 := x.inv_val
    have hsub : ((x * u * x⁻¹ : GLn 5 F3) : SqMat 5 F3) - 1 =
        (x : SqMat 5 F3) * ((u : SqMat 5 F3) - 1) * ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) := by
      change (x : SqMat 5 F3) * (u : SqMat 5 F3) * ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) - 1 = _
      rw [mul_sub, mul_one, sub_mul, hxv]
    have hpow : ∀ k : ℕ, ((x : SqMat 5 F3) * ((u : SqMat 5 F3) - 1) *
        ((x⁻¹ : GLn 5 F3) : SqMat 5 F3)) ^ k =
        (x : SqMat 5 F3) * ((u : SqMat 5 F3) - 1) ^ k * ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ih, pow_succ]
        calc _ = (x : SqMat 5 F3) * ((u : SqMat 5 F3) - 1) ^ k *
              (((x⁻¹ : GLn 5 F3) : SqMat 5 F3) * (x : SqMat 5 F3)) *
              ((u : SqMat 5 F3) - 1) * ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) := by
                simp only [Matrix.mul_assoc]
          _ = _ := by rw [hxiv]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [hsub, hpow 5, hu]; simp
  exact (by
  have hσ_term : ∀ (u x : GLn 5 F3), ((u : SqMat 5 F3) - 1) ^ 5 = 0 →
      ∃ k : ℕ,
        (if hx : x * u * x⁻¹ ∈ P5 F3 then
          (thetaF3 (projP5F3 ⟨_, hx⟩) : ℂ) * LinearMap.trace ℂ _ (l4 (projP5F3 ⟨_, hx⟩))
        else 0) = (k : ℂ) ∧
        (k ≠ 0 ↔ ∃ hx : x * u * x⁻¹ ∈ P5 F3,
          (projP5F3 ⟨_, hx⟩).2 = 1 ∧
          Module.finrank F3 (LinearMap.range (((projP5F3 ⟨_, hx⟩).1 : SqMat 3 F3) - 1).mulVecLin) ≤ 1) :=
    fun u x hu => by
      by_cases hx : x * u * x⁻¹ ∈ P5 F3
      · rcases hunip_p5_blocks ⟨_, hx⟩ (hconj5 x u hu) with ⟨h1, h2⟩
        rcases hv21_unip _ h1 with ⟨k₁, hk₁, hk₁_iff⟩
        by_cases hu2 : (projP5F3 ⟨_, hx⟩).2 = 1
        · refine ⟨3 * k₁, ?_, ?_⟩
          · rw [dif_pos hx, htheta_unip _ h2, Units.val_one, one_mul]; change LinearMap.trace ℂ _ (extProdRep v21Rep st2Rep _) = _; rw [trace_extProdRep, hk₁, hst2_unip _ h2, if_pos hu2]; push_cast; ring
          · simp [hx, hu2, ← hk₁_iff]
        · refine ⟨0, ?_, ?_⟩
          · simp [dif_pos hx, htheta_unip _ h2, l4, trace_extProdRep, hst2_unip _ h2, hu2]
          · simp [hx, hu2]
      · exact ⟨0, by simp [dif_neg hx], by simp [hx]⟩
  refine ⟨⟨⟨u32 K3, trivial⟩, hunip_u32, rfl⟩, ?_, fun O' ⟨w, hwU, hO'⟩ ⟨u, huO', hu_ne⟩ => ?_⟩
  · rw [finsum_eq_sum_of_fintype]
    let g₀ := (glFrobEquiv 5).symm (u32 F3)
    have hg₀ : (g₀ : (⊤ : Subgroup (GLn 5 K3))) = ⟨u32 K3, trivial⟩ := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [g₀, glFrobEquiv_symm_val, u32, unipOfCubeZero, N32]
    refine hsum_pos_of_nonneg (fun g : frobFixed 1 (⊤ : Subgroup (GLn 5 K3)) => g.1 ∈ Oσ)
      σ g₀ (hg₀ ▸ ⟨1, by group⟩)
      (fun g hg => by
        have hu := hunip_K_to_F g (isUnipotent_conj (H := ⊤) (u := ⟨u32 K3, trivial⟩) (v := g.1) hunip_u32 hg)
        choose kf hkf _ using fun x => hσ_term (glFrobEquiv 5 g) x hu
        have heq := hHC_eq g
        simp_rw [hkf] at heq
        exact ⟨(Fintype.card (P5 F3) : ℝ)⁻¹ * ∑ x : GLn 5 F3, (kf x : ℝ),
          mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
            (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _),
          heq.trans (by push_cast; rfl)⟩)
      (by
        have hu : ((u32 F3 : SqMat 5 F3) - 1) ^ 5 = 0 :=
          isUnipotent_of_cube_zero _ (by simp [pow_succ, N32, add_mul, mul_add])
        choose kf hkf hkf_iff using fun x => hσ_term (u32 F3) x hu
        have heq := hHC_eq g₀
        simp only [g₀, MulEquiv.apply_symm_apply] at heq
        simp_rw [hkf] at heq
        let x₀ : GLn 5 F3 := permGL (K := F3) (Equiv.swap 2 3)
        have hconj_ent : ((x₀ * u32 F3 * x₀⁻¹ : GLn 5 F3) : SqMat 5 F3) =
            1 + Matrix.single 0 1 1 + Matrix.single 1 3 1 + Matrix.single 2 4 1 := by
          have hmul : (x₀ : SqMat 5 F3) * (u32 F3 : SqMat 5 F3) =
              (1 + Matrix.single 0 1 1 + Matrix.single 1 3 1 + Matrix.single 2 4 1) *
                (x₀ : SqMat 5 F3) := by
            ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_five]
            fin_cases i <;> fin_cases j <;> decide
          calc (x₀ : SqMat 5 F3) * (u32 F3 : SqMat 5 F3) * ((x₀⁻¹ : GLn 5 F3) : SqMat 5 F3)
              = (1 + Matrix.single 0 1 1 + Matrix.single 1 3 1 + Matrix.single 2 4 1) *
                  ((x₀ : SqMat 5 F3) * ((x₀⁻¹ : GLn 5 F3) : SqMat 5 F3)) := by
                rw [hmul, Matrix.mul_assoc]
            _ = _ := by
                have hv : (x₀ : SqMat 5 F3) * ((x₀⁻¹ : GLn 5 F3) : SqMat 5 F3) = 1 := x₀.val_inv
                rw [hv, Matrix.mul_one]
        have hx₀P : x₀ * u32 F3 * x₀⁻¹ ∈ P5 F3 := fun i j hi hj => by
          rw [hconj_ent]; fin_cases i <;> fin_cases j <;> simp at hi hj ⊢
        have hx₀2 : (projP5F3 ⟨_, hx₀P⟩).2 = 1 := by
          ext a b; change ((x₀ * u32 F3 * x₀⁻¹ : GLn 5 F3) : SqMat 5 F3) ⟨a.1 + 3, by omega⟩ ⟨b.1 + 3, by omega⟩ = _
          rw [hconj_ent]; fin_cases a <;> fin_cases b <;> decide
        have hx₀1 : Module.finrank F3 (LinearMap.range (((projP5F3 ⟨_, hx₀P⟩).1 : SqMat 3 F3) - 1).mulVecLin) ≤ 1 := by
          have hsub : LinearMap.range (((projP5F3 ⟨_, hx₀P⟩).1 : SqMat 3 F3) - 1).mulVecLin ≤
              Submodule.span F3 {(Pi.single (0 : Fin 3) (1 : F3) : Fin 3 → F3)} := by
            rintro _ ⟨v, rfl⟩; refine Submodule.mem_span_singleton.mpr ⟨v 1, ?_⟩
            have hent1 : (((projP5F3 ⟨_, hx₀P⟩).1 : SqMat 3 F3) - 1) = Matrix.single 0 1 1 := by
              ext a b
              change ((x₀ * u32 F3 * x₀⁻¹ : GLn 5 F3) : SqMat 5 F3) ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ -
                (1 : SqMat 3 F3) a b = _
              rw [hconj_ent]; fin_cases a <;> fin_cases b <;> decide
            symm; change (((projP5F3 ⟨_, hx₀P⟩).1 : SqMat 3 F3) - 1).mulVec v = _
            rw [hent1]; ext a; fin_cases a <;> simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
          exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card _).trans (by simp))
        have hkx₀ : 1 ≤ kf x₀ := Nat.pos_of_ne_zero ((hkf_iff x₀).mpr ⟨hx₀P, hx₀2, hx₀1⟩)
        have hle_sum : ∀ {ι : Type} [Fintype ι] (fn : ι → ℕ) (a : ι), fn a ≤ ∑ i, fn i :=
          fun fn a => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        have hsum_pos : 1 ≤ ∑ x : GLn 5 F3, kf x := le_trans hkx₀ (hle_sum kf x₀)
        refine ⟨(Fintype.card (P5 F3) : ℝ)⁻¹ * ∑ x : GLn 5 F3, (kf x : ℝ),
          mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) (by exact_mod_cast hsum_pos), ?_⟩
        exact heq.trans (by push_cast; rfl))
  · subst hO'
    have huU : IsUnipotent u.1.1 := isUnipotent_conj hwU huO'
    have huF := hunip_K_to_F u huU
    choose kf hkf hkf_iff using fun x => hσ_term (glFrobEquiv 5 u) x huF
    have heq := hHC_eq u
    simp_rw [hkf] at heq
    rw [show sigmaChar u = _ from heq] at hu_ne
    obtain ⟨x, hxP, hx2, hx1⟩ : ∃ (x : GLn 5 F3) (hx : x * glFrobEquiv 5 u * x⁻¹ ∈ P5 F3),
        (projP5F3 ⟨_, hx⟩).2 = 1 ∧
        Module.finrank F3 (LinearMap.range (((projP5F3 ⟨_, hx⟩).1 : SqMat 3 F3) - 1).mulVecLin) ≤ 1 := by
      by_contra hall; push Not at hall; apply hu_ne
      have hz : ∀ x, kf x = 0 := fun x => by
        by_contra hne; rcases (hkf_iff x).mp hne with ⟨hx, h2, h1⟩; exact not_le_of_gt (hall x hx h2) h1
      rw [Finset.sum_eq_zero fun x _ => by rw [hz x, Nat.cast_zero], mul_zero]
    let uF := glFrobEquiv 5 u
    let M : SqMat 5 F3 := ((x * uF * x⁻¹ : GLn 5 F3) : SqMat 5 F3) - 1
    let N1 : SqMat 3 F3 := ((projP5F3 ⟨_, hxP⟩).1 : SqMat 3 F3) - 1
    have hM_row0 : ∀ (i : Fin 5), 3 ≤ i.1 → ∀ j : Fin 5, M i j = 0 := fun i hi j => by
      by_cases hj : j.1 < 3
      · change ((x * uF * x⁻¹ : GLn 5 F3) : SqMat 5 F3) i j - (1 : SqMat 5 F3) i j = 0
        rw [hxP i j hi hj, Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega)), sub_zero]
      · have h2 := congr_arg (fun g : GLn 2 F3 =>
          (g : SqMat 2 F3) ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩) hx2
        change ((x * uF * x⁻¹ : GLn 5 F3) : SqMat 5 F3)
          ⟨i.1 - 3 + 3, by omega⟩ ⟨j.1 - 3 + 3, by omega⟩ =
          (1 : SqMat 2 F3) ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩ at h2
        have hi' : (⟨i.1 - 3 + 3, by omega⟩ : Fin 5) = i := Fin.ext (by dsimp; omega)
        have hj' : (⟨j.1 - 3 + 3, by omega⟩ : Fin 5) = j := Fin.ext (by dsimp; omega)
        rw [hi', hj'] at h2
        have hone : (1 : SqMat 2 F3) ⟨i.1 - 3, by omega⟩ ⟨j.1 - 3, by omega⟩ =
            (1 : SqMat 5 F3) i j := by
          simp only [Matrix.one_apply, Fin.ext_iff]; by_cases h : i.1 = j.1
          · simp [h]
          · simp [h, show ¬(i.1 - 3 = j.1 - 3) by omega]
        exact sub_eq_zero.mpr (h2.trans hone)
    have hM_tl : ∀ a b : Fin 3, M ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = N1 a b := fun a b => by
      dsimp only [M, N1, projP5F3, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.sub_apply, Matrix.one_apply]
      exact congr_arg₂ (· - ·) rfl (if_congr (by simp [Fin.ext_iff]) rfl rfl)
    have hN1_sq : N1 ^ 2 = 0 := by
      rcases hunip_p5_blocks ⟨_, hxP⟩ (hconj5 x uF huF) with ⟨h1, _⟩
      have hN1_3 : N1 ^ 3 = 0 := nilp_pow_dim_eq_zero N1 h1
      by_contra hne
      obtain ⟨v, hv⟩ : ∃ v : Fin 3 → F3, (N1 ^ 2).mulVec v ≠ 0 := by
        by_contra ha; push Not at ha
        exact hne (Matrix.ext_of_mulVec_single fun j => (ha (Pi.single j 1)).trans (Matrix.zero_mulVec _).symm)
      have hli : LinearIndependent F3 ![(⟨(N1 ^ 2).mulVec v, N1.mulVec v, by
          change N1.mulVec (N1.mulVec v) = _; rw [Matrix.mulVec_mulVec, ← sq]⟩ :
            LinearMap.range N1.mulVecLin), ⟨N1.mulVec v, v, rfl⟩] := by
        rw [LinearIndependent.pair_iff]; intro a b hab
        have hval : a • (N1 ^ 2).mulVec v + b • N1.mulVec v = 0 := congr_arg Subtype.val hab
        have hb0 : b = 0 := by
          have := congr_arg N1.mulVec hval
          have h30 : N1.mulVec ((N1 ^ 2).mulVec v) = 0 := by
            rw [Matrix.mulVec_mulVec, ← pow_succ', hN1_3, Matrix.zero_mulVec]
          have h2v : N1.mulVec (N1.mulVec v) = (N1 ^ 2).mulVec v := by rw [Matrix.mulVec_mulVec, ← sq]
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul, h30, h2v, smul_zero, zero_add] at this
          exact (smul_eq_zero.mp this).resolve_right hv
        rw [hb0, zero_smul, add_zero] at hval
        exact ⟨(smul_eq_zero.mp hval).resolve_right hv, hb0⟩
      have h2le := LinearIndependent.fintype_card_le_finrank hli
      rw [Fintype.card_fin] at h2le; change Module.finrank F3 (LinearMap.range N1.mulVecLin) ≤ 1 at hx1; omega
    have hM_rk3 : Module.finrank F3 (LinearMap.range M.mulVecLin) ≤ 3 := by
      let e3 : Fin 3 → Fin 5 → F3 := fun a => Pi.single ⟨a.1, by omega⟩ 1
      have hsub : LinearMap.range M.mulVecLin ≤ Submodule.span F3 (Set.range e3) := by
        rintro _ ⟨y, rfl⟩
        have he : M.mulVec y = ∑ a : Fin 3, (M.mulVec y ⟨a.1, by omega⟩) • e3 a := by
          ext i; fin_cases i <;>
            simp [Fin.sum_univ_three, e3, Pi.single_apply, Matrix.mulVec, dotProduct,
              hM_row0 3 (by omega), hM_row0 4 (by omega)]
        change M.mulVec y ∈ _; rw [he]
        exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
      exact (Submodule.finrank_mono hsub).trans ((finrank_range_le_card _).trans (by simp))
    have hM2_rk1 : Module.finrank F3 (LinearMap.range (M ^ 2).mulVecLin) ≤ 1 := by
      let emb3 : (Fin 3 → F3) →ₗ[F3] (Fin 5 → F3) :=
        { toFun := fun v i => if hi : i.1 < 3 then v ⟨i.1, hi⟩ else 0
          map_add' := fun a b => by ext i; by_cases hi : i.1 < 3 <;> simp [hi]
          map_smul' := fun c a => by ext i; by_cases hi : i.1 < 3 <;> simp [hi] }
      have hsub : LinearMap.range (M ^ 2).mulVecLin ≤
          (LinearMap.range N1.mulVecLin).map emb3 := by
        rintro _ ⟨y, rfl⟩
        let w : Fin 3 → F3 := fun b => (M.mulVec y) ⟨b.1, by omega⟩
        refine ⟨N1.mulVec w, ⟨w, rfl⟩, ?_⟩
        ext i; dsimp only [emb3, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply]
        rw [sq, ← Matrix.mulVec_mulVec]
        by_cases hi : i.1 < 3
        · rw [dif_pos hi]
          have h3 : M.mulVec y 3 = 0 := by simp [Matrix.mulVec, dotProduct, hM_row0 3 (by omega)]
          have h4 : M.mulVec y 4 = 0 := by simp [Matrix.mulVec, dotProduct, hM_row0 4 (by omega)]
          change N1.mulVec w ⟨i.1, hi⟩ = M.mulVec (M.mulVec y) i
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
            h3, h4, mul_zero, mul_zero, add_zero, add_zero]
          have hi_eq : (⟨i.1, by omega⟩ : Fin 5) = i := Fin.ext rfl
          simp only [w, ← hM_tl, hi_eq]; rfl
        · rw [dif_neg hi]; simp [Matrix.mulVec, dotProduct, hM_row0 i (by omega)]
      exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le emb3 _ |>.trans hx1)
    have hM3 : M ^ 3 = 0 := by
      ext i j; rw [show M ^ 3 = M * (M * M) by rw [pow_succ', sq], Matrix.mul_apply, Matrix.zero_apply]
      by_cases hi : i.1 < 3
      · have hM2_ent : ∀ k : Fin 5, (M * M) k j =
            if hk : k.1 < 3 then ∑ b : Fin 3, N1 ⟨k.1, hk⟩ b * M ⟨b.1, by omega⟩ j else 0 := fun k => by
          by_cases hk : k.1 < 3
          · rw [dif_pos hk, Matrix.mul_apply, Fin.sum_univ_five, Fin.sum_univ_three,
              hM_row0 3 (by omega) j, hM_row0 4 (by omega) j, mul_zero, mul_zero, add_zero, add_zero]
            simp only [← hM_tl]; rfl
          · rw [dif_neg hk, Matrix.mul_apply]; exact Finset.sum_eq_zero fun r _ => by
              rw [hM_row0 k (by omega) r, zero_mul]
        simp_rw [hM2_ent]; rw [Fin.sum_univ_five]; simp only [show (0 : Fin 5).1 < 3 by omega,
          show (1 : Fin 5).1 < 3 by omega, show (2 : Fin 5).1 < 3 by omega,
          show ¬(3 : Fin 5).1 < 3 by omega, show ¬(4 : Fin 5).1 < 3 by omega,
          ↓reduceDIte, mul_zero, add_zero]
        have hrearr : ∑ a : Fin 3, N1 ⟨i.1, hi⟩ a * (∑ b : Fin 3, N1 a b * M ⟨b.1, by omega⟩ j) =
            ∑ b : Fin 3, ((N1 ^ 2) ⟨i.1, hi⟩ b) * M ⟨b.1, by omega⟩ j := by
          simp_rw [sq, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
        have h0 : ∑ b : Fin 3, ((N1 ^ 2) ⟨i.1, hi⟩ b) * M ⟨b.1, by omega⟩ j = 0 := by
          simp [hN1_sq]
        have hexp : (∑ a : Fin 3, N1 ⟨i.1, hi⟩ a * ∑ b : Fin 3, N1 a b * M ⟨b.1, by omega⟩ j) =
            M i 0 * (∑ b : Fin 3, N1 0 b * M ⟨b.1, by omega⟩ j) +
            M i 1 * (∑ b : Fin 3, N1 1 b * M ⟨b.1, by omega⟩ j) +
            M i 2 * (∑ b : Fin 3, N1 2 b * M ⟨b.1, by omega⟩ j) := by
          rw [Fin.sum_univ_three, ← hM_tl ⟨i.1, hi⟩ 0, ← hM_tl ⟨i.1, hi⟩ 1, ← hM_tl ⟨i.1, hi⟩ 2]; rfl
        exact hexp.symm.trans (hrearr.trans h0)
      · exact Finset.sum_eq_zero fun k _ => by rw [hM_row0 i (by omega) k, zero_mul]
    have hxv : (x : SqMat 5 F3) * ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) = 1 := x.val_inv
    have hxiv : ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) * (x : SqMat 5 F3) = 1 := x.inv_val
    have hM_conj : M = (x : SqMat 5 F3) * ((uF : SqMat 5 F3) - 1) *
        ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) := by
      change (x : SqMat 5 F3) * _ * _ - 1 = _; rw [mul_sub, mul_one, sub_mul, hxv]
    have hM2_conj : M ^ 2 = (x : SqMat 5 F3) * ((uF : SqMat 5 F3) - 1) ^ 2 *
        ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) := by
      rw [sq, sq, hM_conj]
      calc _ = (x : SqMat 5 F3) * ((uF : SqMat 5 F3) - 1) *
            (((x⁻¹ : GLn 5 F3) : SqMat 5 F3) * (x : SqMat 5 F3)) *
            ((uF : SqMat 5 F3) - 1) * ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hxiv]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    have hM3_conj : M ^ 3 = (x : SqMat 5 F3) * ((uF : SqMat 5 F3) - 1) ^ 3 *
        ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) := by
      rw [pow_succ M 2, hM2_conj, hM_conj, pow_succ ((uF : SqMat 5 F3) - 1) 2]
      simp only [mul_assoc]
      rw [← mul_assoc ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) (x : SqMat 5 F3), hxiv, one_mul]
    have huF_3 : ((uF : SqMat 5 F3) - 1) ^ 3 = 0 := by
      have := congr_arg (fun A => ((x⁻¹ : GLn 5 F3) : SqMat 5 F3) * A * (x : SqMat 5 F3))
        (hM3_conj.symm.trans hM3)
      simpa [← Matrix.mul_assoc, hxiv, Matrix.mul_assoc] using this
    have hg : u.1.1 = GeneralLinearGroup.map (algebraMap F3 K3) uF :=
      congr_arg (fun z => z.1.1) ((glFrobEquiv 5).symm_apply_apply u).symm
    have hms : ((u.1.1 : SqMat 5 K3) - 1) = ((uF : SqMat 5 F3) - 1).map (algebraMap F3 K3) := by
      rw [hg]; ext i j; simp [Matrix.one_apply]
    have hms2 : ((u.1.1 : SqMat 5 K3) - 1) ^ 2 =
        (((uF : SqMat 5 F3) - 1) ^ 2).map (algebraMap F3 K3) := by
      rw [hms]; exact ((RingHom.mapMatrix (m := Fin 5) (algebraMap F3 K3)).map_pow _ 2).symm
    have huK_3 : ((u.1.1 : SqMat 5 K3) - 1) ^ 3 = 0 := by
      rw [hms]
      have hm := ((RingHom.mapMatrix (m := Fin 5) (algebraMap F3 K3)).map_pow
        ((uF : SqMat 5 F3) - 1) 3).symm
      rw [huF_3, map_zero] at hm; exact hm
    have hcw : conjClass w = conjClass (u : ↥(⊤ : Subgroup (GLn 5 K3))) := by
      rcases huO' with ⟨g, hg⟩; ext z; simp only [conjClass, Set.mem_ofPred]
      exact ⟨fun ⟨k, hk⟩ => ⟨k * g⁻¹, by rw [hk, hg]; simp [mul_assoc, mul_inv_rev]⟩,
        fun ⟨k, hk⟩ => ⟨k * g, by rw [hk, hg]; simp [mul_assoc, mul_inv_rev]⟩⟩
    rw [hcw]; refine conjClass_subset_zariskiClosure _
      (mem_closure_u32_of_sigma_cond u.1.1 huU ?_ ?_ huK_3)
    · rw [hms]; exact (finrank_range_map_le _ _).trans ((finrank_range_conj x _).symm.trans_le (hM_conj ▸ hM_rk3))
    · rw [hms2]; exact (finrank_range_map_le _ _).trans ((finrank_range_conj x _).symm.trans_le (hM2_conj ▸ hM2_rk1)))

lemma unipSupport_L_incomp :
    ¬ (conjClass uLrho ⊆ zariskiClosure (L5 K3) (conjClass uLsigma) ∨
       conjClass uLsigma ⊆ zariskiClosure (L5 K3) (conjClass uLrho)) := by
  rintro (h1 | h2)
  · have hmem : uLrho ∈ zariskiClosure (L5 K3) (conjClass uLsigma) :=
      h1 ⟨1, by rw [one_mul, inv_one, mul_one]⟩
    have hvan : ∀ y ∈ conjClass uLsigma, MvPolynomial.eval (glCoords y.1)
        (MvPolynomial.X (Sum.inl ((3 : Fin 5), (4 : Fin 5)))) = 0 := by
      rintro _ ⟨g, rfl⟩
      obtain ⟨⟨g₁, g₂⟩, rfl⟩ := (blockEquivL5 K3).surjective g
      have heq : blockEquivL5 K3 (g₁, g₂) * uLsigma * (blockEquivL5 K3 (g₁, g₂))⁻¹ =
          blockEquivL5 K3 (g₁ * transv 0 1 (by decide) 1 * g₁⁻¹, 1) := by
        dsimp only [uLsigma]; rw [← map_inv, ← map_mul, ← map_mul]; congr 1
        exact Prod.ext rfl (by dsimp; rw [mul_one, mul_inv_cancel])
      rw [heq]; simp [MvPolynomial.eval_X, glCoords, blockEquivL5, blockMat, split5]
    have hval := hmem (MvPolynomial.X (Sum.inl ((3 : Fin 5), (4 : Fin 5)))) hvan
    have h10 : ((uLrho.1 : SqMat 5 K3) 3 4) = 1 := by
      simp [uLrho, blockEquivL5, blockMat, split5, transv]
    have h00 : ((uLrho.1 : SqMat 5 K3) 3 4) = 0 := by
      simpa [MvPolynomial.eval_X, glCoords] using hval
    exact (one_ne_zero : (1 : K3) ≠ 0) (h10.symm.trans h00)
  · have hmem : uLsigma ∈ zariskiClosure (L5 K3) (conjClass uLrho) :=
      h2 ⟨1, by rw [one_mul, inv_one, mul_one]⟩
    have hvan : ∀ y ∈ conjClass uLrho, MvPolynomial.eval (glCoords y.1)
        (MvPolynomial.X (Sum.inl ((0 : Fin 5), (1 : Fin 5)))) = 0 := by
      rintro _ ⟨g, rfl⟩
      obtain ⟨⟨g₁, g₂⟩, rfl⟩ := (blockEquivL5 K3).surjective g
      have heq : blockEquivL5 K3 (g₁, g₂) * uLrho * (blockEquivL5 K3 (g₁, g₂))⁻¹ =
          blockEquivL5 K3 (1, g₂ * transv 0 1 (by decide) 1 * g₂⁻¹) := by
        dsimp only [uLrho]; rw [← map_inv, ← map_mul, ← map_mul]; congr 1
        exact Prod.ext (by dsimp; rw [mul_one, mul_inv_cancel]) rfl
      rw [heq]; simp [MvPolynomial.eval_X, glCoords, blockEquivL5, blockMat, split5]
    have hval := hmem (MvPolynomial.X (Sum.inl ((0 : Fin 5), (1 : Fin 5)))) hvan
    have h10 : ((uLsigma.1 : SqMat 5 K3) 0 1) = 1 := by
      simp [uLsigma, blockEquivL5, blockMat, split5, transv]
    have h00 : ((uLsigma.1 : SqMat 5 K3) 0 1) = 0 := by
      simpa [MvPolynomial.eval_X, glCoords] using hval
    exact (one_ne_zero : (1 : K3) ≠ 0) (h10.symm.trans h00)

lemma datum_5 : IsSelfDualSplitLeviDatum (p := 3) 1
    (⊤ : Subgroup (GLn 5 K3)) (upperTri 5 K3) diagGL.range (P5 K3) (L5 K3) (U5 K3) diagGL :=
  isSelfDualSplitLeviDatum_5
    (fun H P hpoly Q hh h1 h2 => isZariskiConnected_of_ratParam H P hpoly Q hh h1 h2)
    (isConnectedReductive_gl 5 K3 (by omega))
    (isBorel_upperTri 5 K3)
    (fun m U hn hu => if hm : m = 0 then by
        rw [eq_bot_iff]; intro u _; apply Units.ext; ext i j; exact Fin.elim0 (hm ▸ i)
      else normal_unipotent_eq_bot (m := m) (Nat.pos_of_ne_zero hm) U hn hu)
    (fun m B' hle hs => upperTri_maximal_solvable m K3 B' hle hs)
    (fun a b hab => sl2Embed a b hab)
    (fun a b hab m x hm => by
      ext i j
      change (sl2Embed a b hab m : SqMat 5 K3) i j = ((1 : SqMat 5 K3) + Matrix.single a b x) i j
      dsimp only [sl2Embed, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [hm]; simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      by_cases hia : i = a <;> by_cases hib : i = b <;>
        by_cases hja : j = a <;> by_cases hjb : j = b
      all_goals first
        | exact absurd (hia.symm.trans hib) hab
        | exact absurd (hja.symm.trans hjb) hab
        | (rw [hia, hja]; simp [hab.symm])
        | (rw [hia, hjb]; simp [hab, hab.symm])
        | (rw [hib, hja]; simp [hab, hab.symm])
        | (rw [hib, hjb]; simp [hab, hab.symm])
        | (rw [hia]; simp [hja, hjb, Ne.symm hja, Ne.symm hjb])
        | (rw [hib]; simp [hja, hjb, Ne.symm hjb, hab.symm])
        | (simp only [hia, hib, false_and, ↓reduceIte]; rw [if_neg (fun h : a = i ∧ b = j => hia h.1.symm), add_zero]))
    (fun a b hab m c hm => by
      ext i j
      change (sl2Embed a b hab m : SqMat 5 K3) i j =
        Matrix.diagonal (fun k => ((if k = a then c else if k = b then c⁻¹ else 1 : K3ˣ) : K3)) i j
      dsimp only [sl2Embed, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [hm]; simp only [Matrix.of_apply, Matrix.diagonal_apply]
      by_cases hia : i = a <;> by_cases hib : i = b <;>
        by_cases hja : j = a <;> by_cases hjb : j = b
      all_goals first
        | exact absurd (hia.symm.trans hib) hab
        | exact absurd (hja.symm.trans hjb) hab
        | (rw [hia, hja]; simp)
        | (rw [hia, hjb]; simp [hab, hab.symm])
        | (rw [hib, hja]; simp [hab.symm])
        | (rw [hib, hjb]; simp [hab.symm])
        | (rw [hia]; simp [hja, hjb, Ne.symm hja])
        | (rw [hib]; simp [hja, hjb, Ne.symm hjb])
        | simp [hia, hib])

lemma irr_rho_sigma : IsIrreducibleCharacter rhoChar ∧ IsIrreducibleCharacter sigmaChar :=
  ⟨isIrreducibleCharacter_pullback (glFrobEquiv 5)
      (indRep (P5 F3) ((twistRep thetaF3 l2Rep).comp projP5F3))
      (fun g => (harishChandraInd_eq_indP5 (fun q => LinearMap.trace ℂ _ (l2Rep q)) g).trans
        (by simp only [trace_indRep, MonoidHom.comp_apply, trace_twistRep]))
      (norm_chi6Vec 2),
   isIrreducibleCharacter_pullback (glFrobEquiv 5)
      (indRep (P5 F3) ((twistRep thetaF3 l4Rep).comp projP5F3))
      (fun g => (harishChandraInd_eq_indP5 (fun q => LinearMap.trace ℂ _ (l4Rep q)) g).trans
        (by simp only [trace_indRep, MonoidHom.comp_apply, trace_twistRep]))
      (norm_chi6Vec 4)⟩

end Mo371937

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371937.main) := fun hmain =>
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  Mo371937.unipSupport_L_incomp <|
    hmain 3 1 5 5 Mo371937.K3
      (⊤ : Subgroup (OMA.S_mo_371937.GLn 5 Mo371937.K3))
      (Mo371937.upperTri 5 Mo371937.K3)
      Mo371937.diagGL.range
      (Mo371937.P5 Mo371937.K3)
      (Mo371937.L5 Mo371937.K3)
      (Mo371937.U5 Mo371937.K3)
      Mo371937.diagGL Mo371937.s5 Mo371937.theta5
      Mo371937.psiRho Mo371937.psiSigma
      (OMA.S_mo_371937.conjClass ⟨Mo371937.u311 Mo371937.K3, trivial⟩)
      (OMA.S_mo_371937.conjClass ⟨Mo371937.u32 Mo371937.K3, trivial⟩)
      (OMA.S_mo_371937.conjClass Mo371937.uLrho)
      (OMA.S_mo_371937.conjClass Mo371937.uLsigma)
      Mo371937.datum_5
      Mo371937.isRegularLeviSeriesPair_5
      Mo371937.isPrincipal_psiRho_psiSigma.1
      Mo371937.isPrincipal_psiRho_psiSigma.2
      Mo371937.irr_rho_sigma.1
      Mo371937.irr_rho_sigma.2
      Mo371937.unipSupport_G5_rho
      Mo371937.unipSupport_G5_sigma
      Mo371937.unipSupport_Lrho
      Mo371937.unipSupport_Lsigma
      Mo371937.conjClass_u311_subset_closure_u32

end
