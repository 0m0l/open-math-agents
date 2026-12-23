import OMAStatements.S_mo_237687

open OMA.S_mo_237687
open scoped BigOperators Matrix

namespace OMA.P_mo_237687

lemma orth_mul_transpose {m : ℕ} {g : Matrix (Fin m) (Fin m) ℝ}
    (hg : g ∈ Matrix.orthogonalGroup (Fin m) ℝ) : g * gᵀ = 1 := by
  rwa [Matrix.mem_orthogonalGroup_iff] at hg

lemma orth_transpose_mul {m : ℕ} {g : Matrix (Fin m) (Fin m) ℝ}
    (hg : g ∈ Matrix.orthogonalGroup (Fin m) ℝ) : gᵀ * g = 1 := by
  rwa [Matrix.mem_orthogonalGroup_iff'] at hg

/-! Section 1: Weyl First Fundamental Theorem for O(m) on tensors -/

abbrev Tensor (m d : ℕ) : Type := (Fin d → Fin m) → ℝ

def tAct {m d : ℕ} (g : Matrix (Fin m) (Fin m) ℝ) (T : Tensor m d) : Tensor m d :=
  fun I => ∑ J : Fin d → Fin m, (∏ b : Fin d, g (I b) (J b)) * T J

def tInner {m d : ℕ} (S T : Tensor m d) : ℝ :=
  ∑ I : Fin d → Fin m, S I * T I

def IsPairing {d : ℕ} (σ : Fin d → Fin d) : Prop :=
  (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i)

def contraction (m d : ℕ) (σ : Fin d → Fin d) : Tensor m d :=
  fun I => if ∀ i, I (σ i) = I i then 1 else 0

def ContractionSpan (m d : ℕ) : Submodule ℝ (Tensor m d) :=
  Submodule.span ℝ {T | ∃ σ : Fin d → Fin d, IsPairing σ ∧ T = contraction m d σ}

lemma contraction_tAct_invariant {m d : ℕ} {σ : Fin d → Fin d} (hσ : IsPairing σ)
    {g : Matrix (Fin m) (Fin m) ℝ} (hg : g ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    tAct g (contraction m d σ) = contraction m d σ := by
  have hg_mul : ∀ a b : Fin m, ∑ j : Fin m, g a j * g b j = if a = b then 1 else 0 := by
    intro a b
    have h1 := congr_fun (congr_fun ((orth_mul_transpose hg)) a) b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1
  -- Pair indices into representatives {i | i < σ i}
  let rep : Finset (Fin d) := Finset.univ.filter (fun i => i < σ i)
  have hpart : ∀ i : Fin d, (i ∈ rep ∧ σ i ∉ rep) ∨ (σ i ∈ rep ∧ i ∉ rep) := by
    intro i
    rcases lt_or_gt_of_ne (hσ.2 i).symm with h | h
    · left
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, ?_⟩
      simp only [rep, Finset.mem_filter, Finset.mem_univ, true_and, hσ.1 i, not_lt]
      exact le_of_lt h
    · right
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hσ.1 i] using h⟩, ?_⟩
      simp only [rep, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      exact le_of_lt h
  have hprod_split : ∀ (f : Fin d → ℝ),
      ∏ i : Fin d, f i = ∏ i ∈ rep, (f i * f (σ i)) := by
    intro f
    have hdisj : Disjoint rep (rep.image σ) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx2 with ⟨y, hy, rfl⟩
      rcases hpart y with ⟨_, hny⟩ | ⟨_, hny⟩
      · exact hny hx1
      · exact hny hy
    have hunion : rep ∪ rep.image σ = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
      rcases hpart i with ⟨hi, _⟩ | ⟨hsi, _⟩
      · exact Or.inl hi
      · exact Or.inr ⟨σ i, hsi, hσ.1 i⟩
    have hinj : Function.Injective σ := Function.Involutive.injective hσ.1
    calc
      ∏ i : Fin d, f i = ∏ i ∈ rep ∪ rep.image σ, f i := by rw [hunion]
      _ = (∏ i ∈ rep, f i) * (∏ i ∈ rep.image σ, f i) := Finset.prod_union hdisj
      _ = (∏ i ∈ rep, f i) * (∏ i ∈ rep, f (σ i)) := by
        rw [Finset.prod_image (fun a _ b _ h => hinj h)]
      _ = ∏ i ∈ rep, (f i * f (σ i)) := (Finset.prod_mul_distrib).symm
  funext I
  unfold tAct contraction
  -- Sum over J satisfying ∀ i, J (σ i) = J i corresponds to summing over f : rep → Fin m
  let toJ : (↥rep → Fin m) → (Fin d → Fin m) := fun f i =>
    if h : i ∈ rep then f ⟨i, h⟩
    else f ⟨σ i, (hpart i).resolve_left (fun h' => h h'.1) |>.1⟩
  have htoJ_inv : ∀ f i, toJ f (σ i) = toJ f i := by
    intro f i
    rcases hpart i with ⟨hi, hnsi⟩ | ⟨hsi, hni⟩
    · simp [toJ, hi, hnsi, hσ.1 i]
    · simp [toJ, hsi, hni]
  have htoJ_inj : Function.Injective toJ := by
    intro f₁ f₂ h
    funext ⟨i, hi⟩
    have := congr_fun h i
    simpa [toJ, hi] using this
  have hsum_eq :
      ∑ J : Fin d → Fin m, (∏ b : Fin d, g (I b) (J b)) * (if ∀ i, J (σ i) = J i then (1 : ℝ) else 0) =
      ∑ f : ↥rep → Fin m, ∏ b : Fin d, g (I b) (toJ f b) := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter (p := fun J : Fin d → Fin m => ∀ i, J (σ i) = J i)]
    refine (Finset.sum_nbij toJ ?_ ?_ ?_ ?_).symm
    · intro f _
      simp [htoJ_inv]
    · intro f₁ _ f₂ _ h
      exact htoJ_inj h
    · intro J hJ
      have hJ' : ∀ i, J (σ i) = J i := (Finset.mem_filter.mp hJ).2
      refine ⟨fun x => J x.1, Finset.mem_univ _, ?_⟩
      funext i
      rcases hpart i with ⟨hi, _⟩ | ⟨hsi, hni⟩
      · simp [toJ, hi]
      · simp [toJ, hni, hJ' i]
    · intro f _
      simp [htoJ_inv]
  rw [hsum_eq]
  have hprod_toJ : ∀ f : ↥rep → Fin m,
      ∏ b : Fin d, g (I b) (toJ f b) =
      ∏ x : ↥rep, (g (I x.1) (f x) * g (I (σ x.1)) (f x)) := by
    intro f
    rw [hprod_split, ← Finset.prod_coe_sort rep]
    refine Finset.prod_congr rfl fun x _ => ?_
    have hx : x.1 ∈ rep := x.2
    have hnsx : σ x.1 ∉ rep := (hpart x.1).resolve_right (fun h => h.2 hx) |>.2
    simp [toJ, hx, hnsx, hσ.1 x.1]
  simp_rw [hprod_toJ]
  rw [← Fintype.prod_sum (fun (x : ↥rep) (j : Fin m) => g (I x.1) j * g (I (σ x.1)) j)]
  simp_rw [hg_mul]
  by_cases hI : ∀ i : Fin d, I (σ i) = I i
  · rw [if_pos hI]
    refine Finset.prod_eq_one fun x _ => ?_
    rw [if_pos (hI x.1).symm]
  · rw [if_neg hI]
    push_neg at hI
    rcases hI with ⟨i, hi⟩
    rcases hpart i with ⟨h1, _⟩ | ⟨h2, _⟩
    · refine Finset.prod_eq_zero (Finset.mem_univ (⟨i, h1⟩ : ↥rep)) ?_
      simp [Ne.symm hi]
    · refine Finset.prod_eq_zero (Finset.mem_univ (⟨σ i, h2⟩ : ↥rep)) ?_
      simp [hσ.1 i, hi]

lemma tAct_linear {m d : ℕ} (g : Matrix (Fin m) (Fin m) ℝ) :
    (∀ T₁ T₂ : Tensor m d, tAct g (T₁ + T₂) = tAct g T₁ + tAct g T₂) ∧
    (∀ (c : ℝ) (T : Tensor m d), tAct g (c • T) = c • tAct g T) := by
  constructor
  · intro T₁ T₂; funext I; simp [tAct, mul_add, Finset.sum_add_distrib]
  · intro c T; funext I; simp [tAct, Finset.mul_sum]; congr 1; ext J; ring

lemma tAct_invariant_mem_contractionSpan {m d : ℕ} {T : Tensor m d}
    (hT : T ∈ ContractionSpan m d)
    {g : Matrix (Fin m) (Fin m) ℝ} (hg : g ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    tAct g T = T := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hT
  · rintro _ ⟨σ, hσ, rfl⟩
    exact contraction_tAct_invariant hσ hg
  · funext I; simp [tAct]
  · intro x y _ _ hx hy
    rw [(tAct_linear g).1, hx, hy]
  · intro c x _ hx
    rw [(tAct_linear g).2, hx]

-- Orthogonal decomposition of Tensor m d relative to ContractionSpan m d
lemma exists_ortho_decomp {m d : ℕ} (S : Submodule ℝ (Tensor m d)) (T : Tensor m d) :
    ∃ T₀ ∈ S, ∀ U ∈ S, tInner (T - T₀) U = 0 := by
  let e : Tensor m d ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d → Fin m) :=
    (WithLp.linearEquiv 2 ℝ ((Fin d → Fin m) → ℝ)).symm
  let S' : Submodule ℝ (EuclideanSpace ℝ (Fin d → Fin m)) := S.map e.toLinearMap
  haveI : S'.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S'
  let p := S'.starProjection (e T)
  have hp : p ∈ S' := by
    dsimp only [p]; rw [Submodule.starProjection_apply]; exact (S'.orthogonalProjection (e T)).2
  rcases Submodule.mem_map.mp hp with ⟨T₀, hT₀S, hT₀eq⟩
  refine ⟨T₀, hT₀S, fun U hUS => ?_⟩
  have hU' : e U ∈ S' := Submodule.mem_map.mpr ⟨U, hUS, rfl⟩
  have horth : inner ℝ (e U) (e T - p) = 0 :=
    Submodule.inner_right_of_mem_orthogonal hU' (S'.sub_starProjection_mem_orthogonal (e T))
  have hT₀eq' : e T₀ = p := hT₀eq
  rw [← hT₀eq', ← map_sub] at horth
  have h2 : inner ℝ (e U) (e (T - T₀)) = tInner (T - T₀) U := by
    simp [tInner, e, PiLp.inner_apply]
  rw [← h2]; exact horth

-- Diagonal sign flip matrix
def signMat {m : ℕ} (p : Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i => if i = p then (-1 : ℝ) else 1)

lemma signMat_mem_orthogonalGroup {m : ℕ} (p : Fin m) :
    signMat p ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  unfold signMat
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1; funext i; by_cases h : i = p <;> simp [h]

lemma tAct_signMat {m d : ℕ} (p : Fin m) (T : Tensor m d) (I : Fin d → Fin m) :
    tAct (signMat p) T I = (-1 : ℝ) ^ (Finset.univ.filter (fun b : Fin d => I b = p)).card * T I := by
  unfold tAct
  rw [Finset.sum_eq_single I]
  · congr 1
    have h1 : ∀ b : Fin d, signMat p (I b) (I b) = if I b = p then (-1 : ℝ) else 1 := by
      intro b; simp [signMat]
    simp_rw [h1]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  · intro J _ hJI
    have ⟨b, hb⟩ : ∃ b, I b ≠ J b := by
      by_contra h; push_neg at h; exact hJI (funext h).symm
    have hzero : ∏ c : Fin d, signMat p (I c) (J c) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ b) (by simp [signMat, Matrix.diagonal_apply, hb])
    simp [hzero]
  · intro h; exact absurd (Finset.mem_univ I) h

lemma even_card_of_sign_invariant {m d : ℕ} {T : Tensor m d}
    (hT : ∀ g ∈ Matrix.orthogonalGroup (Fin m) ℝ, tAct g T = T)
    (I : Fin d → Fin m) (hTI : T I ≠ 0) (p : Fin m) :
    Even (Finset.univ.filter (fun b : Fin d => I b = p)).card := by
  have h1 := congr_fun (hT (signMat p) (signMat_mem_orthogonalGroup p)) I
  rw [tAct_signMat] at h1
  have hpow : (-1 : ℝ) ^ (Finset.univ.filter (fun b : Fin d => I b = p)).card = 1 := by
    have : ((-1 : ℝ) ^ (Finset.univ.filter (fun b : Fin d => I b = p)).card - 1) * T I = 0 := by
      linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hTI
  rcases Nat.even_or_odd (Finset.univ.filter (fun b : Fin d => I b = p)).card with he | ho
  · exact he
  · rw [Odd.neg_one_pow ho] at hpow
    linarith

-- Planar rotation matrix
noncomputable def rotMat {m : ℕ} (p q : Fin m) (θ : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j =>
    (if i = p then Real.cos θ else if i = q then Real.sin θ else 0) * (if j = p then (1 : ℝ) else 0) +
    (if i = p then -Real.sin θ else if i = q then Real.cos θ else 0) * (if j = q then (1 : ℝ) else 0) +
    (if i = p ∨ i = q then (0 : ℝ) else 1) * (if j = i then (1 : ℝ) else 0)

def rotDeriv {m : ℕ} (p q : Fin m) (i j : Fin m) : ℝ :=
  if i = p ∧ j = q then -1 else if i = q ∧ j = p then 1 else 0

lemma rotMat_mem_orthogonalGroup {m : ℕ} {p q : Fin m} (hpq : p ≠ q) (θ : ℝ) :
    rotMat p q θ ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hs : ∀ (x y : ℝ) (a b : Fin m),
      ∑ j : Fin m, x * (if j = a then (1:ℝ) else 0) * (y * (if j = b then (1:ℝ) else 0)) =
        if a = b then x * y else 0 := by
    intro x y a b
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · simp [hab]
      · simp [hab]
    · intro j _ hja; simp [hja]
    · intro h; exact absurd (Finset.mem_univ a) h
  have hqp : q ≠ p := hpq.symm
  have hcs := Real.sin_sq_add_cos_sq θ
  simp only [rotMat, Matrix.transpose_apply, add_mul, mul_add, Finset.sum_add_distrib, hs]
  clear hs
  by_cases hip : i = p
  · subst hip
    by_cases hkp : k = i
    · subst hkp
      simp [hpq, hqp]
      nlinarith [hcs]
    · by_cases hkq : k = q
      · subst hkq
        simp [hpq, hqp]
        ring
      · simp [hpq, hqp, hkp, hkq, Ne.symm hkp, Ne.symm hkq]
  · by_cases hiq : i = q
    · subst hiq
      by_cases hkp : k = p
      · subst hkp
        simp [hpq, hqp]
        ring
      · by_cases hkq : k = i
        · subst hkq
          simp [hpq, hqp]
          nlinarith [hcs]
        · simp [hpq, hqp, hkp, hkq, Ne.symm hkp, Ne.symm hkq]
    · by_cases hkp : k = p
      · subst hkp
        simp [hpq, hqp, hip, hiq, Ne.symm hip, Ne.symm hiq]
      · by_cases hkq : k = q
        · subst hkq
          simp [hpq, hqp, hip, hiq, Ne.symm hip, Ne.symm hiq]
        · simp [hpq, hqp, hkp, hkq, hip, hiq]

lemma rotMat_zero {m : ℕ} {p q : Fin m} (hpq : p ≠ q) (i j : Fin m) :
    rotMat p q 0 i j = if i = j then 1 else 0 := by
  have hqp : q ≠ p := hpq.symm
  simp only [rotMat, Real.cos_zero, Real.sin_zero, neg_zero]
  by_cases hip : i = p
  · subst hip
    by_cases hj : j = i
    · subst hj; simp [hpq]
    · simp [hj, Ne.symm hj]
  · by_cases hiq : i = q
    · subst hiq
      by_cases hj : j = i
      · subst hj; simp [hqp]
      · simp [hj, Ne.symm hj, hqp]
    · by_cases hj : j = i
      · subst hj; simp [hip, hiq]
      · simp [hj, Ne.symm hj, hip, hiq]

lemma hasDerivAt_rotMat {m : ℕ} {p q : Fin m} (hpq : p ≠ q) (i j : Fin m) :
    HasDerivAt (fun θ => rotMat p q θ i j) (rotDeriv p q i j) 0 := by
  have hqp : q ≠ p := hpq.symm
  have hc := Real.hasDerivAt_cos 0
  have hs := Real.hasDerivAt_sin 0
  have key : ∀ (u v a b c : ℝ), HasDerivAt
      (fun θ : ℝ => (u * Real.cos θ + v * Real.sin θ) * a + (-(u * Real.sin θ) + v * Real.cos θ) * b + c)
      (v * a - u * b) 0 := by
    intro u v a b c
    have h1 : HasDerivAt (fun θ : ℝ => u * Real.cos θ + v * Real.sin θ)
        (u * (-Real.sin 0) + v * Real.cos 0) 0 := (hc.const_mul u).add (hs.const_mul v)
    have h2 : HasDerivAt (fun θ : ℝ => -(u * Real.sin θ) + v * Real.cos θ)
        (-(u * Real.cos 0) + v * (-Real.sin 0)) 0 := ((hs.const_mul u).neg).add (hc.const_mul v)
    have h3 := ((h1.mul_const a).add (h2.mul_const b)).add_const c
    have e : (u * (-Real.sin 0) + v * Real.cos 0) * a + (-(u * Real.cos 0) + v * (-Real.sin 0)) * b
        = v * a - u * b := by simp; ring
    rw [← e]; exact h3
  have h := key (if i = p then 1 else 0) (if i = q then 1 else 0) (if j = p then (1 : ℝ) else 0)
    (if j = q then (1 : ℝ) else 0)
    ((if i = p ∨ i = q then (0 : ℝ) else 1) * (if j = i then (1 : ℝ) else 0))
  have e1 : (fun θ => rotMat p q θ i j) = fun θ : ℝ =>
      ((if i = p then (1:ℝ) else 0) * Real.cos θ + (if i = q then (1:ℝ) else 0) * Real.sin θ) *
        (if j = p then (1 : ℝ) else 0) +
      (-((if i = p then (1:ℝ) else 0) * Real.sin θ) + (if i = q then (1:ℝ) else 0) * Real.cos θ) *
        (if j = q then (1 : ℝ) else 0) +
      ((if i = p ∨ i = q then (0 : ℝ) else 1) * (if j = i then (1 : ℝ) else 0)) := by
    funext θ
    unfold rotMat
    by_cases hip : i = p
    · subst hip; simp [hpq]
    · by_cases hiq : i = q
      · subst hiq; simp [hqp]
      · simp [hip, hiq]
  have e2 : rotDeriv p q i j = (if i = q then (1:ℝ) else 0) * (if j = p then (1 : ℝ) else 0) -
      (if i = p then (1:ℝ) else 0) * (if j = q then (1 : ℝ) else 0) := by
    unfold rotDeriv
    by_cases hip : i = p
    · subst hip
      by_cases hjq : j = q
      · subst hjq; simp [hqp]
      · simp [hpq, hjq]
    · by_cases hiq : i = q
      · subst hiq
        by_cases hjp : j = p
        · subst hjp; simp [hpq]
        · simp [hqp, hjp]
      · simp [hip, hiq]
  rw [e1, e2]; exact h

def Xop {m d : ℕ} (p q : Fin m) (T : Tensor m d) : Tensor m d :=
  fun I => ∑ b : Fin d, if I b = p then T (Function.update I b q) else 0

lemma Xop_symm_of_invariant {m d : ℕ} {T : Tensor m d}
    (hT : ∀ g ∈ Matrix.orthogonalGroup (Fin m) ℝ, tAct g T = T)
    (p q : Fin m) : Xop p q T = Xop q p T := by
  by_cases hpq : p = q
  · subst hpq; rfl
  have hpq : p ≠ q := hpq
  funext I
  have hconst : (fun θ => tAct (rotMat p q θ) T I) = fun _ => T I := by
    funext θ
    exact congr_fun (hT (rotMat p q θ) (rotMat_mem_orthogonalGroup hpq θ)) I
  have hd0 : HasDerivAt (fun θ => tAct (rotMat p q θ) T I) 0 0 := by
    rw [hconst]; exact hasDerivAt_const 0 (T I)
  have hd1 : HasDerivAt (fun θ => tAct (rotMat p q θ) T I)
      (∑ J : Fin d → Fin m,
        (∑ b : Fin d, (∏ c ∈ Finset.univ.erase b, rotMat p q 0 (I c) (J c)) *
          rotDeriv p q (I b) (J b)) * T J) 0 := by
    unfold tAct
    refine HasDerivAt.fun_sum fun J _ => ?_
    refine (HasDerivAt.fun_finsetProd (u := Finset.univ) fun b _ =>
      hasDerivAt_rotMat hpq (I b) (J b)).mul_const (T J)
  have heq := hd1.unique hd0
  -- Simplify the derivative expression
  have hsimp :
      (∑ J : Fin d → Fin m,
        (∑ b : Fin d, (∏ c ∈ Finset.univ.erase b, rotMat p q 0 (I c) (J c)) *
          rotDeriv p q (I b) (J b)) * T J) = Xop q p T I - Xop p q T I := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ b : Fin d,
        ∑ J : Fin d → Fin m,
          (∏ c ∈ Finset.univ.erase b, rotMat p q 0 (I c) (J c)) *
            rotDeriv p q (I b) (J b) * T J =
        (if I b = q then T (Function.update I b p) else 0) -
        (if I b = p then T (Function.update I b q) else 0) := by
      intro b
      have hterm : ∀ J : Fin d → Fin m,
          (∏ c ∈ Finset.univ.erase b, rotMat p q 0 (I c) (J c)) *
            rotDeriv p q (I b) (J b) * T J =
          if J = Function.update I b (J b) then rotDeriv p q (I b) (J b) * T J else 0 := by
        intro J
        by_cases hJ : J = Function.update I b (J b)
        · rw [if_pos hJ]
          have hprod : ∏ c ∈ Finset.univ.erase b, rotMat p q 0 (I c) (J c) = 1 := by
            refine Finset.prod_eq_one fun c hc => ?_
            rw [rotMat_zero hpq, if_pos]
            have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
            rw [hJ, Function.update_of_ne hcb]
          rw [hprod, one_mul]
        · rw [if_neg hJ]
          have ⟨c, hcb, hcne⟩ : ∃ c ≠ b, I c ≠ J c := by
            by_contra h; push_neg at h
            apply hJ; funext c
            by_cases hcb : c = b
            · subst hcb; simp
            · rw [Function.update_of_ne hcb, h c hcb]
          have hprod : ∏ c ∈ Finset.univ.erase b, rotMat p q 0 (I c) (J c) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hcb, Finset.mem_univ c⟩)
              (by rw [rotMat_zero hpq, if_neg hcne])
          simp [hprod]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      have hbij : ∑ J ∈ Finset.univ.filter (fun J : Fin d → Fin m => J = Function.update I b (J b)),
            rotDeriv p q (I b) (J b) * T J =
          ∑ r : Fin m, rotDeriv p q (I b) r * T (Function.update I b r) := by
        refine (Finset.sum_nbij (fun r : Fin m => Function.update I b r) ?_ ?_ ?_ ?_).symm
        · intro r _; simp
        · intro r₁ _ r₂ _ h
          have := congr_fun h b; simpa using this
        · intro J hJ
          have hJ' : J = Function.update I b (J b) := (Finset.mem_filter.mp hJ).2
          exact ⟨J b, Finset.mem_univ _, hJ'.symm⟩
        · intro r _; simp
      rw [hbij]
      by_cases hIbq : I b = q
      · rw [if_pos hIbq, if_neg (by rw [hIbq]; exact hpq.symm), sub_zero]
        rw [Finset.sum_eq_single p]
        · simp [rotDeriv, hIbq, hpq.symm]
        · intro r _ hrp; simp [rotDeriv, hIbq, hpq.symm, hrp]
        · intro h; exact absurd (Finset.mem_univ p) h
      · by_cases hIbp : I b = p
        · rw [if_neg hIbq, if_pos hIbp, zero_sub]
          rw [Finset.sum_eq_single q]
          · simp [rotDeriv, hIbp]
          · intro r _ hrq; simp [rotDeriv, hIbp, hpq, hrq]
          · intro h; exact absurd (Finset.mem_univ q) h
        · rw [if_neg hIbq, if_neg hIbp, sub_self]
          refine Finset.sum_eq_zero fun r _ => ?_
          simp [rotDeriv, hIbp, hIbq]
    simp_rw [hinner]
    rw [Finset.sum_sub_distrib]
    rfl
  rw [hsimp] at heq
  linarith

lemma tInner_Xop {m d : ℕ} (p q : Fin m) (S T : Tensor m d) :
    tInner S (Xop p q T) = tInner (Xop q p S) T := by
  unfold tInner Xop
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [mul_ite, mul_zero, ite_mul, zero_mul]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij (fun I => Function.update I b q) ?_ ?_ ?_ ?_
  · intro I hI
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
    simp
  · intro I₁ hI₁ I₂ hI₂ h
    have h1 : I₁ b = p := (Finset.mem_filter.mp hI₁).2
    have h2 : I₂ b = p := (Finset.mem_filter.mp hI₂).2
    funext c
    by_cases hcb : c = b
    · subst hcb; rw [h1, h2]
    · have := congr_fun h c
      simpa [Function.update_of_ne hcb] using this
  · intro J hJ
    have hJ' : J b = q := (Finset.mem_filter.mp hJ).2
    refine ⟨Function.update J b p, ?_, ?_⟩
    · simp
    · funext c
      by_cases hcb : c = b
      · subst hcb; simp [hJ']
      · simp [Function.update_of_ne hcb]
  · intro I hI
    have hI' : I b = p := (Finset.mem_filter.mp hI).2
    congr 1
    congr 1
    funext c
    by_cases hcb : c = b
    · subst hcb; simp [hI']
    · simp [Function.update_of_ne hcb]

-- Sum of Xop p q (Xop p q T) for a traceless tensor T
lemma sum_Xop_Xop_of_traceless {m d : ℕ} {T : Tensor m d}
    (htr : ∀ (a b : Fin d), a ≠ b → ∀ I : Fin d → Fin m,
      ∑ q : Fin m, T (Function.update (Function.update I a q) b q) = 0)
    (I : Fin d → Fin m) :
    ∑ p : Fin m, ∑ q : Fin m, Xop p q (Xop p q T) I = (d : ℝ) * T I := by
  unfold Xop
  have h1 : ∀ p q : Fin m,
      (∑ a : Fin d, if I a = p then
        ∑ b : Fin d, if Function.update I a q b = p then
          T (Function.update (Function.update I a q) b q) else 0 else 0) =
      (∑ a : Fin d, if I a = p ∧ p = q then T I else 0) +
      (∑ a : Fin d, ∑ b ∈ Finset.univ.erase a,
        if I a = p ∧ I b = p then T (Function.update (Function.update I a q) b q) else 0) := by
    intro p q
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases hIa : I a = p
    · rw [if_pos hIa, ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      congr 1
      · by_cases hpq : p = q
        · subst hpq
          simp only [hIa, and_self, ite_true, Function.update_self]
          have hupd : Function.update (Function.update I a p) a p = I := by
            funext c; by_cases hca : c = a
            · subst hca; simp [hIa]
            · simp [hca]
          first | rw [hupd] | simp [hupd]
        · simp [hpq, Ne.symm hpq]
      · refine Finset.sum_congr rfl fun b hb => ?_
        have hba : b ≠ a := (Finset.mem_erase.mp hb).1
        simp [Function.update_of_ne hba, hIa]
    · simp [hIa]
  simp_rw [h1, Finset.sum_add_distrib]
  have hdiag :
      ∑ p : Fin m, ∑ q : Fin m, ∑ a : Fin d, (if I a = p ∧ p = q then T I else 0) =
      (d : ℝ) * T I := by
    calc
      ∑ p : Fin m, ∑ q : Fin m, ∑ a : Fin d, (if I a = p ∧ p = q then T I else 0)
        = ∑ a : Fin d, ∑ p : Fin m, ∑ q : Fin m, (if I a = p ∧ p = q then T I else 0) := by
          trans (∑ p : Fin m, ∑ a : Fin d, ∑ q : Fin m, (if I a = p ∧ p = q then T I else 0))
          · exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ a : Fin d, T I := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single (I a)]
          · rw [Finset.sum_eq_single (I a)]
            · simp
            · intro q _ hq; simp [Ne.symm hq]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro p _ hp
            refine Finset.sum_eq_zero fun q _ => ?_
            simp [Ne.symm hp]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = (d : ℝ) * T I := by simp
  have hoff :
      ∑ p : Fin m, ∑ q : Fin m, ∑ a : Fin d, ∑ b ∈ Finset.univ.erase a,
        (if I a = p ∧ I b = p then T (Function.update (Function.update I a q) b q) else 0) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    by_cases hIab : I a = p ∧ I b = p
    · simp only [if_pos hIab]
      exact htr a b hba.symm I
    · simp [hIab]
  rw [hdiag, hoff, add_zero]

lemma traceless_invariant_eq_zero {m d : ℕ} (hd : 1 ≤ d) {T : Tensor m d}
    (hT : ∀ g ∈ Matrix.orthogonalGroup (Fin m) ℝ, tAct g T = T)
    (htr : ∀ (a b : Fin d), a ≠ b → ∀ I : Fin d → Fin m,
      ∑ q : Fin m, T (Function.update (Function.update I a q) b q) = 0) :
    T = 0 := by
  have hsum_sq :
      ∑ p : Fin m, ∑ q : Fin m, tInner (Xop q p T) (Xop q p T) = (d : ℝ) * tInner T T := by
    have h1 : ∀ p q : Fin m, tInner (Xop q p T) (Xop q p T) = tInner T (Xop p q (Xop p q T)) := by
      intro p q
      rw [← tInner_Xop, Xop_symm_of_invariant hT p q]
    simp_rw [h1]
    unfold tInner
    calc
      ∑ p : Fin m, ∑ q : Fin m, ∑ I : Fin d → Fin m, T I * Xop p q (Xop p q T) I
        = ∑ I : Fin d → Fin m, T I * (∑ p : Fin m, ∑ q : Fin m, Xop p q (Xop p q T) I) := by
          simp_rw [Finset.mul_sum]
          trans (∑ p : Fin m, ∑ I : Fin d → Fin m, ∑ q : Fin m, T I * Xop p q (Xop p q T) I)
          · exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
          · exact Finset.sum_comm
      _ = ∑ I : Fin d → Fin m, T I * ((d : ℝ) * T I) := by
          refine Finset.sum_congr rfl fun I _ => by rw [sum_Xop_Xop_of_traceless htr]
      _ = (d : ℝ) * ∑ I : Fin d → Fin m, T I * T I := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun I _ => by ring
  have hdiag_le :
      ∑ p : Fin m, tInner (Xop p p T) (Xop p p T) ≤
      ∑ p : Fin m, ∑ q : Fin m, tInner (Xop q p T) (Xop q p T) := by
    refine Finset.sum_le_sum fun p _ => ?_
    exact Finset.single_le_sum (f := fun q => tInner (Xop q p T) (Xop q p T))
      (fun q _ => Finset.sum_nonneg fun I _ => mul_self_nonneg _) (Finset.mem_univ p)
  have hdiag_ge :
      2 * (d : ℝ) * tInner T T ≤ ∑ p : Fin m, tInner (Xop p p T) (Xop p p T) := by
    have hXpp : ∀ p I, Xop p p T I =
        ((Finset.univ.filter (fun b : Fin d => I b = p)).card : ℝ) * T I := by
      intro p I
      unfold Xop
      have : ∀ b : Fin d, (if I b = p then T (Function.update I b p) else 0) =
          if I b = p then T I else 0 := by
        intro b
        by_cases h : I b = p
        · rw [if_pos h, if_pos h]
          congr 1; funext c; by_cases hcb : c = b <;> simp [hcb, h]
        · rw [if_neg h, if_neg h]
      simp_rw [this]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    unfold tInner
    simp_rw [hXpp]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    by_cases hTI : T I = 0
    · simp [hTI]
    · have hsum_c : ∑ p : Fin m, ((Finset.univ.filter (fun b : Fin d => I b = p)).card : ℝ) = d := by
        norm_cast
        have := Finset.card_eq_sum_card_fiberwise (f := I) (s := Finset.univ) (t := Finset.univ)
          (fun b _ => Finset.mem_univ (I b))
        simpa using this.symm
      have hsq : 2 * (d : ℝ) ≤
          ∑ p : Fin m, ((Finset.univ.filter (fun b : Fin d => I b = p)).card : ℝ) ^ 2 := by
        rw [← hsum_c, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ => ?_
        have hev := even_card_of_sign_invariant hT I hTI p
        rcases hev with ⟨r, hr⟩
        have hnat : 2 * (Finset.univ.filter (fun b : Fin d => I b = p)).card ≤
            (Finset.univ.filter (fun b : Fin d => I b = p)).card ^ 2 := by
          rw [hr]
          rcases r with _ | r
          · simp
          · nlinarith
        exact_mod_cast hnat
      have hTsq : 0 ≤ T I * T I := mul_self_nonneg (T I)
      calc
        2 * (d : ℝ) * (T I * T I)
          ≤ (∑ p : Fin m, ((Finset.univ.filter (fun b : Fin d => I b = p)).card : ℝ) ^ 2) *
              (T I * T I) := mul_le_mul_of_nonneg_right hsq hTsq
        _ = ∑ p : Fin m,
              (((Finset.univ.filter (fun b : Fin d => I b = p)).card : ℝ) * T I) *
              (((Finset.univ.filter (fun b : Fin d => I b = p)).card : ℝ) * T I) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => by ring
  have hnorm0 : tInner T T = 0 := by
    have hpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hnn : 0 ≤ tInner T T := Finset.sum_nonneg fun I _ => mul_self_nonneg _
    nlinarith
  funext I
  have hle : T I * T I ≤ tInner T T :=
    Finset.single_le_sum (fun J _ => mul_self_nonneg (T J)) (Finset.mem_univ I)
  have hsq0 : T I * T I = 0 := le_antisymm (hnorm0 ▸ hle) (mul_self_nonneg (T I))
  exact mul_self_eq_zero.mp hsq0

-- Trace along two distinct indices a ≠ b in Fin (d + 2)
def insertTwo {m d : ℕ} (e : Fin d ⊕ Fin 2 ≃ Fin (d + 2)) (J : Fin d → Fin m) (q : Fin m) :
    Fin (d + 2) → Fin m :=
  fun i => Sum.elim J (fun _ => q) (e.symm i)

def partTrace {m d : ℕ} (e : Fin d ⊕ Fin 2 ≃ Fin (d + 2)) (T : Tensor m (d + 2)) : Tensor m d :=
  fun J => ∑ q : Fin m, T (insertTwo e J q)

lemma partTrace_invariant {m d : ℕ} (e : Fin d ⊕ Fin 2 ≃ Fin (d + 2)) {T : Tensor m (d + 2)}
    (hT : ∀ g ∈ Matrix.orthogonalGroup (Fin m) ℝ, tAct g T = T)
    {g : Matrix (Fin m) (Fin m) ℝ} (hg : g ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    tAct g (partTrace e T) = partTrace e T := by
  have hg_mul : ∀ a b : Fin m, ∑ q : Fin m, g q a * g q b = if a = b then 1 else 0 := by
    intro a b
    have h1 := congr_fun (congr_fun (orth_transpose_mul hg) a) b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1
  funext J
  let Φ : ((Fin d → Fin m) × (Fin 2 → Fin m)) ≃ (Fin (d + 2) → Fin m) :=
    (Equiv.sumArrowEquivProdArrow (Fin d) (Fin 2) (Fin m)).symm.trans
      (Equiv.arrowCongr e (Equiv.refl _))
  have hΦ : ∀ (K : Fin d → Fin m) (M : Fin 2 → Fin m) (i : Fin (d + 2)),
      Φ (K, M) i = Sum.elim K M (e.symm i) := by
    intro K M i; rfl
  have hins : ∀ (K : Fin d → Fin m) (r : Fin m), Φ (K, fun _ => r) = insertTwo e K r := by
    intro K r; funext i; rw [hΦ]; rfl
  have hprod : ∀ (q : Fin m) (K : Fin d → Fin m) (M : Fin 2 → Fin m),
      ∏ i : Fin (d + 2), g (insertTwo e J q i) (Φ (K, M) i) =
        (∏ k : Fin d, g (J k) (K k)) * (g q (M 0) * g q (M 1)) := by
    intro q K M
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type, Fin.prod_univ_two]
    simp [hΦ, insertTwo]
  have hM : ∀ (F : (Fin 2 → Fin m) → ℝ),
      ∑ M : Fin 2 → Fin m, (if M 0 = M 1 then (1:ℝ) else 0) * F M = ∑ r : Fin m, F (fun _ => r) := by
    intro F
    rw [← (finTwoArrowEquiv (Fin m)).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · have hc : (finTwoArrowEquiv (Fin m)).symm (a, a) = fun _ => a := by
        funext c; fin_cases c <;> rfl
      rw [hc]; simp
    · intro b _ hba
      have hne : ((finTwoArrowEquiv (Fin m)).symm (a, b)) 0 ≠ ((finTwoArrowEquiv (Fin m)).symm (a, b)) 1 := by
        show a ≠ b
        exact Ne.symm hba
      rw [if_neg hne, zero_mul]
    · intro h; exact absurd (Finset.mem_univ a) h
  calc tAct g (partTrace e T) J
      = ∑ K : Fin d → Fin m, (∏ k : Fin d, g (J k) (K k)) * ∑ r : Fin m, T (Φ (K, fun _ => r)) := by
        unfold tAct partTrace; simp_rw [hins]
    _ = ∑ K : Fin d → Fin m, (∏ k : Fin d, g (J k) (K k)) *
          ∑ M : Fin 2 → Fin m, (if M 0 = M 1 then (1:ℝ) else 0) * T (Φ (K, M)) := by
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [hM (fun M => T (Φ (K, M)))]
    _ = ∑ K : Fin d → Fin m, ∑ q : Fin m, ∑ M : Fin 2 → Fin m,
          (∏ k : Fin d, g (J k) (K k)) * (g q (M 0) * g q (M 1)) * T (Φ (K, M)) := by
        refine Finset.sum_congr rfl fun K _ => ?_
        rw [Finset.mul_sum]
        trans (∑ M : Fin 2 → Fin m, ∑ q : Fin m,
          (∏ k : Fin d, g (J k) (K k)) * (g q (M 0) * g q (M 1)) * T (Φ (K, M)))
        · refine Finset.sum_congr rfl fun M _ => ?_
          rw [← hg_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
        · exact Finset.sum_comm
    _ = ∑ q : Fin m, ∑ K : Fin d → Fin m, ∑ M : Fin 2 → Fin m,
          (∏ k : Fin d, g (J k) (K k)) * (g q (M 0) * g q (M 1)) * T (Φ (K, M)) := Finset.sum_comm
    _ = ∑ q : Fin m, tAct g T (insertTwo e J q) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        unfold tAct
        rw [← Equiv.sum_comp Φ, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun K _ => Finset.sum_congr rfl fun M _ => ?_
        rw [hprod]
    _ = partTrace e T J := by
        unfold partTrace
        exact Finset.sum_congr rfl fun q _ => congr_fun (hT g hg) (insertTwo e J q)

lemma tInner_partTrace_contraction {m d : ℕ} (e : Fin d ⊕ Fin 2 ≃ Fin (d + 2))
    (T : Tensor m (d + 2)) (σ : Fin d → Fin d) (hσ : IsPairing σ) :
    ∃ τ : Fin (d + 2) → Fin (d + 2), IsPairing τ ∧
      tInner (partTrace e T) (contraction m d σ) = tInner T (contraction m (d + 2) τ) := by
  let τ : Fin (d + 2) → Fin (d + 2) := fun i =>
    match e.symm i with
    | Sum.inl k => e (Sum.inl (σ k))
    | Sum.inr c => e (Sum.inr (if c = 0 then 1 else 0))
  have hτ : IsPairing τ := by
    constructor
    · intro i
      rcases h : e.symm i with k | c
      · simp [τ, h, hσ.1 k]
        exact (e.symm_apply_eq.mp h).symm
      · fin_cases c <;> simp [τ, h] <;> exact (e.symm_apply_eq.mp h).symm
    · intro i hi
      rcases h : e.symm i with k | c
      · simp only [τ, h] at hi
        have h1 : e.symm (e (Sum.inl (σ k))) = e.symm i := congrArg e.symm hi
        rw [e.symm_apply_apply, h] at h1
        exact hσ.2 k (Sum.inl.inj h1)
      · simp only [τ, h] at hi
        have h1 := congrArg e.symm hi
        rw [e.symm_apply_apply, h] at h1
        have h2 := Sum.inr.inj h1
        fin_cases c <;> simp at h2
  refine ⟨τ, hτ, ?_⟩
  unfold tInner partTrace contraction
  simp_rw [Finset.sum_mul]
  rw [← Fintype.sum_prod_type']
  -- Map (J, q) ↦ insertTwo e J q
  have hsum :
      ∑ I : Fin (d + 2) → Fin m, T I * (if ∀ i, I (τ i) = I i then (1 : ℝ) else 0) =
      ∑ p : (Fin d → Fin m) × Fin m,
        T (insertTwo e p.1 p.2) * (if ∀ k, p.1 (σ k) = p.1 k then (1 : ℝ) else 0) := by
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter (p := fun I : Fin (d + 2) → Fin m => ∀ i, I (τ i) = I i)]
    rw [← Finset.sum_filter (p := fun p : (Fin d → Fin m) × Fin m => ∀ k, p.1 (σ k) = p.1 k)]
    refine (Finset.sum_nbij (fun p : (Fin d → Fin m) × Fin m => insertTwo e p.1 p.2) ?_ ?_ ?_ ?_).symm
    · intro ⟨J, q⟩ hp
      have hJ : ∀ k, J (σ k) = J k := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      rcases h : e.symm i with k | c
      · simp [insertTwo, τ, h, hJ k]
      · fin_cases c <;> simp [insertTwo, τ, h]
    · intro ⟨J₁, q₁⟩ _ ⟨J₂, q₂⟩ _ h
      refine Prod.ext (funext fun k => ?_) ?_
      · have := congr_fun h (e (Sum.inl k)); simpa [insertTwo] using this
      · have := congr_fun h (e (Sum.inr 0)); simpa [insertTwo] using this
    · intro I hI
      have hI' : ∀ i, I (τ i) = I i := (Finset.mem_filter.mp hI).2
      refine ⟨(fun k => I (e (Sum.inl k)), I (e (Sum.inr 0))), ?_, ?_⟩
      · refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
        intro k
        have := hI' (e (Sum.inl k))
        simpa [τ] using this
      · funext i
        rcases h : e.symm i with k | c
        · have hi : i = e (Sum.inl k) := by rw [← h, e.apply_symm_apply]
          simp [insertTwo, hi]
        · have hi : i = e (Sum.inr c) := by rw [← h, e.apply_symm_apply]
          have h01 := hI' (e (Sum.inr 1))
          simp [τ] at h01
          fin_cases c
          · simp [insertTwo, hi]
          · simp [insertTwo, hi, h01]
    · intro ⟨J, q⟩ hp
      have hJ : ∀ k, J (σ k) = J k := (Finset.mem_filter.mp hp).2
      rfl
  rw [hsum]

lemma weyl_fft (m : ℕ) : ∀ (d : ℕ) (T : Tensor m d),
    (∀ g ∈ Matrix.orthogonalGroup (Fin m) ℝ, tAct g T = T) → T ∈ ContractionSpan m d := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro T hT
    rcases d with _ | _ | d
    · -- d = 0
      have h0 : T = T Fin.elim0 • contraction m 0 Fin.elim0 := by
        funext I
        have hI : I = Fin.elim0 := funext fun i => i.elim0
        subst hI
        simp [contraction]
      rw [h0]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, rfl⟩
    · -- d = 1
      have hzero : T = 0 := by
        funext I
        have hneg : (-1 : Matrix (Fin m) (Fin m) ℝ) ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
          rw [Matrix.mem_orthogonalGroup_iff]; simp
        have h1 := congr_fun (hT (-1) hneg) I
        have h2 : tAct (-1 : Matrix (Fin m) (Fin m) ℝ) T I = -T I := by
          unfold tAct
          rw [Finset.sum_eq_single I]
          · simp [Matrix.one_apply]
          · intro J _ hJI
            have h0 : I 0 ≠ J 0 := fun h => hJI (funext fun i => by fin_cases i; exact h.symm)
            simp [Matrix.one_apply, h0]
          · intro h; exact absurd (Finset.mem_univ I) h
        show T I = 0
        linarith
      rw [hzero]; exact Submodule.zero_mem _
    · -- d + 2
      rcases exists_ortho_decomp (ContractionSpan m (d + 2)) T with ⟨T₀, hT₀, horth⟩
      have hT1_inv : ∀ g ∈ Matrix.orthogonalGroup (Fin m) ℝ, tAct g (T - T₀) = T - T₀ := by
        intro g hg
        have hsub : T - T₀ = T + (-1 : ℝ) • T₀ := by ext; simp [sub_eq_add_neg]
        rw [hsub, (tAct_linear g).1, (tAct_linear g).2, hT g hg,
          tAct_invariant_mem_contractionSpan hT₀ hg]
      have hT1_tr : ∀ (a b : Fin (d + 2)), a ≠ b → ∀ I : Fin (d + 2) → Fin m,
          ∑ q : Fin m, (T - T₀) (Function.update (Function.update I a q) b q) = 0 := by
        intro a b hab I
        -- Build an equivalence e : Fin d ⊕ Fin 2 ≃ Fin (d + 2) sending inr 0 ↦ a, inr 1 ↦ b
        have hcard : Fintype.card {i : Fin (d + 2) // i ≠ a ∧ i ≠ b} = d := by
          have h1 : Fintype.card {i : Fin (d + 2) // i ≠ a ∧ i ≠ b} =
              (Finset.univ.filter (fun i : Fin (d + 2) => i ≠ a ∧ i ≠ b)).card :=
            Fintype.card_subtype _
          rw [h1]
          have h2 : Finset.univ.filter (fun i : Fin (d + 2) => i ≠ a ∧ i ≠ b) =
              (Finset.univ.erase a).erase b := by
            ext i; simp [and_comm]
          rw [h2, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
            Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
          omega
        let eRest : Fin d ≃ {i : Fin (d + 2) // i ≠ a ∧ i ≠ b} :=
          (Fintype.equivFinOfCardEq hcard).symm
        let e : Fin d ⊕ Fin 2 ≃ Fin (d + 2) :=
          { toFun := fun x => match x with
              | Sum.inl k => (eRest k).1
              | Sum.inr c => if c = 0 then a else b
            invFun := fun i =>
              if hia : i = a then Sum.inr 0
              else if hib : i = b then Sum.inr 1
              else Sum.inl (eRest.symm ⟨i, hia, hib⟩)
            left_inv := by
              rintro (k | c)
              · have hk := (eRest k).2
                simp [hk.1, hk.2]
              · fin_cases c
                · simp
                · simp [hab.symm]
            right_inv := by
              intro i
              by_cases hia : i = a
              · subst hia; simp
              · by_cases hib : i = b
                · subst hib; simp [hia]
                · simp [hia, hib] }
        have hpt_inv : ∀ g ∈ Matrix.orthogonalGroup (Fin m) ℝ,
            tAct g (partTrace e (T - T₀)) = partTrace e (T - T₀) :=
          fun g hg => partTrace_invariant e hT1_inv hg
        have hpt_mem : partTrace e (T - T₀) ∈ ContractionSpan m d :=
          ih d (by omega) (partTrace e (T - T₀)) hpt_inv
        have hpt_orth : ∀ U ∈ ContractionSpan m d, tInner (partTrace e (T - T₀)) U = 0 := by
          intro U hU
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hU
          · rintro _ ⟨σ, hσ, rfl⟩
            rcases tInner_partTrace_contraction e (T - T₀) σ hσ with ⟨τ, hτ, heq⟩
            rw [heq]
            exact horth _ (Submodule.subset_span ⟨τ, hτ, rfl⟩)
          · simp [tInner]
          · intro x y _ _ hx hy; simp [tInner, mul_add, Finset.sum_add_distrib] at hx hy ⊢; linarith
          · intro c x _ hx
            have : tInner (partTrace e (T - T₀)) (c • x) = c * tInner (partTrace e (T - T₀)) x := by
              unfold tInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ => by simp; ring
            rw [this, hx, mul_zero]
        have hpt_zero : partTrace e (T - T₀) = 0 := by
          have h0 := hpt_orth _ hpt_mem
          funext J
          have hle := Finset.single_le_sum (fun K _ => mul_self_nonneg (partTrace e (T - T₀) K))
            (Finset.mem_univ J)
          exact mul_self_eq_zero.mp (le_antisymm (h0 ▸ hle) (mul_self_nonneg _))
        have hval : partTrace e (T - T₀) (fun k => I (e (Sum.inl k))) = 0 := by
          rw [hpt_zero]; rfl
        unfold partTrace at hval
        rw [← hval]
        refine Finset.sum_congr rfl fun q _ => ?_
        refine congrArg (T - T₀) ?_
        funext i
        by_cases hib : i = b
        · subst hib
          have he1 : e.symm i = Sum.inr 1 := by simp [e, hab.symm]
          simp [insertTwo, he1]
        · by_cases hia : i = a
          · subst hia
            have he0 : e.symm i = Sum.inr 0 := by simp [e]
            simp [insertTwo, he0, hib]
          · have her : e.symm i = Sum.inl (eRest.symm ⟨i, hia, hib⟩) := by simp [e, hia, hib]
            rw [Function.update_of_ne hib, Function.update_of_ne hia]
            show I i = Sum.elim (fun k => I (e (Sum.inl k))) (fun _ => q) (e.symm i)
            rw [her]
            simp [e]
      have hT1_zero : T - T₀ = 0 := traceless_invariant_eq_zero (by omega) hT1_inv hT1_tr
      have hTeq : T = T₀ := sub_eq_zero.mp hT1_zero
      rwa [hTeq]

/-! Section 2: Curvature projection, polarization, and surjectivity of restriction -/

abbrev Curv (n : ℕ) : Type := {R : T n // IsCurv R}

def CurvSub (n : ℕ) : Submodule ℝ (T n) where
  carrier := {R | IsCurv R}
  zero_mem' := by
    show IsCurv (0 : T n)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro i j k l <;> simp
  add_mem' := by
    intro R S ⟨hR1, hR2, hR3, hR4⟩ ⟨hS1, hS2, hS3, hS4⟩
    refine ⟨fun i j k l => by simp [hR1 i j k l, hS1 i j k l]; ring,
      fun i j k l => by simp [hR2 i j k l, hS2 i j k l]; ring,
      fun i j k l => by simp [hR3 i j k l, hS3 i j k l],
      fun i j k l => by
        change (R i j k l + S i j k l) + (R i k l j + S i k l j) + (R i l j k + S i l j k) = 0
        linarith [hR4 i j k l, hS4 i j k l]⟩
  smul_mem' := by
    intro c R ⟨hR1, hR2, hR3, hR4⟩
    refine ⟨fun i j k l => by simp [hR1 i j k l],
      fun i j k l => by simp [hR2 i j k l],
      fun i j k l => by simp [hR3 i j k l],
      fun i j k l => by
        change c * R i j k l + c * R i k l j + c * R i l j k = 0
        have := hR4 i j k l; linear_combination c * this⟩

-- Explicit projection onto algebraic curvature tensors
noncomputable def proj1 {n : ℕ} (R : T n) : T n :=
  fun i j k l => (1 / 8 : ℝ) *
    ((R i j k l - R j i k l - R i j l k + R j i l k) +
     (R k l i j - R l k i j - R k l j i + R l k j i))

noncomputable def projCurv {n : ℕ} (R : T n) : T n :=
  fun i j k l => proj1 R i j k l - (1 / 3 : ℝ) * (proj1 R i j k l + proj1 R i k l j + proj1 R i l j k)

lemma proj1_symm {n : ℕ} (R : T n) :
    (∀ i j k l, proj1 R i j k l = -proj1 R j i k l) ∧
    (∀ i j k l, proj1 R i j k l = -proj1 R i j l k) ∧
    (∀ i j k l, proj1 R i j k l = proj1 R k l i j) := by
  refine ⟨fun i j k l => by simp [proj1]; ring,
    fun i j k l => by simp [proj1]; ring,
    fun i j k l => by simp [proj1]; ring⟩

lemma projCurv_isCurv {n : ℕ} (R : T n) : IsCurv (projCurv R) := by
  obtain ⟨h1, h2, h3⟩ := proj1_symm R
  have hb_symm1 : ∀ i j k l,
      proj1 R j i k l + proj1 R j k l i + proj1 R j l i k =
      -(proj1 R i j k l + proj1 R i k l j + proj1 R i l j k) := by
    intro i j k l
    have e1 := h1 i j k l
    have e2 : proj1 R j k l i = -proj1 R i l j k := by
      linarith [h3 j k l i, h1 l i j k]
    have e3 : proj1 R j l i k = -proj1 R i k l j := by
      linarith [h3 j l i k, h2 i k j l]
    linarith
  have hb_symm2 : ∀ i j k l,
      proj1 R i j l k + proj1 R i l k j + proj1 R i k j l =
      -(proj1 R i j k l + proj1 R i k l j + proj1 R i l j k) := by
    intro i j k l
    have e1 := h2 i j k l
    have e2 := h2 i l j k
    have e3 := h2 i k l j
    linarith
  have hb_symm3 : ∀ i j k l,
      proj1 R k l i j + proj1 R k i j l + proj1 R k j l i =
      proj1 R i j k l + proj1 R i k l j + proj1 R i l j k := by
    intro i j k l
    have e1 := h3 i j k l
    have e2 : proj1 R k i j l = proj1 R i k l j := by
      linarith [h1 k i j l, h2 i k j l]
    have e3 : proj1 R k j l i = proj1 R i l j k := by
      linarith [h3 k j l i, h1 l i k j, h2 i l k j]
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j k l; unfold projCurv; linarith [h1 i j k l, hb_symm1 i j k l]
  · intro i j k l; unfold projCurv; linarith [h2 i j k l, hb_symm2 i j k l]
  · intro i j k l; unfold projCurv; linarith [h3 i j k l, hb_symm3 i j k l]
  · intro i j k l; unfold projCurv; ring

lemma projCurv_eq_self {n : ℕ} {R : T n} (hR : IsCurv R) : projCurv R = R := by
  rcases hR with ⟨h1, h2, h3, h4⟩
  have hp1 : proj1 R = R := by
    funext i j k l
    unfold proj1
    have e1 := h1 i j k l
    have e2 := h2 i j k l
    have e3 : R j i l k = R i j k l := by linarith [h1 i j l k, h2 i j k l]
    have e4 := h3 i j k l
    have e5 : R l k i j = -R i j k l := by linarith [h1 k l i j, h3 i j k l]
    have e6 : R k l j i = -R i j k l := by linarith [h2 k l i j, h3 i j k l]
    have e7 : R l k j i = R i j k l := by linarith [h1 k l j i, h2 k l i j, h3 i j k l]
    linarith
  funext i j k l
  unfold projCurv
  rw [hp1, h4 i j k l]
  ring

-- Helper: act g commutes with index permutations of T n
lemma act_swap12 {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (R : T n) (i j k l : Fin n) :
    act g (fun a b c d => R b a c d) i j k l = act g R j i k l := by
  unfold act
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

lemma act_swap34 {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (R : T n) (i j k l : Fin n) :
    act g (fun a b c d => R a b d c) i j k l = act g R i j l k := by
  unfold act
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring

lemma act_swap12_34 {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (R : T n) (i j k l : Fin n) :
    act g (fun a b c d => R c d a b) i j k l = act g R k l i j := by
  unfold act
  trans (∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ b : Fin n,
    g i a * g j b * g k c * g l d * R c d a b)
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring

lemma act_cyc234 {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (R : T n) (i j k l : Fin n) :
    act g (fun a b c d => R a c d b) i j k l = act g R i k l j := by
  unfold act
  refine Finset.sum_congr rfl fun a _ => ?_
  trans (∑ c : Fin n, ∑ d : Fin n, ∑ b : Fin n, g i a * g j b * g k c * g l d * R a c d b)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_comm
  · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      Finset.sum_congr rfl fun b _ => by ring

lemma act_linear {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) :
    (∀ R S : T n, act g (R + S) = act g R + act g S) ∧
    (∀ (c : ℝ) (R : T n), act g (c • R) = c • act g R) := by
  constructor
  · intro R S; funext i j k l
    simp only [act, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  · intro c R; funext i j k l
    simp only [act, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun d _ => by ring

lemma act_neg' {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (R : T n) (i j k l : Fin n) :
    act g (fun a b c d => -R a b c d) i j k l = -act g R i j k l := by
  unfold act
  simp [Finset.sum_neg_distrib]

lemma act_isCurv {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) {R : T n} (hR : IsCurv R) :
    IsCurv (act g R) := by
  rcases hR with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j k l
    have e : R = fun a b c d => -(fun a b c d => R b a c d) a b c d := by
      funext a b c d; exact h1 a b c d
    have e1 := congrArg (fun S : T n => act g S i j k l) e
    have e2 := act_neg' g (fun a b c d => R b a c d) i j k l
    have e3 := act_swap12 g R i j k l
    exact e1.trans (e2.trans (by rw [e3]))
  · intro i j k l
    have e : R = fun a b c d => -(fun a b c d => R a b d c) a b c d := by
      funext a b c d; exact h2 a b c d
    have e1 := congrArg (fun S : T n => act g S i j k l) e
    have e2 := act_neg' g (fun a b c d => R a b d c) i j k l
    have e3 := act_swap34 g R i j k l
    exact e1.trans (e2.trans (by rw [e3]))
  · intro i j k l
    have e : R = fun a b c d => R c d a b := by
      funext a b c d; exact h3 a b c d
    have e1 := congrArg (fun S : T n => act g S i j k l) e
    exact e1.trans (act_swap12_34 g R i j k l)
  · intro i j k l
    have hz : R + (fun a b c d => R a c d b) + (fun a b c d => R a d b c) = 0 := by
      funext a b c d
      show R a b c d + R a c d b + R a d b c = 0
      exact h4 a b c d
    have h := congr_fun (congr_fun (congr_fun (congr_fun (congrArg (act g) hz) i) j) k) l
    rw [(act_linear g).1, (act_linear g).1] at h
    have h0 : act g (0 : T n) = 0 := by
      have := (act_linear g).2 0 R
      simpa using this
    rw [h0] at h
    have hc1 := act_cyc234 g R i j k l
    have hc2 : act g (fun a b c d => R a d b c) i j k l = act g R i l j k := by
      have := act_cyc234 g (fun a b c d => R a c d b) i j k l
      rw [act_cyc234 g R i k l j] at this
      exact this
    rw [← hc1, ← hc2]; exact h

lemma projCurv_act {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (R : T n) :
    projCurv (act g R) = act g (projCurv R) := by
  have hp1 : proj1 (act g R) = act g (proj1 R) := by
    funext i j k l
    have hsub : ∀ A B : T n, act g (A - B) i j k l = act g A i j k l - act g B i j k l := by
      intro A B
      have := congr_fun (congr_fun (congr_fun (congr_fun ((act_linear g).1 A (-B)) i) j) k) l
      have hneg := congr_fun (congr_fun (congr_fun (congr_fun ((act_linear g).2 (-1) B) i) j) k) l
      have heq : A - B = A + (-1 : ℝ) • B := by ext; simp [sub_eq_add_neg]
      rw [heq, (act_linear g).1, (act_linear g).2]
      simp [sub_eq_add_neg]
    have hadd : ∀ A B : T n, act g (A + B) i j k l = act g A i j k l + act g B i j k l := by
      intro A B; rw [(act_linear g).1]; rfl
    have hsmul : ∀ (c : ℝ) (A : T n), act g (c • A) i j k l = c * act g A i j k l := by
      intro c A; rw [(act_linear g).2]; rfl
    have h1 : proj1 R = (1 / 8 : ℝ) •
        (((R - (fun a b c d => R b a c d)) - (fun a b c d => R a b d c) +
          (fun a b c d => R b a d c)) +
         (((fun a b c d => R c d a b) - (fun a b c d => R d c a b)) -
          (fun a b c d => R c d b a) + (fun a b c d => R d c b a))) := by
      funext a b c d; simp [proj1]
    rw [h1, hsmul, hadd, hadd, hsub, hsub, hadd, hsub, hsub]
    have hs1 := act_swap12 g R i j k l
    have hs2 := act_swap34 g R i j k l
    have hs3 : act g (fun a b c d => R b a d c) i j k l = act g R j i l k :=
      (act_swap34 g (fun a b c d => R b a c d) i j k l).trans (act_swap12 g R i j l k)
    have hs4 := act_swap12_34 g R i j k l
    have hs5 : act g (fun a b c d => R d c a b) i j k l = act g R l k i j :=
      (act_swap12_34 g (fun a b c d => R b a c d) i j k l).trans (act_swap12 g R k l i j)
    have hs6 : act g (fun a b c d => R c d b a) i j k l = act g R k l j i :=
      (act_swap12_34 g (fun a b c d => R a b d c) i j k l).trans (act_swap34 g R k l i j)
    have hs7 : act g (fun a b c d => R d c b a) i j k l = act g R l k j i :=
      (act_swap12_34 g (fun a b c d => R b a d c) i j k l).trans
        ((act_swap34 g (fun a b c d => R b a c d) k l i j).trans (act_swap12 g R k l j i))
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7]
    rfl
  funext i j k l
  have hpc : projCurv R = proj1 R - (1 / 3 : ℝ) •
      (proj1 R + (fun a b c d => proj1 R a c d b) + (fun a b c d => proj1 R a d b c)) := by
    funext a b c d
    show projCurv R a b c d = proj1 R a b c d -
      (1 / 3 : ℝ) * (proj1 R a b c d + proj1 R a c d b + proj1 R a d b c)
    rfl
  rw [hpc]
  have hsub : ∀ A B : T n, act g (A - B) i j k l = act g A i j k l - act g B i j k l := by
    intro A B
    have heq : A - B = A + (-1 : ℝ) • B := by ext; simp [sub_eq_add_neg]
    rw [heq, (act_linear g).1, (act_linear g).2]; simp [sub_eq_add_neg]
  rw [hsub, (act_linear g).2]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [(act_linear g).1, (act_linear g).1]
  simp only [Pi.add_apply]
  have hc1 := act_cyc234 g (proj1 R) i j k l
  have hc2 : act g (fun a b c d => proj1 R a d b c) i j k l = act g (proj1 R) i l j k := by
    have := act_cyc234 g (fun a b c d => proj1 R a c d b) i j k l
    rw [act_cyc234 g (proj1 R) i k l j] at this
    exact this
  rw [hc1, hc2, ← hp1]
  rfl

-- Composition of an MvPolynomial with projCurv
noncomputable def proj1Poly {n : ℕ} (q : Fin n × Fin n × Fin n × Fin n) :
    MvPolynomial (Fin n × Fin n × Fin n × Fin n) ℝ :=
  let i := q.1; let j := q.2.1; let k := q.2.2.1; let l := q.2.2.2
  MvPolynomial.C (1 / 8 : ℝ) *
    ((MvPolynomial.X (i, j, k, l) - MvPolynomial.X (j, i, k, l) -
      MvPolynomial.X (i, j, l, k) + MvPolynomial.X (j, i, l, k)) +
     (MvPolynomial.X (k, l, i, j) - MvPolynomial.X (l, k, i, j) -
      MvPolynomial.X (k, l, j, i) + MvPolynomial.X (l, k, j, i)))

noncomputable def projCurvPoly {n : ℕ} (q : Fin n × Fin n × Fin n × Fin n) :
    MvPolynomial (Fin n × Fin n × Fin n × Fin n) ℝ :=
  let i := q.1; let j := q.2.1; let k := q.2.2.1; let l := q.2.2.2
  proj1Poly (i, j, k, l) - MvPolynomial.C (1 / 3 : ℝ) *
    (proj1Poly (i, j, k, l) + proj1Poly (i, k, l, j) + proj1Poly (i, l, j, k))

lemma projCurvPoly_isHomogeneous {n : ℕ} (q : Fin n × Fin n × Fin n × Fin n) :
    (projCurvPoly q).IsHomogeneous 1 := by
  have hp1 : ∀ r, (proj1Poly r).IsHomogeneous 1 := fun r => by
    unfold proj1Poly
    have hX := MvPolynomial.isHomogeneous_X (σ := Fin n × Fin n × Fin n × Fin n) ℝ
    have hC := MvPolynomial.isHomogeneous_C (σ := Fin n × Fin n × Fin n × Fin n) (1 / 8 : ℝ)
    simpa using hC.mul (((((hX _).sub (hX _)).sub (hX _)).add (hX _)).add
      ((((hX _).sub (hX _)).sub (hX _)).add (hX _)))
  unfold projCurvPoly
  have hC := MvPolynomial.isHomogeneous_C (σ := Fin n × Fin n × Fin n × Fin n) (1 / 3 : ℝ)
  simpa using (hp1 _).sub (hC.mul (((hp1 _).add (hp1 _)).add (hp1 _)))

lemma eval_projCurvPoly {n : ℕ} (R : T n) (q : Fin n × Fin n × Fin n × Fin n) :
    MvPolynomial.eval (coords R) (projCurvPoly q) = coords (projCurv R) q := by
  have hp1 : ∀ i j k l, MvPolynomial.eval (coords R) (proj1Poly (i, j, k, l)) = proj1 R i j k l := by
    intro i j k l; simp [proj1Poly, proj1, coords]
  rcases q with ⟨i, j, k, l⟩
  simp [projCurvPoly, projCurv, coords, hp1]

lemma eval_aeval_projCurvPoly {n : ℕ}
    (p : MvPolynomial (Fin n × Fin n × Fin n × Fin n) ℝ) (R : T n) :
    MvPolynomial.eval (coords R) (MvPolynomial.aeval projCurvPoly p) =
      MvPolynomial.eval (coords (projCurv R)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | mul_X p₁ a ih =>
    rw [map_mul, map_mul, map_mul, ih, MvPolynomial.aeval_X, MvPolynomial.eval_X,
      eval_projCurvPoly]

lemma aeval_projCurvPoly_isHomogeneous {n k : ℕ}
    {p : MvPolynomial (Fin n × Fin n × Fin n × Fin n) ℝ} (hp : p.IsHomogeneous k) :
    (MvPolynomial.aeval projCurvPoly p).IsHomogeneous k := by
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hdeg : m.degree = k := by
    by_contra hne; exact (MvPolynomial.mem_support_iff.mp hm) (hp.coeff_eq_zero hne)
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hprod : (MvPolynomial.aeval projCurvPoly
      (m.prod fun a e => (MvPolynomial.X a : MvPolynomial _ ℝ) ^ e)).IsHomogeneous k := by
    rw [Finsupp.prod, map_prod]
    have h1 : ∀ s : Finset (Fin n × Fin n × Fin n × Fin n),
        (∏ a ∈ s, (projCurvPoly a) ^ m a).IsHomogeneous (∑ a ∈ s, m a) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using MvPolynomial.isHomogeneous_one _ ℝ
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons]
        have hpow : ∀ e : ℕ, (projCurvPoly a ^ e).IsHomogeneous e := by
          intro e; induction e with
          | zero => simpa using MvPolynomial.isHomogeneous_one _ ℝ
          | succ e ihe => rw [pow_succ]; exact ihe.mul (projCurvPoly_isHomogeneous a)
        exact (hpow (m a)).mul ih
    have h2 := h1 m.support
    have h3 : ∑ a ∈ m.support, m a = k := by
      first | exact hdeg | (rw [← hdeg]; rfl) | (simpa [Finsupp.degree, Finsupp.sum] using hdeg)
    rw [h3] at h2
    simpa [map_pow, MvPolynomial.aeval_X] using h2
  simpa using (MvPolynomial.isHomogeneous_C _ _).mul hprod

-- Polarization of a homogeneous degree-k polynomial
noncomputable def polarize {α : Type*} [Fintype α] {k : ℕ} (p : MvPolynomial α ℝ)
    (v : Fin k → (α → ℝ)) : ℝ :=
  (1 / (Nat.factorial k : ℝ)) *
    ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) *
      MvPolynomial.eval (fun a => ∑ s ∈ S, v s a) p

-- Key combinatorial identity: for any multiset m of degree k, polarization of X^m
-- is (1 / k!) * ∑ σ : Equiv.Perm (Fin k), ∏ s, v (σ s) (idx s)
lemma polarize_monomial {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (f : Fin k → α) (v : Fin k → (α → ℝ)) :
    polarize (∏ r : Fin k, MvPolynomial.X (f r)) v =
      (1 / (Nat.factorial k : ℝ)) * ∑ σ : Equiv.Perm (Fin k), ∏ r : Fin k, v (σ r) (f r) := by
  unfold polarize
  congr 1
  have heval : ∀ S : Finset (Fin k),
      MvPolynomial.eval (fun a => ∑ s ∈ S, v s a) (∏ r : Fin k, MvPolynomial.X (f r)) =
      ∑ g : Fin k → Fin k, if (∀ r, g r ∈ S) then ∏ r : Fin k, v (g r) (f r) else 0 := by
    intro S
    rw [map_prod]
    simp_rw [MvPolynomial.eval_X]
    have e0 : ∀ x : Fin k, ∑ s ∈ S, v s (f x) = ∑ s : ↥S, v s.1 (f x) := fun x =>
      (Finset.sum_coe_sort S (fun s => v s (f x))).symm
    simp_rw [e0]
    rw [Fintype.prod_sum (fun (r : Fin k) (s : ↥S) => v s.1 (f r))]
    have h1 : ∑ g : Fin k → ↥S, ∏ r : Fin k, v (g r).1 (f r) =
        ∑ g : Fin k → Fin k, if (∀ r, g r ∈ S) then ∏ r : Fin k, v (g r) (f r) else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij (fun (g : Fin k → ↥S) (r : Fin k) => (g r).1) ?_ ?_ ?_ ?_
      · intro g _; simp
      · intro g₁ _ g₂ _ h; funext r; exact Subtype.ext (congr_fun h r)
      · intro g hg
        have hg' : ∀ r, g r ∈ S := (Finset.mem_filter.mp hg).2
        exact ⟨fun r => ⟨g r, hg' r⟩, Finset.mem_univ _, rfl⟩
      · intro g _; rfl
    exact h1
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoeff : ∀ g : Fin k → Fin k,
      (∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) *
        (if ∀ r, g r ∈ S then ∏ r : Fin k, v (g r) (f r) else 0)) =
      if Function.Surjective g then ∏ r : Fin k, v (g r) (f r) else 0 := by
    intro g
    let img : Finset (Fin k) := Finset.univ.image g
    have hcond : ∀ S : Finset (Fin k), (∀ r, g r ∈ S) ↔ img ⊆ S := by
      intro S; simp [img, Finset.subset_iff]
    simp_rw [hcond, mul_ite, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_mul]
    by_cases hsurj : Function.Surjective g
    · rw [if_pos hsurj]
      have himg : img = Finset.univ := by
        ext x; simp only [img, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact hsurj x
      have hfilt : Finset.univ.filter (fun S : Finset (Fin k) => img ⊆ S) = {Finset.univ} := by
        ext S; simp [himg, Finset.univ_subset_iff]
      rw [hfilt, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, one_mul]
    · rw [if_neg hsurj]
      have hne : img ≠ Finset.univ := by
        intro h
        apply hsurj; intro x
        have : x ∈ img := h ▸ Finset.mem_univ x
        rcases Finset.mem_image.mp this with ⟨r, _, hr⟩
        exact ⟨r, hr⟩
      have hcompl : (Finset.univ \ img).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro h; exact hne (Finset.univ_subset_iff.mp h)
      rcases hcompl with ⟨x₀, hx₀⟩
      have hx₀_not : x₀ ∉ img := (Finset.mem_sdiff.mp hx₀).2
      -- Pair S with symmDiff S {x₀} to cancel the alternating sum
      have hzero : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => img ⊆ S),
          (-1 : ℝ) ^ (k - S.card) = 0 := by
        let A := Finset.univ.filter (fun S : Finset (Fin k) => img ⊆ S ∧ x₀ ∉ S)
        let B := Finset.univ.filter (fun S : Finset (Fin k) => img ⊆ S ∧ x₀ ∈ S)
        have hdisj : Disjoint A B := by
          rw [Finset.disjoint_left]; intro S hA hB
          exact (Finset.mem_filter.mp hA).2.2 (Finset.mem_filter.mp hB).2.2
        have hunion : A ∪ B = Finset.univ.filter (fun S : Finset (Fin k) => img ⊆ S) := by
          ext S; simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        rw [← hunion, Finset.sum_union hdisj]
        have hB : ∑ S ∈ B, (-1 : ℝ) ^ (k - S.card) = - ∑ S ∈ A, (-1 : ℝ) ^ (k - S.card) := by
          rw [← Finset.sum_neg_distrib]
          refine (Finset.sum_nbij (fun S => insert x₀ S) ?_ ?_ ?_ ?_).symm
          · intro S hS
            rcases (Finset.mem_filter.mp hS).2 with ⟨hsub, hx⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub.trans (Finset.subset_insert _ _),
              Finset.mem_insert_self _ _⟩
          · intro S₁ hS₁ S₂ hS₂ h
            have hx1 : x₀ ∉ S₁ := (Finset.mem_filter.mp hS₁).2.2
            have hx2 : x₀ ∉ S₂ := (Finset.mem_filter.mp hS₂).2.2
            have := congrArg (fun T => T.erase x₀) h
            simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using this
          · intro S hS
            rcases (Finset.mem_filter.mp hS).2 with ⟨hsub, hx⟩
            refine ⟨S.erase x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.notMem_erase _ _⟩,
              Finset.insert_erase hx⟩
            intro y hy
            exact Finset.mem_erase.mpr ⟨fun hyx => hx₀_not (hyx ▸ hy), hsub hy⟩
          · intro S hS
            have hx : x₀ ∉ S := (Finset.mem_filter.mp hS).2.2
            have hcard : (insert x₀ S).card = S.card + 1 := Finset.card_insert_of_notMem hx
            have hle : S.card + 1 ≤ k := by
              rw [← hcard]; exact (Finset.card_le_univ _).trans (by simp)
            rw [hcard]
            have hsub_eq : k - S.card = (k - (S.card + 1)) + 1 := by omega
            rw [hsub_eq, pow_succ]; ring
        rw [hB, add_neg_cancel]
      rw [hzero, zero_mul]
  simp_rw [hcoeff]
  rw [← Finset.sum_filter]
  refine (Finset.sum_nbij (fun σ : Equiv.Perm (Fin k) => (σ : Fin k → Fin k)) ?_ ?_ ?_ ?_).symm
  · intro σ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.surjective⟩
  · intro σ₁ _ σ₂ _ h; exact Equiv.ext (congr_fun h)
  · intro g hg
    have hsurj : Function.Surjective g := (Finset.mem_filter.mp hg).2
    have hbij : Function.Bijective g := Finite.injective_iff_surjective.mpr hsurj |> fun hi => ⟨hi, hsurj⟩
    exact ⟨Equiv.ofBijective g hbij, Finset.mem_univ _, rfl⟩
  · intro σ _; rfl

lemma finsupp_prod_eq_fin_prod {α : Type*} [DecidableEq α] {k : ℕ} (m : α →₀ ℕ) (hdeg : m.degree = k) :
    ∃ f : Fin k → α,
      m.prod (fun a e => (MvPolynomial.X a : MvPolynomial α ℝ) ^ e) =
      ∏ r : Fin k, MvPolynomial.X (f r) := by
  have hcard : m.toMultiset.card = k := by rw [Finsupp.card_toMultiset]; exact hdeg
  let l : List α := m.toMultiset.toList
  have hlen : l.length = k := by rw [Multiset.length_toList, hcard]
  refine ⟨fun r => l.get (r.cast hlen.symm), ?_⟩
  have haux : ∀ (u : α →₀ ℕ),
      (u.toMultiset.map (fun a => (MvPolynomial.X a : MvPolynomial α ℝ))).prod =
      u.prod (fun a e => (MvPolynomial.X a : MvPolynomial α ℝ) ^ e) := by
    intro u
    induction u using Finsupp.induction with
    | zero => simp
    | single_add a b u ha hb ihu =>
      rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add,
        Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), ihu]
      congr 1
      rw [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.prod_nsmul,
        Multiset.map_singleton, Multiset.prod_singleton]
      exact (Finsupp.prod_single_index (h := fun a e => (MvPolynomial.X a : MvPolynomial α ℝ) ^ e) (pow_zero _)).symm
  rw [← haux]
  have h2 : (m.toMultiset.map (fun a => (MvPolynomial.X a : MvPolynomial α ℝ))).prod =
      (l.map (fun a => (MvPolynomial.X a : MvPolynomial α ℝ))).prod := by simp [l]
  rw [h2, ← Fin.prod_ofFn]
  congr 1
  refine List.ext_get (by simp [hlen]) fun i hi₁ hi₂ => ?_
  simp [List.get_ofFn]

lemma polarize_diag {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {p : MvPolynomial α ℝ} (hp : p.IsHomogeneous k) (x : α → ℝ) :
    polarize p (fun _ : Fin k => x) = MvPolynomial.eval x p := by
  have hlin : ∀ (p₁ p₂ : MvPolynomial α ℝ),
      polarize (p₁ + p₂) (fun _ : Fin k => x) =
      polarize p₁ (fun _ : Fin k => x) + polarize p₂ (fun _ : Fin k => x) := by
    intro p₁ p₂; unfold polarize
    simp_rw [map_add, mul_add, Finset.sum_add_distrib, mul_add]
  have hsmul : ∀ (c : ℝ) (p₁ : MvPolynomial α ℝ),
      polarize (MvPolynomial.C c * p₁) (fun _ : Fin k => x) =
      c * polarize p₁ (fun _ : Fin k => x) := by
    intro c p₁; unfold polarize
    simp_rw [map_mul, MvPolynomial.eval_C]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  rw [p.as_sum]
  have hsum_pol : ∀ (s : Finset (α →₀ ℕ)) (f : (α →₀ ℕ) → MvPolynomial α ℝ),
      polarize (∑ m ∈ s, f m) (fun _ : Fin k => x) =
      ∑ m ∈ s, polarize (f m) (fun _ : Fin k => x) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp [polarize]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hlin, ih]
  rw [hsum_pol, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : m.degree = k := by
    by_contra hne
    have h0 := hp.coeff_eq_zero hne
    exact (MvPolynomial.mem_support_iff.mp hm) h0
  rw [MvPolynomial.monomial_eq, hsmul, map_mul, MvPolynomial.eval_C]
  congr 1
  rcases finsupp_prod_eq_fin_prod m hdeg with ⟨f, hprod⟩
  rw [hprod, polarize_monomial]
  rw [map_prod]
  simp_rw [MvPolynomial.eval_X]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

lemma polarize_multilinear {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {p : MvPolynomial α ℝ} (hp : p.IsHomogeneous k) :
    (∀ (s : Fin k) (v : Fin k → (α → ℝ)) (x y : α → ℝ),
      polarize p (Function.update v s (x + y)) =
      polarize p (Function.update v s x) + polarize p (Function.update v s y)) ∧
    (∀ (s : Fin k) (v : Fin k → (α → ℝ)) (c : ℝ) (x : α → ℝ),
      polarize p (Function.update v s (c • x)) = c * polarize p (Function.update v s x)) := by
  have hmon : ∀ (f : Fin k → α),
      (∀ (s : Fin k) (v : Fin k → (α → ℝ)) (x y : α → ℝ),
        polarize (∏ r : Fin k, MvPolynomial.X (f r)) (Function.update v s (x + y)) =
        polarize (∏ r : Fin k, MvPolynomial.X (f r)) (Function.update v s x) +
        polarize (∏ r : Fin k, MvPolynomial.X (f r)) (Function.update v s y)) ∧
      (∀ (s : Fin k) (v : Fin k → (α → ℝ)) (c : ℝ) (x : α → ℝ),
        polarize (∏ r : Fin k, MvPolynomial.X (f r)) (Function.update v s (c • x)) =
        c * polarize (∏ r : Fin k, MvPolynomial.X (f r)) (Function.update v s x)) := by
    intro f
    constructor
    · intro s v x y
      simp_rw [polarize_monomial, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
      have h1 : ∀ w : α → ℝ,
          ∏ r : Fin k, Function.update v s w (σ r) (f r) =
          w (f (σ.symm s)) * ∏ r ∈ Finset.univ.erase (σ.symm s), v (σ r) (f r) := by
        intro w
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (σ.symm s))]
        simp only [Equiv.apply_symm_apply, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun r hr => ?_
        have hne : σ r ≠ s := fun h => (Finset.mem_erase.mp hr).1 (by rw [← h, Equiv.symm_apply_apply])
        rw [Function.update_of_ne hne]
      rw [h1 (x + y), h1 x, h1 y]; simp [add_mul]
    · intro s v c x
      simp_rw [polarize_monomial]
      have hR : ∀ (A S : ℝ), c * (A * S) = A * (c * S) := fun A S => by ring
      rw [hR]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have h1 : ∀ w : α → ℝ,
          ∏ r : Fin k, Function.update v s w (σ r) (f r) =
          w (f (σ.symm s)) * ∏ r ∈ Finset.univ.erase (σ.symm s), v (σ r) (f r) := by
        intro w
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (σ.symm s))]
        simp only [Equiv.apply_symm_apply, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun r hr => ?_
        have hne : σ r ≠ s := fun h => (Finset.mem_erase.mp hr).1 (by rw [← h, Equiv.symm_apply_apply])
        rw [Function.update_of_ne hne]
      rw [h1 (c • x), h1 x]; simp [mul_assoc]
  have hlin : ∀ (p₁ p₂ : MvPolynomial α ℝ) (v : Fin k → (α → ℝ)),
      polarize (p₁ + p₂) v = polarize p₁ v + polarize p₂ v := by
    intro p₁ p₂ v; unfold polarize; simp_rw [map_add, mul_add, Finset.sum_add_distrib, mul_add]
  have hsmul : ∀ (c : ℝ) (p₁ : MvPolynomial α ℝ) (v : Fin k → (α → ℝ)),
      polarize (MvPolynomial.C c * p₁) v = c * polarize p₁ v := by
    intro c p₁ v; unfold polarize; simp_rw [map_mul, MvPolynomial.eval_C]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => by ring
  have hsum_pol : ∀ (s : Finset (α →₀ ℕ)) (f : (α →₀ ℕ) → MvPolynomial α ℝ) (v : Fin k → (α → ℝ)),
      polarize (∑ m ∈ s, f m) v = ∑ m ∈ s, polarize (f m) v := by
    intro s f v
    induction s using Finset.cons_induction with
    | empty => simp [polarize]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hlin, ih]
  have hmon_prod : ∀ m ∈ p.support, ∃ f : Fin k → α,
      m.prod (fun a e => (MvPolynomial.X a : MvPolynomial α ℝ) ^ e) =
      ∏ r : Fin k, MvPolynomial.X (f r) := by
    intro m hm
    have hdeg : m.degree = k := by
      by_contra hne; exact (MvPolynomial.mem_support_iff.mp hm) (hp.coeff_eq_zero hne)
    exact finsupp_prod_eq_fin_prod m hdeg
  constructor
  · intro s v x y
    rw [p.as_sum, hsum_pol, hsum_pol, hsum_pol, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rcases hmon_prod m hm with ⟨f, hf⟩
    rw [MvPolynomial.monomial_eq, hf, hsmul, hsmul, hsmul, (hmon f).1, mul_add]
  · intro s v c x
    rw [p.as_sum, hsum_pol, hsum_pol, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rcases hmon_prod m hm with ⟨f, hf⟩
    rw [MvPolynomial.monomial_eq, hf, hsmul, hsmul, (hmon f).2]; ring

-- Complete contraction polynomial on T n of degree k
def split4 {k : ℕ} (s : Fin k) (r : Fin 4) : Fin (4 * k) :=
  ⟨4 * s.val + r.val, by omega⟩

noncomputable def contractionPoly (n k : ℕ) (σ : Fin (4 * k) → Fin (4 * k)) :
    MvPolynomial (Fin n × Fin n × Fin n × Fin n) ℝ :=
  ∑ I : Fin (4 * k) → Fin n,
    MvPolynomial.C (contraction n (4 * k) σ I) *
      ∏ s : Fin k, MvPolynomial.X (I (split4 s 0), I (split4 s 1), I (split4 s 2), I (split4 s 3))

lemma contractionPoly_isHomogeneous (n k : ℕ) (σ : Fin (4 * k) → Fin (4 * k)) :
    (contractionPoly n k σ).IsHomogeneous k := by
  unfold contractionPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun I _ => ?_
  have hprod : (∏ s : Fin k,
      (MvPolynomial.X (I (split4 s 0), I (split4 s 1), I (split4 s 2), I (split4 s 3)) :
        MvPolynomial (Fin n × Fin n × Fin n × Fin n) ℝ)).IsHomogeneous k := by
    have : ∀ (S : Finset (Fin k)),
        (∏ s ∈ S, (MvPolynomial.X (I (split4 s 0), I (split4 s 1), I (split4 s 2), I (split4 s 3)) :
          MvPolynomial (Fin n × Fin n × Fin n × Fin n) ℝ)).IsHomogeneous S.card := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simpa using MvPolynomial.isHomogeneous_one _ ℝ
      | cons a S ha ih =>
        rw [Finset.prod_cons, Finset.card_cons, add_comm]
        exact (MvPolynomial.isHomogeneous_X ℝ _).mul ih
    simpa using this Finset.univ
  have hmul := (MvPolynomial.isHomogeneous_C _ (contraction n (4 * k) σ I)).mul hprod
  rw [zero_add] at hmul
  exact hmul

-- Rewrite evaluation of a contraction polynomial as tInner
lemma eval_contractionPoly (n k : ℕ) (σ : Fin (4 * k) → Fin (4 * k)) (R : T n) :
    MvPolynomial.eval (coords R) (contractionPoly n k σ) =
      ∑ I : Fin (4 * k) → Fin n, contraction n (4 * k) σ I *
        ∏ s : Fin k, R (I (split4 s 0)) (I (split4 s 1)) (I (split4 s 2)) (I (split4 s 3)) := by
  unfold contractionPoly
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_mul, MvPolynomial.eval_C, map_prod]
  simp [coords]

-- Equivalence Fin (4 * k) ≃ Fin k × Fin 4
def fin4kEquiv (k : ℕ) : Fin k × Fin 4 ≃ Fin (4 * k) where
  toFun := fun ⟨s, r⟩ => split4 s r
  invFun := fun i => (⟨i.val / 4, by omega⟩, ⟨i.val % 4, by omega⟩)
  left_inv := by
    rintro ⟨s, r⟩
    ext <;> simp [split4] <;> omega
  right_inv := by
    intro i
    ext
    simp [split4]
    omega

lemma prod_act_eq {n k : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (R : T n) (I : Fin (4 * k) → Fin n) :
    ∏ s : Fin k, act g R (I (split4 s 0)) (I (split4 s 1)) (I (split4 s 2)) (I (split4 s 3)) =
    ∑ J : Fin (4 * k) → Fin n, (∏ b : Fin (4 * k), g (I b) (J b)) *
      ∏ s : Fin k, R (J (split4 s 0)) (J (split4 s 1)) (J (split4 s 2)) (J (split4 s 3)) := by
  have h1 : ∀ s : Fin k,
      act g R (I (split4 s 0)) (I (split4 s 1)) (I (split4 s 2)) (I (split4 s 3)) =
      ∑ q : Fin 4 → Fin n,
        (∏ r : Fin 4, g (I (split4 s r)) (q r)) * R (q 0) (q 1) (q 2) (q 3) := by
    intro s
    unfold act
    let e4 : (Fin n × Fin n × Fin n × Fin n) ≃ (Fin 4 → Fin n) :=
      { toFun := fun ⟨a, b, c, d⟩ r => match r with
          | 0 => a | 1 => b | 2 => c | 3 => d
        invFun := fun q => (q 0, q 1, q 2, q 3)
        left_inv := by rintro ⟨a, b, c, d⟩; rfl
        right_inv := by intro q; funext r; fin_cases r <;> rfl }
    rw [← Equiv.sum_comp e4]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    simp [e4, Fin.prod_univ_four, mul_assoc]
  simp_rw [h1]
  rw [Fintype.prod_sum]
  let eJ : (Fin k → Fin 4 → Fin n) ≃ (Fin (4 * k) → Fin n) :=
    { toFun := fun F b => F ((fin4kEquiv k).symm b).1 ((fin4kEquiv k).symm b).2
      invFun := fun J s r => J (split4 s r)
      left_inv := by
        intro F; funext s r
        have h' : (fin4kEquiv k).symm (split4 s r) = (s, r) := (fin4kEquiv k).symm_apply_apply (s, r)
        show F ((fin4kEquiv k).symm (split4 s r)).1 ((fin4kEquiv k).symm (split4 s r)).2 = F s r
        rw [h']
      right_inv := by
        intro J; funext b
        show J (split4 ((fin4kEquiv k).symm b).1 ((fin4kEquiv k).symm b).2) = J b
        exact congrArg J ((fin4kEquiv k).apply_symm_apply b) }
  have heJ : ∀ (F : Fin k → Fin 4 → Fin n) (s : Fin k) (r : Fin 4), eJ F (split4 s r) = F s r := by
    intro F s r
    have h' : (fin4kEquiv k).symm (split4 s r) = (s, r) := (fin4kEquiv k).symm_apply_apply (s, r)
    show F ((fin4kEquiv k).symm (split4 s r)).1 ((fin4kEquiv k).symm (split4 s r)).2 = F s r
    rw [h']
  have hsp : ∀ (s : Fin k) (r : Fin 4), (fin4kEquiv k) (s, r) = split4 s r := fun _ _ => rfl
  rw [← Equiv.sum_comp eJ]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  · rw [← Equiv.prod_comp (fin4kEquiv k), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun r _ => ?_
    simp only [hsp, heJ]
  · refine Finset.prod_congr rfl fun s _ => ?_
    simp only [heJ]

lemma contractionPoly_invariant {n k : ℕ} {σ : Fin (4 * k) → Fin (4 * k)} (hσ : IsPairing σ)
    {g : Matrix (Fin n) (Fin n) ℝ} (hg : g ∈ Matrix.orthogonalGroup (Fin n) ℝ) (R : T n) :
    MvPolynomial.eval (coords (act g R)) (contractionPoly n k σ) =
    MvPolynomial.eval (coords R) (contractionPoly n k σ) := by
  simp_rw [eval_contractionPoly, prod_act_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hgt : gᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact orth_transpose_mul hg
  have hinv := contraction_tAct_invariant (m := n) (d := 4 * k) hσ hgt
  refine Finset.sum_congr rfl fun J _ => ?_
  have hJ := congr_fun hinv J
  unfold tAct at hJ
  calc
    ∑ I : Fin (4 * k) → Fin n, contraction n (4 * k) σ I *
        ((∏ b : Fin (4 * k), g (I b) (J b)) *
          ∏ s : Fin k, R (J (split4 s 0)) (J (split4 s 1)) (J (split4 s 2)) (J (split4 s 3)))
      = (∑ I : Fin (4 * k) → Fin n, (∏ b : Fin (4 * k), gᵀ (J b) (I b)) * contraction n (4 * k) σ I) *
          ∏ s : Fin k, R (J (split4 s 0)) (J (split4 s 1)) (J (split4 s 2)) (J (split4 s 3)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ => by simp [Matrix.transpose_apply]; ring
    _ = contraction n (4 * k) σ J *
          ∏ s : Fin k, R (J (split4 s 0)) (J (split4 s 1)) (J (split4 s 2)) (J (split4 s 3)) := by
        rw [hJ]

noncomputable def contractionFn (n k : ℕ) (σ : Fin (4 * k) → Fin (4 * k)) : Curv n → ℝ :=
  fun R => MvPolynomial.eval (coords R.1) (contractionPoly n k σ)

lemma contractionFn_mem_InvSet {n k : ℕ} {σ : Fin (4 * k) → Fin (4 * k)} (hσ : IsPairing σ) :
    contractionFn n k σ ∈ InvSet n k :=
  ⟨contractionPoly n k σ, contractionPoly_isHomogeneous n k σ, fun _ => rfl,
    fun g hg R => contractionPoly_invariant hσ hg R.1⟩

lemma polarize_expand {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {p : MvPolynomial α ℝ} (hp : p.IsHomogeneous k) (v : Fin k → (α → ℝ)) :
    polarize p v = ∑ h : Fin k → α, (∏ s : Fin k, v s (h s)) *
      polarize p (fun s : Fin k => fun b : α => if b = h s then (1 : ℝ) else 0) := by
  let M : MultilinearMap ℝ (fun _ : Fin k => (α → ℝ)) ℝ :=
    { toFun := fun w => polarize p w
      map_update_add' := by
        intro inst m i x y
        have hinst : inst = instDecidableEqFin k := Subsingleton.elim _ _
        subst hinst
        exact (polarize_multilinear hp).1 i m x y
      map_update_smul' := by
        intro inst m i c x
        have hinst : inst = instDecidableEqFin k := Subsingleton.elim _ _
        subst hinst
        exact (polarize_multilinear hp).2 i m c x }
  have hv : ∀ s : Fin k, v s = ∑ a : α, v s a • (fun b : α => if b = a then (1 : ℝ) else 0) := by
    intro s; funext b
    simp [Finset.sum_apply]
  have h1 : polarize p v =
      M (fun s : Fin k => ∑ a : α, v s a • (fun b : α => if b = a then (1 : ℝ) else 0)) := by
    show polarize p v = polarize p _
    congr 1
    funext s
    exact hv s
  rw [h1, MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  exact M.map_smul_univ (fun s => v s (h s)) (fun s => fun b : α => if b = h s then (1 : ℝ) else 0)

def e4 (n : ℕ) : (Fin n × Fin n × Fin n × Fin n) ≃ (Fin 4 → Fin n) where
  toFun := fun x => ![x.1, x.2.1, x.2.2.1, x.2.2.2]
  invFun := fun q => (q 0, q 1, q 2, q 3)
  left_inv := fun _ => rfl
  right_inv := fun q => by funext r; fin_cases r <;> rfl

def eI (n k : ℕ) : (Fin k → Fin n × Fin n × Fin n × Fin n) ≃ (Fin (4 * k) → Fin n) where
  toFun := fun h b => e4 n (h ((fin4kEquiv k).symm b).1) ((fin4kEquiv k).symm b).2
  invFun := fun I s => (I (split4 s 0), I (split4 s 1), I (split4 s 2), I (split4 s 3))
  left_inv := by
    intro h; funext s
    have h' : ∀ r : Fin 4, (fin4kEquiv k).symm (split4 s r) = (s, r) := fun r =>
      (fin4kEquiv k).symm_apply_apply (s, r)
    show (e4 n (h ((fin4kEquiv k).symm (split4 s 0)).1) ((fin4kEquiv k).symm (split4 s 0)).2,
      e4 n (h ((fin4kEquiv k).symm (split4 s 1)).1) ((fin4kEquiv k).symm (split4 s 1)).2,
      e4 n (h ((fin4kEquiv k).symm (split4 s 2)).1) ((fin4kEquiv k).symm (split4 s 2)).2,
      e4 n (h ((fin4kEquiv k).symm (split4 s 3)).1) ((fin4kEquiv k).symm (split4 s 3)).2) = h s
    rw [h' 0, h' 1, h' 2, h' 3]
    rfl
  right_inv := by
    intro I; funext b
    have hb : split4 ((fin4kEquiv k).symm b).1 ((fin4kEquiv k).symm b).2 = b :=
      (fin4kEquiv k).apply_symm_apply b
    show e4 n (I (split4 ((fin4kEquiv k).symm b).1 0), I (split4 ((fin4kEquiv k).symm b).1 1),
      I (split4 ((fin4kEquiv k).symm b).1 2), I (split4 ((fin4kEquiv k).symm b).1 3))
      ((fin4kEquiv k).symm b).2 = I b
    generalize (fin4kEquiv k).symm b = p at hb ⊢
    rcases p with ⟨s, r⟩
    rw [← hb]
    fin_cases r <;> rfl

-- Every f ∈ InvSet n k is in the span of {contractionFn n k σ | IsPairing σ}
lemma mem_span_contractionFn_of_mem_InvSet {n k : ℕ} {f : Curv n → ℝ} (hf : f ∈ InvSet n k) :
    f ∈ Submodule.span ℝ {h | ∃ σ : Fin (4 * k) → Fin (4 * k), IsPairing σ ∧ h = contractionFn n k σ} := by
  rcases hf with ⟨p, hp_hom, hp_eq, hp_inv⟩
  -- Compose p with projCurvPoly to get an O(n)-invariant homogeneous degree-k polynomial on ALL T n
  let q : MvPolynomial (Fin n × Fin n × Fin n × Fin n) ℝ :=
    MvPolynomial.aeval projCurvPoly p
  have hq_eval : ∀ R : T n, MvPolynomial.eval (coords R) q = MvPolynomial.eval (coords (projCurv R)) p :=
    fun R => eval_aeval_projCurvPoly p R
  have hq_hom : q.IsHomogeneous k := aeval_projCurvPoly_isHomogeneous hp_hom
  have hq_inv : ∀ g ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ R : T n,
      MvPolynomial.eval (coords (act g R)) q = MvPolynomial.eval (coords R) q := by
    intro g hg R
    rw [hq_eval, hq_eval, projCurv_act]
    exact hp_inv g hg ⟨projCurv R, projCurv_isCurv R⟩
  -- Define the tensor T ∈ Tensor n (4 * k) from polarize q on basis 4-tensors
  let E : (Fin n × Fin n × Fin n × Fin n) → (Fin n × Fin n × Fin n × Fin n → ℝ) :=
    fun q₀ q₁ => if q₁ = q₀ then 1 else 0
  let Tval : Tensor n (4 * k) := fun I =>
    polarize q (fun s : Fin k => E (I (split4 s 0), I (split4 s 1), I (split4 s 2), I (split4 s 3)))
  have hpol_expand : ∀ (v : Fin k → (Fin n × Fin n × Fin n × Fin n → ℝ)),
      polarize q v = ∑ I : Fin (4 * k) → Fin n, Tval I *
        ∏ s : Fin k, v s (I (split4 s 0), I (split4 s 1), I (split4 s 2), I (split4 s 3)) := by
    intro v
    rw [polarize_expand hq_hom v]
    rw [← Equiv.sum_comp (eI n k) (fun I : Fin (4 * k) → Fin n => Tval I *
        ∏ s : Fin k, v s (I (split4 s 0), I (split4 s 1), I (split4 s 2), I (split4 s 3)))]
    refine Finset.sum_congr rfl fun h _ => ?_
    have hblk : ∀ s : Fin k, (eI n k h (split4 s 0), eI n k h (split4 s 1), eI n k h (split4 s 2),
        eI n k h (split4 s 3)) = h s := fun s => congr_fun ((eI n k).left_inv h) s
    show _ = polarize q (fun s : Fin k => E (eI n k h (split4 s 0), eI n k h (split4 s 1),
      eI n k h (split4 s 2), eI n k h (split4 s 3))) * _
    simp only [hblk]
    rw [mul_comm]
  -- Show Tval is O(n)-invariant
  have hTval_inv : ∀ g ∈ Matrix.orthogonalGroup (Fin n) ℝ, tAct g Tval = Tval := by
    intro g hg
    funext I
    have hgt : gᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
      exact orth_transpose_mul hg
    -- Notice: coords (act gᵀ R₀) for basis tensor R₀ = E(a,b,c,d)
    let R_of : (Fin n × Fin n × Fin n × Fin n) → T n := fun q₀ i j k l => E q₀ (i, j, k, l)
    have hact_E : ∀ q₀ : Fin n × Fin n × Fin n × Fin n,
        coords (act gᵀ (R_of q₀)) =
        fun q₁ => g q₀.1 q₁.1 * g q₀.2.1 q₁.2.1 * g q₀.2.2.1 q₁.2.2.1 * g q₀.2.2.2 q₁.2.2.2 := by
      intro ⟨a₀, b₀, c₀, d₀⟩
      funext ⟨i, j, k, l⟩
      simp only [coords, act, R_of, E, Matrix.transpose_apply]
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.sum_eq_single b₀]
        · rw [Finset.sum_eq_single c₀]
          · rw [Finset.sum_eq_single d₀]
            · simp
            · intro d _ hd; simp [hd]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro c _ hc; refine Finset.sum_eq_zero fun d _ => by simp [hc]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hb; refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
          Finset.sum_eq_zero fun d _ => by simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpol_inv :
        polarize q (fun s : Fin k => coords (act gᵀ (R_of (I (split4 s 0), I (split4 s 1), I (split4 s 2), I (split4 s 3))))) =
        polarize q (fun s : Fin k => E (I (split4 s 0), I (split4 s 1), I (split4 s 2), I (split4 s 3))) := by
      unfold polarize
      congr 1
      refine Finset.sum_congr rfl fun S _ => ?_
      congr 1
      have hsum_act : (fun a => ∑ s ∈ S, coords (act gᵀ (R_of (I (split4 s 0), I (split4 s 1), I (split4 s 2), I (split4 s 3)))) a) =
          coords (act gᵀ (∑ s ∈ S, R_of (I (split4 s 0), I (split4 s 1), I (split4 s 2), I (split4 s 3)))) := by
        have hact_sum : ∀ (U : Finset (Fin k)) (F : Fin k → T n),
            act gᵀ (∑ s ∈ U, F s) = ∑ s ∈ U, act gᵀ (F s) := by
          intro U F
          induction U using Finset.cons_induction with
          | empty => funext i j k l; simp [act]
          | cons a U ha ih => rw [Finset.sum_cons, Finset.sum_cons, (act_linear gᵀ).1, ih]
        rw [hact_sum]
        funext ⟨i, j, k, l⟩
        simp [coords]
      rw [hsum_act, hq_inv gᵀ hgt]
      congr 2
      funext ⟨i, j, k, l⟩
      simp [coords, R_of]
    change tAct g Tval I = polarize q (fun s : Fin k => E (I (split4 s 0), I (split4 s 1), I (split4 s 2), I (split4 s 3)))
    rw [← hpol_inv, hpol_expand]
    unfold tAct
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [mul_comm]
    congr 1
    simp_rw [hact_E]
    rw [← Equiv.prod_comp (fin4kEquiv k), Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun s _ => ?_
    simp [fin4kEquiv, Fin.prod_univ_four, mul_assoc]
  -- Apply Weyl's FFT to Tval!
  have hTval_mem : Tval ∈ ContractionSpan n (4 * k) := weyl_fft n (4 * k) Tval hTval_inv
  -- Transfer the linear combination from Tensor n (4 * k) to Curv n → ℝ
  let evalT : Tensor n (4 * k) →ₗ[ℝ] (Curv n → ℝ) :=
    { toFun := fun U R => ∑ I : Fin (4 * k) → Fin n, U I *
        ∏ s : Fin k, R.1 (I (split4 s 0)) (I (split4 s 1)) (I (split4 s 2)) (I (split4 s 3))
      map_add' := fun U₁ U₂ => by
        funext R; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c U => by
        funext R; simp [Finset.mul_sum, mul_assoc] }
  have hf_eq : f = evalT Tval := by
    funext R
    rw [hp_eq R, ← projCurv_eq_self R.2, ← hq_eval R.1, ← polarize_diag hq_hom (coords R.1),
      hpol_expand]
    first | rfl | simp [evalT, coords]
  rw [hf_eq]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hTval_mem
  · rintro _ ⟨σ, hσ, rfl⟩
    refine Submodule.subset_span ⟨σ, hσ, ?_⟩
    funext R
    show _ = MvPolynomial.eval (coords R.1) (contractionPoly n k σ)
    rw [eval_contractionPoly]
    rfl
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

-- InvSet n k is already a subspace, so Submodule.span ℝ (InvSet n k) has carrier = InvSet n k
lemma InvSet_zero (n k : ℕ) : (0 : Curv n → ℝ) ∈ InvSet n k :=
  ⟨0, MvPolynomial.isHomogeneous_zero _ ℝ k, fun _ => by simp, fun _ _ _ => by simp⟩

lemma InvSet_add {n k : ℕ} {f₁ f₂ : Curv n → ℝ} (h₁ : f₁ ∈ InvSet n k) (h₂ : f₂ ∈ InvSet n k) :
    f₁ + f₂ ∈ InvSet n k := by
  rcases h₁ with ⟨p₁, hp₁, he₁, hi₁⟩
  rcases h₂ with ⟨p₂, hp₂, he₂, hi₂⟩
  exact ⟨p₁ + p₂, hp₁.add hp₂, fun R => by simp [he₁ R, he₂ R],
    fun g hg R => by simp [hi₁ g hg R, hi₂ g hg R]⟩

lemma InvSet_smul {n k : ℕ} (c : ℝ) {f : Curv n → ℝ} (hf : f ∈ InvSet n k) :
    c • f ∈ InvSet n k := by
  rcases hf with ⟨p, hp, he, hi⟩
  refine ⟨MvPolynomial.C c * p, ?_, fun R => by simp [he R],
    fun g hg R => by simp [hi g hg R]⟩
  simpa using (MvPolynomial.isHomogeneous_C _ c).mul hp

lemma mem_span_InvSet_iff {n k : ℕ} {f : Curv n → ℝ} :
    f ∈ Submodule.span ℝ (InvSet n k) ↔ f ∈ InvSet n k := by
  constructor
  · intro h
    refine Submodule.span_induction (fun _ hx => hx) (InvSet_zero n k)
      (fun _ _ _ _ => InvSet_add) (fun (c : ℝ) _ _ => InvSet_smul c) h
  · intro h; exact Submodule.subset_span h

lemma span_InvSet_eq_span_contractionFn (n k : ℕ) :
    Submodule.span ℝ (InvSet n k) =
    Submodule.span ℝ {h | ∃ σ : Fin (4 * k) → Fin (4 * k), IsPairing σ ∧ h = contractionFn n k σ} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro f hf
    exact mem_span_contractionFn_of_mem_InvSet hf
  · rw [Submodule.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    exact Submodule.subset_span (contractionFn_mem_InvSet hσ)

instance instFiniteDimensionalInv (n k : ℕ) :
    FiniteDimensional ℝ (Submodule.span ℝ (InvSet n k)) := by
  rw [span_InvSet_eq_span_contractionFn]
  have hfin : Set.Finite {h : Curv n → ℝ | ∃ σ : Fin (4 * k) → Fin (4 * k),
      IsPairing σ ∧ h = contractionFn n k σ} := by
    refine (Set.finite_univ.image (contractionFn n k)).subset ?_
    rintro _ ⟨σ, _, rfl⟩
    exact ⟨σ, Set.mem_univ _, rfl⟩
  exact FiniteDimensional.span_of_finite ℝ hfin

-- Extension of a curvature tensor from ℝ^m to ℝ^n (for m ≤ n) by 0
def extCurv {m n : ℕ} (hmn : m ≤ n) (R : T m) : T n :=
  fun i j k l =>
    if h : i.val < m ∧ j.val < m ∧ k.val < m ∧ l.val < m then
      R ⟨i.val, h.1⟩ ⟨j.val, h.2.1⟩ ⟨k.val, h.2.2.1⟩ ⟨l.val, h.2.2.2⟩
    else 0

lemma extCurv_isCurv {m n : ℕ} (hmn : m ≤ n) {R : T m} (hR : IsCurv R) :
    IsCurv (extCurv hmn R) := by
  rcases hR with ⟨h1, h2, h3, h4⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j k l; unfold extCurv
    by_cases h : i.val < m ∧ j.val < m ∧ k.val < m ∧ l.val < m
    · rw [dif_pos h, dif_pos ⟨h.2.1, h.1, h.2.2.1, h.2.2.2⟩]; exact h1 _ _ _ _
    · rw [dif_neg h, dif_neg (fun h' => h ⟨h'.2.1, h'.1, h'.2.2.1, h'.2.2.2⟩), neg_zero]
  · intro i j k l; unfold extCurv
    by_cases h : i.val < m ∧ j.val < m ∧ k.val < m ∧ l.val < m
    · rw [dif_pos h, dif_pos ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩]; exact h2 _ _ _ _
    · rw [dif_neg h, dif_neg (fun h' => h ⟨h'.1, h'.2.1, h'.2.2.2, h'.2.2.1⟩), neg_zero]
  · intro i j k l; unfold extCurv
    by_cases h : i.val < m ∧ j.val < m ∧ k.val < m ∧ l.val < m
    · rw [dif_pos h, dif_pos ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩]; exact h3 _ _ _ _
    · rw [dif_neg h, dif_neg (fun h' => h ⟨h'.2.2.1, h'.2.2.2, h'.1, h'.2.1⟩)]
  · intro i j k l; unfold extCurv
    by_cases h : i.val < m ∧ j.val < m ∧ k.val < m ∧ l.val < m
    · rw [dif_pos h, dif_pos ⟨h.1, h.2.2.1, h.2.2.2, h.2.1⟩, dif_pos ⟨h.1, h.2.2.2, h.2.1, h.2.2.1⟩]
      exact h4 _ _ _ _
    · rw [dif_neg h, dif_neg (fun h' => h ⟨h'.1, h'.2.2.2, h'.2.1, h'.2.2.1⟩),
        dif_neg (fun h' => h ⟨h'.1, h'.2.2.1, h'.2.2.2, h'.2.1⟩)]
      simp

def extCurvSub {m n : ℕ} (hmn : m ≤ n) (R : Curv m) : Curv n :=
  ⟨extCurv hmn R.1, extCurv_isCurv hmn R.2⟩

lemma contractionFn_extCurv {m n k : ℕ} (hmn : m ≤ n) (σ : Fin (4 * k) → Fin (4 * k)) (R : Curv m) :
    contractionFn n k σ (extCurvSub hmn R) = contractionFn m k σ R := by
  unfold contractionFn
  rw [eval_contractionPoly, eval_contractionPoly]
  let lift : (Fin (4 * k) → Fin m) → (Fin (4 * k) → Fin n) := fun I b => Fin.castLE hmn (I b)
  let good : Finset (Fin (4 * k) → Fin n) := Finset.univ.filter (fun I => ∀ b, (I b).val < m)
  have hfilt :
      ∑ I : Fin (4 * k) → Fin n, contraction n (4 * k) σ I *
        ∏ s : Fin k, (extCurvSub hmn R).1 (I (split4 s 0)) (I (split4 s 1))
          (I (split4 s 2)) (I (split4 s 3)) =
      ∑ I ∈ good, contraction n (4 * k) σ I *
        ∏ s : Fin k, (extCurvSub hmn R).1 (I (split4 s 0)) (I (split4 s 1))
          (I (split4 s 2)) (I (split4 s 3)) := by
    refine (Finset.sum_subset (Finset.subset_univ good) ?_).symm
    intro I _ hnot
    have ⟨b, hb⟩ : ∃ b, m ≤ (I b).val := by
      by_contra h; push_neg at h
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    let sr := (fin4kEquiv k).symm b
    have hbe : split4 sr.1 sr.2 = b := (fin4kEquiv k).apply_symm_apply b
    have hprod0 : ∏ s : Fin k, extCurv hmn R.1 (I (split4 s 0)) (I (split4 s 1))
        (I (split4 s 2)) (I (split4 s 3)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ sr.1) ?_
      unfold extCurv
      rw [dif_neg]
      intro ⟨h0, h1, h2, h3⟩
      rcases sr with ⟨s, r⟩
      dsimp only at h0 h1 h2 h3 hbe
      fin_cases r <;>
        simp only [Fin.zero_eta, Fin.mk_one, show (⟨2, by decide⟩ : Fin 4) = 2 from rfl,
          show (⟨3, by decide⟩ : Fin 4) = 3 from rfl] at hbe <;>
        rw [← hbe] at hb <;> omega
    simp [extCurvSub, hprod0]
  rw [hfilt]
  refine (Finset.sum_nbij lift ?_ ?_ ?_ ?_).symm
  · intro I _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun b => (I b).isLt⟩
  · intro I₁ _ I₂ _ h
    funext b
    have := congr_fun h b
    exact Fin.ext (by simpa [lift] using congrArg Fin.val this)
  · intro I hI
    have hI' : ∀ b, (I b).val < m := (Finset.mem_filter.mp hI).2
    exact ⟨fun b => ⟨(I b).val, hI' b⟩, Finset.mem_univ _, funext fun b => Fin.ext rfl⟩
  · intro I _
    congr 1
    · unfold contraction
      have hiff : (∀ i, I (σ i) = I i) ↔ (∀ i, lift I (σ i) = lift I i) := by
        constructor
        · intro h i; simp [lift, h i]
        · intro h i; exact Fin.ext (by simpa [lift] using congrArg Fin.val (h i))
      simp [hiff]
    · refine Finset.prod_congr rfl fun s _ => ?_
      simp [extCurvSub, extCurv, lift, Fin.isLt]

-- Restriction linear map Inv(n, k) →ₗ[ℝ] Inv(m, k)
def resMap {m n k : ℕ} (hmn : m ≤ n) :
    Submodule.span ℝ (InvSet n k) →ₗ[ℝ] Submodule.span ℝ (InvSet m k) where
  toFun f := ⟨fun R => f.1 (extCurvSub hmn R), by
    have hf : f.1 ∈ Submodule.span ℝ
        {h | ∃ σ : Fin (4 * k) → Fin (4 * k), IsPairing σ ∧ h = contractionFn n k σ} := by
      rw [← span_InvSet_eq_span_contractionFn]; exact f.2
    rw [span_InvSet_eq_span_contractionFn]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨σ, hσ, rfl⟩
      refine Submodule.subset_span ⟨σ, hσ, ?_⟩
      funext R; exact contractionFn_extCurv hmn σ R
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; exact Submodule.smul_mem _ c hx⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma resMap_surjective {m n k : ℕ} (hmn : m ≤ n) :
    Function.Surjective (resMap (k := k) hmn) := by
  intro ⟨g, hg⟩
  have hmem : g ∈ Submodule.span ℝ
      {h | ∃ σ : Fin (4 * k) → Fin (4 * k), IsPairing σ ∧ h = contractionFn m k σ} := by
    rwa [← span_InvSet_eq_span_contractionFn]
  have hgen : ∃ f : Submodule.span ℝ (InvSet n k), (resMap (k := k) hmn f).1 = g := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · rintro _ ⟨σ, hσ, rfl⟩
      refine ⟨⟨contractionFn n k σ, Submodule.subset_span (contractionFn_mem_InvSet hσ)⟩, ?_⟩
      funext R; exact contractionFn_extCurv hmn σ R
    · exact ⟨0, rfl⟩
    · intro x y _ _ ⟨fx, hfx⟩ ⟨fy, hfy⟩
      refine ⟨fx + fy, ?_⟩
      change (resMap hmn fx).1 + (resMap hmn fy).1 = x + y
      rw [hfx, hfy]
    · intro (c : ℝ) x _ ⟨fx, hfx⟩
      refine ⟨c • fx, ?_⟩
      change c • (resMap hmn fx).1 = c • x
      rw [hfx]
  rcases hgen with ⟨f, hf⟩
  exact ⟨f, Subtype.ext hf⟩

/-! Section 3: Rank-2 curvature tensors span K(ℝⁿ) and injectivity of resMap for n ≥ 2k -/

def Ruv {n : ℕ} (u v : Fin n → ℝ) : T n :=
  fun i j k l => (u i * v j - u j * v i) * (u k * v l - u l * v k)

lemma Ruv_isCurv {n : ℕ} (u v : Fin n → ℝ) : IsCurv (Ruv u v) :=
  ⟨fun _ _ _ _ => by simp [Ruv]; ring,
   fun _ _ _ _ => by simp [Ruv]; ring,
   fun _ _ _ _ => by simp [Ruv]; ring,
   fun _ _ _ _ => by simp [Ruv]; ring⟩

def RuvSub {n : ℕ} (u v : Fin n → ℝ) : Curv n := ⟨Ruv u v, Ruv_isCurv u v⟩

lemma act_Ruv {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    act g (Ruv u v) = Ruv (g.mulVec u) (g.mulVec v) := by
  funext i j k l
  unfold act Ruv
  simp only [Matrix.mulVec, dotProduct]
  have hfactor : ∀ (p q : Fin n),
      (∑ a : Fin n, g p a * u a) * (∑ b : Fin n, g q b * v b) -
      (∑ a : Fin n, g q a * u a) * (∑ b : Fin n, g p b * v b) =
      ∑ a : Fin n, ∑ b : Fin n, g p a * g q b * (u a * v b - u b * v a) := by
    intro p q
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum]
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hfactor i j, hfactor k l]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => by ring

-- Helper: every R ∈ CurvSub n is in the span of {Ruv u v}
lemma mem_span_Ruv {n : ℕ} (R : T n) (hR : IsCurv R) :
    R ∈ Submodule.span ℝ {S : T n | ∃ u v : Fin n → ℝ, S = Ruv u v} := by
  let S : Submodule ℝ (T n) := Submodule.span ℝ {X : T n | ∃ u v : Fin n → ℝ, X = Ruv u v}
  -- Use EuclideanSpace orthogonal projection on (Fin n × Fin n × Fin n × Fin n → ℝ)
  let e : T n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n × Fin n × Fin n × Fin n) :=
    { toFun := fun A => WithLp.toLp 2 (coords A)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun f i j k l => f (i, j, k, l)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let S' : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin n × Fin n × Fin n)) := S.map e.toLinearMap
  haveI : S'.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S'
  let p := S'.starProjection (e R)
  have hp : p ∈ S' := by
    dsimp only [p]; rw [Submodule.starProjection_apply]; exact (S'.orthogonalProjection (e R)).2
  rcases Submodule.mem_map.mp hp with ⟨R₀, hR₀S, hR₀eq⟩
  have hR₀curv : IsCurv R₀ := by
    refine Submodule.span_induction ?_ (CurvSub n).zero_mem
      (fun _ _ _ _ => (CurvSub n).add_mem) (fun (c : ℝ) _ _ => (CurvSub n).smul_mem c) hR₀S
    rintro _ ⟨u, v, rfl⟩; exact Ruv_isCurv u v
  let A : T n := R - R₀
  have hAcurv : IsCurv A := (CurvSub n).sub_mem hR hR₀curv
  have hAorth : ∀ u v : Fin n → ℝ,
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        A i j k l * Ruv u v i j k l = 0 := by
    intro u v
    have hmem : e (Ruv u v) ∈ S' :=
      Submodule.mem_map.mpr ⟨Ruv u v, Submodule.subset_span ⟨u, v, rfl⟩, rfl⟩
    have horth : inner ℝ (e (Ruv u v)) (e R - p) = 0 :=
      Submodule.inner_right_of_mem_orthogonal hmem (S'.sub_starProjection_mem_orthogonal (e R))
    have hsub : e R - p = e A := by
      rw [← hR₀eq]; exact (map_sub e R R₀).symm
    rw [hsub, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
    change ∑ q : Fin n × Fin n × Fin n × Fin n, coords A q * coords (Ruv u v) q = 0 at horth
    simp_rw [Fintype.sum_prod_type] at horth
    exact horth
  -- Define multilinear evaluation evalA u v x w = ∑ i j k l, A i j k l * u i * v j * x k * w l
  let evalA : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
    fun u v x w => ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      A i j k l * u i * v j * x k * w l
  rcases hAcurv with ⟨hA1, hA2, hA3, hA4⟩
  have hA_symm1 : ∀ u v x w, evalA u v x w = -evalA v u x w := by
    intro u v x w; simp only [evalA]
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hA1 i j k l]; ring
  have hA_symm2 : ∀ u v x w, evalA u v x w = -evalA u v w x := by
    intro u v x w; simp only [evalA]
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by rw [hA2 i j k l]; ring
  have hA_symm3 : ∀ u v x w, evalA u v x w = evalA x w u v := by
    intro u v x w; simp only [evalA]
    trans (∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin n,
      A i j k l * u i * v j * x k * w l)
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by rw [hA3 i j k l]; ring
  have hA_bianchi : ∀ u v x w, evalA u v x w + evalA u x w v + evalA u w v x = 0 := by
    intro u v x w; simp only [evalA]
    have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        A i j k l * u i * x j * w k * v l) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        A i k l j * u i * v j * x k * w l := by
      refine Finset.sum_congr rfl fun i _ => ?_
      trans (∑ k : Fin n, ∑ l : Fin n, ∑ j : Fin n, A i k l j * u i * x k * w l * v j)
      · rfl
      · rw [Finset.sum_comm]
        trans (∑ l : Fin n, ∑ j : Fin n, ∑ k : Fin n, A i k l j * u i * x k * w l * v j)
        · refine Finset.sum_congr rfl fun l _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have h2 : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        A i j k l * u i * w j * v k * x l) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        A i l j k * u i * v j * x k * w l := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [h1, h2]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    linear_combination (u i * v j * x k * w l) * hA4 i j k l
  have hA_uvuv : ∀ u v, evalA u v u v = 0 := by
    intro u v
    have h0 := hAorth u v
    have h4eq : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        A i j k l * Ruv u v i j k l = 4 * evalA u v u v := by
      have hsplit : ∀ i j k l, A i j k l * Ruv u v i j k l =
          A i j k l * u i * v j * u k * v l -
          A i j k l * v i * u j * u k * v l -
          A i j k l * u i * v j * v k * u l +
          A i j k l * v i * u j * v k * u l := fun i j k l => by simp [Ruv]; ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      change evalA u v u v - evalA v u u v - evalA u v v u + evalA v u v u = 4 * evalA u v u v
      have e1 := hA_symm1 u v u v
      have e2 := hA_symm2 u v u v
      have e3 : evalA v u v u = evalA u v u v := by rw [hA_symm1 v u v u, hA_symm2 u v v u]; ring
      linarith
    linarith
  have hA_uvuw : ∀ u v w, evalA u v u w = 0 := by
    intro u v w
    have h1 := hA_uvuv u (v + w)
    have h2 := hA_uvuv u v
    have h3 := hA_uvuv u w
    have hexp : evalA u (v + w) u (v + w) =
        evalA u v u v + evalA u v u w + evalA u w u v + evalA u w u w := by
      simp only [evalA, Pi.add_apply]
      have : ∀ i j k l, A i j k l * u i * (v j + w j) * u k * (v l + w l) =
          A i j k l * u i * v j * u k * v l + A i j k l * u i * v j * u k * w l +
          A i j k l * u i * w j * u k * v l + A i j k l * u i * w j * u k * w l := fun _ _ _ _ => by ring
      simp_rw [this, Finset.sum_add_distrib]
    have hsym := hA_symm3 u v u w
    linarith
  have hA_skew : ∀ u v x w, evalA u v x w = -evalA x v u w := by
    intro u v x w
    have h1 := hA_uvuw (u + x) v w
    have h2 := hA_uvuw u v w
    have h3 := hA_uvuw x v w
    have hexp : evalA (u + x) v (u + x) w =
        evalA u v u w + evalA u v x w + evalA x v u w + evalA x v x w := by
      simp only [evalA, Pi.add_apply]
      have : ∀ i j k l, A i j k l * (u i + x i) * v j * (u k + x k) * w l =
          A i j k l * u i * v j * u k * w l + A i j k l * u i * v j * x k * w l +
          A i j k l * x i * v j * u k * w l + A i j k l * x i * v j * x k * w l := fun _ _ _ _ => by ring
      simp_rw [this, Finset.sum_add_distrib]
    linarith
  have hA_all : ∀ u v x w, evalA u v x w = 0 := by
    intro u v x w
    have hb := hA_bianchi u v x w
    have e1 : evalA u x w v = evalA u v x w := by
      rw [hA_skew u x w v, hA_symm1 w x u v, hA_symm3 x w u v]; ring
    have e2 : evalA u w v x = evalA u v x w := by
      rw [hA_skew u w v x, hA_symm2 v w u x, hA_symm3 v w x u, hA_symm1 x u v w,
        hA_symm2 u x v w]
      linarith [e1]
    linarith
  have hA_zero : A = 0 := by
    funext i j k l
    let δ : Fin n → (Fin n → ℝ) := fun a b => if b = a then 1 else 0
    have h0 := hA_all (δ i) (δ j) (δ k) (δ l)
    have hev : evalA (δ i) (δ j) (δ k) (δ l) = A i j k l := by
      simp only [evalA, δ]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single k]
          · rw [Finset.sum_eq_single l]
            · simp
            · intro d _ hd; simp [hd]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro c _ hc; refine Finset.sum_eq_zero fun d _ => by simp [hc]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b _ hb; refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
          Finset.sum_eq_zero fun d _ => by simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    change A i j k l = 0
    linarith
  have hReq : R = R₀ := sub_eq_zero.mp hA_zero
  rwa [hReq]

-- Given a subspace W of ℝ^n of dim ≤ m ≤ n, there exists g ∈ O(n) sending W into first m coords
lemma exists_orth_map_into_first {m n : ℕ} (hmn : m ≤ n)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hW : Module.finrank ℝ W ≤ m) :
    ∃ g ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      ∀ x ∈ W, ∀ i : Fin n, m ≤ i.val → (g.mulVec x) i = 0 := by
  let d := Module.finrank ℝ W
  have hdn : d ≤ n := hW.trans hmn
  let bW : OrthonormalBasis (Fin d) ℝ W := stdOrthonormalBasis ℝ W
  let s : Set (Fin n) := {i : Fin n | i.val < d}
  let v : Fin n → EuclideanSpace ℝ (Fin n) := fun i =>
    if h : i.val < d then (bW ⟨i.val, h⟩ : EuclideanSpace ℝ (Fin n)) else 0
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i.val < d := hi
    have hj' : j.val < d := hj
    simp only [Set.domRestrict_apply, v, dif_pos hi', dif_pos hj']
    have hinner := (orthonormal_iff_ite.mp bW.orthonormal) ⟨i.val, hi'⟩ ⟨j.val, hj'⟩
    have heq : (⟨i.val, hi'⟩ : Fin d) = ⟨j.val, hj'⟩ ↔ (⟨i, hi⟩ : s) = ⟨j, hj⟩ := by
      constructor
      · intro h; exact Subtype.ext (Fin.ext (congrArg (fun x : Fin d => x.val) h))
      · intro h; exact Fin.ext (congrArg (fun x => x.1.val) h)
    simpa [heq] using hinner
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
    simp [finrank_euclideanSpace]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq hcard
  let g : Matrix (Fin n) (Fin n) ℝ := fun i j => b i j
  have hg : g ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner := (orthonormal_iff_ite.mp b.orthonormal) i k
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinner
    change ∑ x : Fin n, (b i).ofLp x * (b k).ofLp x = if i = k then 1 else 0
    simpa [mul_comm] using hinner
  refine ⟨g, hg, fun x hxW i him => ?_⟩
  have hid : d ≤ i.val := hW.trans him
  have hinner0 : inner ℝ (b i) x = 0 := by
    have hx_span : x = ∑ r : Fin d, inner ℝ (bW r : EuclideanSpace ℝ (Fin n)) x • (bW r : EuclideanSpace ℝ (Fin n)) := by
      have := bW.sum_repr' ⟨x, hxW⟩
      have hval := congrArg Subtype.val this
      simpa [Submodule.coe_sum] using hval.symm
    rw [hx_span, inner_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [inner_smul_right]
    have hbr : (bW r : EuclideanSpace ℝ (Fin n)) = b ⟨r.val, by omega⟩ := by
      have hmem : (⟨r.val, by omega⟩ : Fin n) ∈ s := r.isLt
      have := hb ⟨r.val, by omega⟩ hmem
      simpa [v, r.isLt] using this.symm
    rw [hbr]
    have hne : i ≠ ⟨r.val, by omega⟩ := fun h => by
      have hr := r.isLt
      have := congrArg Fin.val h; dsimp at this; omega
    rw [(orthonormal_iff_ite.mp b.orthonormal) i ⟨r.val, by omega⟩, if_neg hne, mul_zero]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hinner0
  simpa [g, Matrix.mulVec, dotProduct, mul_comm] using hinner0

-- Injectivity of resMap for 2 * k ≤ n
lemma resMap_injective {n k : ℕ} (hnk : 2 * k ≤ n) :
    Function.Injective (resMap (m := 2 * k) (n := n) (k := k) hnk) := by
  rw [injective_iff_map_eq_zero]
  intro ⟨f, hf⟩ hres
  have hf_van : ∀ R : Curv (2 * k), f (extCurvSub hnk R) = 0 := fun R =>
    congr_fun (congrArg Subtype.val hres) R
  rcases mem_span_InvSet_iff.mp hf with ⟨p, hp_hom, hp_eq, hp_inv⟩
  -- Compose with projCurvPoly so polarize works on all of T n
  let q : MvPolynomial (Fin n × Fin n × Fin n × Fin n) ℝ := MvPolynomial.aeval projCurvPoly p
  have hq_eval : ∀ R : T n, MvPolynomial.eval (coords R) q = MvPolynomial.eval (coords (projCurv R)) p :=
    eval_aeval_projCurvPoly p
  have hq_hom : q.IsHomogeneous k := aeval_projCurvPoly_isHomogeneous hp_hom
  have hq_inv : ∀ g ∈ Matrix.orthogonalGroup (Fin n) ℝ, ∀ R : T n,
      MvPolynomial.eval (coords (act g R)) q = MvPolynomial.eval (coords R) q := by
    intro g hg R
    rw [hq_eval, hq_eval, projCurv_act]
    exact hp_inv g hg ⟨projCurv R, projCurv_isCurv R⟩
  -- Polarize q vanishes on any k-tuple of Ruv(u_s, v_s)
  have hpol_Ruv : ∀ (u v : Fin k → (Fin n → ℝ)),
      polarize q (fun s => coords (Ruv (u s) (v s))) = 0 := by
    intro u v
    -- The 2k vectors u s, v s span a subspace W of dim ≤ 2k
    let vecs : Fin (2 * k) → EuclideanSpace ℝ (Fin n) := fun i =>
      if h : i.val < k then WithLp.toLp 2 (u ⟨i.val, h⟩)
      else WithLp.toLp 2 (v ⟨i.val - k, by omega⟩)
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := Submodule.span ℝ (Set.range vecs)
    have hW_dim : Module.finrank ℝ W ≤ 2 * k := by
      have h1 := finrank_span_le_card (R := ℝ) (Set.range vecs)
      rw [Set.toFinset_card] at h1
      have h2 : Fintype.card (Set.range vecs) ≤ 2 * k := by
        calc Fintype.card (Set.range vecs)
            ≤ Fintype.card (Fin (2 * k)) := Fintype.card_range_le vecs
          _ = 2 * k := Fintype.card_fin (2 * k)
      exact h1.trans h2
    obtain ⟨g, hg, hgx⟩ := exists_orth_map_into_first hnk W hW_dim
    -- Show polarize q is unchanged by acting with g
    have hpol_act :
        polarize q (fun s => coords (Ruv (u s) (v s))) =
        polarize q (fun s => coords (Ruv (g.mulVec (u s)) (g.mulVec (v s)))) := by
      unfold polarize
      congr 1; refine Finset.sum_congr rfl fun S _ => ?_; congr 1
      have hsum1 : (fun a => ∑ s ∈ S, coords (Ruv (u s) (v s)) a) =
          coords (∑ s ∈ S, Ruv (u s) (v s)) := by funext ⟨i, j, k', l⟩; simp [coords]
      have hsum2 : (fun a => ∑ s ∈ S, coords (Ruv (g.mulVec (u s)) (g.mulVec (v s))) a) =
          coords (act g (∑ s ∈ S, Ruv (u s) (v s))) := by
        have hact_sum : ∀ (U : Finset (Fin k)) (F : Fin k → T n),
            act g (∑ s ∈ U, F s) = ∑ s ∈ U, act g (F s) := by
          intro U F
          induction U using Finset.cons_induction with
          | empty => funext i j k' l; simp [act]
          | cons a U ha ih => rw [Finset.sum_cons, Finset.sum_cons, (act_linear g).1, ih]
        rw [hact_sum]
        funext ⟨i, j, k', l⟩
        simp [coords, act_Ruv]
      rw [hsum1, hsum2, hq_inv g hg]
    rw [hpol_act]
    unfold polarize
    suffices h : ∀ S : Finset (Fin k),
        MvPolynomial.eval (fun a => ∑ s ∈ S, coords (Ruv (g.mulVec (u s)) (g.mulVec (v s))) a) q = 0 by
      simp [h]
    intro S
    let u' : Fin k → (Fin (2 * k) → ℝ) := fun s i => g.mulVec (u s) (Fin.castLE hnk i)
    let v' : Fin k → (Fin (2 * k) → ℝ) := fun s i => g.mulVec (v s) (Fin.castLE hnk i)
    let R' : Curv (2 * k) :=
      ⟨∑ s ∈ S, Ruv (u' s) (v' s),
        (CurvSub (2 * k)).sum_mem fun s _ => Ruv_isCurv (u' s) (v' s)⟩
    have hext : (fun a => ∑ s ∈ S, coords (Ruv (g.mulVec (u s)) (g.mulVec (v s))) a) =
        coords (extCurv hnk R'.1) := by
      funext ⟨i, j, k', l⟩
      simp only [coords, extCurv, R', Finset.sum_apply]
      by_cases h : i.val < 2 * k ∧ j.val < 2 * k ∧ k'.val < 2 * k ∧ l.val < 2 * k
      · rw [dif_pos h]
        refine Finset.sum_congr rfl fun s _ => by simp [Ruv, u', v']
      · rw [dif_neg h]
        refine Finset.sum_eq_zero fun s _ => ?_
        have huW : WithLp.toLp 2 (u s) ∈ W :=
          Submodule.subset_span ⟨⟨s.val, by omega⟩, by simp [vecs, s.isLt]⟩
        have hvW : WithLp.toLp 2 (v s) ∈ W :=
          Submodule.subset_span ⟨⟨s.val + k, by omega⟩, by
            simp [vecs, show ¬ (s.val + k < k) by omega]⟩
        simp only [not_and_or, not_lt] at h
        rcases h with hi | hj | hk' | hl
        · simp [Ruv, hgx _ huW i hi, hgx _ hvW i hi]
        · simp [Ruv, hgx _ huW j hj, hgx _ hvW j hj]
        · simp [Ruv, hgx _ huW k' hk', hgx _ hvW k' hk']
        · simp [Ruv, hgx _ huW l hl, hgx _ hvW l hl]
    rw [hext, hq_eval, projCurv_eq_self (extCurv_isCurv hnk R'.2)]
    have := hf_van R'
    rw [hp_eq (extCurvSub hnk R')] at this
    exact this
  -- Since {Ruv u v} spans CurvSub n and polarize q is multilinear, polarize q vanishes on all Curv n
  have hpol_all : ∀ (R : Fin k → T n), (∀ s, IsCurv (R s)) →
      polarize q (fun s => coords (R s)) = 0 := by
    have hstep : ∀ (r : ℕ) (hr : r ≤ k) (R : Fin k → T n),
        (∀ s : Fin k, s.val < r → IsCurv (R s)) →
        (∀ s : Fin k, r ≤ s.val → ∃ u v, R s = Ruv u v) →
        polarize q (fun s => coords (R s)) = 0 := by
      intro r
      induction r with
      | zero =>
        intro _ R _ hRuv
        choose u v huv using fun s : Fin k => hRuv s (Nat.zero_le _)
        have hEq : (fun s => coords (R s)) = fun s => coords (Ruv (u s) (v s)) := by
          funext s; rw [huv s]
        rw [hEq]; exact hpol_Ruv u v
      | succ r ihr =>
        intro hr R hcurv hRuv
        let s₀ : Fin k := ⟨r, hr⟩
        have hs₀ : R s₀ ∈ Submodule.span ℝ {X : T n | ∃ u v : Fin n → ℝ, X = Ruv u v} :=
          mem_span_Ruv (R s₀) (hcurv s₀ (Nat.lt_succ_self r))
        have hcoords_add : ∀ A B : T n, coords (A + B) = coords A + coords B := fun _ _ => rfl
        have hcoords_smul : ∀ (c : ℝ) (A : T n), coords (c • A) = c • coords A := fun _ _ => rfl
        have hupd_eq : (fun s => coords (R s)) =
            Function.update (fun s => coords (R s)) s₀ (coords (R s₀)) := by
          funext s; by_cases hs : s = s₀ <;> simp [hs]
        rw [hupd_eq]
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hs₀
        · rintro _ ⟨u, v, rfl⟩
          have h1 : Function.update (fun s => coords (R s)) s₀ (coords (Ruv u v)) =
              fun s => coords (Function.update R s₀ (Ruv u v) s) := by
            funext s; by_cases hs : s = s₀ <;> simp [hs]
          rw [h1]
          refine ihr (by omega) (Function.update R s₀ (Ruv u v)) ?_ ?_
          · intro s hs
            have hne : s ≠ s₀ := fun h => by subst h; simp [s₀] at hs
            rw [Function.update_of_ne hne]; exact hcurv s (by omega)
          · intro s hs
            by_cases hseq : s = s₀
            · subst hseq; simp
            · rw [Function.update_of_ne hseq]
              exact hRuv s (by have : s.val ≠ r := fun h => hseq (Fin.ext h); omega)
        · have h0 := (polarize_multilinear hq_hom).2 s₀ (fun s => coords (R s)) 0 0
          have h0c : coords (0 : T n) = 0 := rfl
          rw [h0c]; simpa using h0
        · intro A B _ _ hA hB
          rw [hcoords_add, (polarize_multilinear hq_hom).1, hA, hB, add_zero]
        · intro c A _ hA
          rw [hcoords_smul, (polarize_multilinear hq_hom).2, hA, mul_zero]
    intro R hR
    exact hstep k le_rfl R (fun s _ => hR s) (fun s hs => by omega)
  -- Conclude f = 0
  ext R
  change f R = 0
  rw [hp_eq R, ← projCurv_eq_self R.2, ← hq_eval R.1, ← polarize_diag hq_hom (coords R.1)]
  exact hpol_all (fun _ => R.1) (fun _ => R.2)

/-! Section 4: Irreducibility of detPoly, det_dvd_of_vanish, and finrank (ker res_{2k, 2k-1}) ≤ 1 -/

noncomputable def detPoly (m : ℕ) : MvPolynomial (Fin m × Fin m) ℝ :=
  Matrix.det (Matrix.of fun i j => MvPolynomial.X (i, j))

lemma eval_detPoly {m : ℕ} (X : Fin m × Fin m → ℝ) :
    MvPolynomial.eval X (detPoly m) = (Matrix.of fun i j => X (i, j)).det := by
  unfold detPoly
  rw [RingHom.map_det]
  congr 1; ext i j; simp

lemma detPoly_isHomogeneous (m : ℕ) : (detPoly m).IsHomogeneous m := by
  unfold detPoly
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ => ?_
  have hprod : (∏ i : Fin m, (MvPolynomial.X (σ i, i) : MvPolynomial (Fin m × Fin m) ℝ)).IsHomogeneous m := by
    have : ∀ (S : Finset (Fin m)),
        (∏ i ∈ S, (MvPolynomial.X (σ i, i) : MvPolynomial (Fin m × Fin m) ℝ)).IsHomogeneous S.card := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simpa using MvPolynomial.isHomogeneous_one _ ℝ
      | cons a S ha ih =>
        rw [Finset.prod_cons, Finset.card_cons, add_comm]
        exact (MvPolynomial.isHomogeneous_X ℝ _).mul ih
    simpa using this Finset.univ
  have hsmul : ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin m,
      (MvPolynomial.X (σ i, i) : MvPolynomial (Fin m × Fin m) ℝ)) =
      MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i : Fin m, MvPolynomial.X (σ i, i) := by
    simp [zsmul_eq_mul]
  simp only [Matrix.of_apply, Units.smul_def]
  rw [hsmul]
  have h0 : (MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℝ) *
      ∏ i : Fin m, (MvPolynomial.X (σ i, i) : MvPolynomial (Fin m × Fin m) ℝ)).IsHomogeneous (0 + m) :=
    (MvPolynomial.isHomogeneous_C _ _).mul hprod
  rw [zero_add] at h0
  exact h0

lemma detPoly_ne_zero (m : ℕ) : detPoly m ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun p : Fin m × Fin m => if p.1 = p.2 then (1 : ℝ) else 0)) h
  rw [eval_detPoly, map_zero] at this
  have hI : (Matrix.of fun i j : Fin m => if i = j then (1 : ℝ) else 0) = 1 := by
    ext i j; simp [Matrix.one_apply]
  rw [hI, Matrix.det_one] at this
  exact one_ne_zero this

-- Helper: renaming by an injection preserves irreducibility
lemma irreducible_rename_of_injective {α β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {p : MvPolynomial α ℝ} (hp : Irreducible p) :
    Irreducible (MvPolynomial.rename f p) := by
  classical
  -- Define left-inverse evaluation sending variables outside range f to 0
  let π : MvPolynomial β ℝ →ₐ[ℝ] MvPolynomial α ℝ :=
    MvPolynomial.aeval (fun b =>
      if h : ∃ a, f a = b then MvPolynomial.X (Classical.choose h) else 0)
  have hπ_rename : ∀ q : MvPolynomial α ℝ, π (MvPolynomial.rename f q) = q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [π]
    | add q₁ q₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
    | mul_X q₁ a ih =>
      simp only [map_mul, MvPolynomial.rename_X, ih]
      congr 1
      have hex : ∃ a', f a' = f a := ⟨a, rfl⟩
      simp only [π, MvPolynomial.aeval_X, dif_pos hex]
      congr 1
      exact hf (Classical.choose_spec hex)
  have hdeg_out : ∀ q : MvPolynomial β ℝ, (∀ b, b ∉ Set.range f → q.degreeOf b = 0) →
      MvPolynomial.rename f (π q) = q := by
    intro q hq
    rw [q.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.rename_C]
    congr 1
    rw [Finsupp.prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun b hb => ?_
    have hmb : m b ≠ 0 := Finsupp.mem_support_iff.mp hb
    have hbr : b ∈ Set.range f := by
      by_contra hnot
      have h0 := hq b hnot
      have hle : m b ≤ q.degreeOf b :=
        MvPolynomial.le_degreeOf_of_mem_support b hm
      omega
    have hex : ∃ a, f a = b := hbr
    simp only [map_pow, π, MvPolynomial.aeval_X, dif_pos hex, MvPolynomial.rename_X]
    rw [Classical.choose_spec hex]
  refine ⟨?_, ?_⟩
  · intro hu
    exact hp.not_isUnit (by rw [← hπ_rename p]; exact hu.map π.toRingHom)
  · intro u v huv
    have hu0 : u ≠ 0 := fun h => by
      rw [h, zero_mul] at huv
      have := congrArg π huv
      rw [hπ_rename, map_zero] at this
      exact hp.ne_zero this
    have hv0 : v ≠ 0 := fun h => by
      rw [h, mul_zero] at huv
      have := congrArg π huv
      rw [hπ_rename, map_zero] at this
      exact hp.ne_zero this
    have hdeg_p : ∀ b, b ∉ Set.range f → (MvPolynomial.rename f p).degreeOf b = 0 := by
      intro b hnot
      have haux : ∀ q : MvPolynomial α ℝ, (MvPolynomial.rename f q).degreeOf b = 0 := by
        intro q
        induction q using MvPolynomial.induction_on with
        | C c => simp
        | add q₁ q₂ ih₁ ih₂ =>
          rw [map_add]
          exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le b _ _).trans (by simp [ih₁, ih₂]))
        | mul_X q₁ a ih =>
          rw [map_mul, MvPolynomial.rename_X]
          have hne : f a ≠ b := fun h => hnot ⟨a, h⟩
          have hX : (MvPolynomial.X (f a) : MvPolynomial β ℝ).degreeOf b = 0 := by
            rw [MvPolynomial.degreeOf_X]; simp [hne.symm]
          exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le b _ _).trans (by simp [ih, hX]))
      exact haux p
    have hdeg_uv : ∀ b, b ∉ Set.range f → u.degreeOf b = 0 ∧ v.degreeOf b = 0 := by
      intro b hnot
      have h0 := hdeg_p b hnot
      rw [huv, MvPolynomial.degreeOf_mul_eq hu0 hv0] at h0
      exact ⟨by omega, by omega⟩
    have hu_eq : MvPolynomial.rename f (π u) = u := hdeg_out u fun b hb => (hdeg_uv b hb).1
    have hv_eq : MvPolynomial.rename f (π v) = v := hdeg_out v fun b hb => (hdeg_uv b hb).2
    have hfact : p = π u * π v := by
      have := congrArg π huv
      rwa [hπ_rename, map_mul] at this
    rcases hp.isUnit_or_isUnit hfact with h1 | h2
    · left; rw [← hu_eq]; exact h1.map (MvPolynomial.rename f).toRingHom
    · right; rw [← hv_eq]; exact h2.map (MvPolynomial.rename f).toRingHom

-- Equivalence isolating (0, 0) from Fin (m + 1) × Fin (m + 1)
def split00 (m : ℕ) : Fin (m + 1) × Fin (m + 1) ≃ Option {p : Fin (m + 1) × Fin (m + 1) // p ≠ (0, 0)} where
  toFun := fun p => if h : p = (0, 0) then none else some ⟨p, h⟩
  invFun := fun o => match o with | none => (0, 0) | some p => p.1
  left_inv := by intro p; by_cases h : p = (0, 0) <;> simp [h]
  right_inv := by
    rintro (_ | ⟨p, hp⟩)
    · simp
    · simp [hp]

noncomputable def iso00 (m : ℕ) :
    MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℝ ≃ₐ[ℝ]
      Polynomial (MvPolynomial {p : Fin (m + 1) × Fin (m + 1) // p ≠ (0, 0)} ℝ) :=
  (MvPolynomial.renameEquiv ℝ (split00 m)).trans (MvPolynomial.optionEquivLeft ℝ _)

def succEmbed (m : ℕ) : Fin m × Fin m → {p : Fin (m + 1) × Fin (m + 1) // p ≠ (0, 0)} :=
  fun p => ⟨(p.1.succ, p.2.succ), fun h => Fin.succ_ne_zero p.1 (congrArg Prod.fst h)⟩

lemma succEmbed_injective (m : ℕ) : Function.Injective (succEmbed m) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have h1 := congrArg (fun x => x.1.1) h
  have h2 := congrArg (fun x => x.1.2) h
  exact Prod.ext (Fin.succ_injective _ h1) (Fin.succ_injective _ h2)

-- Express iso00 m (detPoly (m + 1)) = C (rename (succEmbed m) (detPoly m)) * X + C B
set_option maxHeartbeats 800000 in
lemma iso00_detPoly (m : ℕ) :
    ∃ B : MvPolynomial {p : Fin (m + 1) × Fin (m + 1) // p ≠ (0, 0)} ℝ,
      iso00 m (detPoly (m + 1)) =
        Polynomial.C (MvPolynomial.rename (succEmbed m) (detPoly m)) * Polynomial.X +
        Polynomial.C B := by
  have hX00 : iso00 m (MvPolynomial.X (0, 0)) = Polynomial.X := by
    simp [iso00, split00, MvPolynomial.optionEquivLeft_X_none]
  have hXne : ∀ (p : Fin (m + 1) × Fin (m + 1)) (hp : p ≠ (0, 0)),
      iso00 m (MvPolynomial.X p) = Polynomial.C (MvPolynomial.X ⟨p, hp⟩) := by
    intro p hp
    simp [iso00, split00, hp, MvPolynomial.optionEquivLeft_X_some]
  have hne0 : ∀ j : Fin m, ((0 : Fin (m + 1)), j.succ) ≠ (0, 0) := fun j h =>
    Fin.succ_ne_zero j (congrArg Prod.snd h)
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℝ) :=
    Matrix.of fun i j => MvPolynomial.X (i, j)
  let N : Fin (m + 1) → Matrix (Fin m) (Fin m)
      (MvPolynomial {p : Fin (m + 1) × Fin (m + 1) // p ≠ (0, 0)} ℝ) := fun j =>
    Matrix.of fun a b => MvPolynomial.X ⟨(a.succ, j.succAbove b),
      fun h => Fin.succ_ne_zero a (congrArg Prod.fst h)⟩
  have hsub : ∀ j : Fin (m + 1),
      iso00 m (M.submatrix Fin.succ j.succAbove).det = Polynomial.C (N j).det := by
    intro j
    rw [AlgEquiv.map_det, RingHom.map_det Polynomial.C]
    refine congrArg Matrix.det ?_
    refine Matrix.ext fun a b => ?_
    exact hXne (a.succ, j.succAbove b) (fun h => Fin.succ_ne_zero a (congrArg Prod.fst h))
  have hN0 : (N 0).det = MvPolynomial.rename (succEmbed m) (detPoly m) := by
    unfold detPoly
    rw [AlgHom.map_det]
    refine congrArg Matrix.det ?_
    refine Matrix.ext fun a b => ?_
    show MvPolynomial.X (⟨(a.succ, (0 : Fin (m + 1)).succAbove b),
        fun h => Fin.succ_ne_zero a (congrArg Prod.fst h)⟩ :
        {p : Fin (m + 1) × Fin (m + 1) // p ≠ (0, 0)}) =
      MvPolynomial.rename (succEmbed m) (MvPolynomial.X (a, b))
    rw [MvPolynomial.rename_X]
    have h0 : (0 : Fin (m + 1)).succAbove b = b.succ := congr_fun Fin.succAbove_zero b
    refine congrArg MvPolynomial.X (Subtype.ext ?_)
    exact Prod.ext rfl h0
  have hterm0 : iso00 m ((-1) ^ ((0 : Fin (m + 1)) : ℕ) * M 0 0 *
      (M.submatrix Fin.succ (0 : Fin (m + 1)).succAbove).det) =
      Polynomial.C (MvPolynomial.rename (succEmbed m) (detPoly m)) * Polynomial.X := by
    rw [map_mul, map_mul, hsub 0, hN0]
    have h00 : M 0 0 = MvPolynomial.X (0, 0) := rfl
    rw [h00, hX00, Fin.val_zero, pow_zero, map_one, one_mul, mul_comm]
  have hterms : ∀ j : Fin m, iso00 m ((-1) ^ ((j.succ : Fin (m + 1)) : ℕ) * M 0 j.succ *
      (M.submatrix Fin.succ j.succ.succAbove).det) =
      Polynomial.C ((-1) ^ (j.val + 1) * MvPolynomial.X ⟨(0, j.succ), hne0 j⟩ * (N j.succ).det) := by
    intro j
    rw [map_mul, map_mul, hsub j.succ]
    have h0j : M 0 j.succ = MvPolynomial.X (0, j.succ) := rfl
    rw [h0j, hXne _ (hne0 j), Fin.val_succ, map_pow, map_neg, map_one, Polynomial.C_mul,
      Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]
  have hdet : detPoly (m + 1) = ∑ j : Fin (m + 1), (-1) ^ (j : ℕ) * M 0 j *
      (M.submatrix Fin.succ j.succAbove).det := Matrix.det_succ_row_zero M
  refine ⟨∑ j : Fin m, (-1) ^ (j.val + 1) * MvPolynomial.X ⟨(0, j.succ), hne0 j⟩ * (N j.succ).det, ?_⟩
  rw [hdet, map_sum, Fin.sum_univ_succ, map_sum]
  exact congrArg₂ (· + ·) hterm0 (Finset.sum_congr rfl fun j _ => hterms j)

lemma eval_iso00 {m : ℕ} (P : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℝ)
    (X : Fin (m + 1) × Fin (m + 1) → ℝ) :
    Polynomial.eval (X (0, 0))
      ((iso00 m P).map (MvPolynomial.eval (fun p : {q : Fin (m + 1) × Fin (m + 1) // q ≠ (0, 0)} => X p.1))) =
    MvPolynomial.eval X P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [iso00]
  | add P₁ P₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X P₁ p ih =>
    rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, ih, map_mul, MvPolynomial.eval_X]
    congr 1
    by_cases hp : p = (0, 0)
    · subst hp
      simp [iso00, split00, MvPolynomial.optionEquivLeft_X_none]
    · simp [iso00, split00, hp, MvPolynomial.optionEquivLeft_X_some]

lemma natDegree_C_mul_X_add_C_eq_one {R : Type*} [CommRing R] [IsDomain R] {c : R}
    (hc : c ≠ 0) (b : R) :
    (Polynomial.C c * Polynomial.X + Polynomial.C b).natDegree = 1 := by
  have h1 : (Polynomial.C c * Polynomial.X).natDegree = 1 := Polynomial.natDegree_C_mul_X c hc
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact h1
  · rw [h1, Polynomial.natDegree_C]; omega

set_option maxHeartbeats 800000 in
lemma detPoly_irreducible : ∀ m : ℕ, 1 ≤ m → Irreducible (detPoly m) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · -- m + 1 = 1
      have h1 : detPoly 1 = MvPolynomial.X (0, 0) := by
        unfold detPoly
        rw [Matrix.det_unique]
        simp
      rw [h1]
      -- X (0, 0) maps to Polynomial.X under iso00 0, which is irreducible
      have hX : iso00 0 (MvPolynomial.X (0, 0)) = Polynomial.X := by
        simp [iso00, split00, MvPolynomial.optionEquivLeft_X_none]
      have hirr : Irreducible (Polynomial.X : Polynomial (MvPolynomial {p : Fin 1 × Fin 1 // p ≠ (0, 0)} ℝ)) :=
        Polynomial.irreducible_X
      rw [← hX] at hirr
      exact ⟨fun hu => hirr.not_isUnit (hu.map (iso00 0).toRingHom),
        fun u v huv => by
          have h := hirr.isUnit_or_isUnit (by rw [huv, map_mul])
          rcases h with h1 | h2
          · left; exact (by simpa using h1.map (iso00 0).symm.toRingHom)
          · right; exact (by simpa using h2.map (iso00 0).symm.toRingHom)⟩
    · -- m + 2 ≥ 2
      have hC_irr : Irreducible (MvPolynomial.rename (succEmbed (m + 1)) (detPoly (m + 1))) :=
        irreducible_rename_of_injective (succEmbed_injective (m + 1)) (ih (by omega))
      rcases iso00_detPoly (m + 1) with ⟨B, hD⟩
      let C := MvPolynomial.rename (succEmbed (m + 1)) (detPoly (m + 1))
      have hC_ne : C ≠ 0 := hC_irr.ne_zero
      -- Prove C * X + C B is irreducible in Polynomial R
      have hD_irr : Irreducible (Polynomial.C C * Polynomial.X + Polynomial.C B) := by
        have hdeg : (Polynomial.C C * Polynomial.X + Polynomial.C B).natDegree = 1 :=
          natDegree_C_mul_X_add_C_eq_one hC_ne B
        refine ⟨?_, ?_⟩
        · intro hu
          have := Polynomial.natDegree_eq_zero_of_isUnit hu
          omega
        · intro u v huv
          have hu0 : u ≠ 0 := fun h => by
            rw [h, zero_mul] at huv; simp [huv] at hdeg
          have hv0 : v ≠ 0 := fun h => by
            rw [h, mul_zero] at huv; simp [huv] at hdeg
          have hdeg_sum : u.natDegree + v.natDegree = 1 := by
            rw [← Polynomial.natDegree_mul hu0 hv0, ← huv, hdeg]
          -- Helper: if a factor has natDegree 0, it must be a unit
          have hdeg0_unit : ∀ (a b : Polynomial _), a.natDegree = 0 →
              Polynomial.C C * Polynomial.X + Polynomial.C B = a * b → IsUnit a := by
            intro a b ha hab
            rw [Polynomial.eq_C_of_natDegree_eq_zero ha] at hab ⊢
            have ha0 : a.coeff 0 ∣ C := by
              have h1 := congrArg (fun p => p.coeff 1) hab
              simp [Polynomial.coeff_C_mul] at h1
              exact ⟨b.coeff 1, h1⟩
            have hb0 : a.coeff 0 ∣ B := by
              have h1 := congrArg (fun p => p.coeff 0) hab
              simp [Polynomial.coeff_C_mul] at h1
              exact ⟨b.coeff 0, h1⟩
            rcases hC_irr.dvd_iff.mp ha0 with hunit | hassoc
            · exact hunit.map Polynomial.C
            · -- Then C ∣ B, impossible!
              exfalso
              have hCB : C ∣ B := hassoc.dvd.trans hb0
              rcases hCB with ⟨q, hq⟩
              -- Evaluate at the transposition matrix M swapping 0 and 1
              let M : Fin (m + 2) × Fin (m + 2) → ℝ := fun p =>
                if p = (0, 1) then 1
                else if p = (1, 0) then 1
                else if p.1 = p.2 ∧ p.1.val ≥ 2 then 1
                else 0
              let M' : {p : Fin (m + 2) × Fin (m + 2) // p ≠ (0, 0)} → ℝ := fun p => M p.1
              have hCM : MvPolynomial.eval M' C = 0 := by
                simp only [C, MvPolynomial.eval_rename]
                rw [eval_detPoly]
                -- Row 0 of the submatrix (which is row 1 of M, cols ≥ 1) is all 0!
                refine Matrix.det_eq_zero_of_row_eq_zero (0 : Fin (m + 1)) fun j => ?_
                simp only [Matrix.of_apply, Function.comp_apply, succEmbed, M', M]
                have h10 : ((0 : Fin (m + 1)).succ, j.succ) ≠ (0, 1) := by
                  intro h; exact Fin.succ_ne_zero (0 : Fin (m + 1)) (congrArg Prod.fst h)
                have h01 : ((0 : Fin (m + 1)).succ, j.succ) ≠ (1, 0) := by
                  intro h; exact Fin.succ_ne_zero j (congrArg Prod.snd h)
                have hlt : ¬ ((0 : Fin (m + 1)).succ.val ≥ 2) := by simp
                simp [h10, h01, hlt]
              have hBM : MvPolynomial.eval M' B = -1 := by
                have hev := eval_iso00 (detPoly (m + 2)) M
                rw [hD, eval_detPoly] at hev
                have hM00 : M (0, 0) = 0 := by simp [M]
                simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
                  Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
                  hM00, mul_zero, zero_add] at hev
                have hM_perm : (Matrix.of fun i j : Fin (m + 2) => M (i, j)) =
                    (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ).submatrix id (Equiv.swap (0 : Fin (m + 2)) 1) := by
                  ext i j
                  simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, M]
                  by_cases hi0 : i = 0
                  · subst hi0
                    by_cases hj1 : j = 1
                    · subst hj1; simp [Equiv.swap_apply_right]
                    · have h01 : ((0 : Fin (m + 2)), j) ≠ (0, 1) := fun h => hj1 (congrArg Prod.snd h)
                      have h10 : ((0 : Fin (m + 2)), j) ≠ (1, 0) := fun h => Fin.zero_ne_one (congrArg Prod.fst h)
                      have hsw : Equiv.swap (0 : Fin (m + 2)) 1 j ≠ 0 := by
                        intro h; apply hj1
                        have := congrArg (Equiv.swap (0 : Fin (m + 2)) 1) h
                        simpa using this
                      simp [h01, h10, hsw.symm]
                  · by_cases hi1 : i = 1
                    · subst hi1
                      by_cases hj0 : j = 0
                      · subst hj0; simp [Equiv.swap_apply_left, hi0]
                      · have h01 : ((1 : Fin (m + 2)), j) ≠ (0, 1) := fun h => hi0 (congrArg Prod.fst h)
                        have h10 : ((1 : Fin (m + 2)), j) ≠ (1, 0) := fun h => hj0 (congrArg Prod.snd h)
                        have hsw : Equiv.swap (0 : Fin (m + 2)) 1 j ≠ 1 := by
                          intro h; apply hj0
                          have := congrArg (Equiv.swap (0 : Fin (m + 2)) 1) h
                          simpa using this
                        simp [h01, h10, hsw.symm]
                    · have hge2 : i.val ≥ 2 := by
                        have h0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
                        have h1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
                        omega
                      by_cases hij : i = j
                      · subst hij
                        simp [hi0, hi1, hge2, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
                      · have hsw : i ≠ Equiv.swap (0 : Fin (m + 2)) 1 j := by
                          intro h; apply hij
                          have := congrArg (Equiv.swap (0 : Fin (m + 2)) 1) h
                          simpa [Equiv.swap_apply_of_ne_of_ne hi0 hi1] using this
                        simp [hi0, hi1, hij, hsw]
                rw [hM_perm, Matrix.det_permute', Matrix.det_one, mul_one,
                  Equiv.Perm.sign_swap (Fin.zero_ne_one : (0 : Fin (m + 2)) ≠ 1)] at hev
                simpa using hev
              have h0 := congrArg (MvPolynomial.eval M') hq
              rw [map_mul, hCM, zero_mul, hBM] at h0
              linarith
          rcases (show u.natDegree = 0 ∨ v.natDegree = 0 by omega) with hu0' | hv0'
          · exact Or.inl (hdeg0_unit u v hu0' huv)
          · exact Or.inr (hdeg0_unit v u hv0' (huv.trans (mul_comm u v)))
      rw [← hD] at hD_irr
      exact ⟨fun hu => hD_irr.not_isUnit (hu.map (iso00 (m + 1)).toRingHom),
        fun u v huv => by
          rcases hD_irr.isUnit_or_isUnit (by rw [huv, map_mul]) with h1 | h2
          · left; exact (by simpa using h1.map (iso00 (m + 1)).symm.toRingHom)
          · right; exact (by simpa using h2.map (iso00 (m + 1)).symm.toRingHom)⟩

-- Pseudo-division by a linear polynomial C * X + B in Polynomial R
lemma poly_pseudo_div {R : Type*} [CommRing R] (c b : R) :
    ∀ (f : Polynomial R), ∃ (q : Polynomial R) (r : R),
      Polynomial.C (c ^ f.natDegree) * f = (Polynomial.C c * Polynomial.X + Polynomial.C b) * q + Polynomial.C r := by
  intro f
  generalize hn : f.natDegree = n
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    rcases n with _ | n
    · refine ⟨0, f.coeff 0, ?_⟩
      rw [Polynomial.eq_C_of_natDegree_eq_zero hn]
      simp
    · let a := f.coeff (n + 1)
      let f' := Polynomial.C c * f - (Polynomial.C c * Polynomial.X + Polynomial.C b) * (Polynomial.C a * Polynomial.X ^ n)
      have hf'_deg : f'.natDegree ≤ n := by
        refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
        have hfk : f.coeff k = if k = n + 1 then a else 0 := by
          by_cases hkn : k = n + 1
          · subst hkn; simp [a]
          · rw [if_neg hkn]
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp only [f', Polynomial.coeff_sub, Polynomial.coeff_C_mul, add_mul, Polynomial.coeff_add,
          mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul_X_pow]
        by_cases hkn : k = n + 1
        · subst hkn
          have hne : n + 1 ≠ n := by omega
          simp [a, hne]
        · have hne1 : k - 1 ≠ n := by omega
          have hne2 : k ≠ n := by omega
          have hfk0 : f.coeff k = 0 := by rw [hfk, if_neg hkn]
          cases k with
          | zero => omega
          | succ k =>
            have hne1' : k ≠ n := by omega
            simp [hfk0, hne1', hne2]
      have hlt : f'.natDegree < n + 1 := by omega
      rcases ih f'.natDegree hlt f' rfl with ⟨q', r', hq'⟩
      let d := n - f'.natDegree
      refine ⟨Polynomial.C (c ^ n) * (Polynomial.C a * Polynomial.X ^ n) + Polynomial.C (c ^ d) * q',
        c ^ d * r', ?_⟩
      have hpow : c ^ (n + 1) = c ^ d * c ^ f'.natDegree * c := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      have h1 : Polynomial.C (c ^ (n + 1)) * f =
          Polynomial.C (c ^ d) * (Polynomial.C (c ^ f'.natDegree) * (Polynomial.C c * f)) := by
        rw [hpow, map_mul, map_mul]; ring
      have h2 : Polynomial.C c * f =
          (Polynomial.C c * Polynomial.X + Polynomial.C b) * (Polynomial.C a * Polynomial.X ^ n) + f' := by
        simp [f']
      rw [h1, h2, mul_add, mul_add, hq']
      have hpow2 : c ^ d * c ^ f'.natDegree = c ^ n := by
        rw [← pow_add]; congr 1; omega
      have hC2 : Polynomial.C (c ^ d) * Polynomial.C (c ^ f'.natDegree) = Polynomial.C (c ^ n) := by
        rw [← map_mul, hpow2]
      calc
        Polynomial.C (c ^ d) * (Polynomial.C (c ^ f'.natDegree) *
            ((Polynomial.C c * Polynomial.X + Polynomial.C b) * (Polynomial.C a * Polynomial.X ^ n))) +
        Polynomial.C (c ^ d) * ((Polynomial.C c * Polynomial.X + Polynomial.C b) * q' + Polynomial.C r')
          = (Polynomial.C c * Polynomial.X + Polynomial.C b) *
              ((Polynomial.C (c ^ d) * Polynomial.C (c ^ f'.natDegree)) * (Polynomial.C a * Polynomial.X ^ n) +
                Polynomial.C (c ^ d) * q') + Polynomial.C (c ^ d) * Polynomial.C r' := by ring
        _ = (Polynomial.C c * Polynomial.X + Polynomial.C b) *
              (Polynomial.C (c ^ n) * (Polynomial.C a * Polynomial.X ^ n) + Polynomial.C (c ^ d) * q') +
              Polynomial.C (c ^ d * r') := by rw [hC2, ← map_mul]

lemma det_dvd_of_vanish {m : ℕ} (hm : 1 ≤ m) (P : MvPolynomial (Fin m × Fin m) ℝ)
    (hvan : ∀ X : Fin m × Fin m → ℝ, (Matrix.of fun i j => X (i, j)).det = 0 → MvPolynomial.eval X P = 0) :
    detPoly m ∣ P := by
  rcases m with _ | m
  · omega
  rcases iso00_detPoly m with ⟨B, hD⟩
  let C := MvPolynomial.rename (succEmbed m) (detPoly m)
  have hC_ne : C ≠ 0 := by
    intro h
    have hI := congrArg (MvPolynomial.eval (fun p : {q : Fin (m + 1) × Fin (m + 1) // q ≠ (0, 0)} =>
      if p.1.1 = p.1.2 then (1 : ℝ) else 0)) h
    dsimp only [C] at hI
    rw [MvPolynomial.eval_rename, eval_detPoly, map_zero] at hI
    have hmat : (Matrix.of fun i j : Fin m =>
        ((fun p : {q : Fin (m + 1) × Fin (m + 1) // q ≠ (0, 0)} =>
          if p.1.1 = p.1.2 then (1 : ℝ) else 0) ∘ succEmbed m) (i, j)) = 1 := by
      ext i j; simp [succEmbed, Matrix.one_apply]
    rw [hmat, Matrix.det_one] at hI
    exact one_ne_zero hI
  rcases poly_pseudo_div C B (iso00 m P) with ⟨q, r, hqr⟩
  -- Show C * r = 0 by MvPolynomial.funext
  have hCr : C * r = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [map_mul, map_zero]
    by_cases hCy : MvPolynomial.eval y C = 0
    · rw [hCy, zero_mul]
    · -- Extend y to X on Fin (m+1) × Fin (m+1) with X (0, 0) = -B(y)/C(y)
      let x0 : ℝ := -MvPolynomial.eval y B / MvPolynomial.eval y C
      let X : Fin (m + 1) × Fin (m + 1) → ℝ := fun p =>
        if h : p = (0, 0) then x0 else y ⟨p, h⟩
      have hX_rest : (fun p : {q : Fin (m + 1) × Fin (m + 1) // q ≠ (0, 0)} => X p.1) = y := by
        funext ⟨p, hp⟩; simp [X, hp]
      have hdetX : (Matrix.of fun i j => X (i, j)).det = 0 := by
        rw [← eval_detPoly, ← eval_iso00, hD, hX_rest]
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
          Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, X, dif_pos rfl]
        dsimp only [C] at hCy; dsimp only [x0, C]; field_simp [hCy]; ring
      have hPX : MvPolynomial.eval X P = 0 := hvan X hdetX
      have hev := congrArg (fun f => Polynomial.eval x0 (f.map (MvPolynomial.eval y))) hqr
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
        Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X] at hev
      have hPX' : Polynomial.eval x0 ((iso00 m P).map (MvPolynomial.eval y)) = 0 := by
        rw [← hX_rest, show x0 = X (0, 0) from by simp [X], eval_iso00, hPX]
      have hlin0 : MvPolynomial.eval y C * x0 + MvPolynomial.eval y B = 0 := by
        dsimp only [x0]; field_simp [hCy]; ring
      rw [hPX', mul_zero, hlin0, zero_mul, zero_add] at hev
      rw [← hev, mul_zero]
  have hr0 : r = 0 := (mul_eq_zero.mp hCr).resolve_left hC_ne
  rw [hr0, map_zero, add_zero, ← hD] at hqr
  -- Pull back via (iso00 m).symm
  let C_poly : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℝ := (iso00 m).symm (Polynomial.C C)
  have hdvd : detPoly (m + 1) ∣ C_poly ^ (iso00 m P).natDegree * P := by
    refine ⟨(iso00 m).symm q, ?_⟩
    have := congrArg (iso00 m).symm hqr
    simpa [C_poly, map_mul, map_pow] using this
  have hprime : Prime (detPoly (m + 1)) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (detPoly_irreducible (m + 1) (by omega))
  rcases hprime.dvd_or_dvd hdvd with h1 | h2
  · exfalso
    have hdivC : detPoly (m + 1) ∣ C_poly := hprime.dvd_of_dvd_pow h1
    rcases hdivC with ⟨w, hw⟩
    have hw' := congrArg (iso00 m) hw
    rw [map_mul, hD] at hw'
    simp only [C_poly, AlgEquiv.apply_symm_apply] at hw'
    have hw0 : iso00 m w ≠ 0 := fun h => by
      rw [h, mul_zero] at hw'
      exact hC_ne (Polynomial.C_injective (hw'.trans (map_zero Polynomial.C).symm))
    have hD0 : Polynomial.C C * Polynomial.X + Polynomial.C B ≠ 0 := by
      intro h; have := congrArg (fun f => f.coeff 1) h; simp at this; exact hC_ne this
    have hdeg := congrArg Polynomial.natDegree hw'
    rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hD0 hw0,
      natDegree_C_mul_X_add_C_eq_one hC_ne B] at hdeg
    omega
  · exact h2

-- Householder reflection fixing a subspace W of dim ≤ m - 1 in ℝ^m
lemma exists_reflection_fixing {m : ℕ} (hm : 1 ≤ m)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin m))) (hW : Module.finrank ℝ W ≤ m - 1) :
    ∃ g ∈ Matrix.orthogonalGroup (Fin m) ℝ,
      g.det = -1 ∧ ∀ x ∈ W, g.mulVec x = x := by
  -- Use exists_orth_map_into_first to map W into first m - 1 coords
  obtain ⟨B, hB, hBx⟩ := exists_orth_map_into_first (m := m - 1) (n := m) (by omega) W hW
  let last : Fin m := ⟨m - 1, by omega⟩
  let D : Matrix (Fin m) (Fin m) ℝ := Matrix.diagonal (fun i => if i = last then (-1 : ℝ) else 1)
  let g : Matrix (Fin m) (Fin m) ℝ := Bᵀ * D * B
  have hD_orth : D ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hil : i = last <;> simp [hil]
    · simp [hij]
  have hBt : Bᵀ ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact orth_transpose_mul hB
  have hg_orth : g ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hBt hD_orth) hB
  have hD_det : D.det = -1 := by
    rw [Matrix.det_diagonal]
    rw [Finset.prod_eq_single last]
    · simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB_det_sq : B.det * B.det = 1 := by
    have h1 := congrArg Matrix.det (orth_mul_transpose hB)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    exact h1
  have hg_det : g.det = -1 := by
    simp only [g, Matrix.det_mul, Matrix.det_transpose, hD_det]
    linarith [hB_det_sq]
  refine ⟨g, hg_orth, hg_det, fun x hxW => ?_⟩
  have hDBx : D.mulVec (B.mulVec x) = B.mulVec x := by
    funext i
    simp only [D, Matrix.mulVec_diagonal]
    by_cases hil : i = last
    · subst hil
      have h0 : (B.mulVec x) last = 0 := hBx x hxW last (le_refl _)
      simp [h0]
    · simp [hil]
  calc
    g.mulVec x = Bᵀ.mulVec (D.mulVec (B.mulVec x)) := by
      simp [g, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = Bᵀ.mulVec (B.mulVec x) := by rw [hDBx]
    _ = (Bᵀ * B).mulVec x := by rw [Matrix.mulVec_mulVec]
    _ = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec x := by rw [orth_transpose_mul hB]
    _ = x := Matrix.one_mulVec x

-- Polynomial version of Ruv for columns 2s, 2s+1 of a 2k × 2k matrix
noncomputable def RuvPoly {k : ℕ} (s : Fin k) (q : Fin (2 * k) × Fin (2 * k) × Fin (2 * k) × Fin (2 * k)) :
    MvPolynomial (Fin (2 * k) × Fin (2 * k)) ℝ :=
  let c0 : Fin (2 * k) := ⟨2 * s.val, by omega⟩
  let c1 : Fin (2 * k) := ⟨2 * s.val + 1, by omega⟩
  (MvPolynomial.X (q.1, c0) * MvPolynomial.X (q.2.1, c1) -
   MvPolynomial.X (q.2.1, c0) * MvPolynomial.X (q.1, c1)) *
  (MvPolynomial.X (q.2.2.1, c0) * MvPolynomial.X (q.2.2.2, c1) -
   MvPolynomial.X (q.2.2.2, c0) * MvPolynomial.X (q.2.2.1, c1))

lemma RuvPoly_isHomogeneous {k : ℕ} (s : Fin k) (q : Fin (2 * k) × Fin (2 * k) × Fin (2 * k) × Fin (2 * k)) :
    (RuvPoly s q).IsHomogeneous 4 := by
  unfold RuvPoly
  have hX := MvPolynomial.isHomogeneous_X (σ := Fin (2 * k) × Fin (2 * k)) ℝ
  exact (((hX _).mul (hX _)).sub ((hX _).mul (hX _))).mul
    (((hX _).mul (hX _)).sub ((hX _).mul (hX _)))

lemma eval_RuvPoly {k : ℕ} (s : Fin k) (X : Fin (2 * k) × Fin (2 * k) → ℝ)
    (q : Fin (2 * k) × Fin (2 * k) × Fin (2 * k) × Fin (2 * k)) :
    MvPolynomial.eval X (RuvPoly s q) =
      coords (Ruv (fun i => X (i, ⟨2 * s.val, by omega⟩)) (fun i => X (i, ⟨2 * s.val + 1, by omega⟩))) q := by
  simp [RuvPoly, coords, Ruv]

-- Kernel of resMap (2k-1 ≤ 2k) has finrank ≤ 1
set_option maxHeartbeats 1600000 in
lemma finrank_ker_resMap_le_one {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℝ (LinearMap.ker (resMap (m := 2 * k - 1) (n := 2 * k) (k := k) (by omega))) ≤ 1 := by
  -- Define the linear functional L : ker →ₗ[ℝ] ℝ given by evaluating polarize at standard basis pairs
  let eVec : Fin (2 * k) → (Fin (2 * k) → ℝ) := fun j i => if i = j then 1 else 0
  let Rstd : Fin k → Curv (2 * k) := fun s =>
    RuvSub (eVec ⟨2 * s.val, by omega⟩) (eVec ⟨2 * s.val + 1, by omega⟩)
  let L : LinearMap.ker (resMap (m := 2 * k - 1) (n := 2 * k) (k := k) (by omega)) →ₗ[ℝ] ℝ :=
    { toFun := fun f =>
        (1 / (Nat.factorial k : ℝ)) *
          ∑ S : Finset (Fin k), (-1 : ℝ) ^ (k - S.card) *
            f.1.1 ⟨∑ s ∈ S, (Rstd s).1, (CurvSub (2 * k)).sum_mem fun s _ => (Rstd s).2⟩
      map_add' := fun f₁ f₂ => by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => by ring }
  -- Show L is injective!
  have hL_inj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro ⟨⟨f, hf⟩, hfker⟩ hLf
    have hf_van : ∀ R : Curv (2 * k - 1), f (extCurvSub (by omega) R) = 0 := fun R =>
      congr_fun (congrArg Subtype.val (LinearMap.mem_ker.mp hfker)) R
    rcases mem_span_InvSet_iff.mp hf with ⟨p, hp_hom, hp_eq, hp_inv⟩
    let q : MvPolynomial (Fin (2 * k) × Fin (2 * k) × Fin (2 * k) × Fin (2 * k)) ℝ :=
      MvPolynomial.aeval projCurvPoly p
    have hq_eval : ∀ R : T (2 * k),
        MvPolynomial.eval (coords R) q = MvPolynomial.eval (coords (projCurv R)) p :=
      eval_aeval_projCurvPoly p
    have hq_hom : q.IsHomogeneous k := aeval_projCurvPoly_isHomogeneous hp_hom
    have hq_inv : ∀ g ∈ Matrix.orthogonalGroup (Fin (2 * k)) ℝ, ∀ R : T (2 * k),
        MvPolynomial.eval (coords (act g R)) q = MvPolynomial.eval (coords R) q := by
      intro g hg R
      rw [hq_eval, hq_eval, projCurv_act]
      exact hp_inv g hg ⟨projCurv R, projCurv_isCurv R⟩
    -- Build the polynomial Φ in the (2k × 2k) matrix entries
    let Φ : MvPolynomial (Fin (2 * k) × Fin (2 * k)) ℝ :=
      MvPolynomial.C (1 / (Nat.factorial k : ℝ)) *
        ∑ S : Finset (Fin k), MvPolynomial.C ((-1 : ℝ) ^ (k - S.card)) *
          MvPolynomial.aeval (fun a => ∑ s ∈ S, RuvPoly s a) q
    have hΦ_eval : ∀ X : Fin (2 * k) × Fin (2 * k) → ℝ,
        MvPolynomial.eval X Φ =
        polarize q (fun s : Fin k => coords (Ruv (fun i => X (i, ⟨2 * s.val, by omega⟩))
          (fun i => X (i, ⟨2 * s.val + 1, by omega⟩)))) := by
      intro X
      unfold Φ polarize
      rw [map_mul, MvPolynomial.eval_C, map_sum]
      congr 1; refine Finset.sum_congr rfl fun S _ => ?_
      rw [map_mul, MvPolynomial.eval_C]
      congr 1
      have haev : ∀ r : MvPolynomial (Fin (2 * k) × Fin (2 * k) × Fin (2 * k) × Fin (2 * k)) ℝ,
          MvPolynomial.eval X (MvPolynomial.aeval (fun a => ∑ s ∈ S, RuvPoly s a) r) =
          MvPolynomial.eval (fun a => ∑ s ∈ S, coords (Ruv (fun i => X (i, ⟨2 * s.val, by omega⟩))
            (fun i => X (i, ⟨2 * s.val + 1, by omega⟩))) a) r := by
        intro r
        induction r using MvPolynomial.induction_on with
        | C c => simp
        | add r₁ r₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
        | mul_X r₁ a ih =>
          rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ih, map_sum]
          congr 1; refine Finset.sum_congr rfl fun s _ => eval_RuvPoly s X a
      exact haev q
    have hΦ_hom : Φ.IsHomogeneous (4 * k) := by
      dsimp only [Φ]
      have hsum : (∑ S : Finset (Fin k), MvPolynomial.C ((-1 : ℝ) ^ (k - S.card)) *
          MvPolynomial.aeval (fun a => ∑ s ∈ S, RuvPoly s a) q).IsHomogeneous (4 * k) := by
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun S _ => ?_
        have haev_hom : (MvPolynomial.aeval (fun a => ∑ s ∈ S, RuvPoly s a) q).IsHomogeneous (4 * k) := by
          rw [q.as_sum, map_sum]
          refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
          have hdeg : m.degree = k := by
            by_contra hne; exact (MvPolynomial.mem_support_iff.mp hm) (hq_hom.coeff_eq_zero hne)
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
          have hRsum : ∀ a, (∑ s ∈ S, RuvPoly s a).IsHomogeneous 4 := fun a =>
            MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ => RuvPoly_isHomogeneous s a
          have hprod : (MvPolynomial.aeval (fun a => ∑ s ∈ S, RuvPoly s a)
              (m.prod fun a e => (MvPolynomial.X a : MvPolynomial _ ℝ) ^ e)).IsHomogeneous (4 * k) := by
            rw [Finsupp.prod, map_prod]
            have h1 : ∀ U : Finset (Fin (2 * k) × Fin (2 * k) × Fin (2 * k) × Fin (2 * k)),
                (∏ a ∈ U, (∑ s ∈ S, RuvPoly s a) ^ m a).IsHomogeneous (∑ a ∈ U, 4 * m a) := by
              intro U
              induction U using Finset.cons_induction with
              | empty => simpa using MvPolynomial.isHomogeneous_one _ ℝ
              | cons a U ha ih =>
                rw [Finset.prod_cons, Finset.sum_cons]
                have hpow : ∀ e : ℕ, ((∑ s ∈ S, RuvPoly s a) ^ e).IsHomogeneous (4 * e) := by
                  intro e; induction e with
                  | zero => simpa using MvPolynomial.isHomogeneous_one _ ℝ
                  | succ e ihe =>
                    rw [pow_succ, show 4 * (e + 1) = 4 * e + 4 by omega]
                    exact ihe.mul (hRsum a)
                exact (hpow (m a)).mul ih
            have h2 := h1 m.support
            have h3 : ∑ a ∈ m.support, 4 * m a = 4 * k := by
              rw [← Finset.mul_sum]
              have : ∑ a ∈ m.support, m a = k := by
                simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.sum] using hdeg
              rw [this]
            rw [h3] at h2
            simpa [map_pow, MvPolynomial.aeval_X] using h2
          rw [← zero_add (4 * k)]
          exact (MvPolynomial.isHomogeneous_C _ _).mul hprod
        rw [← zero_add (4 * k)]
        exact (MvPolynomial.isHomogeneous_C _ _).mul haev_hom
      rw [← zero_add (4 * k)]
      exact (MvPolynomial.isHomogeneous_C _ _).mul hsum
    -- Helper: O(2k)-invariance of Φ(g * X) = Φ(X)
    have hΦ_orth : ∀ g ∈ Matrix.orthogonalGroup (Fin (2 * k)) ℝ,
        ∀ X : Fin (2 * k) × Fin (2 * k) → ℝ,
        MvPolynomial.eval (fun p => (g * Matrix.of fun i j => X (i, j)) p.1 p.2) Φ =
        MvPolynomial.eval X Φ := by
      intro g hg X
      rw [hΦ_eval, hΦ_eval]
      unfold polarize
      congr 1; refine Finset.sum_congr rfl fun S _ => ?_; congr 1
      have hcol : ∀ (j : Fin (2 * k)),
          (fun i => (g * Matrix.of fun i j => X (i, j)) i j) =
          g.mulVec (fun i => X (i, j)) := by
        intro j; funext i; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      have hsum1 : (fun a => ∑ s ∈ S, coords (Ruv (fun i => X (i, ⟨2 * s.val, by omega⟩))
          (fun i => X (i, ⟨2 * s.val + 1, by omega⟩))) a) =
          coords (∑ s ∈ S, Ruv (fun i => X (i, ⟨2 * s.val, by omega⟩))
            (fun i => X (i, ⟨2 * s.val + 1, by omega⟩))) := by
        funext ⟨i, j, k', l⟩; simp [coords]
      have hsum2 : (fun a => ∑ s ∈ S, coords (Ruv (fun i => (g * Matrix.of fun i j => X (i, j)) i ⟨2 * s.val, by omega⟩)
          (fun i => (g * Matrix.of fun i j => X (i, j)) i ⟨2 * s.val + 1, by omega⟩)) a) =
          coords (act g (∑ s ∈ S, Ruv (fun i => X (i, ⟨2 * s.val, by omega⟩))
            (fun i => X (i, ⟨2 * s.val + 1, by omega⟩)))) := by
        have hact_sum : ∀ (U : Finset (Fin k)) (F : Fin k → T (2 * k)),
            act g (∑ s ∈ U, F s) = ∑ s ∈ U, act g (F s) := by
          intro U F
          induction U using Finset.cons_induction with
          | empty => funext i j k' l; simp [act]
          | cons a U ha ih => rw [Finset.sum_cons, Finset.sum_cons, (act_linear g).1, ih]
        rw [hact_sum]
        funext ⟨i, j, k', l⟩
        simp only [coords, Finset.sum_apply, hcol, act_Ruv]
      rw [hsum1, hsum2, hq_inv g hg]
    -- Helper: if det X = 0, then the column span of X has dim ≤ 2k - 1
    have hcol_dim : ∀ X : Fin (2 * k) × Fin (2 * k) → ℝ,
        (Matrix.of fun i j => X (i, j)).det = 0 →
        Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : Fin (2 * k) =>
          WithLp.toLp 2 (fun i : Fin (2 * k) => X (i, j)))) ≤ 2 * k - 1 := by
      intro X hdet
      let W : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * k))) :=
        Submodule.span ℝ (Set.range fun j : Fin (2 * k) =>
          WithLp.toLp 2 (fun i : Fin (2 * k) => X (i, j)))
      have hle : Module.finrank ℝ W ≤ 2 * k := by
        have := Submodule.finrank_le W
        simpa [finrank_euclideanSpace] using this
      have hlt : Module.finrank ℝ W ≠ 2 * k := by
        intro heq
        have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa [finrank_euclideanSpace] using heq)
        -- Then the columns of X are linearly independent, contradicting det = 0
        have hli : LinearIndependent ℝ (fun j : Fin (2 * k) =>
            WithLp.toLp 2 (fun i : Fin (2 * k) => X (i, j))) := by
          refine linearIndependent_iff_card_eq_finrank_span.mpr ?_
          rw [Set.finrank]
          have : Submodule.span ℝ (Set.range fun j : Fin (2 * k) =>
              WithLp.toLp 2 (fun i : Fin (2 * k) => X (i, j))) = ⊤ := htop
          rw [this, finrank_top, finrank_euclideanSpace, Fintype.card_fin]
        have hM_li : LinearIndependent ℝ (fun j : Fin (2 * k) => fun i : Fin (2 * k) => X (i, j)) := by
          let e := WithLp.linearEquiv 2 ℝ (Fin (2 * k) → ℝ)
          exact hli.map' e.toLinearMap e.ker
        obtain ⟨v, hvne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
        have hcomb : ∑ j : Fin (2 * k), v j • (fun i : Fin (2 * k) => X (i, j)) = 0 := by
          funext i
          have hi := congr_fun hv0 i
          simpa [Matrix.mulVec, dotProduct, mul_comm] using hi
        have hvall := Fintype.linearIndependent_iff.mp hM_li v hcomb
        exact hvne (funext hvall)
      change Module.finrank ℝ W ≤ 2 * k - 1
      omega
    -- Step 1: Φ vanishes whenever det X = 0
    have hΦ_van : ∀ X : Fin (2 * k) × Fin (2 * k) → ℝ,
        (Matrix.of fun i j => X (i, j)).det = 0 → MvPolynomial.eval X Φ = 0 := by
      intro X hdet
      let W : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * k))) :=
        Submodule.span ℝ (Set.range fun j : Fin (2 * k) =>
          WithLp.toLp 2 (fun i : Fin (2 * k) => X (i, j)))
      obtain ⟨g, hg, hgx⟩ := exists_orth_map_into_first (m := 2 * k - 1) (n := 2 * k) (by omega) W (hcol_dim X hdet)
      rw [← hΦ_orth g hg X, hΦ_eval]
      unfold polarize
      suffices h : ∀ S : Finset (Fin k),
          MvPolynomial.eval (fun a => ∑ s ∈ S, coords (Ruv
            (fun i => (g * Matrix.of fun i j => X (i, j)) i ⟨2 * s.val, by omega⟩)
            (fun i => (g * Matrix.of fun i j => X (i, j)) i ⟨2 * s.val + 1, by omega⟩)) a) q = 0 by
        simp [h]
      intro S
      let Y : Fin (2 * k) × Fin (2 * k) → ℝ := fun p => (g * Matrix.of fun i j => X (i, j)) p.1 p.2
      have hY0 : ∀ (j : Fin (2 * k)) (i : Fin (2 * k)), 2 * k - 1 ≤ i.val → Y (i, j) = 0 := by
        intro j i hi
        have hjW : WithLp.toLp 2 (fun r : Fin (2 * k) => X (r, j)) ∈ W :=
          Submodule.subset_span ⟨j, rfl⟩
        have h0 := hgx _ hjW i hi
        simpa [Y, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h0
      let u' : Fin k → (Fin (2 * k - 1) → ℝ) := fun s i => Y (Fin.castLE (by omega) i, ⟨2 * s.val, by omega⟩)
      let v' : Fin k → (Fin (2 * k - 1) → ℝ) := fun s i => Y (Fin.castLE (by omega) i, ⟨2 * s.val + 1, by omega⟩)
      let R' : Curv (2 * k - 1) :=
        ⟨∑ s ∈ S, Ruv (u' s) (v' s),
          (CurvSub (2 * k - 1)).sum_mem fun s _ => Ruv_isCurv (u' s) (v' s)⟩
      have hext : (fun a => ∑ s ∈ S, coords (Ruv
          (fun i => Y (i, ⟨2 * s.val, by omega⟩))
          (fun i => Y (i, ⟨2 * s.val + 1, by omega⟩))) a) =
          coords (extCurv (by omega : 2 * k - 1 ≤ 2 * k) R'.1) := by
        funext ⟨i, j, k', l⟩
        simp only [coords, extCurv, R', Finset.sum_apply]
        by_cases h : i.val < 2 * k - 1 ∧ j.val < 2 * k - 1 ∧ k'.val < 2 * k - 1 ∧ l.val < 2 * k - 1
        · rw [dif_pos h]; refine Finset.sum_congr rfl fun s _ => by simp [Ruv, u', v']
        · rw [dif_neg h]
          refine Finset.sum_eq_zero fun s _ => ?_
          simp only [not_and_or, not_lt] at h
          rcases h with hi | hj | hk' | hl
          · simp [Ruv, hY0 _ i hi]
          · simp [Ruv, hY0 _ j hj]
          · simp [Ruv, hY0 _ k' hk']
          · simp [Ruv, hY0 _ l hl]
      rw [hext, hq_eval, projCurv_eq_self (extCurv_isCurv _ R'.2)]
      have := hf_van R'
      rw [hp_eq (extCurvSub _ R')] at this
      exact this
    -- Step 2: detPoly (2 * k) ∣ Φ
    rcases det_dvd_of_vanish (by omega : 1 ≤ 2 * k) Φ hΦ_van with ⟨Q, hΦQ⟩
    -- Step 3: Q(g X) = det(g) * Q(X) for all g ∈ O(2k) and all X
    have hQ_orth : ∀ g ∈ Matrix.orthogonalGroup (Fin (2 * k)) ℝ,
        ∀ X : Fin (2 * k) × Fin (2 * k) → ℝ,
        MvPolynomial.eval (fun p => (g * Matrix.of fun i j => X (i, j)) p.1 p.2) Q =
        g.det * MvPolynomial.eval X Q := by
      intro g hg
      -- Build polynomial Q_g(X) = Q(g * X)
      let gX : Fin (2 * k) × Fin (2 * k) → MvPolynomial (Fin (2 * k) × Fin (2 * k)) ℝ :=
        fun p => ∑ r : Fin (2 * k), MvPolynomial.C (g p.1 r) * MvPolynomial.X (r, p.2)
      let Qg : MvPolynomial (Fin (2 * k) × Fin (2 * k)) ℝ := MvPolynomial.aeval gX Q
      have hQg_eval : ∀ X : Fin (2 * k) × Fin (2 * k) → ℝ,
          MvPolynomial.eval X Qg = MvPolynomial.eval (fun p => (g * Matrix.of fun i j => X (i, j)) p.1 p.2) Q := by
        have haux : ∀ (R_poly : MvPolynomial (Fin (2 * k) × Fin (2 * k)) ℝ)
            (X : Fin (2 * k) × Fin (2 * k) → ℝ),
            MvPolynomial.eval X (MvPolynomial.aeval gX R_poly) =
            MvPolynomial.eval (fun p => (g * Matrix.of fun i j => X (i, j)) p.1 p.2) R_poly := by
          intro R_poly X
          induction R_poly using MvPolynomial.induction_on with
          | C c => simp
          | add Q₁ Q₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
          | mul_X Q₁ p ih =>
            simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ih, gX, map_sum,
              MvPolynomial.eval_C, Matrix.mul_apply, Matrix.of_apply]
        exact haux Q
      have hdet_mul : detPoly (2 * k) * (Qg - MvPolynomial.C g.det * Q) = 0 := by
        apply MvPolynomial.funext
        intro X
        rw [map_mul, map_sub, map_mul, MvPolynomial.eval_C, map_zero, eval_detPoly, hQg_eval]
        have hdet_sq : g.det * g.det = 1 := by
          have h1 := congrArg Matrix.det (orth_mul_transpose hg)
          rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
          exact h1
        have hΦ1 := hΦ_orth g hg X
        rw [hΦQ, map_mul, map_mul, eval_detPoly, eval_detPoly] at hΦ1
        have hmat_eq : (Matrix.of fun i j => (g * Matrix.of fun i j => X (i, j)) i j) =
            g * Matrix.of fun i j => X (i, j) := by ext i j; rfl
        rw [hmat_eq, Matrix.det_mul] at hΦ1
        have h2 : g.det * (g.det * (Matrix.of fun i j => X (i, j)).det *
            MvPolynomial.eval (fun p => (g * Matrix.of fun i j => X (i, j)) p.1 p.2) Q) =
            g.det * ((Matrix.of fun i j => X (i, j)).det * MvPolynomial.eval X Q) := by
          rw [hΦ1]
        linear_combination h2 - (Matrix.of fun i j => X (i, j)).det *
          MvPolynomial.eval (fun p => (g * Matrix.of fun i j => X (i, j)) p.1 p.2) Q * hdet_sq
      have hQg_eq : Qg = MvPolynomial.C g.det * Q :=
        sub_eq_zero.mp ((mul_eq_zero.mp hdet_mul).resolve_left (detPoly_ne_zero (2 * k)))
      intro X
      rw [← hQg_eval, hQg_eq, map_mul, MvPolynomial.eval_C]
    -- Step 4: Q vanishes whenever det X = 0 (by reflection fixing column space of X!)
    have hQ_van : ∀ X : Fin (2 * k) × Fin (2 * k) → ℝ,
        (Matrix.of fun i j => X (i, j)).det = 0 → MvPolynomial.eval X Q = 0 := by
      intro X hdet
      let W : Submodule ℝ (EuclideanSpace ℝ (Fin (2 * k))) :=
        Submodule.span ℝ (Set.range fun j : Fin (2 * k) =>
          WithLp.toLp 2 (fun i : Fin (2 * k) => X (i, j)))
      obtain ⟨g, hg, hg_det, hgx⟩ := exists_reflection_fixing (by omega : 1 ≤ 2 * k) W (hcol_dim X hdet)
      have hgX_eq : (fun p : Fin (2 * k) × Fin (2 * k) => (g * Matrix.of fun i j => X (i, j)) p.1 p.2) = X := by
        funext ⟨i, j⟩
        have hjW : WithLp.toLp 2 (fun r : Fin (2 * k) => X (r, j)) ∈ W :=
          Submodule.subset_span ⟨j, rfl⟩
        have hfix := congr_fun (hgx _ hjW) i
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hfix
      have h1 := hQ_orth g hg X
      rw [hgX_eq, hg_det] at h1
      linarith
    -- Step 5: detPoly (2 * k) ∣ Q, so Φ = (detPoly (2 * k))^2 * C_poly
    rcases det_dvd_of_vanish (by omega : 1 ≤ 2 * k) Q hQ_van with ⟨Cpoly, hQC⟩
    have hΦ_eq : Φ = (detPoly (2 * k) * detPoly (2 * k)) * Cpoly := by
      rw [hΦQ, hQC]; ring
    -- Step 6: Cpoly has totalDegree 0, so Cpoly = C c
    have hCpoly_const : ∃ c : ℝ, Cpoly = MvPolynomial.C c := by
      by_cases hC0 : Cpoly = 0
      · exact ⟨0, by simp [hC0]⟩
      · have hΦ0 : Φ ≠ 0 := by
          rw [hΦ_eq]
          exact mul_ne_zero (mul_ne_zero (detPoly_ne_zero _) (detPoly_ne_zero _)) hC0
        have hdeg_Φ : Φ.totalDegree = 4 * k := hΦ_hom.totalDegree hΦ0
        have hdeg_det : (detPoly (2 * k)).totalDegree = 2 * k :=
          (detPoly_isHomogeneous (2 * k)).totalDegree (detPoly_ne_zero _)
        have hdeg_mul : Φ.totalDegree =
            (detPoly (2 * k)).totalDegree + (detPoly (2 * k)).totalDegree + Cpoly.totalDegree := by
          rw [hΦ_eq, MvPolynomial.totalDegree_mul_of_isDomain (mul_ne_zero (detPoly_ne_zero _) (detPoly_ne_zero _)) hC0,
            MvPolynomial.totalDegree_mul_of_isDomain (detPoly_ne_zero _) (detPoly_ne_zero _)]
        have hdeg_C : Cpoly.totalDegree = 0 := by omega
        exact ⟨MvPolynomial.coeff 0 Cpoly, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg_C⟩
    rcases hCpoly_const with ⟨c, hc⟩
    -- Evaluate at identity matrix I to get c = L f = 0!
    let Imat : Fin (2 * k) × Fin (2 * k) → ℝ := fun p => if p.1 = p.2 then 1 else 0
    have hc0 : c = 0 := by
      have h1 := hΦ_eval Imat
      rw [hΦ_eq, hc, map_mul, map_mul, eval_detPoly, MvPolynomial.eval_C] at h1
      have hI1 : (Matrix.of fun i j : Fin (2 * k) => Imat (i, j)) = 1 := by
        ext i j; simp [Imat, Matrix.one_apply]
      rw [hI1, Matrix.det_one, mul_one, one_mul] at h1
      -- Compare polarize q at Imat with L f
      have hL_eq : polarize q (fun s : Fin k => coords (Ruv (fun i => Imat (i, ⟨2 * s.val, by omega⟩))
          (fun i => Imat (i, ⟨2 * s.val + 1, by omega⟩)))) = L ⟨⟨f, hf⟩, hfker⟩ := by
        unfold polarize
        dsimp only [L]
        simp only [LinearMap.coe_mk, AddHom.coe_mk]
        congr 1; refine Finset.sum_congr rfl fun S _ => ?_; congr 1
        have hsum_eq : (fun a => ∑ s ∈ S, coords (Ruv (fun i => Imat (i, ⟨2 * s.val, by omega⟩))
            (fun i => Imat (i, ⟨2 * s.val + 1, by omega⟩))) a) =
            coords (∑ s ∈ S, (Rstd s).1) := by
          funext ⟨i, j, k', l⟩
          simp [coords, Rstd, RuvSub, eVec, Imat]
        rw [hsum_eq, hq_eval, projCurv_eq_self ((CurvSub (2 * k)).sum_mem fun s _ => (Rstd s).2)]
        exact (hp_eq ⟨∑ s ∈ S, (Rstd s).1, (CurvSub (2 * k)).sum_mem fun s _ => (Rstd s).2⟩).symm
      rw [hL_eq, hLf] at h1
      exact h1
    -- Therefore Φ = 0, so polarize q vanishes on all Ruv(u_s, v_s), hence f = 0!
    have hΦ0 : Φ = 0 := by rw [hΦ_eq, hc, hc0, map_zero, mul_zero]
    have hpol_Ruv : ∀ (u v : Fin k → (Fin (2 * k) → ℝ)),
        polarize q (fun s => coords (Ruv (u s) (v s))) = 0 := by
      intro u v
      let X : Fin (2 * k) × Fin (2 * k) → ℝ := fun p =>
        if p.2.val % 2 = 0 then u ⟨p.2.val / 2, by omega⟩ p.1
        else v ⟨p.2.val / 2, by omega⟩ p.1
      have h1 := hΦ_eval X
      rw [hΦ0, map_zero] at h1
      have hX_eq : (fun s : Fin k => coords (Ruv (fun i => X (i, ⟨2 * s.val, by omega⟩))
          (fun i => X (i, ⟨2 * s.val + 1, by omega⟩)))) =
          fun s => coords (Ruv (u s) (v s)) := by
        funext s
        congr 1; congr 1
        · funext i; simp [X, Nat.mul_mod_right]
        · funext i
          have hmod : (2 * s.val + 1) % 2 = 1 := by omega
          have hdiv : (2 * s.val + 1) / 2 = s.val := by omega
          simp [X, hmod, hdiv]
      rw [hX_eq] at h1
      exact h1.symm
    -- Same multilinearity + span argument as in resMap_injective
    have hpol_all : ∀ (R : Fin k → T (2 * k)), (∀ s, IsCurv (R s)) →
        polarize q (fun s => coords (R s)) = 0 := by
      have hstep : ∀ (r : ℕ) (hr : r ≤ k) (R : Fin k → T (2 * k)),
          (∀ s : Fin k, s.val < r → IsCurv (R s)) →
          (∀ s : Fin k, r ≤ s.val → ∃ u v, R s = Ruv u v) →
          polarize q (fun s => coords (R s)) = 0 := by
        intro r
        induction r with
        | zero =>
          intro _ R _ hRuv
          choose u v huv using fun s : Fin k => hRuv s (Nat.zero_le _)
          have hEq : (fun s => coords (R s)) = fun s => coords (Ruv (u s) (v s)) := by
            funext s; rw [huv s]
          rw [hEq]; exact hpol_Ruv u v
        | succ r ihr =>
          intro hr R hcurv hRuv
          let s₀ : Fin k := ⟨r, hr⟩
          have hs₀ : R s₀ ∈ Submodule.span ℝ {X : T (2 * k) | ∃ u v : Fin (2 * k) → ℝ, X = Ruv u v} :=
            mem_span_Ruv (R s₀) (hcurv s₀ (Nat.lt_succ_self r))
          have hupd_eq : (fun s => coords (R s)) =
              Function.update (fun s => coords (R s)) s₀ (coords (R s₀)) := by
            funext s; by_cases hs : s = s₀ <;> simp [hs]
          rw [hupd_eq]
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hs₀
          · rintro _ ⟨u, v, rfl⟩
            have h1 : Function.update (fun s => coords (R s)) s₀ (coords (Ruv u v)) =
                fun s => coords (Function.update R s₀ (Ruv u v) s) := by
              funext s; by_cases hs : s = s₀ <;> simp [hs]
            rw [h1]
            refine ihr (by omega) (Function.update R s₀ (Ruv u v)) ?_ ?_
            · intro s hs
              have hne : s ≠ s₀ := fun h => by subst h; simp [s₀] at hs
              rw [Function.update_of_ne hne]; exact hcurv s (by omega)
            · intro s hs
              by_cases hseq : s = s₀
              · subst hseq; simp
              · rw [Function.update_of_ne hseq]
                exact hRuv s (by have : s.val ≠ r := fun h => hseq (Fin.ext h); omega)
          · have h0 := (polarize_multilinear hq_hom).2 s₀ (fun s => coords (R s)) 0 0
            have h0c : coords (0 : T (2 * k)) = 0 := rfl
            rw [h0c]; simpa using h0
          · intro A B _ _ hA hB
            exact (by rw [show coords (A + B) = coords A + coords B from rfl,
              (polarize_multilinear hq_hom).1, hA, hB, add_zero])
          · intro a A _ hA
            exact (by rw [show coords (a • A) = a • coords A from rfl,
              (polarize_multilinear hq_hom).2, hA, mul_zero])
      intro R hR
      exact hstep k le_rfl R (fun s _ => hR s) (fun s hs => by omega)
    refine Subtype.ext (Subtype.ext (funext fun R => ?_))
    change f R = 0
    rw [hp_eq R, ← projCurv_eq_self R.2, ← hq_eval R.1, ← polarize_diag hq_hom (coords R.1)]
    exact hpol_all (fun _ => R.1) (fun _ => R.2)
  have hle := LinearMap.finrank_le_finrank_of_injective hL_inj
  simpa using hle

/-! Section 5: The Euler integrand is nonzero in ker(resMap (2k-1 ≤ 2k)) -/

noncomputable def eulerPoly (k : ℕ) : MvPolynomial (Fin (2 * k) × Fin (2 * k) × Fin (2 * k) × Fin (2 * k)) ℝ :=
  ∑ σ : Equiv.Perm (Fin (2 * k)), ∑ τ : Equiv.Perm (Fin (2 * k)),
    MvPolynomial.C (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ)) *
      ∏ s : Fin k, MvPolynomial.X
        (σ ⟨2 * s.val, by omega⟩, σ ⟨2 * s.val + 1, by omega⟩,
         τ ⟨2 * s.val, by omega⟩, τ ⟨2 * s.val + 1, by omega⟩)

set_option maxHeartbeats 800000 in
lemma eulerPoly_isHomogeneous (k : ℕ) : (eulerPoly k).IsHomogeneous k := by
  unfold eulerPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun τ _ => ?_
  have hprod : (∏ s : Fin k, (MvPolynomial.X
      (σ ⟨2 * s.val, by omega⟩, σ ⟨2 * s.val + 1, by omega⟩,
       τ ⟨2 * s.val, by omega⟩, τ ⟨2 * s.val + 1, by omega⟩) :
      MvPolynomial (Fin (2 * k) × Fin (2 * k) × Fin (2 * k) × Fin (2 * k)) ℝ)).IsHomogeneous k := by
    have : ∀ (S : Finset (Fin k)), (∏ s ∈ S, (MvPolynomial.X
        (σ ⟨2 * s.val, by omega⟩, σ ⟨2 * s.val + 1, by omega⟩,
         τ ⟨2 * s.val, by omega⟩, τ ⟨2 * s.val + 1, by omega⟩) :
        MvPolynomial (Fin (2 * k) × Fin (2 * k) × Fin (2 * k) × Fin (2 * k)) ℝ)).IsHomogeneous S.card := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simpa using MvPolynomial.isHomogeneous_one _ ℝ
      | cons a S ha ih =>
        rw [Finset.prod_cons, Finset.card_cons, add_comm S.card 1]
        exact (MvPolynomial.isHomogeneous_X ℝ _).mul ih
    simpa using this Finset.univ
  have hmul := (MvPolynomial.isHomogeneous_C _
    (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ))).mul hprod
  rw [zero_add] at hmul
  exact hmul

lemma eval_eulerPoly (k : ℕ) (R : T (2 * k)) :
    MvPolynomial.eval (coords R) (eulerPoly k) =
      ∑ σ : Equiv.Perm (Fin (2 * k)), ∑ τ : Equiv.Perm (Fin (2 * k)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ s : Fin k, R (σ ⟨2 * s.val, by omega⟩) (σ ⟨2 * s.val + 1, by omega⟩)
            (τ ⟨2 * s.val, by omega⟩) (τ ⟨2 * s.val + 1, by omega⟩) := by
  unfold eulerPoly
  simp [map_sum, map_mul, map_prod, coords]

-- Helper: ∑ σ : Perm (Fin m), sign σ * ∏ i, g (σ i) (a i) = if Bijective a then sign a * det g else 0
lemma sum_sign_prod_matrix {m : ℕ} (g : Matrix (Fin m) (Fin m) ℝ) (a : Fin m → Fin m) :
    (∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, g (σ i) (a i)) =
      if h : Function.Bijective a then
        ((Equiv.Perm.sign (Equiv.ofBijective a h) : ℤ) : ℝ) * g.det
      else 0 := by
  let M : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => g i (a j)
  have hdet : M.det = ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, g (σ i) (a i) := by
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => by simp [M, Units.smul_def, zsmul_eq_mul]
  rw [← hdet]
  by_cases hbij : Function.Bijective a
  · rw [dif_pos hbij]
    let π := Equiv.ofBijective a hbij
    have hM : M = g.submatrix id π := by ext i j; rfl
    rw [hM, Matrix.det_permute']
  · rw [dif_neg hbij]
    have hninj : ¬ Function.Injective a := fun hi => hbij ⟨hi, Finite.injective_iff_surjective.mp hi⟩
    rw [Function.not_injective_iff] at hninj
    rcases hninj with ⟨j₁, j₂, haeq, hjne⟩
    refine Matrix.det_zero_of_column_eq hjne fun i => ?_
    simp [M, haeq]

set_option maxHeartbeats 800000 in
lemma eulerPoly_invariant {k : ℕ} {g : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ}
    (hg : g ∈ Matrix.orthogonalGroup (Fin (2 * k)) ℝ) (R : T (2 * k)) :
    MvPolynomial.eval (coords (act g R)) (eulerPoly k) =
    MvPolynomial.eval (coords R) (eulerPoly k) := by
  rw [eval_eulerPoly, eval_eulerPoly]
  have hdet_sq : g.det * g.det = 1 := by
    have h1 := congrArg Matrix.det (orth_mul_transpose hg)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    exact h1
  -- Expand ∏ s, act g R ... as a sum over a, b : Fin (2*k) → Fin (2*k)
  let e2k : Fin k × Fin 2 ≃ Fin (2 * k) :=
    { toFun := fun ⟨s, r⟩ => ⟨2 * s.val + r.val, by omega⟩
      invFun := fun i => (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
      left_inv := by rintro ⟨s, r⟩; ext <;> simp <;> omega
      right_inv := by intro i; ext; simp; omega }
  have hprod_act : ∀ (σ τ : Equiv.Perm (Fin (2 * k))),
      ∏ s : Fin k, act g R (σ ⟨2 * s.val, by omega⟩) (σ ⟨2 * s.val + 1, by omega⟩)
          (τ ⟨2 * s.val, by omega⟩) (τ ⟨2 * s.val + 1, by omega⟩) =
      ∑ a : Fin (2 * k) → Fin (2 * k), ∑ b : Fin (2 * k) → Fin (2 * k),
        (∏ i : Fin (2 * k), g (σ i) (a i)) * (∏ i : Fin (2 * k), g (τ i) (b i)) *
        ∏ s : Fin k, R (a ⟨2 * s.val, by omega⟩) (a ⟨2 * s.val + 1, by omega⟩)
          (b ⟨2 * s.val, by omega⟩) (b ⟨2 * s.val + 1, by omega⟩) := by
    intro σ τ
    have h1 : ∀ s : Fin k,
        act g R (σ ⟨2 * s.val, by omega⟩) (σ ⟨2 * s.val + 1, by omega⟩)
          (τ ⟨2 * s.val, by omega⟩) (τ ⟨2 * s.val + 1, by omega⟩) =
        ∑ q : (Fin (2 * k) × Fin (2 * k)) × (Fin (2 * k) × Fin (2 * k)),
          (g (σ ⟨2 * s.val, by omega⟩) q.1.1 * g (σ ⟨2 * s.val + 1, by omega⟩) q.1.2) *
          (g (τ ⟨2 * s.val, by omega⟩) q.2.1 * g (τ ⟨2 * s.val + 1, by omega⟩) q.2.2) *
          R q.1.1 q.1.2 q.2.1 q.2.2 := by
      intro s
      unfold act
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    simp_rw [h1]
    rw [Fintype.prod_sum]
    let eAB : (Fin k → (Fin (2 * k) × Fin (2 * k)) × (Fin (2 * k) × Fin (2 * k))) ≃
        ((Fin (2 * k) → Fin (2 * k)) × (Fin (2 * k) → Fin (2 * k))) :=
      { toFun := fun F =>
          (fun i => if (e2k.symm i).2 = 0 then (F (e2k.symm i).1).1.1 else (F (e2k.symm i).1).1.2,
           fun i => if (e2k.symm i).2 = 0 then (F (e2k.symm i).1).2.1 else (F (e2k.symm i).1).2.2)
        invFun := fun ⟨a, b⟩ s =>
          ((a ⟨2 * s.val, by omega⟩, a ⟨2 * s.val + 1, by omega⟩),
           (b ⟨2 * s.val, by omega⟩, b ⟨2 * s.val + 1, by omega⟩))
        left_inv := by
          intro F; funext s
          have h0 : e2k.symm ⟨2 * s.val, by omega⟩ = (s, 0) := by
            ext <;> simp [e2k] <;> omega
          have h1 : e2k.symm ⟨2 * s.val + 1, by omega⟩ = (s, 1) := by
            ext <;> simp [e2k] <;> omega
          simp [h0, h1]
        right_inv := by
          rintro ⟨a, b⟩
          ext i
          · rcases h : e2k.symm i with ⟨s, r⟩
            have hi : e2k (s, r) = i := by rw [← h, e2k.apply_symm_apply]
            fin_cases r <;> simp [h] <;> exact congrArg (fun x => (a x).val) (by simpa [e2k] using hi)
          · rcases h : e2k.symm i with ⟨s, r⟩
            have hi : e2k (s, r) = i := by rw [← h, e2k.apply_symm_apply]
            fin_cases r <;> simp [h] <;> exact congrArg (fun x => (b x).val) (by simpa [e2k] using hi) }
    rw [← Equiv.sum_comp eAB.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp_rw [Finset.prod_mul_distrib]
    congr 1
    · congr 1
      · rw [← Equiv.prod_comp e2k, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun s _ => by simp [e2k, Fin.prod_univ_two, eAB]
      · rw [← Equiv.prod_comp e2k, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun s _ => by simp [e2k, Fin.prod_univ_two, eAB]
  simp_rw [hprod_act, Finset.mul_sum]
  -- Swap sums so a, b are on the outside and σ, τ are on the inside
  trans (∑ a : Fin (2 * k) → Fin (2 * k), ∑ b : Fin (2 * k) → Fin (2 * k),
    (∑ σ : Equiv.Perm (Fin (2 * k)), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin (2 * k), g (σ i) (a i)) *
    (∑ τ : Equiv.Perm (Fin (2 * k)), ((Equiv.Perm.sign τ : ℤ) : ℝ) * ∏ i : Fin (2 * k), g (τ i) (b i)) *
    ∏ s : Fin k, R (a ⟨2 * s.val, by omega⟩) (a ⟨2 * s.val + 1, by omega⟩)
      (b ⟨2 * s.val, by omega⟩) (b ⟨2 * s.val + 1, by omega⟩))
  · rw [Finset.sum_comm]
    trans (∑ σ : Equiv.Perm (Fin (2 * k)), ∑ a : Fin (2 * k) → Fin (2 * k),
        ∑ b : Fin (2 * k) → Fin (2 * k), ∑ τ : Equiv.Perm (Fin (2 * k)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
        ((∏ i : Fin (2 * k), g (σ i) (a i)) * (∏ i : Fin (2 * k), g (τ i) (b i)) *
          ∏ s : Fin k, R (a ⟨2 * s.val, by omega⟩) (a ⟨2 * s.val + 1, by omega⟩)
            (b ⟨2 * s.val, by omega⟩) (b ⟨2 * s.val + 1, by omega⟩)))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun τ _ => by ring
  simp_rw [sum_sign_prod_matrix]
  -- Collapse sums over bijective a, b to sums over Perm (Fin (2*k))
  have hcollapse : ∀ (F : (Fin (2 * k) → Fin (2 * k)) → ℝ),
      (∑ a : Fin (2 * k) → Fin (2 * k), if h : Function.Bijective a then
        ((Equiv.Perm.sign (Equiv.ofBijective a h) : ℤ) : ℝ) * g.det * F a else 0) =
      ∑ σ : Equiv.Perm (Fin (2 * k)), ((Equiv.Perm.sign σ : ℤ) : ℝ) * g.det * F σ := by
    intro F
    let Sbij : Finset (Fin (2 * k) → Fin (2 * k)) := Finset.univ.filter Function.Bijective
    have hfilt :
        (∑ a : Fin (2 * k) → Fin (2 * k), if h : Function.Bijective a then
          ((Equiv.Perm.sign (Equiv.ofBijective a h) : ℤ) : ℝ) * g.det * F a else 0) =
        ∑ a ∈ Sbij, if h : Function.Bijective a then
          ((Equiv.Perm.sign (Equiv.ofBijective a h) : ℤ) : ℝ) * g.det * F a else 0 := by
      refine (Finset.sum_subset (Finset.subset_univ Sbij) ?_).symm
      intro a _ ha
      rw [dif_neg (fun hb => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩))]
    rw [hfilt]
    refine (Finset.sum_nbij (fun σ : Equiv.Perm (Fin (2 * k)) => (σ : Fin (2 * k) → Fin (2 * k))) ?_ ?_ ?_ ?_).symm
    · intro σ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩
    · intro σ₁ _ σ₂ _ h; exact Equiv.ext (congr_fun h)
    · intro a ha
      have hbij := (Finset.mem_filter.mp ha).2
      exact ⟨Equiv.ofBijective a hbij, Finset.mem_univ _, rfl⟩
    · intro σ _
      simp only [dif_pos σ.bijective]
      have hσeq : Equiv.ofBijective (σ : Fin (2 * k) → Fin (2 * k)) σ.bijective = σ :=
        Equiv.ext fun _ => rfl
      rw [hσeq]
  have h1 : ∀ a : Fin (2 * k) → Fin (2 * k),
      (∑ b : Fin (2 * k) → Fin (2 * k),
        (if h : Function.Bijective a then ((Equiv.Perm.sign (Equiv.ofBijective a h) : ℤ) : ℝ) * g.det else 0) *
        (if h : Function.Bijective b then ((Equiv.Perm.sign (Equiv.ofBijective b h) : ℤ) : ℝ) * g.det else 0) *
        ∏ s : Fin k, R (a ⟨2 * s.val, by omega⟩) (a ⟨2 * s.val + 1, by omega⟩)
          (b ⟨2 * s.val, by omega⟩) (b ⟨2 * s.val + 1, by omega⟩)) =
      if h : Function.Bijective a then
        ((Equiv.Perm.sign (Equiv.ofBijective a h) : ℤ) : ℝ) * g.det *
        ∑ τ : Equiv.Perm (Fin (2 * k)), ((Equiv.Perm.sign τ : ℤ) : ℝ) * g.det *
          ∏ s : Fin k, R (a ⟨2 * s.val, by omega⟩) (a ⟨2 * s.val + 1, by omega⟩)
            (τ ⟨2 * s.val, by omega⟩) (τ ⟨2 * s.val + 1, by omega⟩)
      else 0 := by
    intro a
    by_cases ha : Function.Bijective a
    · simp only [dif_pos ha]
      rw [← hcollapse (fun b => ∏ s : Fin k, R (a ⟨2 * s.val, by omega⟩) (a ⟨2 * s.val + 1, by omega⟩)
          (b ⟨2 * s.val, by omega⟩) (b ⟨2 * s.val + 1, by omega⟩))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : Function.Bijective b <;> simp [mul_assoc]
    · simp only [dif_neg ha, zero_mul, Finset.sum_const_zero]
  simp_rw [h1]
  rw [hcollapse (fun a => ∑ τ : Equiv.Perm (Fin (2 * k)), ((Equiv.Perm.sign τ : ℤ) : ℝ) * g.det *
      ∏ s : Fin k, R (a ⟨2 * s.val, by omega⟩) (a ⟨2 * s.val + 1, by omega⟩)
        (τ ⟨2 * s.val, by omega⟩) (τ ⟨2 * s.val + 1, by omega⟩))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  linear_combination ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
    (∏ s : Fin k, R (σ ⟨2 * s.val, by omega⟩) (σ ⟨2 * s.val + 1, by omega⟩)
      (τ ⟨2 * s.val, by omega⟩) (τ ⟨2 * s.val + 1, by omega⟩)) * hdet_sq

noncomputable def eulerFn (k : ℕ) : Curv (2 * k) → ℝ :=
  fun R => MvPolynomial.eval (coords R.1) (eulerPoly k)

lemma eulerFn_mem_InvSet (k : ℕ) : eulerFn k ∈ InvSet (2 * k) k :=
  ⟨eulerPoly k, eulerPoly_isHomogeneous k, fun _ => rfl, fun _ hg R => eulerPoly_invariant hg R.1⟩

lemma eulerFn_vanish_ext {k : ℕ} (hk : 1 ≤ k) (R : Curv (2 * k - 1)) :
    eulerFn k (extCurvSub (by omega : 2 * k - 1 ≤ 2 * k) R) = 0 := by
  unfold eulerFn
  rw [eval_eulerPoly]
  refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun τ _ => ?_
  -- Some index i has σ i = ⟨2*k - 1, _⟩
  let last : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
  let i₀ := σ.symm last
  let s₀ : Fin k := ⟨i₀.val / 2, by omega⟩
  have hprod0 : ∏ s : Fin k, extCurv (by omega : 2 * k - 1 ≤ 2 * k) R.1
      (σ ⟨2 * s.val, by omega⟩) (σ ⟨2 * s.val + 1, by omega⟩)
      (τ ⟨2 * s.val, by omega⟩) (τ ⟨2 * s.val + 1, by omega⟩) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ s₀) ?_
    unfold extCurv
    rw [dif_neg]
    intro ⟨h0, h1, _, _⟩
    by_cases hev : i₀.val % 2 = 0
    · have heq : (⟨2 * s₀.val, by omega⟩ : Fin (2 * k)) = i₀ := Fin.ext (by simp [s₀]; omega)
      rw [heq, Equiv.apply_symm_apply] at h0
      simp [last] at h0
    · have heq : (⟨2 * s₀.val + 1, by omega⟩ : Fin (2 * k)) = i₀ := Fin.ext (by simp [s₀]; omega)
      rw [heq, Equiv.apply_symm_apply] at h1
      simp [last] at h1
  simp [extCurvSub, hprod0]

set_option maxHeartbeats 800000 in
lemma eulerFn_ne_zero {k : ℕ} (_hk : 1 ≤ k) : eulerFn k ≠ 0 := by
  let eVec : Fin (2 * k) → (Fin (2 * k) → ℝ) := fun j i => if i = j then 1 else 0
  let R₀ : Curv (2 * k) :=
    ⟨∑ r : Fin k, Ruv (eVec ⟨2 * r.val, by omega⟩) (eVec ⟨2 * r.val + 1, by omega⟩),
      (CurvSub (2 * k)).sum_mem fun r _ => Ruv_isCurv _ _⟩
  -- Compute R₀.1 i j a b explicitly
  have hR₀ : ∀ i j a b : Fin (2 * k),
      R₀.1 i j a b =
        if i.val / 2 = j.val / 2 ∧ a.val / 2 = b.val / 2 ∧ i.val / 2 = a.val / 2 ∧ i ≠ j ∧ a ≠ b then
          if i = a then 1 else -1
        else 0 := by
    intro i j a b
    simp only [R₀, Finset.sum_apply, Ruv, eVec]
    have hpair_val : ∀ (r : Fin k) (x y : Fin (2 * k)),
        (if x = ⟨2 * r.val, by omega⟩ then (1 : ℝ) else 0) * (if y = ⟨2 * r.val + 1, by omega⟩ then 1 else 0) -
        (if y = ⟨2 * r.val, by omega⟩ then 1 else 0) * (if x = ⟨2 * r.val + 1, by omega⟩ then 1 else 0) =
        if x.val / 2 = r.val ∧ y.val / 2 = r.val ∧ x ≠ y then
          if x.val % 2 = 0 then 1 else -1
        else 0 := by
      intro r x y
      by_cases hcond : x.val / 2 = r.val ∧ y.val / 2 = r.val ∧ x ≠ y
      · rw [if_pos hcond]
        have hne : (⟨2 * r.val, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rcases Nat.mod_two_eq_zero_or_one x.val with hx | hx
        · have hx0 : x = ⟨2 * r.val, by omega⟩ := Fin.ext (by dsimp; omega)
          have hy1 : y = ⟨2 * r.val + 1, by omega⟩ := by
            apply Fin.ext; dsimp
            have : y.val ≠ x.val := fun h => hcond.2.2 (Fin.ext h.symm)
            omega
          simp [hx0, hy1, hne, hne.symm]
        · have hx1 : x = ⟨2 * r.val + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          have hy0 : y = ⟨2 * r.val, by omega⟩ := by
            apply Fin.ext; dsimp
            have : y.val ≠ x.val := fun h => hcond.2.2 (Fin.ext h.symm)
            omega
          simp [hx1, hy0, hne, hne.symm]
      · rw [if_neg hcond]
        have h1 : ¬ (x = ⟨2 * r.val, by omega⟩ ∧ y = ⟨2 * r.val + 1, by omega⟩) := by
          rintro ⟨rfl, rfl⟩; apply hcond
          refine ⟨by dsimp; omega, by dsimp; omega, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        have h2 : ¬ (y = ⟨2 * r.val, by omega⟩ ∧ x = ⟨2 * r.val + 1, by omega⟩) := by
          rintro ⟨rfl, rfl⟩; apply hcond
          refine ⟨by dsimp; omega, by dsimp; omega, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        by_cases hx0 : x = ⟨2 * r.val, by omega⟩
        · have hy1 : y ≠ ⟨2 * r.val + 1, by omega⟩ := fun h => h1 ⟨hx0, h⟩
          have hx1 : x ≠ ⟨2 * r.val + 1, by omega⟩ := fun h => by
            have := congrArg Fin.val (hx0.symm.trans h); dsimp at this; omega
          simp [hx0, hy1]
        · by_cases hx1 : x = ⟨2 * r.val + 1, by omega⟩
          · have hy0 : y ≠ ⟨2 * r.val, by omega⟩ := fun h => h2 ⟨h, hx1⟩
            simp [hx1, hy0]
          · simp [hx0, hx1]
    have hterm : ∀ r : Fin k,
        ((if i = ⟨2 * r.val, by omega⟩ then (1 : ℝ) else 0) * (if j = ⟨2 * r.val + 1, by omega⟩ then 1 else 0) -
         (if j = ⟨2 * r.val, by omega⟩ then 1 else 0) * (if i = ⟨2 * r.val + 1, by omega⟩ then 1 else 0)) *
        ((if a = ⟨2 * r.val, by omega⟩ then 1 else 0) * (if b = ⟨2 * r.val + 1, by omega⟩ then 1 else 0) -
         (if b = ⟨2 * r.val, by omega⟩ then 1 else 0) * (if a = ⟨2 * r.val + 1, by omega⟩ then 1 else 0)) =
        if i.val / 2 = r.val ∧ j.val / 2 = r.val ∧ a.val / 2 = r.val ∧ b.val / 2 = r.val ∧ i ≠ j ∧ a ≠ b then
          if i = a then 1 else -1
        else 0 := by
      intro r
      rw [hpair_val r i j, hpair_val r a b]
      by_cases hcond : i.val / 2 = r.val ∧ j.val / 2 = r.val ∧ a.val / 2 = r.val ∧ b.val / 2 = r.val ∧ i ≠ j ∧ a ≠ b
      · have h1 : i.val / 2 = r.val ∧ j.val / 2 = r.val ∧ i ≠ j := ⟨hcond.1, hcond.2.1, hcond.2.2.2.2.1⟩
        have h2 : a.val / 2 = r.val ∧ b.val / 2 = r.val ∧ a ≠ b := ⟨hcond.2.2.1, hcond.2.2.2.1, hcond.2.2.2.2.2⟩
        simp only [if_pos hcond, if_pos h1, if_pos h2]
        rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi <;>
          rcases Nat.mod_two_eq_zero_or_one a.val with ha | ha
        · have heq : i = a := Fin.ext (by omega)
          simp [ha, heq]
        · have hne : i ≠ a := fun h => by have := congrArg Fin.val h; omega
          simp [hi, ha, hne]
        · have hne : i ≠ a := fun h => by have := congrArg Fin.val h; omega
          simp [hi, ha, hne]
        · have heq : i = a := Fin.ext (by omega)
          simp [ha, heq]
      · rw [if_neg hcond]
        by_cases h1 : i.val / 2 = r.val ∧ j.val / 2 = r.val ∧ i ≠ j
        · have h2 : ¬ (a.val / 2 = r.val ∧ b.val / 2 = r.val ∧ a ≠ b) := fun h2 =>
            hcond ⟨h1.1, h1.2.1, h2.1, h2.2.1, h1.2.2, h2.2.2⟩
          simp [h1, h2]
        · simp [h1]
    simp_rw [hterm]
    by_cases h : i.val / 2 = j.val / 2 ∧ a.val / 2 = b.val / 2 ∧ i.val / 2 = a.val / 2 ∧ i ≠ j ∧ a ≠ b
    · rw [if_pos h]
      rw [Finset.sum_eq_single ⟨i.val / 2, by omega⟩]
      · simp [h.1.symm, h.2.1, h.2.2.2.1, h.2.2.2.2]
        have : b.val / 2 = i.val / 2 := by omega
        simp [this]
      · intro r _ hr
        have hne : i.val / 2 ≠ r.val := fun h' => hr (Fin.ext h'.symm)
        simp [hne]
      · intro hn; exact absurd (Finset.mem_univ _) hn
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [if_neg]
      intro hr; apply h; exact ⟨by omega, by omega, by omega, hr.2.2.2.2.1, hr.2.2.2.2.2⟩
  -- Now prove every term in eulerFn k R₀ is ≥ 0, and the (1, 1) term is 1!
  have hterm_nonneg : ∀ (σ τ : Equiv.Perm (Fin (2 * k))),
      0 ≤ ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
        ∏ s : Fin k, R₀.1 (σ ⟨2 * s.val, by omega⟩) (σ ⟨2 * s.val + 1, by omega⟩)
          (τ ⟨2 * s.val, by omega⟩) (τ ⟨2 * s.val + 1, by omega⟩) := by
    intro σ τ
    by_cases hmatch : ∀ s : Fin k,
        (σ ⟨2 * s.val, by omega⟩).val / 2 = (σ ⟨2 * s.val + 1, by omega⟩).val / 2 ∧
        (τ ⟨2 * s.val, by omega⟩).val / 2 = (τ ⟨2 * s.val + 1, by omega⟩).val / 2 ∧
        (σ ⟨2 * s.val, by omega⟩).val / 2 = (τ ⟨2 * s.val, by omega⟩).val / 2
    · -- Then τ = σ * ∏_{s : σ(2s) ≠ τ(2s)} swap(2s, 2s+1)!
      let S : Finset (Fin k) := Finset.univ.filter (fun s : Fin k =>
        σ ⟨2 * s.val, by omega⟩ ≠ τ ⟨2 * s.val, by omega⟩)
      have hprod_val :
          ∏ s : Fin k, R₀.1 (σ ⟨2 * s.val, by omega⟩) (σ ⟨2 * s.val + 1, by omega⟩)
            (τ ⟨2 * s.val, by omega⟩) (τ ⟨2 * s.val + 1, by omega⟩) =
          (-1 : ℝ) ^ S.card := by
        have hfac : ∀ s : Fin k,
            R₀.1 (σ ⟨2 * s.val, by omega⟩) (σ ⟨2 * s.val + 1, by omega⟩)
              (τ ⟨2 * s.val, by omega⟩) (τ ⟨2 * s.val + 1, by omega⟩) =
            if σ ⟨2 * s.val, by omega⟩ ≠ τ ⟨2 * s.val, by omega⟩ then (-1 : ℝ) else 1 := by
          intro s
          rw [hR₀]
          have hne1 : σ ⟨2 * s.val, by omega⟩ ≠ σ ⟨2 * s.val + 1, by omega⟩ :=
            fun h => by have := congrArg Fin.val (σ.injective h); dsimp at this; omega
          have hne2 : τ ⟨2 * s.val, by omega⟩ ≠ τ ⟨2 * s.val + 1, by omega⟩ :=
            fun h => by have := congrArg Fin.val (τ.injective h); dsimp at this; omega
          rw [if_pos ⟨(hmatch s).1, (hmatch s).2.1, (hmatch s).2.2, hne1, hne2⟩]
          by_cases heq : σ ⟨2 * s.val, by omega⟩ = τ ⟨2 * s.val, by omega⟩ <;> simp [heq]
        simp_rw [hfac]
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      -- Compute σ⁻¹ * τ as a product of swaps on S!
      let sw : Fin k → Equiv.Perm (Fin (2 * k)) := fun s =>
        Equiv.swap ⟨2 * s.val, by omega⟩ ⟨2 * s.val + 1, by omega⟩
      have hsw_comm : ∀ s₁ s₂ : Fin k, sw s₁ * sw s₂ = sw s₂ * sw s₁ := by
        intro s₁ s₂
        by_cases h : s₁ = s₂
        · subst h; rfl
        · apply Equiv.ext; intro i
          simp only [Equiv.Perm.mul_apply, sw]
          have hne : s₁.val ≠ s₂.val := fun h' => h (Fin.ext h')
          by_cases h1 : i = ⟨2 * s₁.val, by omega⟩
          · subst h1
            have a1 : (⟨2 * s₁.val, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * s₂.val, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
            have a2 : (⟨2 * s₁.val, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * s₂.val + 1, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
            have a3 : (⟨2 * s₁.val + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * s₂.val, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
            have a4 : (⟨2 * s₁.val + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * s₂.val + 1, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
            simp [Equiv.swap_apply_of_ne_of_ne, a1, a2, a3, a4]
          · by_cases h2 : i = ⟨2 * s₁.val + 1, by omega⟩
            · subst h2
              have a1 : (⟨2 * s₁.val + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * s₂.val, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
              have a2 : (⟨2 * s₁.val + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * s₂.val + 1, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
              have a3 : (⟨2 * s₁.val, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * s₂.val, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
              have a4 : (⟨2 * s₁.val, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * s₂.val + 1, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
              simp [Equiv.swap_apply_of_ne_of_ne, a1, a2, a3, a4]
            · by_cases h3 : i = ⟨2 * s₂.val, by omega⟩
              · subst h3
                have a1 : (⟨2 * s₂.val + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * s₁.val, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
                have a2 : (⟨2 * s₂.val + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * s₁.val + 1, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
                simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, a1, a2]
              · by_cases h4 : i = ⟨2 * s₂.val + 1, by omega⟩
                · subst h4
                  have a1 : (⟨2 * s₂.val, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * s₁.val, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
                  have a2 : (⟨2 * s₂.val, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * s₁.val + 1, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
                  simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, a1, a2]
                · simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h4]
      -- Define product of swaps over a Finset via Finset.noncommProd
      have hcomm : Set.Pairwise (S : Set (Fin k)) fun a b => Commute (sw a) (sw b) :=
        fun a _ b _ _ => hsw_comm a b
      let P : Equiv.Perm (Fin (2 * k)) := S.noncommProd sw hcomm
      have hP_apply : ∀ (U : Finset (Fin k)) (hU : Set.Pairwise (U : Set (Fin k)) fun a b => Commute (sw a) (sw b))
          (s : Fin k),
          U.noncommProd sw hU ⟨2 * s.val, by omega⟩ =
            (if s ∈ U then ⟨2 * s.val + 1, by omega⟩ else ⟨2 * s.val, by omega⟩) ∧
          U.noncommProd sw hU ⟨2 * s.val + 1, by omega⟩ =
            (if s ∈ U then ⟨2 * s.val, by omega⟩ else ⟨2 * s.val + 1, by omega⟩) := by
        intro U hU s
        induction U using Finset.cons_induction with
        | empty => simp
        | cons a U ha ih =>
          rw [Finset.noncommProd_cons]
          have ih' := ih (hU.mono (by intro x hx; exact Finset.mem_cons_of_mem hx))
          by_cases hsa : s = a
          · subst hsa
            simp only [Finset.mem_cons_self, ite_true, Equiv.Perm.mul_apply, ih'.1, ih'.2, if_neg ha]
            simp [sw]
          · simp only [Finset.mem_cons, hsa, false_or, Equiv.Perm.mul_apply, ih'.1, ih'.2]
            have hne : s.val ≠ a.val := fun h => hsa (Fin.ext h)
            have a1 : (⟨2 * s.val, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * a.val, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
            have a2 : (⟨2 * s.val, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * a.val + 1, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
            have a3 : (⟨2 * s.val + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * a.val, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
            have a4 : (⟨2 * s.val + 1, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * a.val + 1, by omega⟩ := by intro e; have := congrArg Fin.val e; dsimp at this; omega
            by_cases hsU : s ∈ U <;> simp [hsU, sw, Equiv.swap_apply_of_ne_of_ne, a1, a2, a3, a4]
      have hτ_eq : τ = σ * P := by
        apply Equiv.ext; intro i
        let s : Fin k := ⟨i.val / 2, by omega⟩
        have hpair : ∀ x y : Fin (2 * k), x.val / 2 = y.val / 2 → x ≠ y →
            ∀ z : Fin (2 * k), z.val / 2 = x.val / 2 → z = x ∨ z = y := by
          intro x y hxy hne z hz
          have h1 : x.val = y.val ∨ x.val + 1 = y.val ∨ y.val + 1 = x.val := by omega
          have h2 : z.val = x.val ∨ z.val = y.val := by omega
          rcases h2 with h2 | h2
          · left; exact Fin.ext h2
          · right; exact Fin.ext h2
        have hneσ : σ ⟨2 * s.val, by omega⟩ ≠ σ ⟨2 * s.val + 1, by omega⟩ :=
          fun h => by have := congrArg Fin.val (σ.injective h); dsimp at this; omega
        have hneτ : τ ⟨2 * s.val, by omega⟩ ≠ τ ⟨2 * s.val + 1, by omega⟩ :=
          fun h => by have := congrArg Fin.val (τ.injective h); dsimp at this; omega
        have hτ0 := hpair (σ ⟨2 * s.val, by omega⟩) (σ ⟨2 * s.val + 1, by omega⟩)
          (hmatch s).1 hneσ (τ ⟨2 * s.val, by omega⟩) (hmatch s).2.2.symm
        have hτ1 := hpair (σ ⟨2 * s.val, by omega⟩) (σ ⟨2 * s.val + 1, by omega⟩)
          (hmatch s).1 hneσ (τ ⟨2 * s.val + 1, by omega⟩) ((hmatch s).2.1.symm.trans (hmatch s).2.2.symm)
        rcases Nat.mod_two_eq_zero_or_one i.val with hm | hm
        · have hi : i = ⟨2 * s.val, by omega⟩ := Fin.ext (by simp [s]; omega)
          rw [hi, Equiv.Perm.mul_apply, (hP_apply S hcomm s).1]
          by_cases hsS : s ∈ S
          · rw [if_pos hsS]
            have hne : σ ⟨2 * s.val, by omega⟩ ≠ τ ⟨2 * s.val, by omega⟩ := (Finset.mem_filter.mp hsS).2
            rcases hτ0 with h | h
            · exact absurd h.symm hne
            · exact h
          · rw [if_neg hsS]
            have heq : σ ⟨2 * s.val, by omega⟩ = τ ⟨2 * s.val, by omega⟩ := by
              by_contra h; exact hsS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact heq.symm
        · have hi : i = ⟨2 * s.val + 1, by omega⟩ := Fin.ext (by simp [s]; omega)
          rw [hi, Equiv.Perm.mul_apply, (hP_apply S hcomm s).2]
          by_cases hsS : s ∈ S
          · rw [if_pos hsS]
            have hne : σ ⟨2 * s.val, by omega⟩ ≠ τ ⟨2 * s.val, by omega⟩ := (Finset.mem_filter.mp hsS).2
            have hτ0' : τ ⟨2 * s.val, by omega⟩ = σ ⟨2 * s.val + 1, by omega⟩ :=
              hτ0.resolve_left (Ne.symm hne)
            rcases hτ1 with h | h
            · exact h
            · exact absurd (h.trans hτ0'.symm) hneτ.symm
          · rw [if_neg hsS]
            have heq : σ ⟨2 * s.val, by omega⟩ = τ ⟨2 * s.val, by omega⟩ := by
              by_contra h; exact hsS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            rcases hτ1 with h | h
            · exact absurd (h.trans heq) hneτ.symm
            · exact h
      -- Compute sign(P) = (-1)^S.card
      have hsignP : ((Equiv.Perm.sign P : ℤ) : ℝ) = (-1 : ℝ) ^ S.card := by
        have haux : ∀ (U : Finset (Fin k)) (hU : Set.Pairwise (U : Set (Fin k)) fun a b => Commute (sw a) (sw b)),
            ((Equiv.Perm.sign (U.noncommProd sw hU) : ℤ) : ℝ) = (-1 : ℝ) ^ U.card := by
          intro U hU
          induction U using Finset.cons_induction with
          | empty => simp
          | cons a U ha ih =>
            rw [Finset.noncommProd_cons, map_mul, Finset.card_cons, pow_succ', Units.val_mul,
              Int.cast_mul, ih (hU.mono (by intro x hx; exact Finset.mem_cons_of_mem hx))]
            have hne : (⟨2 * a.val, by omega⟩ : Fin (2 * k)) ≠ ⟨2 * a.val + 1, by omega⟩ := by
              intro e; have := congrArg Fin.val e; dsimp at this; omega
            rw [Equiv.Perm.sign_swap hne]
            simp
        exact haux S hcomm
      rw [hprod_val, hτ_eq, map_mul, Units.val_mul, Int.cast_mul, hsignP]
      have hsq1 : (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      have hsq2 : ((-1 : ℝ) ^ S.card) * ((-1 : ℝ) ^ S.card) = 1 := by
        rw [← mul_pow]; simp
      calc
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ S.card) * (-1 : ℝ) ^ S.card
          = (((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ)) *
              ((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card) := by ring
        _ = 1 := by rw [hsq1, hsq2, mul_one]
        _ ≥ 0 := by norm_num
    · push Not at hmatch
      rcases hmatch with ⟨s, hs⟩
      have h0 : R₀.1 (σ ⟨2 * s.val, by omega⟩) (σ ⟨2 * s.val + 1, by omega⟩)
          (τ ⟨2 * s.val, by omega⟩) (τ ⟨2 * s.val + 1, by omega⟩) = 0 := by
        rw [hR₀, if_neg]
        intro ⟨h1, h2, h3, _, _⟩
        exact hs h1 h2 h3
      have hprod0 : ∏ r : Fin k, R₀.1 (σ ⟨2 * r.val, by omega⟩) (σ ⟨2 * r.val + 1, by omega⟩)
          (τ ⟨2 * r.val, by omega⟩) (τ ⟨2 * r.val + 1, by omega⟩) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s) h0
      rw [hprod0, mul_zero]
  have hone :
      ((Equiv.Perm.sign (1 : Equiv.Perm (Fin (2 * k))) : ℤ) : ℝ) *
      ((Equiv.Perm.sign (1 : Equiv.Perm (Fin (2 * k))) : ℤ) : ℝ) *
      ∏ s : Fin k, R₀.1 ((1 : Equiv.Perm (Fin (2 * k))) ⟨2 * s.val, by omega⟩)
        ((1 : Equiv.Perm (Fin (2 * k))) ⟨2 * s.val + 1, by omega⟩)
        ((1 : Equiv.Perm (Fin (2 * k))) ⟨2 * s.val, by omega⟩)
        ((1 : Equiv.Perm (Fin (2 * k))) ⟨2 * s.val + 1, by omega⟩) = 1 := by
    simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
    refine Finset.prod_eq_one fun s _ => ?_
    rw [hR₀, if_pos]
    · simp
    · refine ⟨by dsimp; omega, by dsimp; omega, rfl, ?_, ?_⟩ <;>
        (intro e; have := congrArg Fin.val e; dsimp at this; omega)
  have hge1 : 1 ≤ eulerFn k R₀ := by
    unfold eulerFn
    rw [eval_eulerPoly]
    have h1 : (∑ τ : Equiv.Perm (Fin (2 * k)),
        ((Equiv.Perm.sign (1 : Equiv.Perm (Fin (2 * k))) : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
        ∏ s : Fin k, R₀.1 ((1 : Equiv.Perm (Fin (2 * k))) ⟨2 * s.val, by omega⟩)
          ((1 : Equiv.Perm (Fin (2 * k))) ⟨2 * s.val + 1, by omega⟩)
          (τ ⟨2 * s.val, by omega⟩) (τ ⟨2 * s.val + 1, by omega⟩)) ≤
        ∑ σ : Equiv.Perm (Fin (2 * k)), ∑ τ : Equiv.Perm (Fin (2 * k)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
          ∏ s : Fin k, R₀.1 (σ ⟨2 * s.val, by omega⟩) (σ ⟨2 * s.val + 1, by omega⟩)
            (τ ⟨2 * s.val, by omega⟩) (τ ⟨2 * s.val + 1, by omega⟩) :=
      Finset.single_le_sum (fun σ _ => Finset.sum_nonneg fun τ _ => hterm_nonneg σ τ) (Finset.mem_univ 1)
    have h2 : 1 ≤ ∑ τ : Equiv.Perm (Fin (2 * k)),
        ((Equiv.Perm.sign (1 : Equiv.Perm (Fin (2 * k))) : ℤ) : ℝ) * ((Equiv.Perm.sign τ : ℤ) : ℝ) *
        ∏ s : Fin k, R₀.1 ((1 : Equiv.Perm (Fin (2 * k))) ⟨2 * s.val, by omega⟩)
          ((1 : Equiv.Perm (Fin (2 * k))) ⟨2 * s.val + 1, by omega⟩)
          (τ ⟨2 * s.val, by omega⟩) (τ ⟨2 * s.val + 1, by omega⟩) := by
      rw [← hone]
      exact Finset.single_le_sum (fun τ _ => hterm_nonneg 1 τ) (Finset.mem_univ 1)
    exact h2.trans h1
  intro h0
  have := congr_fun h0 R₀
  simp at this
  linarith

lemma finrank_ker_resMap_eq_one {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℝ (LinearMap.ker (resMap (m := 2 * k - 1) (n := 2 * k) (k := k) (by omega))) = 1 := by
  have hle := finrank_ker_resMap_le_one hk
  let e : Submodule.span ℝ (InvSet (2 * k) k) :=
    ⟨eulerFn k, Submodule.subset_span (eulerFn_mem_InvSet k)⟩
  have he_ker : e ∈ LinearMap.ker (resMap (m := 2 * k - 1) (n := 2 * k) (k := k) (by omega)) := by
    rw [LinearMap.mem_ker]
    ext R
    exact eulerFn_vanish_ext hk R
  have he_ne : (⟨e, he_ker⟩ : LinearMap.ker (resMap (m := 2 * k - 1) (n := 2 * k) (k := k) (by omega))) ≠ 0 := by
    intro h0
    exact eulerFn_ne_zero hk (congrArg (fun x => x.1.1) h0)
  have hpos : 1 ≤ Module.finrank ℝ (LinearMap.ker (resMap (m := 2 * k - 1) (n := 2 * k) (k := k) (by omega))) := by
    let ι : ℝ →ₗ[ℝ] LinearMap.ker (resMap (m := 2 * k - 1) (n := 2 * k) (k := k) (by omega)) :=
      LinearMap.toSpanSingleton ℝ _ ⟨e, he_ker⟩
    have hinj : Function.Injective ι := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      exact (smul_eq_zero.mp hc).resolve_right he_ne
    simpa using LinearMap.finrank_le_finrank_of_injective hinj
  omega

end OMA.P_mo_237687

theorem OMA.solution : type_of% @OMA.S_mo_237687.main := by
  intro k n hk hnk
  unfold D
  -- Step 1: D k n = D k (2 * k) via bijective resMap
  have hbij : Function.Bijective (OMA.P_mo_237687.resMap (m := 2 * k) (n := n) (k := k) hnk) :=
    ⟨OMA.P_mo_237687.resMap_injective hnk, OMA.P_mo_237687.resMap_surjective hnk⟩
  have h1 : Module.finrank ℝ (Submodule.span ℝ (InvSet n k)) =
      Module.finrank ℝ (Submodule.span ℝ (InvSet (2 * k) k)) :=
    (LinearEquiv.ofBijective _ hbij).finrank_eq
  -- Step 2: D k (2 * k) = D k (2 * k - 1) + 1 via rank-nullity on resMap (2*k - 1 ≤ 2*k)
  let f := OMA.P_mo_237687.resMap (m := 2 * k - 1) (n := 2 * k) (k := k) (by omega)
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = ⊤ :=
    LinearMap.range_eq_top.mpr (OMA.P_mo_237687.resMap_surjective (by omega))
  dsimp only [f] at hrn
  rw [hrange, finrank_top, OMA.P_mo_237687.finrank_ker_resMap_eq_one hk] at hrn
  omega

