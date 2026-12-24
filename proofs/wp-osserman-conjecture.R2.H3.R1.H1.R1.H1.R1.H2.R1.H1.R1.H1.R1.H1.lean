import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-
Dimension 16, three tangent Jacobi eigenvalues, one of multiplicity two: its eigenplane field has a
frame of two linear vector fields.

* Duality: J(u) w = t w for orthogonal unit vectors gives J(w) u = t u (first-order argument). So the
  great circle through u and a unit vector w of the eigenplane of u stays tangent to the eigenplanes.
* Parity: a continuous frame of the eigenplanes over the closed hemisphere can be made even, odd or of
  mixed parity. The winding number of the great circles excludes the even and the mixed case. No
  degree theory and no Borsuk-Ulam theorem is needed.
* Factorization: odd polynomial approximation, unique factorization and a descent over C[X] write the
  quartic eigenprojection as P P + Q Q with homogeneous P, Q of odd degree at most two.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T0

open Set Matrix

abbrev V := Fin 16 → ℝ

def S : Set V := {u | u ⬝ᵥ u = 1}

lemma mem_S {u : V} : u ∈ S ↔ u ⬝ᵥ u = 1 := Iff.rfl

lemma neg_S {u : V} (h : u ∈ S) : -u ∈ S := by
  rw [mem_S] at *; simpa using h

lemma cont_dot : Continuous fun p : V × V => p.1 ⬝ᵥ p.2 := by
  unfold dotProduct; fun_prop

lemma con_dot {X : Type*} [TopologicalSpace X] {s : Set X} {f g : X → V} (hf : ContinuousOn f s)
    (hg : ContinuousOn g s) : ContinuousOn (fun x => f x ⬝ᵥ g x) s :=
  cont_dot.comp_continuousOn (hf.prodMk hg)

lemma closed_S : IsClosed S :=
  isClosed_eq (cont_dot.comp (continuous_id.prodMk continuous_id)) continuous_const

lemma compact_S : IsCompact S := by
  refine Metric.isCompact_of_isClosed_isBounded closed_S ?_
  refine (Metric.isBounded_closedBall (x := (0 : V)) (r := 1)).subset fun u hu => ?_
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : u i * u i ≤ ∑ j, u j * u j :=
    Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h1 : ∑ j, u j * u j = 1 := hu
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

/-- radial normalization -/
noncomputable def nz (x : V) : V := (√(x ⬝ᵥ x))⁻¹ • x

lemma dot_self_pos {x : V} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have h : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  exact lt_of_le_of_ne h fun h0 => hx (dotProduct_self_eq_zero.1 h0.symm)

lemma nz_mem {x : V} (hx : 0 < x ⬝ᵥ x) : nz x ∈ S := by
  rw [mem_S, nz, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv, Real.mul_self_sqrt hx.le, inv_mul_cancel₀ hx.ne']

lemma nz_neg (x : V) : nz (-x) = -nz x := by
  simp [nz]

lemma nz_of_mem {x : V} (hx : x ∈ S) : nz x = x := by
  rw [mem_S] at hx
  simp [nz, hx]

lemma con_nz {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → V} (hf : ContinuousOn f s)
    (h0 : ∀ x ∈ s, 0 < f x ⬝ᵥ f x) : ContinuousOn (fun x => nz (f x)) s := by
  have h1 : ContinuousOn (fun x => √(f x ⬝ᵥ f x)) s :=
    Real.continuous_sqrt.comp_continuousOn (con_dot hf hf)
  have h2 : ContinuousOn (fun x => (√(f x ⬝ᵥ f x))⁻¹) s :=
    h1.inv₀ fun x hx => (Real.sqrt_pos.2 (h0 x hx)).ne'
  exact h2.smul hf

/-- A function continuous on a closed half of a symmetric set glues with its reflection. -/
lemma glue {Y : Type*} [TopologicalSpace Y] {A : Set V} (hA : ∀ u ∈ A, -u ∈ A) (i : Fin 16)
    (τ : Y → Y) (hτ : Continuous τ) (hττ : ∀ y, τ (τ y) = y) (f : V → Y)
    (hf : ContinuousOn f (A ∩ {u | 0 ≤ u i})) (h : ∀ u ∈ A, u i = 0 → f (-u) = τ (f u)) :
    ∃ σ : V → Y, ContinuousOn σ A ∧ (∀ u ∈ A, σ (-u) = τ (σ u)) ∧
      ∀ u, 0 ≤ u i → σ u = f u := by
  classical
  let σ : V → Y := fun u => if 0 ≤ u i then f u else τ (f (-u))
  have h1 : ∀ u, 0 ≤ u i → σ u = f u := fun u hu => by simp [σ, hu]
  have h2 : ∀ u ∈ A, u i ≤ 0 → σ u = τ (f (-u)) := by
    intro u hu hi
    by_cases h0 : u i = 0
    · rw [h1 u h0.ge, h u hu h0, hττ]
    · have : ¬ 0 ≤ u i := fun h' => h0 (le_antisymm hi h')
      simp [σ, this]
  have hci : Continuous fun u : V => u i := continuous_apply i
  refine ⟨σ, ?_, ?_, h1⟩
  · have hU : A = (A ∩ {u | 0 ≤ u i}) ∪ (A ∩ {u | u i ≤ 0}) := by
      ext u; constructor
      · intro hu
        rcases le_total 0 (u i) with h | h
        · exact Or.inl ⟨hu, h⟩
        · exact Or.inr ⟨hu, h⟩
      · rintro (h | h) <;> exact h.1
    have c1 : ContinuousOn σ (A ∩ {u | 0 ≤ u i}) := hf.congr fun u hu => h1 u hu.2
    have c2 : ContinuousOn σ (A ∩ {u | u i ≤ 0}) := by
      refine (hτ.comp_continuousOn (hf.comp continuous_neg.continuousOn ?_)).congr
        fun u hu => h2 u hu.1 hu.2
      intro u hu
      exact ⟨hA u hu.1, by simpa using hu.2⟩
    intro u hu
    have e1 : ContinuousWithinAt σ (A ∩ {u | 0 ≤ u i}) u := by
      by_cases hi : 0 ≤ u i
      · exact c1 u ⟨hu, hi⟩
      · refine continuousWithinAt_of_notMem_closure fun hc => hi ?_
        exact (closure_minimal inter_subset_right (isClosed_le continuous_const hci)) hc
    have e2 : ContinuousWithinAt σ (A ∩ {u | u i ≤ 0}) u := by
      by_cases hi : u i ≤ 0
      · exact c2 u ⟨hu, hi⟩
      · refine continuousWithinAt_of_notMem_closure fun hc => hi ?_
        exact (closure_minimal inter_subset_right (isClosed_le hci continuous_const)) hc
    rw [hU]
    exact e1.union e2
  · intro u hu
    rcases le_total 0 (u i) with hi | hi
    · rw [h1 u hi, h2 (-u) (hA u hu) (by simpa using hi), neg_neg]
    · rw [h1 (-u) (by simpa using hi), h2 u hu hi, hττ]

/-- Clopen continuation along the unit interval. -/
lemma march {X M : Type*} [PseudoMetricSpace X] [CompactSpace X] [PseudoMetricSpace M]
    (Φ : unitInterval × X → M) (hΦ : Continuous Φ) {ε : ℝ} (hε : 0 < ε) (T : unitInterval → Prop)
    (h0 : T 0) (step : ∀ t t', (∀ x, dist (Φ (t, x)) (Φ (t', x)) < ε) → T t → T t') : T 1 := by
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hΦ) ε hε
  have key : ∀ t t', dist t t' < δ → T t → T t' := by
    intro t t' h
    refine step t t' fun x => hd ?_
    rw [Prod.dist_eq, dist_self]; exact max_lt h hδ
  have ho : IsOpen {t | T t} := Metric.isOpen_iff.2 fun t ht => ⟨δ, hδ, fun s hs =>
    key t s (by rw [dist_comm]; exact hs) ht⟩
  have hc : IsClosed {t | T t} := by
    rw [← isOpen_compl_iff]
    exact Metric.isOpen_iff.2 fun t ht => ⟨δ, hδ, fun s hs h' => ht (key s t hs h')⟩
  have := IsClopen.eq_univ ⟨hc, ho⟩ ⟨0, h0⟩
  have h1 : (1 : unitInterval) ∈ {t | T t} := by rw [this]; trivial
  exact h1

lemma ext_on {Y : Type*} [TopologicalSpace Y] [Inhabited Y] {K : Set V} (s : ↥K → Y)
    (hs : Continuous s) : ∃ f : V → Y, ContinuousOn f K ∧ ∀ (u) (h : u ∈ K), f u = s ⟨u, h⟩ := by
  classical
  refine ⟨fun u => if h : u ∈ K then s ⟨u, h⟩ else default, ?_, fun u h => by simp [h]⟩
  rw [continuousOn_iff_continuous_domRestrict]
  convert hs using 1
  funext u
  simp [Set.domRestrict]

/-- The straight contraction to a pole. -/
def ct (i : Fin 16) (t : ℝ) (u : V) : V := (1 - t) • Pi.single i 1 + t • u

lemma ct_pos {i : Fin 16} {t : ℝ} {u : V} (h0 : 0 ≤ t) (h1 : t ≤ 1) (hu : u ∈ S) (hi : 0 ≤ u i) :
    0 < ct i t u ⬝ᵥ ct i t u := by
  have e : ct i t u ⬝ᵥ ct i t u = (1 - t) ^ 2 + 2 * (t * (1 - t) * u i) + t ^ 2 := by
    rw [mem_S] at hu
    simp only [ct, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hu,
      single_one_dotProduct, dotProduct_single_one, smul_eq_mul, Pi.add_apply, Pi.smul_apply,
      Pi.single_eq_same]
    ring
  rw [e]
  have := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) hi
  nlinarith [sq_nonneg (1 - 2 * t)]

lemma ct_one (i : Fin 16) (u : V) : ct i 1 u = u := by simp [ct]
lemma ct_zero (i : Fin 16) (u : V) : ct i 0 u = Pi.single i 1 := by simp [ct]

lemma single_S (i : Fin 16) : (Pi.single i 1 : V) ∈ S := by simp [mem_S]

/-- Homotopy data: a map on a subset of the sphere, pulled back along the contraction. -/
lemma ct_map {M : Type*} [TopologicalSpace M] {A K : Set V} (i : Fin 16) (f : V → M)
    (hf : ContinuousOn f A) (hK : K ⊆ S) (hKi : ∀ u ∈ K, 0 ≤ u i)
    (hKA : ∀ u ∈ K, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → nz (ct i t u) ∈ A) :
    Continuous fun p : unitInterval × ↥K => f (nz (ct i p.1 p.2)) := by
  rw [← continuousOn_univ]
  refine hf.comp (con_nz ?_ ?_) ?_
  · unfold ct; fun_prop
  · intro p _
    exact ct_pos p.1.2.1 p.1.2.2 (hK p.2.2) (hKi _ p.2.2)
  · intro p _
    exact hKA _ p.2.2 _ p.1.2.1 p.1.2.2

lemma int_const {E : Set V} (hE : IsPreconnected E) (f : V → ℝ) (hf : ContinuousOn f E)
    (h : ∀ u ∈ E, ∃ k : ℤ, f u = k) : ∃ k : ℤ, ∀ u ∈ E, f u = k := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | ⟨u₀, h0⟩
  · exact ⟨0, by simp⟩
  choose! k hk using h
  refine ⟨k u₀, fun u hu => ?_⟩
  have hc : ContinuousOn k E := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
    exact hf.congr fun u hu => (hk u hu).symm
  rw [hk u hu, hE.constant hc hu h0]

/-- Lifting a homotopy of unit complex functions through the exponential. -/
lemma lift_march {X : Type*} [PseudoMetricSpace X] [CompactSpace X] (G : unitInterval × X → ℂ)
    (hG : Continuous G) (h1 : ∀ p, ‖G p‖ = 1) (c : ℂ) (h0 : ∀ x, G (0, x) = c) :
    ∃ θ : X → ℝ, Continuous θ ∧ ∀ x, G (1, x) = Complex.exp (θ x * Complex.I) := by
  refine march G hG one_pos
    (fun t => ∃ θ : X → ℝ, Continuous θ ∧ ∀ x, G (t, x) = Complex.exp (θ x * Complex.I)) ?_ ?_
  · refine ⟨fun _ => c.arg, continuous_const, fun x => ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I (G (0, x))
    rw [h1, Complex.ofReal_one, one_mul] at h
    rw [← h0 x, h]
  · rintro t t' hd ⟨θ, hθ, he⟩
    have hs : ∀ s : unitInterval, Continuous fun x : X => G (s, x) := fun s =>
      hG.comp (continuous_const.prodMk continuous_id)
    have hn0 : ∀ x, G (t, x) ≠ 0 := fun x h => by
      have := h1 (t, x); rw [h, norm_zero] at this; exact zero_ne_one this
    have hw : Continuous fun x => G (t', x) / G (t, x) := (hs t').div (hs t) hn0
    have hslit : ∀ x, G (t', x) / G (t, x) ∈ Complex.slitPlane := by
      intro x
      have hx := hd x
      rw [dist_eq_norm] at hx
      have h2 : ‖G (t', x) / G (t, x) - 1‖ < 1 := by
        rw [div_sub_one (hn0 x), norm_div, h1, div_one, norm_sub_rev]
        exact hx
      have h3 := (Complex.abs_re_le_norm _).trans_lt h2
      rw [Complex.sub_re, Complex.one_re, abs_lt] at h3
      exact Or.inl (by linarith [h3.1])
    refine ⟨fun x => θ x + (G (t', x) / G (t, x)).arg,
      hθ.add (continuous_iff_continuousAt.2 fun x =>
        ContinuousAt.comp (f := fun x => G (t', x) / G (t, x))
          (Complex.continuousAt_arg (hslit x)) hw.continuousAt), fun x => ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I (G (t', x) / G (t, x))
    rw [norm_div, h1, h1, div_one, Complex.ofReal_one, one_mul] at h
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, ← he x, h, mul_div_cancel₀ _ (hn0 x)]

/-- Lifting a unit complex function on a closed half of a set through the exponential. -/
lemma lift_half {E : Set V} (hE : E ⊆ S) (hEc : IsClosed E) (i : Fin 16)
    (hct : ∀ u ∈ E, 0 ≤ u i → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → nz (ct i t u) ∈ E)
    (g : V → ℂ) (hg : ContinuousOn g E) (h1 : ∀ u ∈ E, ‖g u‖ = 1) :
    ∃ θ : V → ℝ, ContinuousOn θ (E ∩ {u | 0 ≤ u i}) ∧
      ∀ u ∈ E ∩ {u | 0 ≤ u i}, g u = Complex.exp (θ u * Complex.I) := by
  have hKc : IsCompact (E ∩ {u | 0 ≤ u i}) := compact_S.of_isClosed_subset
    (hEc.inter (isClosed_le continuous_const (continuous_apply i))) fun u hu => hE hu.1
  have : CompactSpace ↥(E ∩ {u | 0 ≤ u i}) := isCompact_iff_compactSpace.1 hKc
  have hΦ := ct_map (K := E ∩ {u | 0 ≤ u i}) i g hg (fun u hu => hE hu.1) (fun u hu => hu.2)
    (fun u hu t h0 h1 => hct u hu.1 hu.2 t h0 h1)
  obtain ⟨θ, hθ, he⟩ := lift_march _ hΦ
    (fun p => h1 _ (hct _ p.2.2.1 p.2.2.2 _ p.1.2.1 p.1.2.2)) (g (nz (Pi.single i 1)))
    (fun x => by
      show g (nz (ct i 0 x)) = _
      rw [ct_zero])
  obtain ⟨f, hf, hfe⟩ := ext_on θ hθ
  refine ⟨f, hf, fun u hu => ?_⟩
  have h2 : g (nz (ct i 1 u)) = Complex.exp (θ ⟨u, hu⟩ * Complex.I) := he ⟨u, hu⟩
  rw [ct_one, nz_of_mem (hE hu.1)] at h2
  rw [h2, hfe u hu]

/-- An orthogonal projection of rank two, as entry conditions. -/
def Proj2 (P : Matrix (Fin 16) (Fin 16) ℝ) : Prop :=
  P.transpose = P ∧ P * P = P ∧ P.trace = 2

/-- An orthonormal pair in the range of P. -/
def Fr (P : Matrix (Fin 16) (Fin 16) ℝ) (a b : V) : Prop :=
  a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = 0 ∧ P.mulVec a = a ∧ P.mulVec b = b

lemma symm_zero {R : Matrix (Fin 16) (Fin 16) ℝ} (h1 : R.transpose = R) (h2 : R * R = R)
    (h3 : R.trace = 0) : R = 0 := by
  have h : (R.transpose * R).trace = 0 := by rw [h1, h2, h3]
  have := (Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A := R)).1
    (by rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact h)
  exact this

lemma vmv_tr (a b : V) : (vecMulVec a b).trace = a ⬝ᵥ b := by
  simp [Matrix.trace, Matrix.diag, vecMulVec_apply, dotProduct]

lemma mulV {P : Matrix (Fin 16) (Fin 16) ℝ} {a : V} (b : V) (h : P.mulVec a = a) :
    P * vecMulVec a b = vecMulVec a b := by
  rw [Matrix.mul_vecMulVec, h]

lemma vMul {P : Matrix (Fin 16) (Fin 16) ℝ} (hP : P.transpose = P) {a : V} (b : V)
    (h : P.mulVec a = a) : vecMulVec b a * P = vecMulVec b a := by
  rw [Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, hP, h]

lemma vv (a b c d : V) : vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- The range of a rank-two projection is spanned by an orthonormal pair. -/
lemma Fr.span {P : Matrix (Fin 16) (Fin 16) ℝ} (hP : Proj2 P) {a b : V} (h : Fr P a b) {v : V}
    (hv : P.mulVec v = v) : v = (v ⬝ᵥ a) • a + (v ⬝ᵥ b) • b := by
  obtain ⟨h1, h2, h3⟩ := hP
  obtain ⟨ha, hb, hab, hPa, hPb⟩ := h
  have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hab
  have hR := symm_zero (R := P - vecMulVec a a - vecMulVec b b)
    (by simp only [Matrix.transpose_sub, Matrix.transpose_vecMulVec, h1])
    (by
      simp only [Matrix.sub_mul, Matrix.mul_sub, h2, mulV _ hPa, mulV _ hPb, vMul h1 _ hPa,
        vMul h1 _ hPb, vv, ha, hb, hab, hba, one_smul, zero_smul]
      abel)
    (by rw [Matrix.trace_sub, Matrix.trace_sub, vmv_tr, vmv_tr, h3, ha, hb]; norm_num)
  have := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℝ => M.mulVec v) hR
  simp only [Matrix.sub_mulVec, hv, Matrix.zero_mulVec] at this
  funext i
  have hi := congrFun this i
  have e : ∀ c : V, (vecMulVec c c).mulVec v i = (v ⬝ᵥ c) * c i := fun c => by
    simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [Pi.sub_apply, e, Pi.zero_apply] at hi
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

lemma nz_dot (x y : V) : nz x ⬝ᵥ y = (√(x ⬝ᵥ x))⁻¹ * (x ⬝ᵥ y) := by
  rw [nz, smul_dotProduct, smul_eq_mul]

/-- Every rank-two projection has an orthonormal pair in its range. -/
lemma Proj2.frame {P : Matrix (Fin 16) (Fin 16) ℝ} (hP : Proj2 P) : ∃ a b : V, Fr P a b := by
  obtain ⟨h1, h2, h3⟩ := hP
  have ex : ∀ M : Matrix (Fin 16) (Fin 16) ℝ, M.trace ≠ 0 → ∃ j, M.col j ≠ 0 := by
    intro M hM
    by_contra hc
    push Not at hc
    exact hM (Finset.sum_eq_zero fun j _ => congrFun (hc j) j)
  have hc : ∀ M : Matrix (Fin 16) (Fin 16) ℝ, P * M = M → ∀ j, P.mulVec (M.col j) = M.col j := by
    intro M hM j
    funext i
    exact congrFun (congrFun hM i) j
  obtain ⟨j, hj⟩ := ex P (by rw [h3]; norm_num)
  set a := nz (P.col j)
  have ha : a ⬝ᵥ a = 1 := nz_mem (dot_self_pos hj)
  have hPa : P.mulVec a = a := by
    simp only [a, nz, Matrix.mulVec_smul, hc P h2 j]
  obtain ⟨k, hk⟩ := ex (P - vecMulVec a a) (by rw [Matrix.trace_sub, vmv_tr, h3, ha]; norm_num)
  have hPk := hc (P - vecMulVec a a) (by rw [Matrix.mul_sub, h2, mulV _ hPa]) k
  have hak : (P - vecMulVec a a).col k ⬝ᵥ a = 0 := by
    have e : a ᵥ* (P - vecMulVec a a) = 0 := by
      rw [Matrix.vecMul_sub, ← Matrix.mulVec_transpose, h1, hPa, Matrix.vecMul_vecMulVec, ha,
        one_smul, sub_self]
    have := congrFun e k
    rw [dotProduct_comm]
    exact this
  refine ⟨a, nz ((P - vecMulVec a a).col k), ha, nz_mem (dot_self_pos hk), ?_, hPa, ?_⟩
  · rw [dotProduct_comm, nz_dot, hak, mul_zero]
  · simp only [nz, Matrix.mulVec_smul, hPk]

lemma abs_le_one {a : V} (h : a ⬝ᵥ a = 1) (i : Fin 16) : |a i| ≤ 1 := by
  have h2 : a i * a i ≤ ∑ j, a j * a j :=
    Finset.single_le_sum (f := fun j => a j * a j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
  have h1 : ∑ j, a j * a j = 1 := h
  rw [abs_le]
  constructor <;> nlinarith

lemma small_dot {P P' : Matrix (Fin 16) (Fin 16) ℝ} (hd : ∀ i j, |P' i j - P i j| ≤ 1 / 10000)
    {a b : V} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hPa : P.mulVec a = a) :
    |P'.mulVec a ⬝ᵥ b - a ⬝ᵥ b| ≤ 1 / 10 := by
  have e : P'.mulVec a ⬝ᵥ b - a ⬝ᵥ b = ∑ i, ∑ j, (P' i j - P i j) * a j * b i := by
    conv_lhs => rw [← hPa]
    rw [hPa]
    nth_rewrite 2 [← hPa]
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  have hb1 : ∀ i j, |(P' i j - P i j) * a j * b i| ≤ 1 / 10000 := by
    intro i j
    rw [abs_mul, abs_mul]
    have h1 := hd i j
    have h2 := abs_le_one ha j
    have h3 := abs_le_one hb i
    calc |P' i j - P i j| * |a j| * |b i| ≤ 1 / 10000 * 1 * 1 := by gcongr
      _ = 1 / 10000 := by norm_num
  calc _ ≤ ∑ i : Fin 16, |∑ j, (P' i j - P i j) * a j * b i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 16, ∑ j : Fin 16, (1 / 10000 : ℝ) :=
      Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ => hb1 i j)
    _ ≤ 1 / 10 := by simp; norm_num

/-- Transport of a frame to a nearby projection by projection and Gram-Schmidt. -/
lemma fr_step {P P' : Matrix (Fin 16) (Fin 16) ℝ} (hP' : P' * P' = P')
    (hd : ∀ i j, |P' i j - P i j| ≤ 1 / 10000) {a b : V} (h : Fr P a b) :
    0 < P'.mulVec a ⬝ᵥ P'.mulVec a ∧
    0 < (P'.mulVec b - (P'.mulVec b ⬝ᵥ nz (P'.mulVec a)) • nz (P'.mulVec a)) ⬝ᵥ
      (P'.mulVec b - (P'.mulVec b ⬝ᵥ nz (P'.mulVec a)) • nz (P'.mulVec a)) ∧
    Fr P' (nz (P'.mulVec a))
      (nz (P'.mulVec b - (P'.mulVec b ⬝ᵥ nz (P'.mulVec a)) • nz (P'.mulVec a))) := by
  obtain ⟨ha, hb, hab, hPa, hPb⟩ := h
  have hba : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact hab
  have aa := small_dot hd ha ha hPa
  have ab := small_dot hd ha hb hPa
  have ba := small_dot hd hb ha hPb
  have bb := small_dot hd hb hb hPb
  rw [ha, abs_le] at aa
  rw [hb, abs_le] at bb
  rw [hab, sub_zero, abs_le] at ab
  rw [hba, sub_zero, abs_le] at ba
  have hPP : ∀ v : V, P'.mulVec (P'.mulVec v) = P'.mulVec v := fun v => by
    rw [Matrix.mulVec_mulVec, hP']
  set p := P'.mulVec a with hp
  set q := P'.mulVec b with hq
  have hp0 : p ≠ 0 := by
    intro h; rw [h, zero_dotProduct] at aa; linarith [aa.1]
  have hpp := dot_self_pos hp0
  have hw : q - (q ⬝ᵥ nz p) • nz p ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ : ∃ c : ℝ, q = c • p := by
      refine ⟨(q ⬝ᵥ nz p) * (√(p ⬝ᵥ p))⁻¹, ?_⟩
      have := sub_eq_zero.1 h
      conv_lhs => rw [this]
      conv_lhs => rw [nz]
      rw [smul_smul, nz]
    rw [hc, smul_dotProduct, smul_eq_mul] at ba bb
    have hc1 : |c| ≤ 1 / 5 := by
      rw [abs_le]
      constructor
      · by_contra hh
        push Not at hh
        nlinarith [aa.1, ba.1]
      · by_contra hh
        push Not at hh
        nlinarith [aa.1, ba.2]
    have h4 : |c * (p ⬝ᵥ b)| ≤ 1 / 5 * (1 / 10) := by
      rw [abs_mul]
      have := abs_le.2 ab
      gcongr
    have := abs_le.1 h4
    linarith [bb.1, this.2]
  have hnn : nz p ⬝ᵥ nz p = 1 := nz_mem hpp
  have hPn : P'.mulVec (nz p) = nz p := by simp only [nz, Matrix.mulVec_smul, hp, hPP]
  refine ⟨hpp, dot_self_pos hw, hnn, nz_mem (dot_self_pos hw), ?_, hPn, ?_⟩
  · have h0 : (q - (q ⬝ᵥ nz p) • nz p) ⬝ᵥ nz p = 0 := by
      rw [sub_dotProduct, smul_dotProduct, hnn, smul_eq_mul, mul_one, sub_self]
    rw [dotProduct_comm, nz_dot, h0, mul_zero]
  · rw [nz, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_smul, hPn, hq, hPP]

/-- Frames move along a homotopy of rank-two projections. -/
lemma fr_march {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    (G : unitInterval × X → Fin 16 → Fin 16 → ℝ) (hG : Continuous G)
    (h1 : ∀ p, Proj2 (Matrix.of (G p))) (a₀ b₀ : V) (h0 : ∀ x, Fr (Matrix.of (G (0, x))) a₀ b₀) :
    ∃ a b : X → V, Continuous a ∧ Continuous b ∧ ∀ x, Fr (Matrix.of (G (1, x))) (a x) (b x) := by
  refine march G hG (by norm_num : (0 : ℝ) < 1 / 10000)
    (fun t => ∃ a b : X → V, Continuous a ∧ Continuous b ∧
      ∀ x, Fr (Matrix.of (G (t, x))) (a x) (b x)) ?_ ?_
  · exact ⟨fun _ => a₀, fun _ => b₀, continuous_const, continuous_const, h0⟩
  · rintro t t' hd ⟨a, b, ha, hb, hf⟩
    have hs : Continuous fun x : X => G (t', x) :=
      hG.comp (continuous_const.prodMk continuous_id)
    have hmv : ∀ c : X → V, Continuous c →
        Continuous fun x => (Matrix.of (G (t', x))).mulVec (c x) := by
      intro c hc
      refine continuous_pi fun i => ?_
      have : ∀ j, Continuous fun x => G (t', x) i j := fun j =>
        (continuous_apply j).comp ((continuous_apply i).comp hs)
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
      exact continuous_finset_sum _ fun j _ => (this j).mul ((continuous_apply j).comp hc)
    have hst := fun x => fr_step (P := Matrix.of (G (t, x))) (P' := Matrix.of (G (t', x)))
      (h1 (t', x)).2.1 (fun i j => by
        have h2 := hd x
        rw [dist_comm] at h2
        have h3 := (dist_le_pi_dist (G (t', x) i) (G (t, x) i) j).trans
          ((dist_le_pi_dist (G (t', x)) (G (t, x)) i).trans h2.le)
        rw [Real.dist_eq] at h3
        exact h3) (hf x)
    have cn : ∀ c : X → V, Continuous c → (∀ x, 0 < c x ⬝ᵥ c x) →
        Continuous fun x => nz (c x) := by
      intro c hc h
      rw [← continuousOn_univ]
      exact con_nz hc.continuousOn fun x _ => h x
    have cp := cn _ (hmv a ha) fun x => (hst x).1
    have cd : ∀ c d : X → V, Continuous c → Continuous d → Continuous fun x => c x ⬝ᵥ d x :=
      fun c d hc hd => cont_dot.comp (hc.prodMk hd)
    have cw := cn _ ((hmv b hb).sub ((cd _ _ (hmv b hb) cp).smul cp)) fun x => (hst x).2.1
    exact ⟨_, _, cp, cw, fun x => (hst x).2.2⟩

/-- A frame over the closed upper hemisphere. -/
lemma frame_half (Q : V → Matrix (Fin 16) (Fin 16) ℝ) (hQ : ContinuousOn Q S)
    (hP : ∀ u ∈ S, Proj2 (Q u)) (i : Fin 16) :
    ∃ a b : V → V, ContinuousOn a (S ∩ {u | 0 ≤ u i}) ∧ ContinuousOn b (S ∩ {u | 0 ≤ u i}) ∧
      ∀ u ∈ S ∩ {u | 0 ≤ u i}, Fr (Q u) (a u) (b u) := by
  have hKc : IsCompact (S ∩ {u : V | 0 ≤ u i}) := compact_S.of_isClosed_subset
    (closed_S.inter (isClosed_le continuous_const (continuous_apply i))) fun u hu => hu.1
  have : CompactSpace ↥(S ∩ {u : V | 0 ≤ u i}) := isCompact_iff_compactSpace.1 hKc
  have hq : ContinuousOn (fun u => (fun k l => Q u k l : Fin 16 → Fin 16 → ℝ)) S := by
    refine continuousOn_pi.2 fun k => continuousOn_pi.2 fun l => ?_
    exact (continuous_id.matrix_elem k l).comp_continuousOn hQ
  have hm : ∀ u ∈ S ∩ {u : V | 0 ≤ u i}, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → nz (ct i t u) ∈ S :=
    fun u hu t h0 h1 => nz_mem (ct_pos h0 h1 hu.1 hu.2)
  have hΦ := ct_map (K := S ∩ {u : V | 0 ≤ u i}) i _ hq (fun u hu => hu.1) (fun u hu => hu.2) hm
  obtain ⟨a₀, b₀, h00⟩ := (hP _ (nz_mem (by rw [mem_S.1 (single_S i)]; exact one_pos :
    0 < (Pi.single i 1 : V) ⬝ᵥ Pi.single i 1))).frame
  obtain ⟨a, b, ha, hb, hf⟩ := fr_march _ hΦ
    (fun p => hP _ (hm _ p.2.2 _ p.1.2.1 p.1.2.2)) a₀ b₀
    (fun x => by
      show Fr (Q (nz (ct i 0 x))) a₀ b₀
      rw [ct_zero]; exact h00)
  obtain ⟨a', ha', hae⟩ := ext_on a ha
  obtain ⟨b', hb', hbe⟩ := ext_on b hb
  refine ⟨a', b', ha', hb', fun u hu => ?_⟩
  have h2 : Fr (Q (nz (ct i 1 u))) (a ⟨u, hu⟩) (b ⟨u, hu⟩) := hf ⟨u, hu⟩
  rw [ct_one, nz_of_mem hu.1] at h2
  rw [hae u hu, hbe u hu]
  exact h2

/-- The equator. -/
def Eq0 : Set V := S ∩ {u | u 0 = 0}

lemma neg_E {u : V} (h : u ∈ Eq0) : -u ∈ Eq0 := ⟨neg_S h.1, by
  have : u 0 = 0 := h.2
  simp [this]⟩

lemma pre_sphere (m : ℕ) (hm : 2 ≤ m) :
    IsPreconnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) := by
  refine isPreconnected_sphere ?_ 0 1
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
  exact_mod_cast hm

lemma pre_E : IsPreconnected Eq0 := by
  have h := (pre_sphere 15 (by norm_num)).image
    (fun y => (Fin.cons 0 (fun j => y j) : V)) (by
      refine Continuous.continuousOn (continuous_pi fun j => ?_)
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [Fin.cons_zero]; exact continuous_const
      · simp only [Fin.cons_succ]; fun_prop)
  rw [EuclideanSpace.sphere_zero_eq _ zero_le_one] at h
  convert h using 1
  ext u
  constructor
  · rintro ⟨h1, h2⟩
    have h2 : u 0 = 0 := h2
    refine ⟨WithLp.toLp 2 (fun j => u j.succ), ?_, ?_⟩
    · have h1 : ∑ i, u i * u i = 1 := h1
      rw [Fin.sum_univ_succ, h2] at h1
      simp only [mem_setOf_eq, pow_two]
      linarith
    · funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [h2]
      · simp
  · rintro ⟨y, hy, rfl⟩
    simp only [mem_setOf_eq, pow_two] at hy
    refine ⟨?_, by simp⟩
    show ∑ i, _ = _
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    linarith

lemma pre_F : IsPreconnected (Eq0 ∩ {u | u 1 = 0}) := by
  have h := (pre_sphere 14 (by norm_num)).image
    (fun y => (Fin.cons 0 (Fin.cons 0 (fun j => y j) : Fin 15 → ℝ) : V)) (by
      refine Continuous.continuousOn (continuous_pi fun j => ?_)
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [Fin.cons_zero]; exact continuous_const
      · simp only [Fin.cons_succ]
        refine Fin.cases ?_ (fun l => ?_) k
        · simp only [Fin.cons_zero]; exact continuous_const
        · simp only [Fin.cons_succ]; fun_prop)
  rw [EuclideanSpace.sphere_zero_eq _ zero_le_one] at h
  convert h using 1
  ext u
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h2 : u 0 = 0 := h2
    have h3 : u (Fin.succ 0) = 0 := h3
    refine ⟨WithLp.toLp 2 (fun j => u j.succ.succ), ?_, ?_⟩
    · have h1 : ∑ i, u i * u i = 1 := h1
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h2, h3] at h1
      simp only [mem_setOf_eq, pow_two]
      linarith
    · funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [h2]
      · refine Fin.cases ?_ (fun l => ?_) k
        · simp only [Fin.cons_succ, Fin.cons_zero, h3]
        · simp
  · rintro ⟨y, hy, rfl⟩
    simp only [mem_setOf_eq, pow_two] at hy
    refine ⟨⟨?_, by simp⟩, ?_⟩
    · show ∑ i, _ = _
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      linarith
    · show (Fin.cons 0 (Fin.cons 0 (fun j => y j) : Fin 15 → ℝ) : V) (Fin.succ 0) = 0
      simp only [Fin.cons_succ, Fin.cons_zero]

lemma closed_E : IsClosed Eq0 :=
  closed_S.inter (isClosed_eq (continuous_apply 0) continuous_const)

lemma ct_E : ∀ u ∈ Eq0, 0 ≤ u 1 → ∀ t : ℝ, 0 ≤ t → t ≤ 1 → nz (ct 1 t u) ∈ Eq0 := by
  intro u hu h1 t h0 ht
  refine ⟨nz_mem (ct_pos h0 ht hu.1 h1), ?_⟩
  have h2 : u 0 = 0 := hu.2
  have h3 : (Pi.single 1 1 : V) 0 = 0 := Pi.single_eq_of_ne (by decide) _
  simp [nz, ct, h2, h3]

/-- The transition angle of a frame along the equator. -/
lemma angle (a b : V → V) (ha : ContinuousOn a Eq0) (hb : ContinuousOn b Eq0)
    (Q : V → Matrix (Fin 16) (Fin 16) ℝ) (hP : ∀ u ∈ S, Proj2 (Q u)) (he : ∀ u ∈ S, Q (-u) = Q u)
    (hf : ∀ u ∈ Eq0, Fr (Q u) (a u) (b u)) :
    ∃ θ : V → ℝ, ContinuousOn θ Eq0 ∧
      ((∃ k : ℤ, ∀ u ∈ Eq0, θ (-u) = 2 * Real.pi * k - θ u ∧
          a (-u) = Real.cos (θ u) • a u + Real.sin (θ u) • b u ∧
          b (-u) = -Real.sin (θ u) • a u + Real.cos (θ u) • b u) ∨
        (∀ u ∈ Eq0, θ (-u) = θ u ∧
          a (-u) = Real.cos (θ u) • a u + Real.sin (θ u) • b u ∧
          b (-u) = Real.sin (θ u) • a u + -Real.cos (θ u) • b u)) := by
  have hcn : ∀ c : V → V, ContinuousOn c Eq0 → ContinuousOn (fun u => c (-u)) Eq0 := fun c hc =>
    hc.comp continuous_neg.continuousOn fun u hu => neg_E hu
  obtain ⟨p, hp⟩ : ∃ p : V → ℝ, ∀ u, p u = a (-u) ⬝ᵥ a u := ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : V → ℝ, ∀ u, q u = a (-u) ⬝ᵥ b u := ⟨_, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : V → ℝ, ∀ u, r u = b (-u) ⬝ᵥ a u := ⟨_, fun _ => rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : V → ℝ, ∀ u, s u = b (-u) ⬝ᵥ b u := ⟨_, fun _ => rfl⟩
  have cp : ContinuousOn p Eq0 := (con_dot (hcn a ha) ha).congr fun u _ => hp u
  have cq : ContinuousOn q Eq0 := (con_dot (hcn a ha) hb).congr fun u _ => hq u
  have cr : ContinuousOn r Eq0 := (con_dot (hcn b hb) ha).congr fun u _ => hr u
  have cs : ContinuousOn s Eq0 := (con_dot (hcn b hb) hb).congr fun u _ => hs u
  have pn : ∀ u, p (-u) = p u := fun u => by rw [hp, hp, neg_neg, dotProduct_comm]
  have qn : ∀ u, q (-u) = r u := fun u => by rw [hq, hr, neg_neg, dotProduct_comm]
  have sa : ∀ u ∈ Eq0, a (-u) = p u • a u + q u • b u := fun u hu => by
    rw [hp, hq]
    exact (hf u hu).span (hP u hu.1) (by rw [← he u hu.1]; exact (hf _ (neg_E hu)).2.2.2.1)
  have sb : ∀ u ∈ Eq0, b (-u) = r u • a u + s u • b u := fun u hu => by
    rw [hr, hs]
    exact (hf u hu).span (hP u hu.1) (by rw [← he u hu.1]; exact (hf _ (neg_E hu)).2.2.2.2)
  have dd : ∀ u ∈ Eq0, ∀ x y z w : ℝ,
      (x • a u + y • b u) ⬝ᵥ (z • a u + w • b u) = x * z + y * w := by
    intro u hu x y z w
    obtain ⟨h1, h2, h3, -, -⟩ := hf u hu
    have h4 : b u ⬝ᵥ a u = 0 := by rw [dotProduct_comm]; exact h3
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, h2, h3, h4,
      smul_eq_mul]
    ring
  have e1 : ∀ u ∈ Eq0, p u * p u + q u * q u = 1 := fun u hu => by
    rw [← dd u hu, ← sa u hu]; exact (hf _ (neg_E hu)).1
  have e2 : ∀ u ∈ Eq0, r u * r u + s u * s u = 1 := fun u hu => by
    rw [← dd u hu, ← sb u hu]; exact (hf _ (neg_E hu)).2.1
  have e3 : ∀ u ∈ Eq0, p u * r u + q u * s u = 0 := fun u hu => by
    rw [← dd u hu, ← sa u hu, ← sb u hu]; exact (hf _ (neg_E hu)).2.2.1
  -- the determinant has a constant sign
  have hD : ∀ u ∈ Eq0, p u * s u - q u * r u = 1 ∨ p u * s u - q u * r u = -1 := fun u hu => by
    have : (p u * s u - q u * r u) ^ 2 = 1 := by
      linear_combination (r u * r u + s u * s u) * e1 u hu + e2 u hu
        - (p u * r u + q u * s u) * e3 u hu
    have h2 : (p u * s u - q u * r u - 1) * (p u * s u - q u * r u + 1) = 0 := by
      linear_combination this
    rcases mul_eq_zero.1 h2 with h | h
    · left; linarith
    · right; linarith
  have hDc : (∀ u ∈ Eq0, p u * s u - q u * r u = 1) ∨
      (∀ u ∈ Eq0, p u * s u - q u * r u = -1) := by
    obtain ⟨k, hk⟩ := int_const pre_E (fun u => p u * s u - q u * r u)
      ((cp.mul cs).sub (cq.mul cr)) (fun u hu => by
        rcases hD u hu with h | h
        · exact ⟨1, by rw [h]; norm_num⟩
        · exact ⟨-1, by rw [h]; norm_num⟩)
    rcases Eq0.eq_empty_or_nonempty with h | ⟨u₀, h0⟩
    · left; rw [h]; simp
    · rcases hD u₀ h0 with h | h
      · left; intro u hu; rw [hk u hu, ← hk u₀ h0]; exact h
      · right; intro u hu; rw [hk u hu, ← hk u₀ h0]; exact h
  -- the angle on the closed half of the equator
  obtain ⟨φ, hφ, hφe⟩ := lift_half (E := Eq0) (fun u hu => hu.1) closed_E 1 ct_E
    (fun u => (p u : ℂ) + (q u : ℂ) * Complex.I)
    ((Complex.continuous_ofReal.comp_continuousOn cp).add
      ((Complex.continuous_ofReal.comp_continuousOn cq).mul continuousOn_const))
    (fun u hu => by
      rw [Complex.norm_add_mul_I, pow_two, pow_two, e1 u hu, Real.sqrt_one])
  have hc : ∀ u ∈ Eq0, 0 ≤ u 1 → p u = Real.cos (φ u) := fun u hu h1 => by
    have := congrArg Complex.re (hφe u ⟨hu, h1⟩)
    rw [Complex.exp_ofReal_mul_I_re] at this
    simpa using this
  have hsn : ∀ u ∈ Eq0, 0 ≤ u 1 → q u = Real.sin (φ u) := fun u hu h1 => by
    have := congrArg Complex.im (hφe u ⟨hu, h1⟩)
    rw [Complex.exp_ofReal_mul_I_im] at this
    simpa using this
  have hEn : ∀ u ∈ Eq0, -u ∈ Eq0 := fun u hu => neg_E hu
  have hFn : ∀ u ∈ Eq0 ∩ {u : V | u 1 = 0}, -u ∈ Eq0 ∩ {u : V | u 1 = 0} := fun u hu =>
    ⟨neg_E hu.1, by have : u 1 = 0 := hu.2; simp [this]⟩
  have hFs : ∀ u ∈ Eq0 ∩ {u : V | u 1 = 0}, 0 ≤ u 1 := fun u hu => (hu.2 : u 1 = 0).ge
  have cF : ContinuousOn φ (Eq0 ∩ {u : V | u 1 = 0}) := hφ.mono fun u hu => ⟨hu.1, hFs u hu⟩
  have cFn : ContinuousOn (fun u => φ (-u)) (Eq0 ∩ {u : V | u 1 = 0}) :=
    cF.comp continuous_neg.continuousOn hFn
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rcases hDc with hD1 | hD1
  · have hsp : ∀ u ∈ Eq0, s u = p u := fun u hu => by
      linear_combination -s u * e1 u hu + p u * hD1 u hu + q u * e3 u hu
    have hrq : ∀ u ∈ Eq0, r u = -q u := fun u hu => by
      linear_combination -r u * e1 u hu + p u * e3 u hu - q u * hD1 u hu
    obtain ⟨k, hk⟩ := int_const pre_F (fun u => (φ u + φ (-u)) / (2 * Real.pi))
      ((cF.add cFn).div_const _) (fun u hu => by
        have h1 : Real.cos (φ u + φ (-u)) = 1 := by
          rw [Real.cos_add, ← hc u hu.1 (hFs u hu), ← hc _ (hFn u hu).1 (hFs _ (hFn u hu)),
            ← hsn u hu.1 (hFs u hu), ← hsn _ (hFn u hu).1 (hFs _ (hFn u hu)), pn, qn,
            hrq u hu.1]
          linear_combination e1 u hu.1
        obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
        exact ⟨n, by rw [← hn, mul_div_cancel_right₀ _ hpi]⟩)
    obtain ⟨θ, hθ, hθn, hθe⟩ := glue hEn 1 (fun x : ℝ => 2 * Real.pi * k - x) (by fun_prop)
      (fun y => by ring) φ hφ (fun u hu h1 => by
        have := hk u ⟨hu, h1⟩
        rw [div_eq_iff hpi] at this
        linarith)
    have hcs : ∀ u ∈ Eq0, p u = Real.cos (θ u) ∧ q u = Real.sin (θ u) := by
      intro u hu
      rcases le_total 0 (u 1) with h | h
      · rw [hθe u h]; exact ⟨hc u hu h, hsn u hu h⟩
      · have h' : 0 ≤ (-u) 1 := by simpa using h
        have t1 := hθn (-u) (neg_E hu)
        rw [neg_neg, hθe _ h'] at t1
        have t2 : θ u = k * (2 * Real.pi) - φ (-u) := by rw [t1]; ring
        rw [t2, Real.cos_int_mul_two_pi_sub, Real.sin_int_mul_two_pi_sub, ← hc _ (neg_E hu) h',
          ← hsn _ (neg_E hu) h', pn, qn, hrq u hu]
        simp
    refine ⟨θ, hθ, Or.inl ⟨k, fun u hu => ⟨hθn u hu, ?_, ?_⟩⟩⟩
    · rw [← (hcs u hu).1, ← (hcs u hu).2]; exact sa u hu
    · rw [← (hcs u hu).1, ← (hcs u hu).2, ← hrq u hu]
      conv_rhs => rw [← hsp u hu]
      exact sb u hu
  · have hsp : ∀ u ∈ Eq0, s u = -p u := fun u hu => by
      linear_combination -s u * e1 u hu + p u * hD1 u hu + q u * e3 u hu
    have hrq : ∀ u ∈ Eq0, r u = q u := fun u hu => by
      linear_combination -r u * e1 u hu + p u * e3 u hu - q u * hD1 u hu
    obtain ⟨k, hk⟩ := int_const pre_F (fun u => (φ u - φ (-u)) / (2 * Real.pi))
      ((cF.sub cFn).div_const _) (fun u hu => by
        have h1 : Real.cos (φ u - φ (-u)) = 1 := by
          rw [Real.cos_sub, ← hc u hu.1 (hFs u hu), ← hc _ (hFn u hu).1 (hFs _ (hFn u hu)),
            ← hsn u hu.1 (hFs u hu), ← hsn _ (hFn u hu).1 (hFs _ (hFn u hu)), pn, qn,
            hrq u hu.1]
          linear_combination e1 u hu.1
        obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 h1
        exact ⟨n, by rw [← hn, mul_div_cancel_right₀ _ hpi]⟩)
    obtain ⟨θ, hθ, hθn, hθe⟩ := glue hEn 1 (fun x : ℝ => x) continuous_id
      (fun y => rfl) φ hφ (fun u hu h1 => by
        have t1 := hk u ⟨hu, h1⟩
        have t2 := hk (-u) (hFn u ⟨hu, h1⟩)
        simp only [neg_neg] at t1 t2
        have t3 : (φ u - φ (-u)) / (2 * Real.pi) = 0 := by
          have : (φ (-u) - φ u) / (2 * Real.pi) = -((φ u - φ (-u)) / (2 * Real.pi)) := by ring
          linarith
        rw [div_eq_zero_iff, or_iff_left hpi] at t3
        linarith)
    have hcs : ∀ u ∈ Eq0, p u = Real.cos (θ u) ∧ q u = Real.sin (θ u) := by
      intro u hu
      rcases le_total 0 (u 1) with h | h
      · rw [hθe u h]; exact ⟨hc u hu h, hsn u hu h⟩
      · have h' : 0 ≤ (-u) 1 := by simpa using h
        have t1 := hθn (-u) (neg_E hu)
        rw [neg_neg, hθe _ h'] at t1
        rw [t1, ← hc _ (neg_E hu) h', ← hsn _ (neg_E hu) h', pn, qn, hrq u hu]
        exact ⟨rfl, rfl⟩
    refine ⟨θ, hθ, Or.inr fun u hu => ⟨hθn u hu, ?_, ?_⟩⟩
    · rw [← (hcs u hu).1, ← (hcs u hu).2]; exact sa u hu
    · rw [← (hcs u hu).1, ← (hcs u hu).2, ← hsp u hu]
      conv_rhs => rw [← hrq u hu]
      exact sb u hu

lemma Fr.rot {P : Matrix (Fin 16) (Fin 16) ℝ} {a b : V} (h : Fr P a b) (x : ℝ) :
    Fr P (Real.cos x • a + Real.sin x • b) (-Real.sin x • a + Real.cos x • b) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h6 : b ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact h3
  have := Real.sin_sq_add_cos_sq x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, h2, h3, h6,
      smul_eq_mul]
    linear_combination this
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, h2, h3, h6,
      smul_eq_mul]
    linear_combination this
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h1, h2, h3, h6,
      smul_eq_mul]
    ring
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h4, h5]
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, h4, h5]

/-- The great circle through a unit vector and a unit vector of its plane stays tangent to the planes. -/
def Dual (Q : V → Matrix (Fin 16) (Fin 16) ℝ) : Prop :=
  ∀ u ∈ S, ∀ w ∈ S, (Q u).mulVec w = w → ∀ x : ℝ,
    Real.cos x • u + Real.sin x • w ∈ S ∧
    -Real.sin x • u + Real.cos x • w ∈ S ∧
    (Q (Real.cos x • u + Real.sin x • w)).mulVec (-Real.sin x • u + Real.cos x • w) =
      -Real.sin x • u + Real.cos x • w

lemma Dual.congr {Q Q' : V → Matrix (Fin 16) (Fin 16) ℝ} (h : ∀ u, ∑ i, u i * u i = 1 → Q u = Q' u)
    (hD : Dual Q) : Dual Q' := by
  intro u hu w hw hq x
  rw [← h u hu] at hq
  obtain ⟨h1, h2, h3⟩ := hD u hu w hw hq x
  exact ⟨h1, h2, by rw [← h _ h1]; exact h3⟩

/-- A continuous logarithm of a constant function is constant. -/
lemma log_const {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (f : X → ℂ)
    (hf : Continuous f) (c : ℂ) (h : ∀ x, Complex.exp (f x) = c) (x y : X) : f x = f y := by
  have h1 : ∀ z, ∃ n : ℤ, f z = f y + n * (2 * Real.pi * Complex.I) := fun z =>
    Complex.exp_eq_exp_iff_exists_int.1 ((h z).trans (h y).symm)
  choose n hn using h1
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hnc : Continuous n := by
    rw [Int.isClosedEmbedding_coe_real.isInducing.continuous_iff]
    have : (fun z => (n z : ℝ)) = fun z => (f z - f y).im / (2 * Real.pi) := by
      funext z
      rw [hn z, eq_div_iff hp]
      simp
    show Continuous fun z => (n z : ℝ)
    rw [this]
    exact (Complex.continuous_im.comp (hf.sub continuous_const)).div_const _
  have h2 := PreconnectedSpace.constant ‹_› hnc (x := x) (y := y)
  have h3 := hn y
  rw [hn x, h2, ← h3]

/-- The two parities that a frame cannot have, by the winding of the great circles. -/
lemma wind (L : ℝ → ℝ → ℂ) (hL : Continuous fun p : ℝ × ℝ => L p.1 p.2)
    (g : ℝ → ℝ → ℂ) (hg : ∀ y x, Complex.exp (L y x) = g y x) (hn : ∀ y x, g y x ≠ 0)
    (g0 : ∀ y, g y 0 = Complex.exp (y * Complex.I))
    (gp : ∀ y x, g (y + Real.pi) x = -g y (-x))
    (h : (∀ y x, g y (x + Real.pi) = -g y x) ∨
      ∀ y, g y Real.pi = -Complex.exp (-(y * Complex.I))) : False := by
  have hc : ∀ {X : Type} [TopologicalSpace X] (a b : X → ℝ), Continuous a → Continuous b →
      Continuous fun z => L (a z) (b z) := fun a b ha hb => hL.comp (ha.prodMk hb)
  rcases h with h | h
  · have k1 := log_const (fun p : ℝ × ℝ => L p.1 (p.2 + Real.pi) - L p.1 p.2)
      ((hc _ _ continuous_fst (continuous_snd.add continuous_const)).sub
        (hc _ _ continuous_fst continuous_snd)) (-1)
      (fun p => by rw [Complex.exp_sub, hg, hg, h, neg_div, div_self (hn _ _)])
    have k2 := log_const (fun x : ℝ => L (0 + Real.pi) x - L 0 (-x))
      ((hc _ _ continuous_const continuous_id).sub (hc _ _ continuous_const continuous_neg)) (-1)
      (fun x => by rw [Complex.exp_sub, hg, hg, gp, neg_div, div_self (hn _ _)])
    have e1 := k1 (0 + Real.pi, 0) (0, -Real.pi)
    have e2 := k2 Real.pi 0
    have e3 := k1 (0, -Real.pi) (0, 0)
    simp only [zero_add, neg_zero, neg_add_cancel] at e1 e2 e3
    have e4 : L 0 Real.pi - L 0 0 = 0 := by linear_combination -(1 / 2 : ℂ) * e1 + (1 / 2 : ℂ) * e2 - e3
    have e5 : Complex.exp (L 0 Real.pi - L 0 0) = -1 := by
      have := h 0 0
      rw [zero_add] at this
      rw [Complex.exp_sub, hg, hg, this, neg_div, div_self (hn _ _)]
    rw [e4, Complex.exp_zero] at e5
    norm_num at e5
  · have gpp : ∀ y x, g (y + 2 * Real.pi) x = g y x := fun y x => by
      rw [show y + 2 * Real.pi = y + Real.pi + Real.pi by ring, gp, gp, neg_neg, neg_neg]
    have k1 := log_const (fun y : ℝ => L y 0 - y * Complex.I)
      ((hc _ _ continuous_id continuous_const).sub (by fun_prop)) 1
      (fun y => by rw [Complex.exp_sub, hg, g0, div_self (Complex.exp_ne_zero _)])
    have k2 := log_const (fun y : ℝ => L y Real.pi + y * Complex.I)
      ((hc _ _ continuous_id continuous_const).add (by fun_prop)) (-1)
      (fun y => by rw [Complex.exp_add, hg, h, neg_mul, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero])
    have k3 := log_const (fun x : ℝ => L (0 + 2 * Real.pi) x - L 0 x)
      ((hc _ _ continuous_const continuous_id).sub (hc _ _ continuous_const continuous_id)) 1
      (fun x => by rw [Complex.exp_sub, hg, hg, gpp, div_self (hn _ _)])
    have e1 := k1 (0 + 2 * Real.pi) 0
    have e2 := k2 (0 + 2 * Real.pi) 0
    have e3 := k3 Real.pi 0
    have e4 : (Real.pi : ℂ) * Complex.I = 0 := by
      push_cast at e1 e2
      linear_combination (1 / 4 : ℂ) * e2 - (1 / 4 : ℂ) * e1 - (1 / 4 : ℂ) * e3
    exact (mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero) e4

/-- An even unit section over the closed hemisphere is impossible. -/
lemma even_bad (Q : V → Matrix (Fin 16) (Fin 16) ℝ) (hP : ∀ u ∈ S, Proj2 (Q u))
    (he : ∀ u ∈ S, Q (-u) = Q u) (hD : Dual Q) (t r : V → V)
    (ht : ContinuousOn t (S ∩ {u | 0 ≤ u 0})) (hr : ContinuousOn r (S ∩ {u | 0 ≤ u 0}))
    (h1 : ∀ u ∈ S ∩ {u | 0 ≤ u 0}, Fr (Q u) (t u) (r u)) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (h3 : ∀ u ∈ Eq0, t (-u) = t u ∧ r (-u) = ε • r u) : False := by
  have hεε : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  obtain ⟨p, hp, hpn, hpe⟩ := glue (fun u hu => neg_S hu) 0 (fun x : V => x) continuous_id
    (fun _ => rfl) t ht (fun u hu h => (h3 u ⟨hu, h⟩).1)
  obtain ⟨q, hq, hqn, hqe⟩ := glue (fun u hu => neg_S hu) 0 (fun x : V => ε • x)
    (continuous_const_smul ε) (fun _ => by rw [smul_smul, hεε, one_smul]) r hr
    (fun u hu h => (h3 u ⟨hu, h⟩).2)
  have key : ∀ u ∈ S, Fr (Q u) (p u) (q u) := by
    intro u hu
    rcases le_total 0 (u 0) with h | h
    · rw [hpe u h, hqe u h]; exact h1 u ⟨hu, h⟩
    · have h' : 0 ≤ (-u) 0 := by simpa using h
      have g1 := hpn (-u) (neg_S hu)
      have g2 := hqn (-u) (neg_S hu)
      rw [neg_neg, hpe _ h'] at g1
      rw [neg_neg, hqe _ h'] at g2
      have hh := h1 (-u) ⟨neg_S hu, h'⟩
      rw [he u hu] at hh
      obtain ⟨f1, f2, f3, f4, f5⟩ := hh
      rw [g1, g2]
      exact ⟨f1, by rw [smul_dotProduct, dotProduct_smul, f2, smul_smul, hεε, one_smul],
        by rw [dotProduct_smul, f3, smul_zero], f4, by rw [Matrix.mulVec_smul, f5]⟩
  obtain ⟨e, heS⟩ : ∃ e : V, e ∈ S := ⟨_, single_S 0⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → V, ∀ y, w y = Real.cos y • p e + Real.sin y • q e := ⟨_, fun _ => rfl⟩
  have hwF : ∀ y, w y ∈ S ∧ (Q e).mulVec (w y) = w y := fun y => by
    rw [hw]; exact ⟨((key e heS).rot y).1, ((key e heS).rot y).2.2.2.1⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ → V, ∀ y x, c y x = Real.cos x • e + Real.sin x • w y :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ → ℝ → V, ∀ y x, d y x = -Real.sin x • e + Real.cos x • w y :=
    ⟨_, fun _ _ => rfl⟩
  have hcd : ∀ y x, c y x ∈ S ∧ d y x ∈ S ∧ (Q (c y x)).mulVec (d y x) = d y x := fun y x => by
    rw [hc, hd]; exact hD e heS (w y) (hwF y).1 (hwF y).2 x
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ → ℂ, ∀ y x, g y x =
      ((d y x ⬝ᵥ p (c y x) : ℝ) : ℂ) + ((d y x ⬝ᵥ q (c y x) : ℝ) : ℂ) * Complex.I :=
    ⟨_, fun _ _ => rfl⟩
  have wn : ∀ y, w (y + Real.pi) = -w y := fun y => by
    rw [hw, hw, Real.cos_add_pi, Real.sin_add_pi]; module
  have cw : Continuous w := by
    rw [show w = _ from funext hw]; fun_prop
  have cc : Continuous fun z : ℝ × ℝ => c z.1 z.2 := by
    simp only [hc]
    exact ((Real.continuous_cos.comp continuous_snd).smul continuous_const).add
      ((Real.continuous_sin.comp continuous_snd).smul (cw.comp continuous_fst))
  have cd : Continuous fun z : ℝ × ℝ => d z.1 z.2 := by
    simp only [hd]
    exact ((Real.continuous_sin.comp continuous_snd).neg.smul continuous_const).add
      ((Real.continuous_cos.comp continuous_snd).smul (cw.comp continuous_fst))
  have cp : Continuous fun z : ℝ × ℝ => p (c z.1 z.2) :=
    hp.comp_continuous cc fun z => (hcd _ _).1
  have cq : Continuous fun z : ℝ × ℝ => q (c z.1 z.2) :=
    hq.comp_continuous cc fun z => (hcd _ _).1
  have cg : Continuous fun z : ℝ × ℝ => g z.1 z.2 := by
    simp only [hg]
    exact (Complex.continuous_ofReal.comp (cont_dot.comp (cd.prodMk cp))).add
      ((Complex.continuous_ofReal.comp (cont_dot.comp (cd.prodMk cq))).mul continuous_const)
  have gn : ∀ y x, g y x ≠ 0 := by
    intro y x h
    obtain ⟨s1, s2, s3⟩ := hcd y x
    have e1 := (key _ s1).span (hP _ s1) s3
    rw [hg] at h
    have r1 := congrArg Complex.re h
    have r2 := congrArg Complex.im h
    simp at r1 r2
    rw [r1, r2, zero_smul, zero_smul, add_zero] at e1
    rw [mem_S, e1, zero_dotProduct] at s2
    exact zero_ne_one s2
  -- the logarithm
  let G : ℂ → ℂ := fun z => g z.re z.im
  have hG : Continuous G := cg.comp (Complex.continuous_re.prodMk Complex.continuous_im)
  have hsc : IsSimplyConnected (Set.univ : Set ℂ) := by
    change SimplyConnectedSpace (Set.univ : Set ℂ)
    let _ : ContractibleSpace (Set.univ : Set ℂ) :=
      (convex_univ : Convex ℝ (Set.univ : Set ℂ)).contractibleSpace Set.univ_nonempty
    infer_instance
  obtain ⟨L, hL, hLift⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    hG.continuousOn (by
      rintro ⟨z, -, hz⟩
      exact gn _ _ hz)
  have hLc : Continuous L := continuousOn_univ.mp hL
  have he' (z : ℂ) : Complex.exp (L z) = G z := hLift (Set.mem_univ z)
  refine wind (fun y x => L (y + x * Complex.I)) (hLc.comp (by fun_prop)) g
    (fun y x => by rw [he']; simp [G]) gn ?_ ?_ ?_
  · intro y
    have h0 : c y 0 = e := by rw [hc]; simp
    have h0' : d y 0 = w y := by rw [hd]; simp
    obtain ⟨f1, f2, f3, -, -⟩ := key e heS
    have f4 : q e ⬝ᵥ p e = 0 := by rw [dotProduct_comm]; exact f3
    rw [hg, h0, h0', hw, Complex.exp_mul_I]
    simp only [add_dotProduct, smul_dotProduct, f1, f2, f3, f4, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add, Complex.ofReal_cos, Complex.ofReal_sin]
  · intro y x
    have h0 : c (y + Real.pi) x = c y (-x) := by
      rw [hc, hc, wn, Real.cos_neg, Real.sin_neg]; module
    have h0' : d (y + Real.pi) x = -d y (-x) := by
      rw [hd, hd, wn, Real.cos_neg, Real.sin_neg]; module
    rw [hg, hg, h0, h0', neg_dotProduct, neg_dotProduct]
    push_cast; ring
  · have h0 : ∀ y x, c y (x + Real.pi) = -c y x := fun y x => by
      rw [hc, hc, Real.cos_add_pi, Real.sin_add_pi]; module
    have h0' : ∀ y x, d y (x + Real.pi) = -d y x := fun y x => by
      rw [hd, hd, Real.cos_add_pi, Real.sin_add_pi]; module
    have hx : ∀ y x, g y (x + Real.pi) = ((-(d y x ⬝ᵥ p (c y x)) : ℝ) : ℂ) +
        ((-(ε * (d y x ⬝ᵥ q (c y x))) : ℝ) : ℂ) * Complex.I := fun y x => by
      rw [hg, h0, h0', hpn _ (hcd y x).1, hqn _ (hcd y x).1, neg_dotProduct, neg_dotProduct,
        dotProduct_smul, smul_eq_mul]
    rcases hε with h | h
    · left
      intro y x
      rw [hx, hg, h]
      push_cast; ring
    · right
      intro y
      have c0 : c y 0 = e := by rw [hc]; simp
      have d0 : d y 0 = w y := by rw [hd]; simp
      obtain ⟨f1, f2, f3, -, -⟩ := key e heS
      have f4 : q e ⬝ᵥ p e = 0 := by rw [dotProduct_comm]; exact f3
      have h5 := hx y 0
      rw [zero_add] at h5
      rw [h5, h, c0, d0, hw, show -((y : ℂ) * Complex.I) = (-(y : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      simp only [add_dotProduct, smul_dotProduct, f1, f2, f3, f4, smul_eq_mul, mul_one, mul_zero,
        add_zero, zero_add]
      push_cast; ring


theorem split (Q : V → Matrix (Fin 16) (Fin 16) ℝ) (hQ : ContinuousOn Q S)
    (he : ∀ u ∈ S, Q (-u) = Q u) (hP : ∀ u ∈ S, Proj2 (Q u))
    (hD : Dual Q) :
    ∃ s₁ s₂ : V → V, ContinuousOn s₁ S ∧ ContinuousOn s₂ S ∧
      (∀ u ∈ S, s₁ (-u) = -s₁ u ∧ s₂ (-u) = -s₂ u) ∧ ∀ u ∈ S, Fr (Q u) (s₁ u) (s₂ u) := by
  obtain ⟨a, b, ha, hb, hf⟩ := frame_half Q hQ hP 0
  have hEH : Eq0 ⊆ S ∩ {u : V | 0 ≤ u 0} := fun u hu => ⟨hu.1, (hu.2 : u 0 = 0).ge⟩
  obtain ⟨θ, hθ, hcase⟩ := angle a b (ha.mono hEH) (hb.mono hEH) Q hP he fun u hu => hf u (hEH hu)
  obtain ⟨α, hα⟩ := ContinuousMap.exists_restrict_eq closed_E
    (⟨Eq0.restrict fun u => θ u / 2, by
      exact continuousOn_iff_continuous_restrict.1 (hθ.div_const 2)⟩ : C(↥Eq0, ℝ))
  have hαe : ∀ u ∈ Eq0, α u = θ u / 2 := fun u hu => congrArg (fun f => f ⟨u, hu⟩) hα
  have cα : ContinuousOn (fun u => α u) (S ∩ {u : V | 0 ≤ u 0}) := α.continuous.continuousOn
  have cc := Real.continuous_cos.comp_continuousOn cα
  have cs := Real.continuous_sin.comp_continuousOn cα
  obtain ⟨t₁, ht1⟩ : ∃ t : V → V, ∀ u, t u = Real.cos (α u) • a u + Real.sin (α u) • b u :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨t₂, ht2⟩ : ∃ t : V → V, ∀ u, t u = -Real.sin (α u) • a u + Real.cos (α u) • b u :=
    ⟨_, fun _ => rfl⟩
  have c1 : ContinuousOn t₁ (S ∩ {u : V | 0 ≤ u 0}) :=
    ((cc.smul ha).add (cs.smul hb)).congr fun u _ => ht1 u
  have c2 : ContinuousOn t₂ (S ∩ {u : V | 0 ≤ u 0}) :=
    ((cs.neg.smul ha).add (cc.smul hb)).congr fun u _ => ht2 u
  have hF : ∀ u ∈ S ∩ {u : V | 0 ≤ u 0}, Fr (Q u) (t₁ u) (t₂ u) := fun u hu => by
    rw [ht1, ht2]; exact (hf u hu).rot _
  rcases hcase with ⟨k, hk⟩ | hk
  · have hA : ∀ u ∈ Eq0, ∀ ε : ℝ, Real.cos (Real.pi * k + θ u / 2) = ε * Real.cos (θ u / 2) →
        Real.sin (Real.pi * k + θ u / 2) = ε * Real.sin (θ u / 2) →
        t₁ (-u) = ε • t₁ u ∧ t₂ (-u) = ε • t₂ u := by
      intro u hu ε e1 e2
      obtain ⟨k1, k2, k3⟩ := hk u hu
      have h1 : Real.pi * k + θ u / 2 = α (-u) + θ u := by
        rw [hαe _ (neg_E hu), k1]; ring
      rw [h1, Real.cos_add] at e1
      rw [h1, Real.sin_add] at e2
      constructor
      · rw [ht1, ht1, k2, k3, hαe u hu]
        funext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination a u j * e1 + b u j * e2
      · rw [ht2, ht2, k2, k3, hαe u hu]
        funext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination b u j * e1 - a u j * e2
    rcases Int.even_or_odd' k with ⟨m, hm | hm⟩
    · exfalso
      refine even_bad Q hP he hD t₁ t₂ c1 c2 hF 1 (Or.inl rfl) fun u hu => ?_
      have e : Real.pi * k + θ u / 2 = θ u / 2 + m * (2 * Real.pi) := by
        rw [hm]; push_cast; ring
      have := hA u hu 1 (by rw [e, Real.cos_add_int_mul_two_pi, one_mul])
        (by rw [e, Real.sin_add_int_mul_two_pi, one_mul])
      exact ⟨by rw [this.1, one_smul], this.2⟩
    · have hodd : ∀ u ∈ Eq0, t₁ (-u) = -t₁ u ∧ t₂ (-u) = -t₂ u := by
        intro u hu
        have e : Real.pi * k + θ u / 2 = θ u / 2 + Real.pi + m * (2 * Real.pi) := by
          rw [hm]; push_cast; ring
        have := hA u hu (-1) (by rw [e, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]; ring)
          (by rw [e, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]; ring)
        simpa using this
      obtain ⟨σ₁, hs1, hn1, hh1⟩ := glue (fun u hu => neg_S hu) 0 (fun x : V => -x) continuous_neg
        (fun _ => neg_neg _) t₁ c1 (fun u hu h => (hodd u ⟨hu, h⟩).1)
      obtain ⟨σ₂, hs2, hn2, hh2⟩ := glue (fun u hu => neg_S hu) 0 (fun x : V => -x) continuous_neg
        (fun _ => neg_neg _) t₂ c2 (fun u hu h => (hodd u ⟨hu, h⟩).2)
      refine ⟨σ₁, σ₂, hs1, hs2, fun u hu => ⟨hn1 u hu, hn2 u hu⟩, fun u hu => ?_⟩
      rcases le_total 0 (u 0) with h | h
      · rw [hh1 u h, hh2 u h]; exact hF u ⟨hu, h⟩
      · have h' : 0 ≤ (-u) 0 := by simpa using h
        have g1 := hn1 (-u) (neg_S hu)
        have g2 := hn2 (-u) (neg_S hu)
        rw [neg_neg, hh1 _ h'] at g1
        rw [neg_neg, hh2 _ h'] at g2
        have hh := hF (-u) ⟨neg_S hu, h'⟩
        rw [he u hu] at hh
        obtain ⟨f1, f2, f3, f4, f5⟩ := hh
        rw [g1, g2]
        exact ⟨by simpa using f1, by simpa using f2, by simpa using f3,
          by rw [Matrix.mulVec_neg, f4], by rw [Matrix.mulVec_neg, f5]⟩
  · exfalso
    refine even_bad Q hP he hD t₁ t₂ c1 c2 hF (-1) (Or.inr rfl) fun u hu => ?_
    obtain ⟨k1, k2, k3⟩ := hk u hu
    have h1 : α (-u) = θ u / 2 := by rw [hαe _ (neg_E hu), k1]
    have h2 : θ u / 2 = θ u - θ u / 2 := by ring
    have e1 : Real.cos (θ u / 2) = Real.cos (θ u) * Real.cos (θ u / 2) +
        Real.sin (θ u) * Real.sin (θ u / 2) := by rw [← Real.cos_sub, ← h2]
    have e2 : Real.sin (θ u / 2) = Real.sin (θ u) * Real.cos (θ u / 2) -
        Real.cos (θ u) * Real.sin (θ u / 2) := by rw [← Real.sin_sub, ← h2]
    constructor
    · rw [ht1, ht1, k2, k3, hαe u hu, h1]
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -a u j * e1 - b u j * e2
    · rw [ht2, ht2, k2, k3, hαe u hu, h1]
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -a u j * e2 + b u j * e1

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T0

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T1

/-- Odd orthonormal sections of an even rank-two tangent projection field. -/
theorem top :
  ∀ Q : (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ,
    ContinuousOn Q {u | ∑ i, u i * u i = 1} →
    (∀ u, ∑ i, u i * u i = 1 → Q (-u) = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).transpose = Q u) →
    (∀ u, ∑ i, u i * u i = 1 → Q u * Q u = Q u) →
    OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T0.Dual Q →
    (∀ u, ∑ i, u i * u i = 1 → (Q u).trace = 2) →
    ∃ s₁ s₂ : (Fin 16 → ℝ) → (Fin 16 → ℝ),
      ContinuousOn s₁ {u | ∑ i, u i * u i = 1} ∧
      ContinuousOn s₂ {u | ∑ i, u i * u i = 1} ∧
      (∀ u, ∑ i, u i * u i = 1 → s₁ (-u) = -s₁ u ∧ s₂ (-u) = -s₂ u) ∧
      (∀ u, ∑ i, u i * u i = 1 →
        ∑ i, s₁ u i * s₁ u i = 1 ∧
        ∑ i, s₂ u i * s₂ u i = 1 ∧
        ∑ i, s₁ u i * s₂ u i = 0 ∧
        (Q u).mulVec (s₁ u) = s₁ u ∧
        (Q u).mulVec (s₂ u) = s₂ u) := by
  intro Q hQ he hs hi ht htr
  obtain ⟨s₁, s₂, h1, h2, h3, h4⟩ :=
    OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T0.split Q hQ he
      (fun u hu => ⟨hs u hu, hi u hu, htr u hu⟩) ht
  exact ⟨s₁, s₂, h1, h2, h3, h4⟩

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T1

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T02

open scoped BigOperators

/-- The unit sphere in R^8 is compact. -/
lemma isCompact_unitSphere : IsCompact {u : Fin 16 → ℝ | ∑ i, u i * u i = 1} := by
  have hClosed : IsClosed {u : Fin 16 → ℝ | ∑ i, u i * u i = 1} :=
    isClosed_eq
      (continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i))
      continuous_const
  refine (isCompact_closedBall (0 : Fin 16 → ℝ) 1).of_isClosed_subset hClosed ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  have hle : u i * u i ≤ 1 := by
    rw [← hu]
    exact Finset.single_le_sum (fun j _ => mul_self_nonneg (u j)) (Finset.mem_univ i)
  have habs : |u i| * |u i| ≤ 1 := by
    rw [abs_mul_abs_self]
    exact hle
  nlinarith [abs_nonneg (u i)]

/-- Stone-Weierstrass polynomial approximation of a continuous real-valued function on S^7. -/
lemma exists_poly_approx {f : (Fin 16 → ℝ) → ℝ}
    (hf : ContinuousOn f {u : Fin 16 → ℝ | ∑ i, u i * u i = 1}) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin 16) ℝ,
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → |MvPolynomial.eval u p - f u| < ε := by
  let U := {u : Fin 16 → ℝ // ∑ i, u i * u i = 1}
  have : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_unitSphere
  let coord : Fin 16 → C(U, ℝ) :=
    fun i => ⟨fun u => u.1 i, (continuous_apply i).comp continuous_subtype_val⟩
  let ev : MvPolynomial (Fin 16) ℝ →ₐ[ℝ] C(U, ℝ) := MvPolynomial.aeval coord
  have hev : ∀ (p : MvPolynomial (Fin 16) ℝ) (u : U), ev p u = MvPolynomial.eval u.1 p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      intro u
      simp [ev, Algebra.algebraMap_eq_smul_one]
    | add p q hp hq =>
      intro u
      simp [map_add, hp u, hq u]
    | mul_X p i hp =>
      intro u
      simp [map_mul, hp u, ev, coord]
  have hsep : ev.range.SeparatesPoints := by
    intro x y hxy
    have hval : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
    obtain ⟨i, hi⟩ : ∃ i, x.1 i ≠ y.1 i := Function.ne_iff.mp hval
    refine ⟨_, ⟨ev (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩, ?_⟩
    simpa [hev] using hi
  have hfc : Continuous (fun u : U => f u.1) := hf.domRestrict
  obtain ⟨⟨g, ⟨p, rfl⟩⟩, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
      ev.range hsep (fun u : U => f u.1) hfc ε hε
  refine ⟨p, fun u hu => ?_⟩
  simpa [hev, Real.norm_eq_abs] using hg ⟨u, hu⟩

/-- Evaluating a homogeneous polynomial of degree m at -x multiplies its value by (-1)^m. -/
lemma eval_neg_of_isHomogeneous {m : ℕ} {φ : MvPolynomial (Fin 16) ℝ}
    (hφ : φ.IsHomogeneous m) (x : Fin 16 → ℝ) :
    MvPolynomial.eval (-x) φ = (-1 : ℝ) ^ m * MvPolynomial.eval x φ := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : m = ∑ i ∈ d.support, d i := hφ.degree_eq_sum_deg_support hd
  have hprod : (∏ i ∈ d.support, (-x i) ^ d i) =
      (-1 : ℝ) ^ (∑ i ∈ d.support, d i) * ∏ i ∈ d.support, x i ^ d i := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← mul_pow, neg_one_mul]
  change φ.coeff d * ∏ i ∈ d.support, (-x i) ^ d i = _
  rw [hprod, ← hdeg]
  ring

/-- Splitting a sum over `Finset.range (2 * n)` into even and odd indices. -/
lemma sum_range_two_mul {α : Type*} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ m ∈ Finset.range (2 * n), f m =
      (∑ k ∈ Finset.range n, f (2 * k)) + ∑ k ∈ Finset.range n, f (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ac_rfl

/-- The squared Euclidean norm polynomial on R^8. -/
noncomputable def normSqPoly : MvPolynomial (Fin 16) ℝ :=
  ∑ j : Fin 16, MvPolynomial.X j * MvPolynomial.X j

lemma normSqPoly_isHomogeneous : normSqPoly.IsHomogeneous 2 := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  exact (MvPolynomial.isHomogeneous_X ℝ j).mul (MvPolynomial.isHomogeneous_X ℝ j)

lemma eval_normSqPoly {u : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1) :
    MvPolynomial.eval u normSqPoly = 1 := by
  unfold normSqPoly
  simp [map_sum, hu]

/-- Odd homogenization of a polynomial p to homogeneous degree `2 * N + 1`. -/
noncomputable def oddHomog (N : ℕ) (p : MvPolynomial (Fin 16) ℝ) : MvPolynomial (Fin 16) ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    MvPolynomial.homogeneousComponent (2 * k + 1) p * normSqPoly ^ (N - k)

lemma oddHomog_isHomogeneous (N : ℕ) (p : MvPolynomial (Fin 16) ℝ) :
    (oddHomog N p).IsHomogeneous (2 * N + 1) := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : (MvPolynomial.homogeneousComponent (2 * k + 1) p).IsHomogeneous (2 * k + 1) :=
    MvPolynomial.homogeneousComponent_isHomogeneous (2 * k + 1) p
  have h2 : (normSqPoly ^ (N - k)).IsHomogeneous (2 * (N - k)) :=
    normSqPoly_isHomogeneous.pow (N - k)
  have hdeg : (2 * k + 1) + 2 * (N - k) = 2 * N + 1 := by omega
  rw [← hdeg]
  exact h1.mul h2

lemma eval_oddHomog_on_sphere {N : ℕ} {p : MvPolynomial (Fin 16) ℝ}
    (hp : p.totalDegree ≤ N) {u : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1) :
    MvPolynomial.eval u (oddHomog N p) =
      (MvPolynomial.eval u p - MvPolynomial.eval (-u) p) / 2 := by
  have hdecomp : ∑ m ∈ Finset.range (2 * (N + 1)), MvPolynomial.homogeneousComponent m p = p := by
    have hsub : ∑ m ∈ Finset.range (p.totalDegree + 1), MvPolynomial.homogeneousComponent m p =
        ∑ m ∈ Finset.range (2 * (N + 1)), MvPolynomial.homogeneousComponent m p := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm1 hm2 => ?_
      rw [Finset.mem_range] at hm1 hm2
      exact MvPolynomial.homogeneousComponent_eq_zero m p (by omega)
    rw [← hsub, MvPolynomial.sum_homogeneousComponent p]
  have hev_pos : MvPolynomial.eval u p =
      (∑ k ∈ Finset.range (N + 1), MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k) p)) +
      (∑ k ∈ Finset.range (N + 1), MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k + 1) p)) := by
    conv_lhs => rw [← hdecomp]
    rw [map_sum, sum_range_two_mul]
  have hev_neg : MvPolynomial.eval (-u) p =
      (∑ k ∈ Finset.range (N + 1), MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k) p)) -
      (∑ k ∈ Finset.range (N + 1), MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k + 1) p)) := by
    conv_lhs => rw [← hdecomp]
    rw [map_sum, sum_range_two_mul]
    have h_even : ∑ k ∈ Finset.range (N + 1),
        MvPolynomial.eval (-u) (MvPolynomial.homogeneousComponent (2 * k) p) =
        ∑ k ∈ Finset.range (N + 1),
          MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k) p) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval_neg_of_isHomogeneous (MvPolynomial.homogeneousComponent_isHomogeneous (2 * k) p) u,
        pow_mul]
      norm_num
    have h_odd : ∑ k ∈ Finset.range (N + 1),
        MvPolynomial.eval (-u) (MvPolynomial.homogeneousComponent (2 * k + 1) p) =
        - ∑ k ∈ Finset.range (N + 1),
          MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k + 1) p) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval_neg_of_isHomogeneous
        (MvPolynomial.homogeneousComponent_isHomogeneous (2 * k + 1) p) u,
        pow_add, pow_mul]
      norm_num
    rw [h_even, h_odd, sub_eq_add_neg]
  have hodd_sum : MvPolynomial.eval u (oddHomog N p) =
      ∑ k ∈ Finset.range (N + 1),
        MvPolynomial.eval u (MvPolynomial.homogeneousComponent (2 * k + 1) p) := by
    unfold oddHomog
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, map_pow, eval_normSqPoly hu, one_pow, mul_one]
  rw [hodd_sum, hev_pos, hev_neg]
  ring

/-- An orthogonal projection matrix does not increase the squared Euclidean norm. -/
lemma proj_norm_sq_le {W : Matrix (Fin 16) (Fin 16) ℝ}
    (hWt : W.transpose = W) (hW2 : W * W = W) (δ : Fin 16 → ℝ) :
    ∑ i, (W.mulVec δ i) * (W.mulVec δ i) ≤ ∑ i, δ i * δ i := by
  have hdot : δ ⬝ᵥ W.mulVec δ = W.mulVec δ ⬝ᵥ W.mulVec δ := by
    conv_lhs => rw [← hW2, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWt]
  have hdot' : ∑ i, δ i * W.mulVec δ i = ∑ i, W.mulVec δ i * W.mulVec δ i := hdot
  have hnonneg : 0 ≤ ∑ i : Fin 16, (δ i - W.mulVec δ i) * (δ i - W.mulVec δ i) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hexp : ∑ i : Fin 16, (δ i - W.mulVec δ i) * (δ i - W.mulVec δ i) =
      (∑ i, δ i * δ i) - 2 * (∑ i, δ i * W.mulVec δ i) +
        ∑ i, W.mulVec δ i * W.mulVec δ i := by
    have hpt : ∀ i : Fin 16, (δ i - W.mulVec δ i) * (δ i - W.mulVec δ i) =
        (δ i * δ i - 2 * (δ i * W.mulVec δ i)) + W.mulVec δ i * W.mulVec δ i := fun _ => by ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- Elementary sum-of-squares bounds on perturbed orthonormal vectors. -/
lemma approx_orthonormal_bounds {r₁ r₂ s₁ s₂ : Fin 16 → ℝ}
    (hs1 : ∑ i, s₁ i * s₁ i = 1) (hs2 : ∑ i, s₂ i * s₂ i = 1)
    (hs12 : ∑ i, s₁ i * s₂ i = 0)
    (he1 : ∑ i, (r₁ i - s₁ i) * (r₁ i - s₁ i) < 1 / 100)
    (he2 : ∑ i, (r₂ i - s₂ i) * (r₂ i - s₂ i) < 1 / 100) :
    (49 : ℝ) / 100 ≤ ∑ i, r₁ i * r₁ i ∧
    (49 : ℝ) / 100 ≤ ∑ i, r₂ i * r₂ i ∧
    -(43 : ℝ) / 200 < ∑ i, r₁ i * r₂ i ∧
    ∑ i, r₁ i * r₂ i < 43 / 200 := by
  have hsq1 : 0 ≤ ∑ i : Fin 16, (2 * r₁ i - s₁ i) * (2 * r₁ i - s₁ i) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hid1 : ∑ i : Fin 16, (2 * r₁ i - s₁ i) * (2 * r₁ i - s₁ i) =
      2 * (∑ i, r₁ i * r₁ i) + 2 * (∑ i, (r₁ i - s₁ i) * (r₁ i - s₁ i)) -
        ∑ i, s₁ i * s₁ i := by
    have hpt : ∀ i : Fin 16, (2 * r₁ i - s₁ i) * (2 * r₁ i - s₁ i) =
        (2 * (r₁ i * r₁ i) + 2 * ((r₁ i - s₁ i) * (r₁ i - s₁ i))) - s₁ i * s₁ i :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq2 : 0 ≤ ∑ i : Fin 16, (2 * r₂ i - s₂ i) * (2 * r₂ i - s₂ i) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hid2 : ∑ i : Fin 16, (2 * r₂ i - s₂ i) * (2 * r₂ i - s₂ i) =
      2 * (∑ i, r₂ i * r₂ i) + 2 * (∑ i, (r₂ i - s₂ i) * (r₂ i - s₂ i)) -
        ∑ i, s₂ i * s₂ i := by
    have hpt : ∀ i : Fin 16, (2 * r₂ i - s₂ i) * (2 * r₂ i - s₂ i) =
        (2 * (r₂ i * r₂ i) + 2 * ((r₂ i - s₂ i) * (r₂ i - s₂ i))) - s₂ i * s₂ i :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpos_cross : 0 ≤ ∑ i : Fin 16,
      ((s₁ i / 4 - 2 * (r₂ i - s₂ i)) * (s₁ i / 4 - 2 * (r₂ i - s₂ i)) +
       (s₂ i / 4 - 2 * (r₁ i - s₁ i)) * (s₂ i / 4 - 2 * (r₁ i - s₁ i)) +
       (1 / 2) * (((r₁ i - s₁ i) - (r₂ i - s₂ i)) * ((r₁ i - s₁ i) - (r₂ i - s₂ i)))) :=
    Finset.sum_nonneg fun i _ => by
      have a := mul_self_nonneg (s₁ i / 4 - 2 * (r₂ i - s₂ i))
      have b := mul_self_nonneg (s₂ i / 4 - 2 * (r₁ i - s₁ i))
      have c := mul_self_nonneg ((r₁ i - s₁ i) - (r₂ i - s₂ i))
      linarith
  have hid_pos : ∑ i : Fin 16,
      ((s₁ i / 4 - 2 * (r₂ i - s₂ i)) * (s₁ i / 4 - 2 * (r₂ i - s₂ i)) +
       (s₂ i / 4 - 2 * (r₁ i - s₁ i)) * (s₂ i / 4 - 2 * (r₁ i - s₁ i)) +
       (1 / 2) * (((r₁ i - s₁ i) - (r₂ i - s₂ i)) * ((r₁ i - s₁ i) - (r₂ i - s₂ i)))) =
      ((1 / 16) * (∑ i, s₁ i * s₁ i) + (1 / 16) * (∑ i, s₂ i * s₂ i) +
       (9 / 2) * (∑ i, (r₁ i - s₁ i) * (r₁ i - s₁ i)) +
       (9 / 2) * (∑ i, (r₂ i - s₂ i) * (r₂ i - s₂ i)) +
       ∑ i, s₁ i * s₂ i) - ∑ i, r₁ i * r₂ i := by
    have hpt : ∀ i : Fin 16,
        (s₁ i / 4 - 2 * (r₂ i - s₂ i)) * (s₁ i / 4 - 2 * (r₂ i - s₂ i)) +
        (s₂ i / 4 - 2 * (r₁ i - s₁ i)) * (s₂ i / 4 - 2 * (r₁ i - s₁ i)) +
        (1 / 2) * (((r₁ i - s₁ i) - (r₂ i - s₂ i)) * ((r₁ i - s₁ i) - (r₂ i - s₂ i))) =
        ((((1 / 16) * (s₁ i * s₁ i) + (1 / 16) * (s₂ i * s₂ i)) +
          (9 / 2) * ((r₁ i - s₁ i) * (r₁ i - s₁ i))) +
          (9 / 2) * ((r₂ i - s₂ i) * (r₂ i - s₂ i)) + s₁ i * s₂ i) - r₁ i * r₂ i :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hneg_cross : 0 ≤ ∑ i : Fin 16,
      ((s₁ i / 4 + 2 * (r₂ i - s₂ i)) * (s₁ i / 4 + 2 * (r₂ i - s₂ i)) +
       (s₂ i / 4 + 2 * (r₁ i - s₁ i)) * (s₂ i / 4 + 2 * (r₁ i - s₁ i)) +
       (1 / 2) * (((r₁ i - s₁ i) + (r₂ i - s₂ i)) * ((r₁ i - s₁ i) + (r₂ i - s₂ i)))) :=
    Finset.sum_nonneg fun i _ => by
      have a := mul_self_nonneg (s₁ i / 4 + 2 * (r₂ i - s₂ i))
      have b := mul_self_nonneg (s₂ i / 4 + 2 * (r₁ i - s₁ i))
      have c := mul_self_nonneg ((r₁ i - s₁ i) + (r₂ i - s₂ i))
      linarith
  have hid_neg : ∑ i : Fin 16,
      ((s₁ i / 4 + 2 * (r₂ i - s₂ i)) * (s₁ i / 4 + 2 * (r₂ i - s₂ i)) +
       (s₂ i / 4 + 2 * (r₁ i - s₁ i)) * (s₂ i / 4 + 2 * (r₁ i - s₁ i)) +
       (1 / 2) * (((r₁ i - s₁ i) + (r₂ i - s₂ i)) * ((r₁ i - s₁ i) + (r₂ i - s₂ i)))) =
      (((1 / 16) * (∑ i, s₁ i * s₁ i) + (1 / 16) * (∑ i, s₂ i * s₂ i) +
       (9 / 2) * (∑ i, (r₁ i - s₁ i) * (r₁ i - s₁ i)) +
       (9 / 2) * (∑ i, (r₂ i - s₂ i) * (r₂ i - s₂ i))) -
       ∑ i, s₁ i * s₂ i) + ∑ i, r₁ i * r₂ i := by
    have hpt : ∀ i : Fin 16,
        (s₁ i / 4 + 2 * (r₂ i - s₂ i)) * (s₁ i / 4 + 2 * (r₂ i - s₂ i)) +
        (s₂ i / 4 + 2 * (r₁ i - s₁ i)) * (s₂ i / 4 + 2 * (r₁ i - s₁ i)) +
        (1 / 2) * (((r₁ i - s₁ i) + (r₂ i - s₂ i)) * ((r₁ i - s₁ i) + (r₂ i - s₂ i))) =
        ((((1 / 16) * (s₁ i * s₁ i) + (1 / 16) * (s₂ i * s₂ i)) +
          (9 / 2) * ((r₁ i - s₁ i) * (r₁ i - s₁ i))) +
          (9 / 2) * ((r₂ i - s₂ i) * (r₂ i - s₂ i)) - s₁ i * s₂ i) + r₁ i * r₂ i :=
      fun _ => by ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T02

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T1

open scoped BigOperators in
open OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T02 in
/-- Odd polynomial approximation of the sections. -/
theorem app :
  ∀ (e : ℕ) (w : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ))
    (s₁ s₂ : (Fin 16 → ℝ) → (Fin 16 → ℝ)),
    (∀ l i, (w l i).IsHomogeneous (2 * e)) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      let W := Matrix.of fun l i => MvPolynomial.eval u (w l i)
      W.transpose = W ∧ W * W = W) →
    ContinuousOn s₁ {u | ∑ i, u i * u i = 1} →
    ContinuousOn s₂ {u | ∑ i, u i * u i = 1} →
    (∀ u, ∑ i, u i * u i = 1 → s₁ (-u) = -s₁ u ∧ s₂ (-u) = -s₂ u) →
    (∀ u, ∑ i, u i * u i = 1 →
      let W := Matrix.of fun l i => MvPolynomial.eval u (w l i)
      ∑ i, s₁ u i * s₁ u i = 1 ∧
      ∑ i, s₂ u i * s₂ u i = 1 ∧
      ∑ i, s₁ u i * s₂ u i = 0 ∧
      W.mulVec (s₁ u) = s₁ u ∧
      W.mulVec (s₂ u) = s₂ u) →
    ∃ (d : ℕ) (P₁ P₂ : Fin 16 → MvPolynomial (Fin 16) ℝ),
      Odd d ∧
      (∀ i, (P₁ i).IsHomogeneous d) ∧
      (∀ i, (P₂ i).IsHomogeneous d) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        let W := Matrix.of fun l i => MvPolynomial.eval u (w l i)
        let p₁ : Fin 16 → ℝ := fun i => MvPolynomial.eval u (P₁ i)
        let p₂ : Fin 16 → ℝ := fun i => MvPolynomial.eval u (P₂ i)
        0 < ∑ i, p₁ i * p₁ i ∧
        0 < ∑ i, p₂ i * p₂ i ∧
        ∑ i, p₁ i * p₂ i = 0 ∧
        W.mulVec p₁ = p₁ ∧
        W.mulVec p₂ = p₂ := by
  intro e w s₁ s₂ hw hWproj hs₁ hs₂ hodd horth
  have h1_ex : ∀ i : Fin 16, ∃ p : MvPolynomial (Fin 16) ℝ,
      ∀ u : Fin 16 → ℝ, ∑ j, u j * u j = 1 → |MvPolynomial.eval u p - s₁ u i| < 1 / 64 :=
    fun i => exists_poly_approx ((continuous_apply i).comp_continuousOn hs₁) (by norm_num)
  have h2_ex : ∀ i : Fin 16, ∃ p : MvPolynomial (Fin 16) ℝ,
      ∀ u : Fin 16 → ℝ, ∑ j, u j * u j = 1 → |MvPolynomial.eval u p - s₂ u i| < 1 / 64 :=
    fun i => exists_poly_approx ((continuous_apply i).comp_continuousOn hs₂) (by norm_num)
  choose p₁_raw hp₁_raw using h1_ex
  choose p₂_raw hp₂_raw using h2_ex
  let N : ℕ := (∑ i : Fin 16, (p₁_raw i).totalDegree) + ∑ i : Fin 16, (p₂_raw i).totalDegree
  have hdeg1 : ∀ i : Fin 16, (p₁_raw i).totalDegree ≤ N := by
    intro i
    have hle : (p₁_raw i).totalDegree ≤ ∑ j : Fin 16, (p₁_raw j).totalDegree :=
      Finset.single_le_sum (f := fun j : Fin 16 => (p₁_raw j).totalDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hdeg2 : ∀ i : Fin 16, (p₂_raw i).totalDegree ≤ N := by
    intro i
    have hle : (p₂_raw i).totalDegree ≤ ∑ j : Fin 16, (p₂_raw j).totalDegree :=
      Finset.single_le_sum (f := fun j : Fin 16 => (p₂_raw j).totalDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  let S₁ : Fin 16 → MvPolynomial (Fin 16) ℝ := fun i => oddHomog N (p₁_raw i)
  let S₂ : Fin 16 → MvPolynomial (Fin 16) ℝ := fun i => oddHomog N (p₂_raw i)
  let K : ℕ := 2 * e + (2 * N + 1)
  let R₁ : Fin 16 → MvPolynomial (Fin 16) ℝ := fun l => ∑ j : Fin 16, w l j * S₁ j
  let R₂ : Fin 16 → MvPolynomial (Fin 16) ℝ := fun l => ∑ j : Fin 16, w l j * S₂ j
  have hR1_hom : ∀ l : Fin 16, (R₁ l).IsHomogeneous K := fun l =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      (hw l j).mul (oddHomog_isHomogeneous N (p₁_raw j))
  have hR2_hom : ∀ l : Fin 16, (R₂ l).IsHomogeneous K := fun l =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
      (hw l j).mul (oddHomog_isHomogeneous N (p₂_raw j))
  let d : ℕ := (K + K) + K
  let P₁ : Fin 16 → MvPolynomial (Fin 16) ℝ :=
    fun i => (∑ j : Fin 16, R₂ j * R₂ j) * R₁ i - (∑ j : Fin 16, R₁ j * R₂ j) * R₂ i
  let P₂ : Fin 16 → MvPolynomial (Fin 16) ℝ :=
    fun i => (∑ j : Fin 16, R₂ j * R₂ j) * R₂ i
  have hd_odd : Odd d := ⟨3 * e + 3 * N + 1, by dsimp [d, K]; omega⟩
  have hsum22_hom : (∑ j : Fin 16, R₂ j * R₂ j).IsHomogeneous (K + K) :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => (hR2_hom j).mul (hR2_hom j)
  have hsum12_hom : (∑ j : Fin 16, R₁ j * R₂ j).IsHomogeneous (K + K) :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => (hR1_hom j).mul (hR2_hom j)
  have hP1_hom : ∀ i : Fin 16, (P₁ i).IsHomogeneous d := fun i =>
    (hsum22_hom.mul (hR1_hom i)).sub (hsum12_hom.mul (hR2_hom i))
  have hP2_hom : ∀ i : Fin 16, (P₂ i).IsHomogeneous d := fun i =>
    hsum22_hom.mul (hR2_hom i)
  refine ⟨d, P₁, P₂, hd_odd, hP1_hom, hP2_hom, ?_⟩
  intro u hu
  set W : Matrix (Fin 16) (Fin 16) ℝ := Matrix.of fun l i => MvPolynomial.eval u (w l i)
  obtain ⟨hWt, hW2⟩ := hWproj u hu
  have hWt' : W.transpose = W := hWt
  have hW2' : W * W = W := hW2
  obtain ⟨hs1_norm, hs2_norm, hs12_orth, hWs1, hWs2⟩ := horth u hu
  have hnegu : ∑ i : Fin 16, (-u) i * (-u) i = 1 := by
    simpa using hu
  let q₁ : Fin 16 → ℝ := fun i => MvPolynomial.eval u (S₁ i)
  let q₂ : Fin 16 → ℝ := fun i => MvPolynomial.eval u (S₂ i)
  have hq1_bound : ∀ i : Fin 16, |q₁ i - s₁ u i| < 1 / 64 := by
    intro i
    have hpos := hp₁_raw i u hu
    have hneg := hp₁_raw i (-u) hnegu
    have hodd1 : s₁ (-u) i = -s₁ u i := by
      rw [(hodd u hu).1]
      rfl
    rw [hodd1] at hneg
    have hev : q₁ i = (MvPolynomial.eval u (p₁_raw i) - MvPolynomial.eval (-u) (p₁_raw i)) / 2 :=
      eval_oddHomog_on_sphere (hdeg1 i) hu
    rw [hev, abs_lt]
    rw [abs_lt] at hpos hneg
    constructor <;> linarith
  have hq2_bound : ∀ i : Fin 16, |q₂ i - s₂ u i| < 1 / 64 := by
    intro i
    have hpos := hp₂_raw i u hu
    have hneg := hp₂_raw i (-u) hnegu
    have hodd2 : s₂ (-u) i = -s₂ u i := by
      rw [(hodd u hu).2]
      rfl
    rw [hodd2] at hneg
    have hev : q₂ i = (MvPolynomial.eval u (p₂_raw i) - MvPolynomial.eval (-u) (p₂_raw i)) / 2 :=
      eval_oddHomog_on_sphere (hdeg2 i) hu
    rw [hev, abs_lt]
    rw [abs_lt] at hpos hneg
    constructor <;> linarith
  have hq1_sq : ∑ i : Fin 16, (q₁ i - s₁ u i) * (q₁ i - s₁ u i) < 1 / 100 := by
    have hsum_lt : ∑ i : Fin 16, (q₁ i - s₁ u i) * (q₁ i - s₁ u i) <
        ∑ _i : Fin 16, ((1 : ℝ) / 64) * (1 / 64) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
      have hb := hq1_bound i
      rw [abs_lt] at hb
      nlinarith
    have hconst : (∑ _i : Fin 16, ((1 : ℝ) / 64) * (1 / 64)) = 1 / 256 := by norm_num
    linarith
  have hq2_sq : ∑ i : Fin 16, (q₂ i - s₂ u i) * (q₂ i - s₂ u i) < 1 / 100 := by
    have hsum_lt : ∑ i : Fin 16, (q₂ i - s₂ u i) * (q₂ i - s₂ u i) <
        ∑ _i : Fin 16, ((1 : ℝ) / 64) * (1 / 64) := by
      refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
      have hb := hq2_bound i
      rw [abs_lt] at hb
      nlinarith
    have hconst : (∑ _i : Fin 16, ((1 : ℝ) / 64) * (1 / 64)) = 1 / 256 := by norm_num
    linarith
  let r₁ : Fin 16 → ℝ := fun l => MvPolynomial.eval u (R₁ l)
  let r₂ : Fin 16 → ℝ := fun l => MvPolynomial.eval u (R₂ l)
  have hr1_eq : r₁ = W.mulVec q₁ := by
    ext l
    simp [r₁, R₁, q₁, W, Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hr2_eq : r₂ = W.mulVec q₂ := by
    ext l
    simp [r₂, R₂, q₂, W, Matrix.mulVec, dotProduct, map_sum, map_mul]
  have hWr1 : W.mulVec r₁ = r₁ := by
    rw [hr1_eq, Matrix.mulVec_mulVec, hW2]
  have hWr2 : W.mulVec r₂ = r₂ := by
    rw [hr2_eq, Matrix.mulVec_mulVec, hW2]
  have hr1_diff : r₁ - s₁ u = W.mulVec (q₁ - s₁ u) := by
    rw [hr1_eq, Matrix.mulVec_sub, hWs1]
  have hr2_diff : r₂ - s₂ u = W.mulVec (q₂ - s₂ u) := by
    rw [hr2_eq, Matrix.mulVec_sub, hWs2]
  have hr1_sq : ∑ i : Fin 16, (r₁ i - s₁ u i) * (r₁ i - s₁ u i) < 1 / 100 := by
    have hle : ∑ i : Fin 16, W.mulVec (q₁ - s₁ u) i * W.mulVec (q₁ - s₁ u) i ≤
        ∑ i : Fin 16, (q₁ i - s₁ u i) * (q₁ i - s₁ u i) :=
      proj_norm_sq_le hWt' hW2' (q₁ - s₁ u)
    have heq : ∑ i : Fin 16, (r₁ i - s₁ u i) * (r₁ i - s₁ u i) =
        ∑ i : Fin 16, W.mulVec (q₁ - s₁ u) i * W.mulVec (q₁ - s₁ u) i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : r₁ i - s₁ u i = W.mulVec (q₁ - s₁ u) i := congrFun hr1_diff i
      rw [hi]
    linarith
  have hr2_sq : ∑ i : Fin 16, (r₂ i - s₂ u i) * (r₂ i - s₂ u i) < 1 / 100 := by
    have hle : ∑ i : Fin 16, W.mulVec (q₂ - s₂ u) i * W.mulVec (q₂ - s₂ u) i ≤
        ∑ i : Fin 16, (q₂ i - s₂ u i) * (q₂ i - s₂ u i) :=
      proj_norm_sq_le hWt' hW2' (q₂ - s₂ u)
    have heq : ∑ i : Fin 16, (r₂ i - s₂ u i) * (r₂ i - s₂ u i) =
        ∑ i : Fin 16, W.mulVec (q₂ - s₂ u) i * W.mulVec (q₂ - s₂ u) i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : r₂ i - s₂ u i = W.mulVec (q₂ - s₂ u) i := congrFun hr2_diff i
      rw [hi]
    linarith
  obtain ⟨hα, hβ, hγ1, hγ2⟩ :=
    approx_orthonormal_bounds hs1_norm hs2_norm hs12_orth hr1_sq hr2_sq
  let α : ℝ := ∑ j : Fin 16, r₁ j * r₁ j
  let β : ℝ := ∑ j : Fin 16, r₂ j * r₂ j
  let γ : ℝ := ∑ j : Fin 16, r₁ j * r₂ j
  let p₁ : Fin 16 → ℝ := fun i => MvPolynomial.eval u (P₁ i)
  let p₂ : Fin 16 → ℝ := fun i => MvPolynomial.eval u (P₂ i)
  have hp1_val : ∀ i : Fin 16, p₁ i = β * r₁ i - γ * r₂ i := by
    intro i
    simp [p₁, P₁, β, γ, r₁, r₂, map_sub, map_mul, map_sum]
  have hp2_val : ∀ i : Fin 16, p₂ i = β * r₂ i := by
    intro i
    simp [p₂, P₂, β, r₂, map_mul, map_sum]
  have hp1_norm : ∑ i : Fin 16, p₁ i * p₁ i = β * (α * β - γ * γ) := by
    have hpt : ∀ i : Fin 16, p₁ i * p₁ i =
        (β * β * (r₁ i * r₁ i) - 2 * β * γ * (r₁ i * r₂ i)) + γ * γ * (r₂ i * r₂ i) := by
      intro i
      rw [hp1_val i]
      ring
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (β * β * α - 2 * β * γ * γ) + γ * γ * β = β * (α * β - γ * γ)
    ring
  have hp2_norm : ∑ i : Fin 16, p₂ i * p₂ i = β * β * β := by
    have hpt : ∀ i : Fin 16, p₂ i * p₂ i = (β * β) * (r₂ i * r₂ i) := by
      intro i
      rw [hp2_val i]
      ring
    simp_rw [hpt, ← Finset.mul_sum]
    change (β * β) * β = β * β * β
    ring
  have hp12_orth : ∑ i : Fin 16, p₁ i * p₂ i = 0 := by
    have hpt : ∀ i : Fin 16, p₁ i * p₂ i =
        (β * β) * (r₁ i * r₂ i) - (β * γ) * (r₂ i * r₂ i) := by
      intro i
      rw [hp1_val i, hp2_val i]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (β * β) * γ - (β * γ) * β = 0
    ring
  have hp1_vec : p₁ = β • r₁ - γ • r₂ := by
    ext i
    exact hp1_val i
  have hp2_vec : p₂ = β • r₂ := by
    ext i
    exact hp2_val i
  have hWp1 : W.mulVec p₁ = p₁ := by
    rw [hp1_vec, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hWr1, hWr2]
  have hWp2 : W.mulVec p₂ = p₂ := by
    rw [hp2_vec, Matrix.mulVec_smul, hWr2]
  change 0 < ∑ i, p₁ i * p₁ i ∧ 0 < ∑ i, p₂ i * p₂ i ∧
    ∑ i, p₁ i * p₂ i = 0 ∧ W.mulVec p₁ = p₁ ∧ W.mulVec p₂ = p₂
  have hα' : (49 : ℝ) / 100 ≤ α := hα
  have hβ' : (49 : ℝ) / 100 ≤ β := hβ
  have hγ1' : -(43 : ℝ) / 200 < γ := hγ1
  have hγ2' : γ < 43 / 200 := hγ2
  have hβ_pos : 0 < β := by linarith
  have hdet_pos : 0 < α * β - γ * γ := by nlinarith
  refine ⟨?_, ?_, hp12_orth, hWp1, hWp2⟩
  · rw [hp1_norm]
    exact mul_pos hβ_pos hdet_pos
  · rw [hp2_norm]
    exact mul_pos (mul_pos hβ_pos hβ_pos) hβ_pos

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T1

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T2

section Q1
open MvPolynomial

/-- A continuous odd complex function on punctured `R^8` has a zero (lifting on a hemisphere
of a two-sphere). -/
lemma odd_zero (f : (Fin 16 → ℝ) → ℂ) (hc : Continuous f)
    (odd : ∀ x, x ≠ 0 → f (-x) = -f x) : ∃ x, x ≠ 0 ∧ f x = 0 := by
  by_contra! hnone
  let v : ℂ → Fin 16 → ℝ := fun z => ![2 * z.re, 2 * z.im, 1 - Complex.normSq z, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  have hv0 : ∀ z, v z ≠ 0 := by
    intro z h
    have h0 : 2 * z.re = 0 := congrFun h 0
    have h1 : 2 * z.im = 0 := congrFun h 1
    have h2 : 1 - Complex.normSq z = 0 := congrFun h 2
    rw [Complex.normSq_apply, show z.re = 0 by linarith, show z.im = 0 by linarith] at h2
    norm_num at h2
  have hvc : Continuous v := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp [v, Complex.normSq_apply] <;> fun_prop
  have hve : ∀ z, Complex.normSq z = 1 → v (-z) = -v z := by
    intro z hz
    funext i
    fin_cases i <;> simp [v, Complex.normSq_neg, hz]
  let g : ℂ → ℂ := fun z => f (v z)
  have hg : Continuous g := hc.comp hvc
  have hnonzero (z : ℂ) : g z ≠ 0 := hnone _ (hv0 z)
  have hsc : IsSimplyConnected (Set.univ : Set ℂ) := by
    change SimplyConnectedSpace (Set.univ : Set ℂ)
    let _ : ContractibleSpace (Set.univ : Set ℂ) :=
      (convex_univ : Convex ℝ (Set.univ : Set ℂ)).contractibleSpace Set.univ_nonempty
    infer_instance
  obtain ⟨L, hL, hLift⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    hg.continuousOn (by simpa [Set.mem_image] using hnonzero)
  have hLc : Continuous L := continuousOn_univ.mp hL
  have he (z : ℂ) : Complex.exp (L z) = g z := hLift (Set.mem_univ z)
  let ζ (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  have hζc : Continuous ζ := by unfold ζ; fun_prop
  have hζ (t : ℝ) : Complex.normSq (ζ t) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
  have hex (t : ℝ) : Complex.exp (L (-ζ t) - L (ζ t)) = -1 := by
    have h : g (-ζ t) = -g (ζ t) := by
      show f (v (-ζ t)) = -f (v (ζ t))
      rw [hve _ (hζ t), odd _ (hv0 _)]
    rw [Complex.exp_sub, he, he, h, neg_div, div_self (hnonzero _)]
  let d (t : ℝ) : ℝ := (L (-ζ t) - L (ζ t)).im
  have hd : Continuous d := Complex.continuous_im.comp ((hLc.comp hζc.neg).sub (hLc.comp hζc))
  have h0 : ζ 0 = 1 := by simp [ζ]
  have hπ : ζ Real.pi = -1 := Complex.exp_pi_mul_I
  have flip : d Real.pi = -d 0 := by
    simp only [d, hπ, h0, neg_neg, Complex.sub_im]
    ring
  have hz : ∃ t, d t = 0 := by
    by_cases hh : d 0 ≤ 0
    · exact intermediate_value_univ 0 Real.pi hd (show (0 : ℝ) ∈ Set.Icc (d 0) (d Real.pi) from
        ⟨hh, by rw [flip]; linarith⟩)
    · exact intermediate_value_univ Real.pi 0 hd (show (0 : ℝ) ∈ Set.Icc (d Real.pi) (d 0) from
        ⟨by rw [flip]; linarith, by linarith⟩)
  obtain ⟨t, ht⟩ := hz
  have h := congrArg Complex.re (hex t)
  rw [Complex.exp_re, show (L (-ζ t) - L (ζ t)).im = 0 from ht,
    Real.cos_zero, mul_one, Complex.neg_re, Complex.one_re] at h
  linarith [Real.exp_pos (L (-ζ t) - L (ζ t)).re]

lemma sum16 {M : Type*} [AddCommMonoid M] (f : Fin 16 → M) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

/-- The squared norm is irreducible over the complex numbers. -/
lemma irrC : Irreducible (∑ i, X i * X i : MvPolynomial (Fin 16) ℂ) := by
  have h1 : Irreducible (sumSMulXSMulY (Finsupp.equivFunOnFinite.symm (fun _ : Fin 8 => (1 : ℂ)))) := by
    refine irreducible_sumSMulXSMulY _ ?_ ?_
    · exact ⟨0, by simp, 1, by simp, by decide⟩
    · intro r hr
      exact isUnit_of_dvd_one (by simpa using hr 0)
  have h2 : sumSMulXSMulY (Finsupp.equivFunOnFinite.symm (fun _ : Fin 8 => (1 : ℂ))) =
      ∑ k : Fin 8, X (Sum.inl k) * X (Sum.inr k) := by
    rw [sumSMulXSMulY, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  rw [h2] at h1
  have hI : (C Complex.I * C Complex.I : MvPolynomial (Fin 16) ℂ) = -1 := by
    rw [← C_mul, Complex.I_mul_I]; simp
  have hI' : (C Complex.I * C Complex.I : MvPolynomial (Fin 8 ⊕ Fin 8) ℂ) = -1 := by
    rw [← C_mul, Complex.I_mul_I]; simp
  have hh : (C (1 / 2) : MvPolynomial (Fin 16) ℂ) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin 16) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]; norm_num
  have hh' : (C (1 / 2) : MvPolynomial (Fin 8 ⊕ Fin 8) ℂ) * 2 = 1 := by
    rw [show (2 : MvPolynomial (Fin 8 ⊕ Fin 8) ℂ) = C 2 from (map_ofNat C 2).symm, ← C_mul]
    norm_num
  let a : Fin 8 → Fin 16 := ![0, 2, 4, 6, 8, 10, 12, 14]
  let b : Fin 8 → Fin 16 := ![1, 3, 5, 7, 9, 11, 13, 15]
  let P : Fin 8 → MvPolynomial (Fin 8 ⊕ Fin 8) ℂ :=
    fun k => C (1 / 2) * (X (Sum.inl k) + X (Sum.inr k))
  let Q : Fin 8 → MvPolynomial (Fin 8 ⊕ Fin 8) ℂ :=
    fun k => C (1 / 2) * (C Complex.I * (X (Sum.inr k) - X (Sum.inl k)))
  let φ : MvPolynomial (Fin 8 ⊕ Fin 8) ℂ →ₐ[ℂ] MvPolynomial (Fin 16) ℂ :=
    aeval (Sum.elim (fun k => X (a k) + C Complex.I * X (b k))
      (fun k => X (a k) - C Complex.I * X (b k)))
  let ψ : MvPolynomial (Fin 16) ℂ →ₐ[ℂ] MvPolynomial (Fin 8 ⊕ Fin 8) ℂ :=
    aeval ![P 0, Q 0, P 1, Q 1, P 2, Q 2, P 3, Q 3, P 4, Q 4, P 5, Q 5, P 6, Q 6, P 7, Q 7]
  have hφC : ∀ c, φ (C c) = C c := fun c => φ.commutes c
  have hψC : ∀ c, ψ (C c) = C c := fun c => ψ.commutes c
  have hφl : ∀ k, φ (X (Sum.inl k)) = X (a k) + C Complex.I * X (b k) := fun k => by simp [φ]
  have hφr : ∀ k, φ (X (Sum.inr k)) = X (a k) - C Complex.I * X (b k) := fun k => by simp [φ]
  have hφP : ∀ k, φ (P k) = X (a k) := fun k => by
    simp only [P, map_mul, map_add, hφC, hφl, hφr]
    linear_combination X (a k) * hh
  have hφQ : ∀ k, φ (Q k) = X (b k) := fun k => by
    simp only [Q, map_mul, map_sub, hφC, hφl, hφr]
    linear_combination X (b k) * hh - 2 * C (1 / 2) * X (b k) * hI
  have hψa : ∀ k, ψ (X (a k)) = P k := fun k => by fin_cases k <;> simp [ψ, a]
  have hψb : ∀ k, ψ (X (b k)) = Q k := fun k => by fin_cases k <;> simp [ψ, b]
  let e : MvPolynomial (Fin 8 ⊕ Fin 8) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 16) ℂ := by
    refine AlgEquiv.ofAlgHom φ ψ ?_ ?_
    · refine MvPolynomial.algHom_ext fun i => ?_
      show φ (ψ (X i)) = X i
      fin_cases i
      · exact (congrArg φ (hψa 0)).trans (hφP 0)
      · exact (congrArg φ (hψb 0)).trans (hφQ 0)
      · exact (congrArg φ (hψa 1)).trans (hφP 1)
      · exact (congrArg φ (hψb 1)).trans (hφQ 1)
      · exact (congrArg φ (hψa 2)).trans (hφP 2)
      · exact (congrArg φ (hψb 2)).trans (hφQ 2)
      · exact (congrArg φ (hψa 3)).trans (hφP 3)
      · exact (congrArg φ (hψb 3)).trans (hφQ 3)
      · exact (congrArg φ (hψa 4)).trans (hφP 4)
      · exact (congrArg φ (hψb 4)).trans (hφQ 4)
      · exact (congrArg φ (hψa 5)).trans (hφP 5)
      · exact (congrArg φ (hψb 5)).trans (hφQ 5)
      · exact (congrArg φ (hψa 6)).trans (hφP 6)
      · exact (congrArg φ (hψb 6)).trans (hφQ 6)
      · exact (congrArg φ (hψa 7)).trans (hφP 7)
      · exact (congrArg φ (hψb 7)).trans (hφQ 7)
    · refine MvPolynomial.algHom_ext fun i => ?_
      show ψ (φ (X i)) = X i
      rcases i with k | k
      · rw [hφl, map_add, map_mul, hψC, hψa, hψb]
        simp only [P, Q]
        linear_combination X (Sum.inl k) * hh' + C (1 / 2) * (X (Sum.inr k) - X (Sum.inl k)) * hI'
      · rw [hφr, map_sub, map_mul, hψC, hψa, hψb]
        simp only [P, Q]
        linear_combination X (Sum.inr k) * hh' - C (1 / 2) * (X (Sum.inr k) - X (Sum.inl k)) * hI'
  have h3 := (MulEquiv.irreducible_iff (e : MvPolynomial (Fin 8 ⊕ Fin 8) ℂ ≃* MvPolynomial (Fin 16) ℂ)).2 h1
  have h4 : e (∑ k : Fin 8, X (Sum.inl k) * X (Sum.inr k)) = ∑ i, X i * X i := by
    show φ _ = _
    simp only [map_sum, map_mul, hφl, hφr]
    simp only [Fin.sum_univ_eight, sum16, a, b, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -(X 1 * X 1 + X 3 * X 3 + X 5 * X 5 + X 7 * X 7 + X 9 * X 9 + X 11 * X 11 + X 13 * X 13 + X 15 * X 15) * hI
  rw [← h4]
  exact h3

/-- A real polynomial that is a unit over the complex numbers is a unit. -/
lemma unit_of_map {p : MvPolynomial (Fin 16) ℝ} (h : IsUnit (map Complex.ofRealHom p)) :
    IsUnit p := by
  obtain ⟨r, hr, hp⟩ := (isUnit_iff_eq_C_of_isReduced).1 h
  have hp2 : p = C (coeff 0 p) := by
    ext m
    have h1 := congrArg (coeff m) hp
    rw [coeff_map, coeff_C] at h1
    rw [coeff_C]
    split_ifs with hm
    · rw [hm]
    · rw [if_neg hm] at h1
      simpa using h1
  have h0 : coeff 0 p ≠ 0 := by
    intro h0
    rw [hp2, h0] at h
    simp at h
  rw [hp2]
  exact (isUnit_iff_ne_zero.2 h0).map C

/-- The squared norm is irreducible over the real numbers. -/
lemma irrR : Irreducible (∑ i, X i * X i : MvPolynomial (Fin 16) ℝ) := by
  have hm : map Complex.ofRealHom (∑ i, X i * X i : MvPolynomial (Fin 16) ℝ) = ∑ i, X i * X i := by
    simp
  refine ⟨fun h => irrC.not_isUnit (hm ▸ h.map _), fun {a b} hab => ?_⟩
  rcases irrC.isUnit_or_isUnit (a := map Complex.ofRealHom a) (b := map Complex.ofRealHom b)
    (by rw [← hm, hab, map_mul]) with h | h
  · exact Or.inl (unit_of_map h)
  · exact Or.inr (unit_of_map h)

/-- A complex polynomial whose modulus is homogeneous along a real line is homogeneous there. -/
lemma scal (F : MvPolynomial (Fin 16) ℂ) (s : ℕ) (x : Fin 16 → ℝ)
    (h : ∀ t : ℝ, t ≠ 0 → Complex.normSq (eval (fun i => ((t * x i : ℝ) : ℂ)) F) =
      t ^ (2 * s) * Complex.normSq (eval (fun i => ((x i : ℝ) : ℂ)) F)) (t : ℝ) :
    eval (fun i => ((t * x i : ℝ) : ℂ)) F = (t : ℂ) ^ s * eval (fun i => ((x i : ℝ) : ℂ)) F := by
  let f : Polynomial ℂ := aeval (fun i => Polynomial.C (x i : ℂ) * Polynomial.X) F
  have hf : ∀ t : ℝ, f.eval (t : ℂ) = eval (fun i => ((t * x i : ℝ) : ℂ)) F := by
    intro t
    have := MvPolynomial.map_aeval (fun i => Polynomial.C (x i : ℂ) * Polynomial.X)
      (Polynomial.evalRingHom (t : ℂ)) F
    show Polynomial.evalRingHom (t : ℂ) f = _
    rw [this, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
    congr 1
    · ext c; simp
    · funext i
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Complex.ofReal_mul]
      ring
  set κ := eval (fun i => ((x i : ℝ) : ℂ)) F with hκ
  have hf1 : f.eval 1 = κ := by
    have := hf 1
    simpa using this
  have key : f * f.map (starRingEnd ℂ) =
      Polynomial.C ((Complex.normSq κ : ℝ) : ℂ) * Polynomial.X ^ (2 * s) := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
    refine Set.Infinite.mono (s := (fun t : ℝ => (t : ℂ)) '' (Set.Ioi (0 : ℝ))) ?_
      ((Set.Ioi_infinite 0).image (Complex.ofReal_injective.injOn))
    rintro _ ⟨t, ht, rfl⟩
    have h2 : (f.map (starRingEnd ℂ)).eval (t : ℂ) = starRingEnd ℂ (f.eval (t : ℂ)) := by
      have := Polynomial.eval₂_at_apply (p := f) (starRingEnd ℂ) (t : ℂ)
      rwa [Complex.conj_ofReal, ← Polynomial.eval_map] at this
    show (f * f.map (starRingEnd ℂ)).eval (t : ℂ) = _
    rw [Polynomial.eval_mul, h2, Complex.mul_conj, hf, h t (ne_of_gt ht)]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Complex.ofReal_mul, Complex.ofReal_pow, mul_comm]
  rw [← hf]
  by_cases h0 : κ = 0
  · have : f = 0 := by
      rw [h0] at key
      simp only [map_zero, Complex.ofReal_zero, zero_mul, mul_eq_zero] at key
      rcases key with h | h
      · exact h
      · exact (Polynomial.map_eq_zero_iff (starRingEnd ℂ).injective).1 h
    rw [this, h0]; simp
  · have hκ0 : ((Complex.normSq κ : ℝ) : ℂ) ≠ 0 := by
      simpa using h0
    have hd : f ∣ Polynomial.X ^ (2 * s) := by
      have h1 : f ∣ Polynomial.C ((Complex.normSq κ : ℝ) : ℂ) * Polynomial.X ^ (2 * s) :=
        ⟨_, key.symm⟩
      exact ((Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hκ0)).dvd_mul_left).1 h1
    obtain ⟨j, -, u, hu⟩ := (dvd_prime_pow Polynomial.prime_X _).1 hd
    obtain ⟨c, hc, hcu⟩ := Polynomial.isUnit_iff.1 u.isUnit
    have hev : ∀ z : ℂ, f.eval z * c = z ^ j := fun z => by
      have := congrArg (Polynomial.eval z) hu
      rwa [Polynomial.eval_mul, ← hcu, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
        at this
    have hc0 : c ≠ 0 := hc.ne_zero
    have h1 : κ * c = 1 := by rw [← hf1, hev, one_pow]
    have hev2 : ∀ z : ℂ, f.eval z = z ^ j * κ := fun z => by
      apply mul_right_cancel₀ hc0
      rw [hev, mul_assoc, h1, mul_one]
    have hj : j = s := by
      have h2 := h 2 two_ne_zero
      rw [← hf, hev2, map_mul, map_pow] at h2
      have h3 := mul_right_cancel₀ (Complex.normSq_pos.2 h0).ne' h2
      have h4 : Complex.normSq ((2 : ℝ) : ℂ) = 2 ^ 2 := by rw [Complex.normSq_ofReal]; norm_num
      rw [h4, ← pow_mul] at h3
      have := pow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) h3
      omega
    rw [hev2, hj]
end Q1

section Q2
open MvPolynomial

/-- Every nonzero element of a factorial domain is a square times a squarefree element. -/
lemma sq_free {R : Type*} [CommRing R] [IsDomain R] [WfDvdMonoid R] (q : R) (hq : q ≠ 0) :
    ∃ s q0 : R, q = s ^ 2 * q0 ∧ Squarefree q0 := by
  induction q using (wellFounded_dvdNotUnit (α := R)).induction with
  | _ q ih =>
    by_cases h : Squarefree q
    · exact ⟨1, q, by ring, h⟩
    · unfold Squarefree at h
      push Not at h
      obtain ⟨x, ⟨y, hy⟩, hx⟩ := h
      have hy0 : y ≠ 0 := by rintro rfl; exact hq (by rw [hy, mul_zero])
      have hx0 : x ≠ 0 := by rintro rfl; exact hq (by rw [hy]; ring)
      obtain ⟨s, q0, h1, h2⟩ := ih y ⟨hy0, x * x, fun hu => hx (isUnit_of_mul_isUnit_left hu),
        by rw [hy]; ring⟩ hy0
      exact ⟨x * s, q0, by rw [hy, h1]; ring, h2⟩

/-- If a common multiplier turns every minor into a square and the minors generate a power of an
irreducible element, then the multiplier is a square up to that element. -/
lemma sq_class {R ι : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (S : Finset ι)
    (q N : R) (hN : Irreducible N) (hq : q ≠ 0) (m z : ι → R) (h : ∀ i, q * m i = z i ^ 2)
    (k : ℕ) (hk : k ≠ 0) (c : R) (hc : IsUnit c) (hs : ∑ i ∈ S, m i = c * N ^ k) :
    ∃ s c : R, IsUnit c ∧ (q = c * s ^ 2 ∨ q = c * N * s ^ 2) := by
  obtain ⟨s, q0, h1, h2⟩ := sq_free q hq
  have hs0 : s ≠ 0 := by rintro rfl; exact hq (by rw [h1]; ring)
  have hq0 : q0 ≠ 0 := by rintro rfl; exact hq (by rw [h1]; ring)
  have hd : ∀ i, q0 ∣ m i := by
    intro i
    have h3 : s ^ 2 ∣ z i ^ 2 := ⟨q0 * m i, by rw [← h i, h1]; ring⟩
    obtain ⟨y, hy⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1 h3
    have h4 : q0 * m i = y ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hs0)
      rw [← mul_assoc, ← h1, h i, hy]; ring
    obtain ⟨w, hw⟩ := (h2.dvd_pow_iff_dvd two_ne_zero).1 (Dvd.intro _ h4)
    refine ⟨w ^ 2, ?_⟩
    apply mul_left_cancel₀ hq0
    rw [h4, hw]; ring
  have h5 : q0 ∣ N := by
    have : q0 ∣ c * N ^ k := hs ▸ Finset.dvd_sum fun i _ => hd i
    exact (h2.dvd_pow_iff_dvd hk).1 ((hc.dvd_mul_left).1 this)
  obtain ⟨e, he⟩ := h5
  rcases hN.isUnit_or_isUnit he with hu | hu
  · exact ⟨s, q0, hu, Or.inl (by rw [h1]; ring)⟩
  · obtain ⟨u, rfl⟩ := hu
    refine ⟨s, ↑u⁻¹, u⁻¹.isUnit, Or.inr ?_⟩
    rw [h1, he]
    linear_combination -(s ^ 2 * q0) * u.inv_mul

/-- The division step of the descent. -/
lemma dstep {R : Type*} [CommRing R] [IsDomain R] (σ : R →+* R)
    {w : Fin 16 → Fin 16 → R} {F : Fin 16 → R} {d r : R} (hr : Prime r) (hrd : r ∣ d)
    (h : ∀ i j, F i * σ (F j) + σ (F i) * F j = d * w i j) (h2 : IsUnit (2 : R)) :
    ∃ G : Fin 16 → R, (∀ i, F i = r * G i) ∨ (∀ i, σ (F i) = r * G i) := by
  have hii : ∀ i, r ∣ F i ∨ r ∣ σ (F i) := by
    intro i
    have h1 : r ∣ 2 * (F i * σ (F i)) := by
      rw [show 2 * (F i * σ (F i)) = d * w i i by rw [← h i i]; ring]
      exact hrd.mul_right _
    exact hr.dvd_or_dvd ((h2.dvd_mul_left).1 h1)
  have key : (∀ i, r ∣ F i) ∨ (∀ i, r ∣ σ (F i)) := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨i, hi⟩, j, hj⟩ := hc
    have h1 := (hii i).resolve_left hi
    have h3 : r ∣ F i * σ (F j) + σ (F i) * F j := h i j ▸ hrd.mul_right _
    have h4 : r ∣ F i * σ (F j) := (dvd_add_left (h1.mul_right _)).1 h3
    rcases hr.dvd_or_dvd h4 with h5 | h5
    · exact hi h5
    · exact hj h5
  rcases key with hk | hk
  · choose G hG using hk
    exact ⟨G, Or.inl hG⟩
  · choose G hG using hk
    exact ⟨G, Or.inr hG⟩

/-- Descent for primes that do not divide all entries. -/
lemma descD {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (σ : R →+* R) (hσ : ∀ x, σ (σ x) = x) (h2 : IsUnit (2 : R))
    {w : Fin 16 → Fin 16 → R} (d : R) :
    d ≠ 0 → σ d = d → (∀ r, Prime r → r ∣ d → ¬ ∀ i j, r ∣ w i j) →
    ∀ F : Fin 16 → R, (∀ i j, F i * σ (F j) + σ (F i) * F j = d * w i j) →
    ∃ (G : Fin 16 → R) (c : R), IsUnit c ∧ σ c = c ∧
      ∀ i j, G i * σ (G j) + σ (G i) * G j = c * w i j := by
  induction d using (wellFounded_dvdNotUnit (α := R)).induction with
  | _ d ih =>
    intro hd0 hdσ hp F hF
    by_cases hu : IsUnit d
    · exact ⟨F, d, hu, hdσ, hF⟩
    obtain ⟨r, hr, hrd⟩ := WfDvdMonoid.exists_irreducible_factor hu hd0
    have hrp : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.1 hr
    let e : R ≃+* R := RingEquiv.ofRingHom σ σ (RingHom.ext hσ) (RingHom.ext hσ)
    have hrp' : Prime (σ r) := (MulEquiv.prime_iff (e : R ≃* R)).2 hrp
    have hrd' : σ r ∣ d := by rw [← hdσ]; exact map_dvd σ hrd
    have hr0 : r ≠ 0 := hrp.ne_zero
    have hr0' : σ r ≠ 0 := hrp'.ne_zero
    obtain ⟨d1, hd1⟩ := hrd
    obtain ⟨G, hG⟩ : ∃ G : Fin 16 → R, ∀ i j,
        r * σ r * (G i * σ (G j) + σ (G i) * G j) = d * w i j := by
      obtain ⟨G, hG | hG⟩ := dstep σ hrp ⟨d1, hd1⟩ hF h2
      · refine ⟨G, fun i j => ?_⟩
        rw [← hF i j, hG i, hG j, map_mul, map_mul]; ring
      · refine ⟨G, fun i j => ?_⟩
        have hG' : ∀ i, F i = σ r * σ (G i) := fun i => by rw [← map_mul, ← hG i, hσ]
        rw [← hF i j, hG i, hG j, hG' i, hG' j]; ring
    have h3 : ∀ i j, σ r * (G i * σ (G j) + σ (G i) * G j) = d1 * w i j := fun i j => by
      apply mul_left_cancel₀ hr0
      rw [← mul_assoc, hG i j, hd1]; ring
    have h4 : σ r ∣ d1 := by
      by_contra hn
      exact hp _ hrp' hrd' fun i j =>
        (hrp'.dvd_or_dvd (Dvd.intro _ (h3 i j))).resolve_left hn
    obtain ⟨d2, hd2⟩ := h4
    have hdd : d = r * σ r * d2 := by rw [hd1, hd2]; ring
    have hd20 : d2 ≠ 0 := by rintro rfl; exact hd0 (by rw [hdd, mul_zero])
    refine ih d2 ⟨hd20, r * σ r, fun h => hrp.not_isUnit (isUnit_of_mul_isUnit_left h),
      by rw [hdd]; ring⟩ hd20 ?_ ?_ G ?_
    · apply mul_left_cancel₀ (mul_ne_zero hr0 hr0')
      rw [← hdd]
      conv_rhs => rw [← hdσ, hdd]
      rw [map_mul, map_mul, hσ]; ring
    · intro p hpp hpd
      exact hp p hpp (hdd ▸ hpd.mul_left _)
    · intro i j
      apply mul_left_cancel₀ hr0'
      rw [h3 i j, hd2]; ring

/-- Descent with one real prime `N` that may divide all entries. -/
lemma descN {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    (σ : R →+* R) (hσ : ∀ x, σ (σ x) = x) (h2 : IsUnit (2 : R))
    {w : Fin 16 → Fin 16 → R} {N : R} (hN : Prime N) (hNσ : σ N = N)
    (hw : ∀ r, Prime r → (∀ i j, r ∣ w i j) → N ∣ r) (d : R) (hd0 : d ≠ 0) (hdσ : σ d = d)
    (hNd : ¬ N ∣ d) : ∀ (k : ℕ) (F : Fin 16 → R),
    (∀ i j, F i * σ (F j) + σ (F i) * F j = N ^ k * d * w i j) →
    ∃ (G : Fin 16 → R) (c : R), IsUnit c ∧ σ c = c ∧
      ((∀ i j, G i * σ (G j) + σ (G i) * G j = c * w i j) ∨
        ∃ w' : Fin 16 → Fin 16 → R, (∀ i j, w i j = N * w' i j) ∧
          ∀ i j, G i * σ (G j) + σ (G i) * G j = c * w' i j) := by
  have step : ∀ (k : ℕ) (F : Fin 16 → R),
      (∀ i j, F i * σ (F j) + σ (F i) * F j = N ^ (k + 1) * d * w i j) →
      ∃ G : Fin 16 → R, ∀ i j, N * (G i * σ (G j) + σ (G i) * G j) = N ^ k * d * w i j := by
    intro k F hF
    have hq : ∀ G : Fin 16 → R, (∀ i j, N * N * (G i * σ (G j) + σ (G i) * G j) =
        N ^ (k + 1) * d * w i j) →
        ∃ G : Fin 16 → R, ∀ i j, N * (G i * σ (G j) + σ (G i) * G j) = N ^ k * d * w i j :=
      fun G hG => ⟨G, fun i j => by
        apply mul_left_cancel₀ hN.ne_zero
        rw [← mul_assoc, hG i j]; ring⟩
    obtain ⟨G, hG | hG⟩ := dstep σ hN ⟨N ^ k * d, by ring⟩ hF h2
    · refine hq G fun i j => ?_
      rw [← hF i j, hG i, hG j, map_mul, map_mul, hNσ]; ring
    · refine hq G fun i j => ?_
      have hG' : ∀ i, F i = N * σ (G i) := fun i => by rw [← hNσ, ← map_mul, ← hG i, hσ]
      rw [← hF i j, hG i, hG j, hG' i, hG' j]; ring
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    intro F hF
    obtain ⟨G, c, hc, hcσ, hG⟩ := descD σ hσ h2 d hd0 hdσ
      (fun r hr hrd hrw => hNd ((hw r hr hrw).trans hrd)) F (by simpa using hF)
    exact ⟨G, c, hc, hcσ, Or.inl hG⟩
  | one =>
    intro F hF
    obtain ⟨G, hG⟩ := step 0 F hF
    have hdv : ∀ i j, N ∣ w i j := fun i j => by
      have : N ∣ d * w i j := ⟨_, by rw [hG i j]; ring⟩
      exact (hN.dvd_or_dvd this).resolve_left hNd
    choose w' hw' using hdv
    obtain ⟨G', c, hc, hcσ, hG'⟩ := descD σ hσ h2 (w := w') d hd0 hdσ
      (fun r hr hrd hrw => hNd ((hw r hr fun i j => by
        rw [hw' i j]; exact (hrw i j).mul_left _).trans hrd)) G (fun i j => by
        apply mul_left_cancel₀ hN.ne_zero
        rw [hG i j, hw' i j]; ring)
    exact ⟨G', c, hc, hcσ, Or.inr ⟨w', hw', hG'⟩⟩
  | more k ih _ =>
    intro F hF
    obtain ⟨G, hG⟩ := step (k + 1) F hF
    exact ih G fun i j => by
      apply mul_left_cancel₀ hN.ne_zero
      rw [hG i j]; ring
end Q2

section Q3
open MvPolynomial Matrix

lemma eval_scale {P : MvPolynomial (Fin 16) ℝ} {n : ℕ} (h : P.IsHomogeneous n) (t : ℝ)
    (x : Fin 16 → ℝ) : eval (fun i => t * x i) P = t ^ n * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h1 : ∑ i, d i = n := by
    have := h (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h1]
  ring

lemma sph {x : Fin 16 → ℝ} (hx : x ≠ 0) : ∃ r : ℝ, 0 < r ∧ ∃ u : Fin 16 → ℝ,
    ∑ i, u i * u i = 1 ∧ x = fun i => r * u i := by
  have hp : 0 < ∑ i, x i * x i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.2 hi⟩
  have hr := Real.sqrt_pos.2 hp
  refine ⟨_, hr, fun i => (√(∑ i, x i * x i))⁻¹ * x i, ?_, ?_⟩
  · have : ∀ i, (√(∑ i, x i * x i))⁻¹ * x i * ((√(∑ i, x i * x i))⁻¹ * x i) =
        (√(∑ i, x i * x i) * √(∑ i, x i * x i))⁻¹ * (x i * x i) := fun i => by
      rw [mul_inv]; ring
    simp only [this, ← Finset.mul_sum]
    rw [Real.mul_self_sqrt hp.le]
    exact inv_mul_cancel₀ hp.ne'
  · funext i
    rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]

lemma hom_ext {f g : MvPolynomial (Fin 16) ℝ} {n : ℕ} (hf : f.IsHomogeneous n)
    (hg : g.IsHomogeneous n) (h : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → eval u f = eval u g) :
    f = g := by
  have h1 : X 0 * f = X 0 * g := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_mul, map_mul, eval_X]
    by_cases hx : x = 0
    · simp [hx]
    · obtain ⟨r, -, u, hu, rfl⟩ := sph hx
      rw [eval_scale hf, eval_scale hg, h u hu]
  exact mul_left_cancel₀ (X_ne_zero 0) h1

lemma vv (a b c d : Fin 16 → ℝ) :
    vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A rank-two orthogonal projection written with two orthogonal vectors of its image. -/
lemma proj_two {Q : Matrix (Fin 16) (Fin 16) ℝ} (h1 : Q.transpose = Q) (h2 : Q * Q = Q)
    (h3 : Q.trace = 2) {p q : Fin 16 → ℝ} (hp : Q.mulVec p = p) (hq : Q.mulVec q = q)
    (hpq : p ⬝ᵥ q = 0) (i j : Fin 16) :
    (q ⬝ᵥ q) * (p i * p j) + (p ⬝ᵥ p) * (q i * q j) = (p ⬝ᵥ p) * (q ⬝ᵥ q) * Q i j := by
  have hqp : q ⬝ᵥ p = 0 := by rw [dotProduct_comm]; exact hpq
  have e1 : ∀ v : Fin 16 → ℝ, Q.mulVec v = v → Q * vecMulVec v v = vecMulVec v v := fun v hv => by
    rw [Matrix.mul_vecMulVec, hv]
  have e2 : ∀ v : Fin 16 → ℝ, Q.mulVec v = v → vecMulVec v v * Q = vecMulVec v v := fun v hv => by
    rw [Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, h1, hv]
  have ht : ∀ v : Fin 16 → ℝ, (vecMulVec v v).trace = v ⬝ᵥ v := fun v => by
    simp [Matrix.trace, vecMulVec_apply, dotProduct]
  obtain ⟨D, hD⟩ : ∃ D, D = ((p ⬝ᵥ p) * (q ⬝ᵥ q)) • Q - (q ⬝ᵥ q) • vecMulVec p p -
    (p ⬝ᵥ p) • vecMulVec q q := ⟨_, rfl⟩
  have hDt : D.transpose = D := by
    rw [hD]
    simp only [Matrix.transpose_sub, Matrix.transpose_smul, h1, Matrix.transpose_vecMulVec]
  have hDD : D * D = ((p ⬝ᵥ p) * (q ⬝ᵥ q)) • D := by
    rw [hD]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, h2, e1 p hp,
      e1 q hq, e2 p hp, e2 q hq, vv, hpq, hqp, zero_smul, smul_zero]
    module
  have hDtr : D.trace = 0 := by
    rw [hD]
    simp only [Matrix.trace_sub, Matrix.trace_smul, h3, ht, smul_eq_mul]
    ring
  have hz : ∑ i, ∑ j, D i j * D i j = 0 := by
    have : (D * D.transpose).trace = 0 := by rw [hDt, hDD, Matrix.trace_smul, hDtr, smul_zero]
    simpa [Matrix.trace, Matrix.mul_apply] using this
  have h0 : D i j = 0 := by
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => mul_self_nonneg (D i j)).1 hz i (Finset.mem_univ i)
    exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_self_nonneg (D i j)).1 h4 j (Finset.mem_univ j))
  rw [hD] at h0
  simp only [Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul] at h0
  linarith

lemma ev_real (p : MvPolynomial (Fin 16) ℝ) (x : Fin 16 → ℝ) :
    eval (fun i => ((x i : ℝ) : ℂ)) (map Complex.ofRealHom p) = ((eval x p : ℝ) : ℂ) :=
  (MvPolynomial.map_eval Complex.ofRealHom x p).symm

lemma ev_conj (p : MvPolynomial (Fin 16) ℂ) (x : Fin 16 → ℝ) :
    eval (fun i => ((x i : ℝ) : ℂ)) (map (starRingEnd ℂ) p) =
      starRingEnd ℂ (eval (fun i => ((x i : ℝ) : ℂ)) p) := by
  rw [MvPolynomial.map_eval]
  congr 2
  funext i
  simp

lemma ev_diff (p : MvPolynomial (Fin 16) ℂ) :
    Differentiable ℝ (fun x : Fin 16 → ℝ => eval (fun i => ((x i : ℝ) : ℂ)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    exact hp.mul (Complex.ofRealCLM.differentiable.comp (differentiable_apply i))

/-- A polynomial that is homogeneous of degree one on real lines is a linear form. -/
lemma lin (p : MvPolynomial (Fin 16) ℂ)
    (h : ∀ x : Fin 16 → ℝ, x ≠ 0 → ∀ t : ℝ, eval (fun i => ((t * x i : ℝ) : ℂ)) p =
      (t : ℂ) * eval (fun i => ((x i : ℝ) : ℂ)) p) :
    ∃ M : Fin 16 → ℂ, ∀ x : Fin 16 → ℝ, x ≠ 0 →
      eval (fun i => ((x i : ℝ) : ℂ)) p = ∑ j, (x j : ℂ) * M j := by
  set f := fun x : Fin 16 → ℝ => eval (fun i => ((x i : ℝ) : ℂ)) p with hf
  let L := fderiv ℝ f 0
  refine ⟨fun j => L (Pi.single j 1), fun x hx => ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
  have h2 : HasFDerivAt f L ((0 : ℝ) • x) := by
    rw [zero_smul]; exact (ev_diff p 0).hasFDerivAt
  have h3 : HasDerivAt (f ∘ fun t : ℝ => t • x) (L x) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) h2 h1
  have h4 : (f ∘ fun t : ℝ => t • x) = fun t : ℝ => (t : ℂ) * f x := by
    funext t; exact h x hx t
  have h5 : HasDerivAt (fun t : ℝ => (t : ℂ) * f x) (1 * f x) 0 :=
    (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (f x)
  rw [h4] at h3
  have h6 : f x = L x := by rw [← one_mul (f x)]; exact h5.unique h3
  show f x = _
  rw [h6]
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (Pi.single j (x j) : Fin 16 → ℝ) = x j • Pi.single j 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, Complex.real_smul]
end Q3

section Q3b
open MvPolynomial
/-- A real polynomial that scales like a homogeneous one is homogeneous. -/
lemma homog_of_eval {p : MvPolynomial (Fin 16) ℝ} {d : ℕ}
    (h : ∀ (t : ℝ) (x : Fin 16 → ℝ), eval (fun i => t * x i) p = t ^ d * eval x p) : p.IsHomogeneous d := by
  have h0 : ∀ k, k ≠ d → homogeneousComponent k p = 0 := by
    intro k hk
    refine MvPolynomial.funext fun x => ?_
    let f : Polynomial ℝ := ∑ k ∈ Finset.range (p.totalDegree + 1),
      Polynomial.C (eval x (homogeneousComponent k p)) * Polynomial.X ^ k -
      Polynomial.C (eval x p) * Polynomial.X ^ d
    have hf : f = 0 := by
      refine Polynomial.funext fun t => ?_
      simp only [f, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
      have h1 := h t x
      conv_lhs at h1 => rw [← sum_homogeneousComponent p]
      rw [map_sum] at h1
      simp only [eval_scale (homogeneousComponent_isHomogeneous _ p)] at h1
      rw [sub_eq_zero, mul_comm (eval x p), ← h1]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have h2 := congrArg (fun q => Polynomial.coeff q k) hf
    simp only [f, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      if_neg hk, mul_zero, sub_zero, mul_ite, mul_one, Polynomial.coeff_zero, Finset.sum_ite_eq] at h2
    rw [map_zero]
    by_cases h3 : k ∈ Finset.range (p.totalDegree + 1)
    · rwa [if_pos h3] at h2
    · rw [homogeneousComponent_eq_zero k p (by simpa using h3), map_zero]
  have h1 : p = homogeneousComponent d p := by
    conv_lhs => rw [← sum_homogeneousComponent p]
    by_cases h3 : d ∈ Finset.range (p.totalDegree + 1)
    · exact Finset.sum_eq_single_of_mem d h3 fun k _ hk => h0 k hk
    · rw [homogeneousComponent_eq_zero d p (by simpa using h3)]
      exact Finset.sum_eq_zero fun k hk => h0 k fun h => h3 (h ▸ hk)
  rw [h1]
  exact homogeneousComponent_isHomogeneous _ _

end Q3b

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T2

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T2

section Q4
open MvPolynomial Matrix

/-- The product of the two squared norms is a square. -/
lemma prod_sq {w : Fin 16 → Fin 16 → MvPolynomial (Fin 16) ℝ} {P₁ P₂ : Fin 16 → MvPolynomial (Fin 16) ℝ}
    {a b N : MvPolynomial (Fin 16) ℝ} {d e₀ : ℕ} (he₀ : e₀ ≠ 0) (hd : Odd d) (hNi : Irreducible N)
    (hN2 : N.IsHomogeneous 2) (habh : (a * b).IsHomogeneous (4 * d))
    (hpos : ∀ x : Fin 16 → ℝ, x ≠ 0 → 0 < eval x (a * b)) (hNpos : ∀ x : Fin 16 → ℝ, x ≠ 0 → 0 < eval x N)
    (hI : ∀ i j, N ^ e₀ * (b * (P₁ i * P₁ j) + a * (P₂ i * P₂ j)) = a * b * w i j)
    (hT : ∑ i, w i i = 2 * N ^ e₀) (hS : ∀ i j, ∑ k, w i k * w k j = N ^ e₀ * w i j)
    (hsym : ∀ i j, w i j = w j i) : ∃ T : MvPolynomial (Fin 16) ℝ, a * b = T ^ 2 := by
  have hne : (fun _ : Fin 16 => (1 : ℝ)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hab0 : a * b ≠ 0 := by
    intro h
    have := hpos _ hne
    rw [h, map_zero] at this
    exact lt_irrefl _ this
  have h2u : IsUnit (2 : MvPolynomial (Fin 16) ℝ) := by
    rw [show (2 : MvPolynomial (Fin 16) ℝ) = C 2 from (map_ofNat C 2).symm]
    exact (isUnit_iff_ne_zero.2 two_ne_zero).map C
  have hm : ∀ p : Fin 16 × Fin 16, a * b * (w p.1 p.1 * w p.2 p.2 - w p.1 p.2 * w p.1 p.2) =
      (N ^ e₀ * (P₁ p.1 * P₂ p.2 - P₁ p.2 * P₂ p.1)) ^ 2 := by
    rintro ⟨i, j⟩
    apply mul_left_cancel₀ hab0
    calc a * b * (a * b * (w i i * w j j - w i j * w i j))
        = (a * b * w i i) * (a * b * w j j) - (a * b * w i j) * (a * b * w i j) := by ring
      _ = _ := by rw [← hI i i, ← hI j j, ← hI i j]; ring
  have hs : ∑ p : Fin 16 × Fin 16, (w p.1 p.1 * w p.2 p.2 - w p.1 p.2 * w p.1 p.2) = 2 * N ^ (2 * e₀) := by
    rw [Finset.sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have e1 : ∑ i, ∑ j, w i i * w j j = (∑ i, w i i) * ∑ j, w j j := by
      rw [Finset.sum_mul_sum]
    have e2 : ∑ i, ∑ j, w i j * w i j = N ^ e₀ * ∑ i, w i i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hS i i]
      exact Finset.sum_congr rfl fun j _ => by rw [hsym j i]
    show ∑ i, ∑ j, w i i * w j j - ∑ i, ∑ j, w i j * w i j = _
    rw [e1, e2, hT]; ring
  obtain ⟨s, c, hc, h⟩ := sq_class Finset.univ (a * b) N hNi hab0 _ _ hm (2 * e₀) (by omega) 2 h2u hs
  obtain ⟨c0, hc0, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).1 hc
  have hc0' : c0 ≠ 0 := hc0.ne_zero
  rcases h with h | h
  · have hcp : 0 < c0 := by
      have h1 := hpos _ hne
      rw [h, map_mul, map_pow, eval_C] at h1
      exact pos_of_mul_pos_left h1 (sq_nonneg _)
    refine ⟨C (√c0) * s, ?_⟩
    rw [h, mul_pow, ← C_pow, Real.sq_sqrt hcp.le]
  · exfalso
    obtain ⟨e, he⟩ := hd
    have hodd : ∀ x : Fin 16 → ℝ, x ≠ 0 → ((eval (-x) s : ℝ) : ℂ) = -((eval x s : ℝ) : ℂ) := by
      intro x hx
      have h1 := scal (map Complex.ofRealHom s) (2 * d - 1) x (fun t ht => by
        have h2 := ev_real s (fun i => t * x i)
        rw [h2, ev_real s x, Complex.normSq_ofReal, Complex.normSq_ofReal]
        have h3 := eval_scale habh t x
        rw [h] at h3
        simp only [map_mul, map_pow, eval_C, eval_scale hN2] at h3
        have h4 : c0 * eval x N * t ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero hc0' (hNpos x hx).ne') (pow_ne_zero 2 ht)
        apply mul_left_cancel₀ h4
        have h5 : t ^ (4 * d) = t ^ 2 * t ^ (2 * (2 * d - 1)) := by
          rw [← pow_add]; congr 1; omega
        rw [h5] at h3
        linear_combination h3) (-1)
      have h2 := ev_real s (fun i => -1 * x i)
      rw [h2, ev_real s x] at h1
      have h3 : (fun i => -1 * x i) = -x := by funext i; simp
      rw [h3] at h1
      have h6 : ((-1 : ℝ) : ℂ) ^ (2 * d - 1) = -1 := by
        rw [Complex.ofReal_neg, Complex.ofReal_one]
        exact Odd.neg_one_pow ⟨2 * e, by omega⟩
      rw [h1, h6]
      ring
    obtain ⟨x, hx, h0⟩ := odd_zero (fun x => ((eval x s : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp (MvPolynomial.continuous_eval s)) hodd
    have h1 := hpos x hx
    rw [h, map_mul, map_pow, Complex.ofReal_eq_zero.1 h0] at h1
    simp at h1

/-- Real form of the complex factorization. -/
lemma re_form {v : Fin 16 → Fin 16 → MvPolynomial (Fin 16) ℝ} {G : Fin 16 → MvPolynomial (Fin 16) ℂ}
    {γ : ℝ} (h : ∀ i j, G i * map (starRingEnd ℂ) (G j) + map (starRingEnd ℂ) (G i) * G j =
      C (γ : ℂ) * map Complex.ofRealHom (v i j)) (x : Fin 16 → ℝ) (i j : Fin 16) :
    γ * eval x (v i j) = 2 * ((eval (fun i => ((x i : ℝ) : ℂ)) (G i)).re *
        (eval (fun i => ((x i : ℝ) : ℂ)) (G j)).re +
      (eval (fun i => ((x i : ℝ) : ℂ)) (G i)).im * (eval (fun i => ((x i : ℝ) : ℂ)) (G j)).im) := by
  have h1 := congrArg (eval (fun i => ((x i : ℝ) : ℂ))) (h i j)
  simp only [map_add, map_mul, ev_conj, ev_real, eval_C] at h1
  have h2 := congrArg Complex.re h1
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im] at h2
  linarith

/-- The complex vector field that starts the descent and the outcome of the descent. -/
lemma factor {w : Fin 16 → Fin 16 → MvPolynomial (Fin 16) ℝ} {P₁ P₂ : Fin 16 → MvPolynomial (Fin 16) ℝ}
    {a b T : MvPolynomial (Fin 16) ℝ} {e₀ : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b = T ^ 2)
    (hI : ∀ i j, (∑ i, X i * X i) ^ e₀ * (b * (P₁ i * P₁ j) + a * (P₂ i * P₂ j)) = a * b * w i j)
    (hT : ∑ i, w i i = 2 * (∑ i, X i * X i) ^ e₀) :
    ∃ (G : Fin 16 → MvPolynomial (Fin 16) ℂ) (γ : ℝ), γ ≠ 0 ∧
      ((∀ i j, G i * map (starRingEnd ℂ) (G j) + map (starRingEnd ℂ) (G i) * G j =
        C (γ : ℂ) * map Complex.ofRealHom (w i j)) ∨
      ∃ v : Fin 16 → Fin 16 → MvPolynomial (Fin 16) ℝ, (∀ i j, w i j = (∑ i, X i * X i) * v i j) ∧
        ∀ i j, G i * map (starRingEnd ℂ) (G j) + map (starRingEnd ℂ) (G i) * G j =
          C (γ : ℂ) * map Complex.ofRealHom (v i j)) := by
  obtain ⟨NR, hNR⟩ : ∃ NR : MvPolynomial (Fin 16) ℝ, NR = ∑ i, X i * X i := ⟨_, rfl⟩
  rw [← hNR] at hI hT ⊢
  obtain ⟨ι, hι⟩ : ∃ ι, ι = (map Complex.ofRealHom : MvPolynomial (Fin 16) ℝ →+* _) := ⟨_, rfl⟩
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = (map (starRingEnd ℂ) : MvPolynomial (Fin 16) ℂ →+* _) := ⟨_, rfl⟩
  have hιinj : Function.Injective ι := hι ▸ map_injective _ Complex.ofReal_injective
  have hσ : ∀ x, σ (σ x) = x := fun x => by
    rw [hσd, MvPolynomial.map_map]
    have : (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ := by ext z; simp
    rw [this, MvPolynomial.map_id]
  have hσι : ∀ p, σ (ι p) = ι p := fun p => by
    have : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom :=
      RingHom.ext fun z => Complex.conj_ofReal z
    rw [hσd, hι, MvPolynomial.map_map, this]
  have hσI : σ (C Complex.I) = -C Complex.I := by rw [hσd, map_C]; simp
  have hII : (C Complex.I * C Complex.I : MvPolynomial (Fin 16) ℂ) = -1 := by
    rw [← C_mul, Complex.I_mul_I]; simp
  have h2u : IsUnit (2 : MvPolynomial (Fin 16) ℂ) := by
    rw [show (2 : MvPolynomial (Fin 16) ℂ) = C 2 from (map_ofNat C 2).symm]
    exact (isUnit_iff_ne_zero.2 two_ne_zero).map C
  have hNi : Irreducible (ι NR) := by
    have : ι NR = ∑ i, X i * X i := by rw [hι, hNR]; simp
    rw [this]; exact irrC
  have hNp : Prime (ι NR) := UniqueFactorizationMonoid.irreducible_iff_prime.1 hNi
  have hNR0 : NR ≠ 0 := fun h => hNi.ne_zero (by rw [h, map_zero])
  have hd0 : ι (2 * (a * b ^ 2) * NR ^ e₀) ≠ 0 := by
    rw [Ne, map_eq_zero_iff ι hιinj]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero ha (pow_ne_zero 2 hb))) (pow_ne_zero _ hNR0)
  obtain ⟨k, d, hNd, hdk⟩ := WfDvdMonoid.max_power_factor hd0 hNi
  have hd : d ≠ 0 := by rintro rfl; exact hNd (dvd_zero _)
  have hdσ : σ d = d := by
    apply mul_left_cancel₀ (pow_ne_zero k hNp.ne_zero)
    rw [← hdk]
    conv_rhs => rw [← hσι, hdk]
    rw [map_mul, map_pow, hσι]
  have hw : ∀ r, Prime r → (∀ i j, r ∣ ι (w i j)) → ι NR ∣ r := by
    intro r hr h
    have h1 : r ∣ ι (∑ i, w i i) := by
      rw [map_sum]; exact Finset.dvd_sum fun i _ => h i i
    rw [hT, map_mul, map_pow, map_ofNat] at h1
    exact hr.irreducible.dvd_symm hNi (hr.dvd_of_dvd_pow ((h2u.dvd_mul_left).1 h1))
  obtain ⟨G, c, hc, hcσ, hG⟩ := descN σ hσ h2u (w := fun i j => ι (w i j)) hNp (hσι NR) hw d hd hdσ
    hNd k (fun i => ι (NR ^ e₀ * b * P₁ i) + C Complex.I * ι (NR ^ e₀ * T * P₂ i)) (by
      intro i j
      rw [← hdk]
      simp only [map_add, map_mul, hσι, hσI]
      have e := congrArg ι (congrArg (fun p => 2 * b * NR ^ e₀ * p) (hI i j))
      have e2 := congrArg ι hab
      simp only [map_add, map_mul, map_pow, map_ofNat] at e e2 ⊢
      linear_combination e - 2 * ι NR ^ (2 * e₀) * ι (P₂ i) * ι (P₂ j) * e2 -
        2 * ι NR ^ (2 * e₀) * ι T ^ 2 * ι (P₂ i) * ι (P₂ j) * hII)
  obtain ⟨c0, hc0, rfl⟩ := (isUnit_iff_eq_C_of_isReduced).1 hc
  have hcr : starRingEnd ℂ c0 = c0 := by
    rw [hσd, map_C] at hcσ
    exact C_injective _ _ hcσ
  obtain ⟨γ, rfl⟩ := Complex.conj_eq_iff_real.1 hcr
  refine ⟨G, γ, fun h => hc0.ne_zero (by rw [h]; simp), ?_⟩
  rw [← hι, ← hσd]
  rcases hG with hG | ⟨w', hw', hG⟩
  · exact Or.inl hG
  · right
    -- the quotient is real
    have hre : ∀ i j, ∃ v, w' i j = ι v := by
      intro i j
      have hf : σ (w' i j) = w' i j := by
        apply mul_left_cancel₀ hNp.ne_zero
        rw [← hw' i j]
        conv_lhs => rw [← hσι NR, ← map_mul, ← hw' i j]
        exact hσι _
      have hc : ∀ m, coeff m (w' i j) = ((coeff m (w' i j)).re : ℂ) := by
        intro m
        have := congrArg (coeff m) hf
        rw [hσd, coeff_map] at this
        exact (Complex.conj_eq_iff_re.1 this).symm
      have hr : w' i j ∈ Set.range (map Complex.ofRealHom : MvPolynomial (Fin 16) ℝ →+* _) := by
        rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
        intro z hz
        obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
        exact ⟨_, (hc m).symm⟩
      obtain ⟨v, hv⟩ := hr
      exact ⟨v, by rw [hι, hv]⟩
    choose v hv using hre
    refine ⟨v, fun i j => hιinj ?_, fun i j => by rw [hG i j, hv i j]⟩
    rw [map_mul, ← hv i j]
    exact hw' i j

end Q4

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T2

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T2

section Q5
open MvPolynomial Matrix

lemma N_hom : (∑ i, X i * X i : MvPolynomial (Fin 16) ℝ).IsHomogeneous 2 :=
  MvPolynomial.IsHomogeneous.sum _ _ 2 fun j _ => (isHomogeneous_X ℝ j).mul (isHomogeneous_X ℝ j)

lemma N_eval (u : Fin 16 → ℝ) : eval u (∑ i, X i * X i : MvPolynomial (Fin 16) ℝ) = ∑ i, u i * u i := by
  simp

/-- The quotient of a homogeneous polynomial by the squared norm is homogeneous. -/
lemma div_hom {s : ℕ} {P : MvPolynomial (Fin 16) ℝ} (hP : P.IsHomogeneous (s + 2))
    (h : (∑ i, X i * X i) ∣ P) :
    ∃ P' : MvPolynomial (Fin 16) ℝ, P'.IsHomogeneous s ∧ P = (∑ i, X i * X i) * P' := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨homogeneousComponent s Q, homogeneousComponent_isHomogeneous _ _, ?_⟩
  have h1 : homogeneousComponent (s + 2) P = P := by
    rw [homogeneousComponent_of_mem hP, if_pos rfl]
  have h2 : Q = ∑ k ∈ Finset.range (Q.totalDegree + 1), homogeneousComponent k Q :=
    (sum_homogeneousComponent Q).symm
  have h3 : homogeneousComponent (s + 2) ((∑ i, X i * X i) * Q) =
      ∑ k ∈ Finset.range (Q.totalDegree + 1), if k = s then (∑ i, X i * X i) * homogeneousComponent k Q
        else 0 := by
    conv_lhs => rw [h2, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [homogeneousComponent_of_mem (N_hom.mul (homogeneousComponent_isHomogeneous k Q))]
    by_cases hk : k = s
    · rw [if_pos hk, if_pos (by omega)]
    · rw [if_neg hk, if_neg (by omega)]
  rw [← h1, hQ, h3, Finset.sum_ite_eq']
  split_ifs with h4
  · rfl
  · rw [homogeneousComponent_eq_zero s Q (by simpa using h4), mul_zero]

/-- Real and imaginary part of a complex polynomial. -/
lemma re_im (p : MvPolynomial (Fin 16) ℂ) : ∃ A B : MvPolynomial (Fin 16) ℝ, ∀ x : Fin 16 → ℝ,
    eval (fun i => ((x i : ℝ) : ℂ)) p = ((eval x A : ℝ) : ℂ) + ((eval x B : ℝ) : ℂ) * Complex.I := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a.re, C a.im, fun x => by simp only [eval_C]; exact (Complex.re_add_im a).symm⟩
  | add p q hp hq =>
    obtain ⟨A, B, h⟩ := hp
    obtain ⟨A', B', h'⟩ := hq
    exact ⟨A + A', B + B', fun x => by rw [map_add, h, h', map_add, map_add]; push_cast; ring⟩
  | mul_X p i hp =>
    obtain ⟨A, B, h⟩ := hp
    exact ⟨A * X i, B * X i, fun x => by
      rw [map_mul, h, map_mul, map_mul, eval_X, eval_X]; push_cast; ring⟩

/-- The case in which the squared norm does not divide all entries. -/
lemma prim (e : ℕ) (he0 : e ≠ 0) (w : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ))
    (hwh : ∀ l i, (w l i).IsHomogeneous (2 * e))
    (hW : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      let W := Matrix.of fun l i => MvPolynomial.eval u (w l i)
      W.transpose = W ∧ W * W = W ∧ W.mulVec u = 0 ∧ W.trace = 2)
    (hD : OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T0.Dual fun u => Matrix.of fun l i => eval u (w l i))
    (hnd : ¬ ∀ i j, (∑ i, X i * X i : MvPolynomial (Fin 16) ℝ) ∣ w i j) :
    ∃ (s : ℕ) (P Q : Fin 16 → MvPolynomial (Fin 16) ℝ), Odd s ∧ s ≤ e ∧ (∀ i, (P i).IsHomogeneous s) ∧
      (∀ i, (Q i).IsHomogeneous s) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => MvPolynomial.eval u (w l i)) =
          Matrix.vecMulVec (fun i => MvPolynomial.eval u (P i)) (fun i => MvPolynomial.eval u (P i)) +
          Matrix.vecMulVec (fun i => MvPolynomial.eval u (Q i)) (fun i => MvPolynomial.eval u (Q i)) := by
  have hneg : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → ∀ l i, eval (-u) (w l i) = eval u (w l i) := by
    intro u _ l i
    have h1 := eval_scale (hwh l i) (-1) u
    rw [show (fun i => -1 * u i) = -u by funext i; simp, (even_two_mul e).neg_one_pow, one_mul] at h1
    exact h1
  obtain ⟨s₁, s₂, hs1, hs2, hso, hs⟩ := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T1.top
    (fun u => Matrix.of fun l i => eval u (w l i))
    (Continuous.continuousOn (continuous_matrix fun l i => MvPolynomial.continuous_eval (w l i)))
    (fun u hu => by ext l i; exact hneg u hu l i)
    (fun u hu => (hW u hu).1) (fun u hu => (hW u hu).2.1) hD
    (fun u hu => (hW u hu).2.2.2)
  obtain ⟨d, P₁, P₂, hd, hP1, hP2, hP⟩ := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T1.app e w s₁ s₂ hwh
    (fun u hu => ⟨(hW u hu).1, (hW u hu).2.1⟩) hs1 hs2 hso hs
  obtain ⟨N, hN⟩ : ∃ N : MvPolynomial (Fin 16) ℝ, N = ∑ i, X i * X i := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = ∑ i, P₁ i * P₁ i := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∑ i, P₂ i * P₂ i := ⟨_, rfl⟩
  have hNe : ∀ x, eval x N = ∑ i, x i * x i := fun x => by rw [hN]; simp
  have hae : ∀ x, eval x a = ∑ i, eval x (P₁ i) * eval x (P₁ i) := fun x => by rw [ha]; simp
  have hbe : ∀ x, eval x b = ∑ i, eval x (P₂ i) * eval x (P₂ i) := fun x => by rw [hb]; simp
  have hNh : N.IsHomogeneous 2 := by
    rw [hN]
    exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ i)
  have hah : a.IsHomogeneous (d + d) := by
    rw [ha]; exact IsHomogeneous.sum _ _ _ fun i _ => (hP1 i).mul (hP1 i)
  have hbh : b.IsHomogeneous (d + d) := by
    rw [hb]; exact IsHomogeneous.sum _ _ _ fun i _ => (hP2 i).mul (hP2 i)
  have hN2h : (N ^ e).IsHomogeneous (2 * e) := hNh.pow e
  have hu1 : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → eval u N = 1 := fun u hu => by rw [hNe, hu]
  have hNpos : ∀ x : Fin 16 → ℝ, x ≠ 0 → 0 < eval x N := by
    intro x hx
    obtain ⟨r, hr, u, hu, rfl⟩ := sph hx
    rw [eval_scale hNh, hu1 u hu]; positivity
  have hapos : ∀ x : Fin 16 → ℝ, x ≠ 0 → 0 < eval x a := by
    intro x hx
    obtain ⟨r, hr, u, hu, rfl⟩ := sph hx
    have : 0 < eval u a := by rw [hae]; exact (hP u hu).1
    rw [eval_scale hah]; positivity
  have hbpos : ∀ x : Fin 16 → ℝ, x ≠ 0 → 0 < eval x b := by
    intro x hx
    obtain ⟨r, hr, u, hu, rfl⟩ := sph hx
    have : 0 < eval u b := by rw [hbe]; exact (hP u hu).2.1
    rw [eval_scale hbh]; positivity
  have hI : ∀ i j, N ^ e * (b * (P₁ i * P₁ j) + a * (P₂ i * P₂ j)) = a * b * w i j := by
    intro i j
    have h1 : (b * (P₁ i * P₁ j) + a * (P₂ i * P₂ j)).IsHomogeneous (d + d + (d + d)) :=
      (hbh.mul ((hP1 i).mul (hP1 j))).add (hah.mul ((hP2 i).mul (hP2 j)))
    refine hom_ext (n := 2 * e + (d + d + (d + d))) (hN2h.mul h1) ?_ fun u hu => ?_
    · rw [add_comm]; exact (hah.mul hbh).mul (hwh i j)
    · obtain ⟨-, -, h3, h4, h5⟩ := hP u hu
      obtain ⟨k1, k2, -, k4⟩ := hW u hu
      have := proj_two k1 k2 k4 h4 h5 h3 i j
      simp only [map_mul, map_add, map_pow, hu1 u hu, one_pow, one_mul, hae, hbe]
      exact this
  have hsym : ∀ i j, w i j = w j i := fun i j =>
    hom_ext (hwh i j) (hwh j i) fun u hu => congrFun (congrFun (hW u hu).1 j) i
  have h2C : (2 : MvPolynomial (Fin 16) ℝ) = C 2 := (map_ofNat C 2).symm
  have hT : ∑ i, w i i = 2 * N ^ e := by
    refine hom_ext (n := 2 * e) (IsHomogeneous.sum _ _ _ fun i _ => hwh i i) ?_ fun u hu => ?_
    · rw [h2C]; exact hN2h.C_mul 2
    · rw [map_mul, map_pow, hu1 u hu, map_sum, h2C, eval_C, one_pow, mul_one]
      exact (hW u hu).2.2.2
  have hS : ∀ i j, ∑ k, w i k * w k j = N ^ e * w i j := by
    intro i j
    refine hom_ext (n := 2 * e + 2 * e) (IsHomogeneous.sum _ _ _ fun k _ => (hwh i k).mul (hwh k j))
      (hN2h.mul (hwh i j)) fun u hu => ?_
    rw [map_mul, map_pow, hu1 u hu, map_sum, one_pow, one_mul]
    have := congrFun (congrFun (hW u hu).2.1 i) j
    simp only [Matrix.mul_apply, Matrix.of_apply] at this
    simpa only [map_mul] using this
  have hWP : ∀ i, ∑ j, w i j * P₁ j = N ^ e * P₁ i := by
    intro i
    refine hom_ext (n := 2 * e + d) (IsHomogeneous.sum _ _ _ fun k _ => (hwh i k).mul (hP1 k))
      (hN2h.mul (hP1 i)) fun u hu => ?_
    rw [map_mul, map_pow, hu1 u hu, map_sum, one_pow, one_mul]
    have := congrFun (hP u hu).2.2.2.1 i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply] at this
    simpa only [map_mul] using this
  have hNi : Irreducible N := hN ▸ irrR
  have habh : (a * b).IsHomogeneous (4 * d) := by
    have := hah.mul hbh
    rwa [show d + d + (d + d) = 4 * d by ring] at this
  obtain ⟨T, hTT⟩ := prod_sq he0 hd hNi hNh habh
    (fun x hx => by rw [map_mul]; exact mul_pos (hapos x hx) (hbpos x hx)) hNpos hI hT hS hsym
  have hne : (fun _ : Fin 16 => (1 : ℝ)) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have ha0 : a ≠ 0 := by
    intro h; have := hapos _ hne; rw [h, map_zero] at this; exact lt_irrefl _ this
  have hb0 : b ≠ 0 := by
    intro h; have := hbpos _ hne; rw [h, map_zero] at this; exact lt_irrefl _ this
  have hfac := factor (w := w) (P₁ := P₁) (P₂ := P₂) (e₀ := e) ha0 hb0 hTT
    (by rw [← hN]; exact hI) (by rw [← hN]; exact hT)
  rw [← hN] at hfac hnd
  obtain ⟨G, γ, hγ0, hG | ⟨v, hwv, -⟩⟩ := hfac
  swap
  · exact absurd (fun i j => ⟨v i j, hwv i j⟩) hnd
  have hre := re_form hG
  have hsc : ∀ (x : Fin 16 → ℝ) (i : Fin 16) (t : ℝ), eval (fun i => ((t * x i : ℝ) : ℂ)) (G i) =
      (t : ℂ) ^ e * eval (fun i => ((x i : ℝ) : ℂ)) (G i) := by
    intro x i t
    exact scal (G i) e x (fun t _ => by
      have e1 := hre (fun i => t * x i) i i
      have e2 := hre x i i
      rw [eval_scale (hwh i i)] at e1
      rw [Complex.normSq_apply, Complex.normSq_apply]
      linear_combination (1 / 2) * t ^ (2 * e) * e2 - (1 / 2) * e1) t
  have hodd : Odd e := by
    by_contra hev0
    rw [Nat.not_odd_iff_even] at hev0
    have hev : ∀ x : Fin 16 → ℝ, ∀ i, eval (fun i => (((-x) i : ℝ) : ℂ)) (G i) =
        eval (fun i => ((x i : ℝ) : ℂ)) (G i) := by
      intro x i
      have h1 := hsc x i (-1)
      have h3 : (fun i => ((-1 * x i : ℝ) : ℂ)) = fun i => (((-x) i : ℝ) : ℂ) := by
        funext i; simp
      rw [h3] at h1
      rw [h1, Complex.ofReal_neg, Complex.ofReal_one, hev0.neg_one_pow, one_mul]
    have hPodd : ∀ x : Fin 16 → ℝ, ∀ i, eval (-x) (P₁ i) = -eval x (P₁ i) := by
      intro x i
      have h1 := eval_scale (hP1 i) (-1) x
      rw [hd.neg_one_pow, show (fun i => -1 * x i) = -x by funext i; simp] at h1
      rw [h1]; ring
    obtain ⟨x, hx, h0⟩ := odd_zero
      (fun x => ∑ i, ((eval x (P₁ i) : ℝ) : ℂ) * eval (fun i => ((x i : ℝ) : ℂ)) (G i))
      (continuous_finsetSum _ fun i _ =>
        (Complex.continuous_ofReal.comp (MvPolynomial.continuous_eval (P₁ i))).mul
          (ev_diff (G i)).continuous)
      (fun x _ => by
        simp only [hev, hPodd]
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by push_cast; ring)
    have hr0 := congrArg Complex.re h0
    have hi0 := congrArg Complex.im h0
    simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.zero_re, Complex.zero_im] at hr0 hi0
    have hz : ∀ i, eval x (P₁ i) = 0 := by
      intro i
      have h1 := congrArg (eval x) (hWP i)
      rw [map_sum, map_mul, map_pow] at h1
      have h2 : γ * (eval x N ^ e * eval x (P₁ i)) = 0 := by
        rw [← h1, Finset.mul_sum]
        have h3 : ∀ j, γ * eval x (w i j * P₁ j) =
            2 * (eval (fun i => ((x i : ℝ) : ℂ)) (G i)).re *
              (eval x (P₁ j) * (eval (fun i => ((x i : ℝ) : ℂ)) (G j)).re) +
            2 * (eval (fun i => ((x i : ℝ) : ℂ)) (G i)).im *
              (eval x (P₁ j) * (eval (fun i => ((x i : ℝ) : ℂ)) (G j)).im) := fun j => by
          rw [map_mul]
          linear_combination eval x (P₁ j) * hre x i j
        simp only [h3]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hr0, hi0]
        ring
      have h4 := (mul_eq_zero.1 h2).resolve_left hγ0
      exact (mul_eq_zero.1 h4).resolve_left (pow_ne_zero e (hNpos x hx).ne')
    have := hapos x hx
    rw [hae] at this
    simp [hz] at this
  have hγ : 0 < γ := by
    have h1 := congrArg (eval (fun _ : Fin 16 => (1 : ℝ))) hT
    rw [map_sum, h2C, map_mul, map_pow, eval_C] at h1
    have h3 : 0 ≤ γ * (2 * eval (fun _ : Fin 16 => (1 : ℝ)) N ^ e) := by
      rw [← h1, Finset.mul_sum]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [hre]
      have := mul_self_nonneg (eval (fun i : Fin 16 => ((1 : ℝ) : ℂ)) (G i)).re
      have := mul_self_nonneg (eval (fun i : Fin 16 => ((1 : ℝ) : ℂ)) (G i)).im
      linarith
    have h4 : 0 < 2 * eval (fun _ : Fin 16 => (1 : ℝ)) N ^ e := by
      have := pow_pos (hNpos _ hne) e; linarith
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left h3 h4) (Ne.symm hγ0)
  choose A B hAB using fun i => re_im (G i)
  have hA : ∀ x i, (eval (fun i => ((x i : ℝ) : ℂ)) (G i)).re = eval x (A i) := fun x i => by
    rw [hAB]; simp
  have hB : ∀ x i, (eval (fun i => ((x i : ℝ) : ℂ)) (G i)).im = eval x (B i) := fun x i => by
    rw [hAB]; simp
  refine ⟨e, fun i => C √(2 / γ) * A i, fun i => C √(2 / γ) * B i, hodd, le_rfl,
    fun i => (homog_of_eval fun t x => ?_).C_mul _, fun i => (homog_of_eval fun t x => ?_).C_mul _,
    fun u hu => ?_⟩
  · rw [← hA, ← hA, hsc, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  · rw [← hB, ← hB, hsc, ← Complex.ofReal_pow, Complex.im_ofReal_mul]
  · ext i j
    have hsq : √(2 / γ) * √(2 / γ) = 2 / γ := Real.mul_self_sqrt (by positivity)
    have h5 := hre u i j
    have h6 : 2 / γ * γ = 2 := by field_simp
    rw [hA, hA, hB, hB] at h5
    rw [Matrix.add_apply, vecMulVec_apply, vecMulVec_apply, Matrix.of_apply, map_mul, map_mul, map_mul,
      map_mul, eval_C]
    apply mul_left_cancel₀ hγ0
    rw [h5]
    linear_combination -(eval u (A i) * eval u (A j) + eval u (B i) * eval u (B j)) * (γ * hsq + h6)

theorem main : ∀ (d : ℕ) (w : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ)),
    (∀ l i, (w l i).IsHomogeneous (2 * d)) →
    (∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      let W := Matrix.of fun l i => MvPolynomial.eval u (w l i)
      W.transpose = W ∧ W * W = W ∧ W.mulVec u = 0 ∧ W.trace = 2) →
    (OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T0.Dual fun u => Matrix.of fun l i => eval u (w l i)) →
    ∃ (s : ℕ) (P Q : Fin 16 → MvPolynomial (Fin 16) ℝ), Odd s ∧ s ≤ d ∧ (∀ i, (P i).IsHomogeneous s) ∧
      (∀ i, (Q i).IsHomogeneous s) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        (Matrix.of fun l i => MvPolynomial.eval u (w l i)) =
          Matrix.vecMulVec (fun i => MvPolynomial.eval u (P i)) (fun i => MvPolynomial.eval u (P i)) +
          Matrix.vecMulVec (fun i => MvPolynomial.eval u (Q i)) (fun i => MvPolynomial.eval u (Q i)) := by
  intro d
  induction d with
  | zero =>
    intro w hw hW hD
    exfalso
    have hc : ∀ l i, ∃ c, w l i = C c := fun l i =>
      ⟨_, (totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (by simpa using (hw l i).totalDegree_le)))⟩
    choose c hc using hc
    have hz : ∀ l i, c l i = 0 := by
      intro l i
      have h1 := congrFun (hW (Pi.single i 1) (by simp [Pi.single_apply])).2.2.1 l
      simpa [Matrix.mulVec, dotProduct, hc, Pi.single_apply] using h1
    have h2 := (hW (Pi.single 0 1) (by simp [Pi.single_apply])).2.2.2
    simp [Matrix.trace, hc, hz] at h2
  | succ d ih =>
    intro w hw hW hD
    by_cases h : ∀ i j, (∑ i, X i * X i : MvPolynomial (Fin 16) ℝ) ∣ w i j
    · have h1 : ∀ i j, ∃ v : MvPolynomial (Fin 16) ℝ, v.IsHomogeneous (2 * d) ∧
          w i j = (∑ i, X i * X i) * v := fun i j =>
        div_hom (s := 2 * d)
          (by have := hw i j; rwa [show 2 * (d + 1) = 2 * d + 2 by ring] at this) (h i j)
      choose v hv hwv using h1
      have he : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (Matrix.of fun l i => eval u (w l i)) =
          Matrix.of fun l i => eval u (v l i) := by
        intro u hu
        ext l i
        have : eval u (∑ i, X i * X i : MvPolynomial (Fin 16) ℝ) = 1 := by simpa using hu
        rw [Matrix.of_apply, Matrix.of_apply, hwv, map_mul, this, one_mul]
      obtain ⟨s, P, Q, h2, h2', h3, h4, h5⟩ := ih v hv (fun u hu => by
        have := hW u hu
        dsimp only at this ⊢
        rwa [he u hu] at this) (OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T0.Dual.congr he hD)
      exact ⟨s, P, Q, h2, h2'.trans (Nat.le_succ d), h3, h4, fun u hu => by rw [he u hu]; exact h5 u hu⟩
    · exact prim (d + 1) (Nat.succ_ne_zero d) w hw hW hD h

end Q5

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T2

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T3

open MvPolynomial Matrix

abbrev Jac (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (u : Fin 16 → ℝ) :
    Matrix (Fin 16) (Fin 16) ℝ :=
  Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l

/-- The spectral data of the Jacobi operators. -/
def Spec (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ) : Prop :=
  ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
    (∀ t ∈ σ, (E t u).transpose = E t u ∧ E t u * E t u = E t u ∧ (E t u).trace = (m t : ℝ) ∧
      Jac R u * E t u = t • E t u) ∧
    (∀ s ∈ σ, ∀ t ∈ σ, s ≠ t → E s u * E t u = 0) ∧
    ∑ t ∈ σ, E t u = 1 - Matrix.vecMulVec u u

/-- The polarized curvature form. -/
def F4 (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (a b c d : Fin 16 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, a i * b j * c k * d l * R i j k l

variable {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}

lemma F4_jac (u v w : Fin 16 → ℝ) : w ⬝ᵥ (Jac R u).mulVec v = F4 R v u u w := by
  simp only [F4, Jac, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Finset.sum_congr rfl fun l _ => by ring

lemma F4_add1 (a a' b c d : Fin 16 → ℝ) (x y : ℝ) :
    F4 R (x • a + y • a') b c d = x * F4 R a b c d + y * F4 R a' b c d := by
  simp only [F4, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma F4_add2 (a b b' c d : Fin 16 → ℝ) (x y : ℝ) :
    F4 R a (x • b + y • b') c d = x * F4 R a b c d + y * F4 R a b' c d := by
  simp only [F4, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
lemma F4_add3 (a b c c' d : Fin 16 → ℝ) (x y : ℝ) :
    F4 R a b (x • c + y • c') d = x * F4 R a b c d + y * F4 R a b c' d := by
  simp only [F4, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma F4_12 (h : ∀ i j k l, R i j k l = -R j i k l) (a b c d : Fin 16 → ℝ) :
    F4 R a b c d = -F4 R b a c d := by
  simp only [F4]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by rw [h j i]; ring

lemma F4_34 (h : ∀ i j k l, R i j k l = -R i j l k) (a b c d : Fin 16 → ℝ) :
    F4 R a b c d = -F4 R a b d c := by
  simp only [F4, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by rw [h i j l k]; ring

lemma pair (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : Fin 16) :
    R i j k l = R k l i j := by
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h2 i j k l, h2 j k i l, h2 k i j l, h1 k l i j, h2 k l i j, h1 l i j k, h2 l i j k, h1 j k l i,
    h2 j k l i, h1 l i k j, h1 i k j l, h2 i k j l, h1 l j i k, h2 l j i k, h1 j l k i, h2 j l k i,
    h1 k l j i, h1 i j l k, h1 j l i k, h2 j l i k, h1 i l j k, h2 i l j k, h1 k j l i, h1 k i l j]

lemma F4_pair (h : ∀ i j k l, R i j k l = R k l i j) (a b c d : Fin 16 → ℝ) :
    F4 R a b c d = F4 R c d a b := by
  have e : ∀ f : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ,
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
    intro f
    calc ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ k, ∑ j, ∑ l, f i j k l :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ j, ∑ l, f i j k l := Finset.sum_comm
      _ = ∑ k, ∑ i, ∑ l, ∑ j, f i j k l :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_comm
  simp only [F4]
  rw [e]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => by rw [h k l i j]; ring

/-- An eigenvector orthogonal to the base point lies in the image of the eigenprojection. -/
lemma mem_eig {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (h : Spec R σ m E) {t : ℝ} (ht : t ∈ σ) {u v : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1)
    (huv : u ⬝ᵥ v = 0) (hv : (Jac R u).mulVec v = t • v) : (E t u).mulVec v = v := by
  classical
  obtain ⟨h1, h2, h3⟩ := h u hu
  have hs : v = ∑ s ∈ σ, (E s u).mulVec v := by
    have := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℝ => M.mulVec v) h3
    simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec, Matrix.vecMulVec_mulVec, huv] at this
    rw [this]; simp
  have hz : ∀ s ∈ σ, s ≠ t → (E s u).mulVec v = 0 := by
    intro s hs' hst
    have e0 : ∀ r ∈ σ, E s u * (Jac R u * E r u) = if r = s then s • E s u else 0 := by
      intro r hr
      rw [(h1 r hr).2.2.2, Matrix.mul_smul]
      split_ifs with hrs
      · rw [hrs, (h1 s hs').2.1]
      · rw [h2 s hs' r hr (Ne.symm hrs), smul_zero]
    have e1 : (E s u).mulVec ((Jac R u).mulVec v) = s • (E s u).mulVec v := by
      conv_lhs => rw [hs]
      rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_mulVec]
      rw [Finset.sum_congr rfl fun r hr => by rw [e0 r hr], Finset.sum_eq_single_of_mem s hs']
      · rw [if_pos rfl, Matrix.smul_mulVec]
      · intro r _ hr; rw [if_neg hr, Matrix.zero_mulVec]
    rw [hv, Matrix.mulVec_smul] at e1
    have e2 : (t - s) • (E s u).mulVec v = 0 := by rw [sub_smul, e1, sub_self]
    exact (smul_eq_zero.1 e2).resolve_left (sub_ne_zero.2 (Ne.symm hst))
  conv_rhs => rw [hs]
  exact (Finset.sum_eq_single_of_mem t ht hz).symm

/-- The Jacobi operators are symmetric. -/
lemma eig_sym (hp : ∀ i j k l, R i j k l = R k l i j) (h1 : ∀ i j k l, R i j k l = -R j i k l)
    (h2 : ∀ i j k l, R i j k l = -R i j l k) (u : Fin 16 → ℝ) : (Jac R u).transpose = Jac R u := by
  ext l i
  simp only [Jac, Matrix.transpose_apply, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hp l k j i, h1 j i l k, h2 i j l k]; ring

/-- Duality of the eigenvalue relation. -/
lemma duality {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (h : Spec R σ m E) {t : ℝ} (ht : t ∈ σ)
    (hc : Continuous fun u : {u : Fin 16 → ℝ // ∑ i, u i * u i = 1} => E t u.1)
    {u w : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1) (hw : ∑ i, w i * w i = 1)
    (hq : (E t u).mulVec w = w) : (Jac R w).mulVec u = t • u := by
  have hp := pair h1 h2 h3
  have hww : w ⬝ᵥ w = 1 := hw
  have huu : u ⬝ᵥ u = 1 := hu
  have hJw : (Jac R u).mulVec w = t • w := by
    conv_lhs => rw [← hq]
    rw [Matrix.mulVec_mulVec, ((h u hu).1 t ht).2.2.2, Matrix.smul_mulVec, hq]
  have key : ∀ x : Fin 16 → ℝ, x ⬝ᵥ x = 1 → u ⬝ᵥ x = 0 → F4 R w u x w = 0 := by
    intro x hx hux
    have hxu : x ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact hux
    have hS : ∀ s : ℝ, ∑ i, (Real.cos s • u + Real.sin s • x) i * (Real.cos s • u + Real.sin s • x) i = 1 := by
      intro s
      change (Real.cos s • u + Real.sin s • x) ⬝ᵥ (Real.cos s • u + Real.sin s • x) = 1
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hx, huu, hux, hxu,
        smul_eq_mul]
      linear_combination Real.cos_sq_add_sin_sq s
    obtain ⟨e, he⟩ : ∃ e : ℝ → Fin 16 → ℝ, ∀ s, e s = (E t (Real.cos s • u + Real.sin s • x)).mulVec w :=
      ⟨_, fun _ => rfl⟩
    have hec : Continuous e := by
      have : Continuous fun s : ℝ => E t (Real.cos s • u + Real.sin s • x) :=
        hc.comp (f := fun s : ℝ => (⟨Real.cos s • u + Real.sin s • x, hS s⟩ :
          {u : Fin 16 → ℝ // ∑ i, u i * u i = 1})) (Continuous.subtype_mk (by fun_prop) _)
      rw [show e = _ from funext he]
      exact this.matrix_mulVec continuous_const
    have he0 : e 0 = w := by rw [he]; simp [hq]
    have hid : ∀ s : ℝ, Real.sin s * (Real.cos s * (F4 R (e s) u x w + F4 R (e s) x u w) +
        Real.sin s * (F4 R (e s) x x w - F4 R (e s) u u w)) = 0 := by
      intro s
      have e1 : (Jac R (Real.cos s • u + Real.sin s • x)).mulVec (e s) = t • e s := by
        rw [he, Matrix.mulVec_mulVec, ((h _ (hS s)).1 t ht).2.2.2, Matrix.smul_mulVec]
      have e2 := congrArg (fun v => w ⬝ᵥ v) e1
      simp only [F4_jac, F4_add2, F4_add3, dotProduct_smul, smul_eq_mul] at e2
      have e3 : F4 R (e s) u u w = t * (w ⬝ᵥ e s) := by
        rw [← F4_jac, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, eig_sym hp h1 h2, hJw,
          smul_dotProduct, smul_eq_mul]
      linear_combination e2 - e3 + F4 R (e s) u u w * (1 - Real.cos_sq_add_sin_sq s)
    have cF : ∀ b c : Fin 16 → ℝ, Continuous fun s => F4 R (e s) b c w := by
      intro b c; unfold F4
      have : ∀ i, Continuous fun s => e s i := fun i => (continuous_apply i).comp hec
      fun_prop
    obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ s, g s = Real.cos s * (F4 R (e s) u x w + F4 R (e s) x u w) +
        Real.sin s * (F4 R (e s) x x w - F4 R (e s) u u w) := ⟨_, fun _ => rfl⟩
    have cg : Continuous g := by
      rw [show g = _ from funext hg]
      exact (Real.continuous_cos.mul ((cF _ _).add (cF _ _))).add
        (Real.continuous_sin.mul ((cF _ _).sub (cF _ _)))
    have h0 : g 0 = 0 := by
      have t1 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioo 0 1)) (nhds (g 0)) :=
        cg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have t2 : Filter.Tendsto g (nhdsWithin 0 (Set.Ioo 0 1)) (nhds 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hpos : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs.1 (hs.2.trans (by linarith [Real.pi_gt_three]))
        have := hid s
        rw [← hg] at this
        exact ((mul_eq_zero.1 this).resolve_left hpos.ne').symm
      have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsGT one_pos]; infer_instance
      exact tendsto_nhds_unique t1 t2
    rw [hg, he0] at h0
    simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero] at h0
    have e4 : F4 R w x u w = F4 R w u x w := by
      rw [F4_pair hp, F4_12 h1, F4_34 h2, neg_neg]
    linarith
  have huu2 : u ⬝ᵥ (Jac R w).mulVec u = t := by
    have e1 : F4 R w u u w = t := by rw [← F4_jac, hJw, dotProduct_smul, hww, smul_eq_mul, mul_one]
    rw [F4_jac, F4_12 h1, F4_34 h2, neg_neg]; exact e1
  -- the remainder is orthogonal to itself
  obtain ⟨y, hy⟩ : ∃ y, y = (Jac R w).mulVec u - t • u := ⟨_, rfl⟩
  have huy : u ⬝ᵥ y = 0 := by rw [hy, dotProduct_sub, huu2, dotProduct_smul, huu, smul_eq_mul, mul_one, sub_self]
  by_cases hy0 : y = 0
  · rw [hy0] at hy; exact (sub_eq_zero.1 hy.symm)
  exfalso
  have hpos : 0 < y ⬝ᵥ y := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T0.dot_self_pos hy0
  have hk := key (OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T0.nz y) (OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T0.nz_mem hpos) (by rw [OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T0.nz, dotProduct_smul, huy, smul_zero])
  have e5 : y ⬝ᵥ (Jac R w).mulVec u = F4 R w u y w := by
    rw [F4_jac, F4_12 h1, F4_34 h2, neg_neg]
  have e6 : F4 R w u (OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T0.nz y) w = (√(y ⬝ᵥ y))⁻¹ * F4 R w u y w := by
    have := F4_add3 (R := R) w u y 0 w (√(y ⬝ᵥ y))⁻¹ 0
    simpa [OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T0.nz] using this
  rw [e6] at hk
  have e7 := (mul_eq_zero.1 hk).resolve_left (inv_ne_zero (Real.sqrt_pos.2 hpos).ne')
  have e8 : y ⬝ᵥ y = 0 := by
    have hyu : y ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huy
    have e9 := congrArg (fun v => y ⬝ᵥ v) hy
    simp only [dotProduct_sub, e5, e7, dotProduct_smul, hyu, smul_zero, sub_zero] at e9
    exact e9
  exact hpos.ne' e8

/-- Eigenplanes contain the velocity of the great circles that they span. -/
lemma dual {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (h : Spec R σ m E) {t : ℝ} (ht : t ∈ σ)
    (hc : Continuous fun u : {u : Fin 16 → ℝ // ∑ i, u i * u i = 1} => E t u.1)
    (hE0 : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (E t u).mulVec u = 0) : OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T0.Dual (E t) := by
  intro u hu w hw hq x
  have hp := pair h1 h2 h3
  have huu : u ⬝ᵥ u = 1 := hu
  have hww : w ⬝ᵥ w = 1 := hw
  have huw : u ⬝ᵥ w = 0 := by
    rw [← hq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ((h u hu).1 t ht).1, hE0 u hu,
      zero_dotProduct]
  have hwu : w ⬝ᵥ u = 0 := by rw [dotProduct_comm]; exact huw
  have hJw : (Jac R u).mulVec w = t • w := by
    conv_lhs => rw [← hq]
    rw [Matrix.mulVec_mulVec, ((h u hu).1 t ht).2.2.2, Matrix.smul_mulVec, hq]
  have hJu := duality h1 h2 h3 h ht hc hu hw hq
  have cs := Real.cos_sq_add_sin_sq x
  have a1 : (Real.cos x • u + Real.sin x • w) ⬝ᵥ (Real.cos x • u + Real.sin x • w) = 1 := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, huu, hww, huw, hwu,
      smul_eq_mul]
    linear_combination cs
  have a2 : (-Real.sin x • u + Real.cos x • w) ⬝ᵥ (-Real.sin x • u + Real.cos x • w) = 1 := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, huu, hww, huw, hwu,
      smul_eq_mul]
    linear_combination cs
  refine ⟨a1, a2, mem_eig h ht a1 ?_ ?_⟩
  · simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, huu, hww, huw, hwu,
      smul_eq_mul]
    ring
  · have ext : ∀ a b : Fin 16 → ℝ, (∀ z, z ⬝ᵥ a = z ⬝ᵥ b) → a = b := by
      intro a b hab
      funext i
      have := hab (Pi.single i 1)
      simpa using this
    refine ext _ _ fun z => ?_
    have z1 : ∀ c d, F4 R u u c d = 0 := fun c d => by linarith [F4_12 h1 u u c d]
    have z2 : ∀ c d, F4 R w w c d = 0 := fun c d => by linarith [F4_12 h1 w w c d]
    have z3 : F4 R w u u z = t * (z ⬝ᵥ w) := by
      rw [← F4_jac, hJw, dotProduct_smul, smul_eq_mul]
    have z4 : F4 R u w w z = t * (z ⬝ᵥ u) := by
      rw [← F4_jac, hJu, dotProduct_smul, smul_eq_mul]
    have z5 : F4 R w u w z = -(t * (z ⬝ᵥ u)) := by rw [F4_12 h1, z4]
    have z6 : F4 R u w u z = -(t * (z ⬝ᵥ w)) := by rw [F4_12 h1, z3]
    rw [F4_jac]
    simp only [F4_add1, F4_add2, F4_add3, z1, z2, z3, z4, z5, z6, dotProduct_smul, dotProduct_add,
      smul_eq_mul]
    linear_combination (t * (Real.cos x * (z ⬝ᵥ w) - Real.sin x * (z ⬝ᵥ u))) * cs

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T3

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T3

open MvPolynomial Matrix

variable {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}

lemma jac_self (h1 : ∀ i j k l, R i j k l = -R j i k l) (u : Fin 16 → ℝ) :
    (Jac R u).mulVec u = 0 := by
  funext l
  have e1 : F4 R u u u (Pi.single l 1) = 0 := by linarith [F4_12 h1 u u u (Pi.single l 1)]
  rw [← F4_jac] at e1
  simpa using e1

lemma E_self {σ : Finset ℝ} {m : ℝ → ℕ} {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (h : Spec R σ m E) {t : ℝ} (ht : t ∈ σ) {u : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1) :
    (E t u).mulVec u = 0 := by
  classical
  obtain ⟨h1, h2, h3⟩ := h u hu
  have huu : u ⬝ᵥ u = 1 := hu
  have e1 : E t u * ∑ s ∈ σ, E s u = E t u := by
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem t ht, (h1 t ht).2.1]
    intro s hs hst
    exact h2 t ht s hs (Ne.symm hst)
  rw [← e1, h3, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, huu]
  simp

/-- The Lagrange form of an eigenprojection. -/
lemma lag (hR1 : ∀ i j k l, R i j k l = -R j i k l) {σ : Finset ℝ} {m : ℝ → ℕ}
    {E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ}
    (h : Spec R σ m E) {a b t : ℝ} (hσ : σ = {a, b, t}) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t)
    {u : Fin 16 → ℝ} (hu : ∑ i, u i * u i = 1) :
    E t u = ((t - a) * (t - b))⁻¹ • (Jac R u * Jac R u - (a + b) • Jac R u +
      (a * b) • (1 - Matrix.vecMulVec u u)) := by
  classical
  obtain ⟨h1, -, h3⟩ := h u hu
  have hJ : Jac R u = ∑ s ∈ σ, s • E s u := by
    have e : Jac R u * (1 - Matrix.vecMulVec u u) = Jac R u := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_vecMulVec, jac_self hR1]; simp
    conv_lhs => rw [← e, ← h3, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs => (h1 s hs).2.2.2
  have hJ2 : Jac R u * Jac R u = ∑ s ∈ σ, (s * s) • E s u := by
    nth_rw 2 [hJ]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Matrix.mul_smul, (h1 s hs).2.2.2, smul_smul]
  have hd : (t - a) * (t - b) ≠ 0 := mul_ne_zero (sub_ne_zero.2 hat.symm) (sub_ne_zero.2 hbt.symm)
  rw [eq_inv_smul_iff₀ hd, hJ2, hJ, ← h3, hσ]
  simp only [Finset.sum_insert (show a ∉ ({b, t} : Finset ℝ) by simp [hab, hat]),
    Finset.sum_insert (show b ∉ ({t} : Finset ℝ) by simp [hbt]), Finset.sum_singleton]
  module

/-- The eigenprojection is a quartic homogeneous polynomial matrix on the unit sphere. -/
lemma quartic (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (c p q : ℝ) :
    ∃ w : Matrix (Fin 16) (Fin 16) (MvPolynomial (Fin 16) ℝ), (∀ l i, (w l i).IsHomogeneous (2 * 2)) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → (Matrix.of fun l i => eval u (w l i)) =
        c • (Jac R u * Jac R u - p • Jac R u + q • (1 - Matrix.vecMulVec u u)) := by
  let N : MvPolynomial (Fin 16) ℝ := ∑ i, X i * X i
  have hN : N.IsHomogeneous 2 := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T2.N_hom
  let J : Fin 16 → Fin 16 → MvPolynomial (Fin 16) ℝ :=
    fun l i => ∑ j, ∑ k, X j * X k * C (R i j k l)
  have hJ : ∀ l i, (J l i).IsHomogeneous 2 := fun l i =>
    IsHomogeneous.sum _ _ _ fun j _ => IsHomogeneous.sum _ _ _ fun k _ =>
      ((isHomogeneous_X ℝ j).mul (isHomogeneous_X ℝ k)).mul (isHomogeneous_C _ _)
  let T : Fin 16 → Fin 16 → MvPolynomial (Fin 16) ℝ :=
    fun l i => C (if l = i then 1 else 0) * N - X l * X i
  have hT : ∀ l i, (T l i).IsHomogeneous 2 := fun l i =>
    (hN.C_mul _).sub ((isHomogeneous_X ℝ l).mul (isHomogeneous_X ℝ i))
  refine ⟨fun l i => C c * (∑ k, J l k * J k i - C p * (N * J l i) + C q * (N * T l i)), ?_, ?_⟩
  · intro l i
    exact (((IsHomogeneous.sum _ _ _ fun k _ => (hJ l k).mul (hJ k i)).sub
      ((hN.mul (hJ l i)).C_mul _)).add ((hN.mul (hT l i)).C_mul _)).C_mul _
  · intro u hu
    have hNe : eval u N = 1 := by simpa [N] using hu
    have hJe : ∀ l i, eval u (J l i) = Jac R u l i := fun l i => by simp [J, Jac]
    ext l i
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, smul_eq_mul, map_mul, map_add, map_sub, map_sum, eval_C, hNe, hJe, T, eval_X,
      Matrix.one_apply, Matrix.vecMulVec_apply, one_mul, mul_one]

theorem final (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (σ : Finset ℝ) (m : ℝ → ℕ)
    (E : ℝ → (Fin 16 → ℝ) → Matrix (Fin 16) (Fin 16) ℝ) (t : ℝ)
    (hR : (∀ i j k l, R i j k l = -R j i k l) ∧ (∀ i j k l, R i j k l = -R i j l k) ∧
      (∀ i j k l, R i j k l + R j k i l + R k i j l = 0))
    (h : Spec R σ m E) (hc : σ.card = 3) (ht : t ∈ σ) (hm : m t = 2) :
    ∃ (d : ℕ) (L : Fin 2 → Fin 16 → MvPolynomial (Fin 16) ℝ),
      Odd d ∧ d ≤ 2 ∧ (∀ s i, (L s i).IsHomogeneous d) ∧
      ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
        E t u = ∑ s, Matrix.vecMulVec (fun i => eval u (L s i)) (fun i => eval u (L s i)) := by
  classical
  obtain ⟨a, b, hab, herase⟩ := Finset.card_eq_two.1
    (show (σ.erase t).card = 2 by have := Finset.card_erase_add_one ht; omega)
  have hat : a ≠ t := Finset.ne_of_mem_erase (s := σ) (by rw [herase]; simp)
  have hbt : b ≠ t := Finset.ne_of_mem_erase (s := σ) (by rw [herase]; simp)
  have hσ : σ = {a, b, t} := by
    rw [← Finset.insert_erase ht, herase]
    ext s
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  obtain ⟨w, hw, hwe⟩ := quartic R ((t - a) * (t - b))⁻¹ (a + b) (a * b)
  have hE : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 → E t u = Matrix.of fun l i => eval u (w l i) :=
    fun u hu => by rw [hwe u hu]; exact lag hR.1 h hσ hab hat hbt hu
  have hcont : Continuous fun u : {u : Fin 16 → ℝ // ∑ i, u i * u i = 1} => E t u.1 := by
    have : (fun u : {u : Fin 16 → ℝ // ∑ i, u i * u i = 1} => E t u.1) =
        fun u => Matrix.of fun l i => eval u.1 (w l i) := funext fun u => hE u.1 u.2
    rw [this]
    exact continuous_matrix fun l i => (MvPolynomial.continuous_eval (w l i)).comp continuous_subtype_val
  have hD := (dual hR.1 hR.2.1 hR.2.2 h ht hcont fun u hu => E_self h ht hu).congr hE
  obtain ⟨s, P, Q, h1, h2, h3, h4, h5⟩ := OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T2.main 2 w hw (fun u hu => by
    intro W
    have e : W = E t u := (hE u hu).symm
    obtain ⟨k1, k2, k3, -⟩ := (h u hu).1 t ht
    rw [e]
    exact ⟨k1, k2, E_self h ht hu, by rw [k3, hm]; norm_num⟩) hD
  refine ⟨s, ![P, Q], h1, h2, ?_, fun u hu => ?_⟩
  · intro k i
    fin_cases k
    · exact h3 i
    · exact h4 i
  · rw [hE u hu, h5 u hu, Fin.sum_univ_two]
    rfl

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T3

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro R σ m E t hR h hc _ ht hm
  exact OMA.P_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.T3.final R σ m E t hR h hc ht hm
