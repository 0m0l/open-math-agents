import OMAStatements.S_mo_448003

open OMA.S_mo_448003
open scoped RealInnerProductSpace
open Set Filter Topology Matrix

namespace OMA.P_mo_448003

abbrev X := EuclideanSpace ℝ (Fin 11)
abbrev Y := EuclideanSpace ℝ (Fin 5)
abbrev M := Matrix (Fin 5) (Fin 5) ℝ

noncomputable def D (i : Fin 5) : M := fun a b => if a = i ∧ b = i then 1 else 0
noncomputable def B (i j : Fin 5) (c : ℝ) : M :=
  fun a b => if (a = i ∧ b = j) ∨ (a = j ∧ b = i) then c else 0

noncomputable def A : Fin 11 → M :=
  ![D 0,D 1,D 2,D 3,D 4,B 0 2 1,B 0 3 (1001/1000),B 0 4 (1002/1000),
    B 1 2 (1003/1000),B 1 3 (1004/1000),B 1 4 (1005/1000)]

lemma Dherm (k : Fin 5) : (D k).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  simp [D, and_comm]

lemma Bherm (k l : Fin 5) (c : ℝ) : (B k l c).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro a b
  simp [B, and_comm, or_comm]

lemma herm (j : Fin 11) : (A j).IsHermitian := by
  fin_cases j <;> first | exact Dherm _ | exact Bherm _ _ _

noncomputable def q (y : Y) : X := WithLp.toLp 2
  ![y 0 ^ 2,y 1 ^ 2,y 2 ^ 2,y 3 ^ 2,y 4 ^ 2,
    2*y 0*y 2,2*(1001/1000)*y 0*y 3,2*(1002/1000)*y 0*y 4,
    2*(1003/1000)*y 1*y 2,2*(1004/1000)*y 1*y 3,2*(1005/1000)*y 1*y 4]

lemma cq : Continuous q := by
  unfold q
  fun_prop

noncomputable def T (x : X) : Y →L[ℝ] Y :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 5) (∑ j : Fin 11, x j • A j)

lemma ray (x : X) (y : Y) : inner ℝ (y) (T x y) = inner ℝ (x) (q y) := by
  rw [T, Matrix.inner_toEuclideanCLM, PiLp.inner_apply]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, A, D, B, q,
    Matrix.sum_apply, Matrix.smul_apply]
  ring

lemma symm (x : X) : (T x).IsSymmetric := by
  change (T x : Y →ₗ[ℝ] Y).IsSymmetric
  rw [T, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.isSymmetric_toEuclideanLin_iff]
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro j hj
  exact ((herm j).smul (IsSelfAdjoint.all _)).eq

lemma eval (x : X) : evalNorm ℝ A x = ‖T x‖ / ‖x‖ := by
  rfl

lemma normbound (x : X) (m : ℝ) (hm : 0 ≤ m)
    (h : ∀ y : Y, ‖y‖ = 1 → |inner ℝ (x) (q y)| ≤ m * ‖x‖) :
    ‖T x‖ ≤ m * ‖x‖ := by
  rw [(T x).norm_eq_iSup_rayleighQuotient (symm x)]
  apply ciSup_le
  intro y
  by_cases hy : y = 0
  · simp [hy, mul_nonneg hm (norm_nonneg x)]
  let z : Y := ‖y‖⁻¹ • y
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have hz : ‖z‖ = 1 := by simp [z, norm_smul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg y)), hn]
  have hq := h z hz
  have he := (T x).rayleigh_smul y (inv_ne_zero hn)
  rw [← he]
  change |(T x).reApplyInnerSelf z / ‖z‖^2| ≤ _
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, hz, one_pow, div_one, RCLike.re_to_real,
    real_inner_comm, ray]
  exact hq

lemma openproj : IsOpenMap (@Quotient.mk' _ (rpSetoid 11)) := by
  intro U hU
  rw [← (isQuotientMap_quotient_mk' (s := rpSetoid 11)).isCoinducing.isOpen_preimage]
  let f (c : {c : ℝ // c ≠ 0}) (x : {x : X // x ≠ 0}) : {x : X // x ≠ 0} :=
    ⟨c.1 • x.1, smul_ne_zero c.2 x.2⟩
  have hf (c) : Continuous (f c) := by
    unfold f
    fun_prop
  have he : (@Quotient.mk' _ (rpSetoid 11)) ⁻¹' ((@Quotient.mk' _ (rpSetoid 11)) '' U)
      = ⋃ c : {c : ℝ // c ≠ 0}, f c ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y,hy,hxy⟩
      have hh : ∃ c : ℝ, c ≠ 0 ∧ c • x.1 = y.1 := Quotient.exact hxy.symm
      obtain ⟨c,hc,he⟩ := hh
      exact ⟨⟨c,hc⟩, (show f ⟨c,hc⟩ x = y from Subtype.ext he) ▸ hy⟩
    · rintro ⟨c,hc⟩
      refine ⟨f c x,hc,Quotient.sound ?_⟩
      change ∃ d : ℝ, d ≠ 0 ∧ d • (f c x).1 = x.1
      exact ⟨c.1⁻¹,inv_ne_zero c.2,by simp [f, inv_smul_smul₀ c.2]⟩
  rw [he]
  exact isOpen_iUnion fun c => hU.preimage (hf c)

noncomputable def w (e : Fin 6) : ℝ := ![1,1001/1000,1002/1000,1003/1000,1004/1000,1005/1000] e
def i (e : Fin 6) : Fin 5 := ![0,0,0,1,1,1] e
def j (e : Fin 6) : Fin 5 := ![2,3,4,2,3,4] e
noncomputable def m (e : Fin 6) : ℝ := Real.sqrt (1/2 + w e ^ 2)
noncomputable def center (e : Fin 6) : X := WithLp.toLp 2
  (fun k => if k.val = (i e).val ∨ k.val = (j e).val then 1/2
     else if k.val = e.val + 5 then w e else 0)

lemma mw (e : Fin 6) : 1 ≤ w e := by fin_cases e <;> norm_num [w]
lemma mpos (e : Fin 6) : 0 < m e := by unfold m; positivity
lemma msq (e : Fin 6) : m e ^ 2 = 1/2 + w e ^ 2 := Real.sq_sqrt (by positivity)
lemma nc (e : Fin 6) : ‖center e‖ = m e := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mpos e).le).mp
  rw [EuclideanSpace.real_norm_sq_eq, msq]
  fin_cases e <;> norm_num [center, i, j, w, Fin.sum_univ_succ] <;> ring

lemma center_ne (e : Fin 6) : center e ≠ 0 := by
  intro h
  have := nc e
  rw [h, norm_zero] at this
  exact (mpos e).ne' this.symm

lemma cenray (e : Fin 6) (y : Y) :
    inner ℝ (center e) (q y) = (y (i e)^2+y (j e)^2)/2 + 2*w e^2*y (i e)*y (j e) := by
  fin_cases e <;> norm_num [PiLp.inner_apply, center, q, i, j, w, Fin.sum_univ_succ]
  <;> ring <;> rfl

lemma poly (a b u v z c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (hz : 0 ≤ z) (hs : a+b+u+v+z = 1) (hc : 1 ≤ c)
    (ha' : a < 11/20) (hb' : b < 11/20) (hab : 9/10 < a+b) :
    a^2+b^2+u^2+v^2+z^2+4*c^2*a*b+
        (41/10)*(a*v+a*z+u*b+u*v+u*z) ≤ 1/2+c^2 := by
  let t := u+v+z
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1/10 := by dsimp [t]; linarith
  have hc' : 1 ≤ c^2 := by nlinarith
  have h₁ : a^2+b^2+4*c^2*a*b ≤ (1/2+c^2)*(a+b)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ c^2-1/2 by linarith) (sq_nonneg (a-b))]
  have h₂ : a*v+a*z+u*b ≤ (11/20)*t := by
    dsimp [t]
    nlinarith [mul_nonneg (show 0 ≤ 11/20-a by linarith) (add_nonneg hv hz),
      mul_nonneg (show 0 ≤ 11/20-b by linarith) hu]
  have h₃ : u^2+v^2+z^2+(41/10)*(u*v+u*z) ≤ 3*t^2 := by
    dsimp [t]
    nlinarith [mul_nonneg hu hv,mul_nonneg hu hz,mul_nonneg hv hz,sq_nonneg u,sq_nonneg v,sq_nonneg z]
  have h₄ : (1/2+c^2)*(1-(a+b)^2) ≥ (57/20)*t := by
    have he : 1-(a+b)^2 = t*(2-t) := by dsimp [t]; linear_combination -(1+(a+b)-(u+v+z))*hs
    rw [he]
    have h₅ : (19/10)*t ≤ t*(2-t) := by nlinarith [mul_nonneg ht (show 0 ≤ 1/10-t by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ c^2-1 by linarith) (show 0 ≤ t*(2-t) by linarith)]
  nlinarith [mul_nonneg ht (show 0 ≤ 1/10-t by linarith)]

def good (e : Fin 6) (y : Y) : Prop :=
  y (i e)^2 < 11/20 ∧ y (j e)^2 < 11/20 ∧ 9/10 < y (i e)^2 + y (j e)^2

set_option maxHeartbeats 3000000 in
lemma qbound (e : Fin 6) (y : Y) (hy : ‖y‖ = 1) (hg : good e y) : ‖q y‖ ≤ m e := by
  apply (sq_le_sq₀ (norm_nonneg _) (mpos e).le).mp
  rw [EuclideanSpace.real_norm_sq_eq, msq]
  have hsum := EuclideanSpace.real_norm_sq_eq y
  rw [hy, one_pow] at hsum
  simp [Fin.sum_univ_succ] at hsum
  symm at hsum
  rcases hg with ⟨ha,hb,hab⟩
  fin_cases e
  · norm_num [q, w, Fin.sum_univ_succ, i, j] at ha hb hab ⊢
    have hp := poly (y 0^2) (y 2^2) (y 1^2) (y 3^2) (y 4^2) (1000/1000 : ℝ)
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      (by linarith) (by norm_num) ha hb hab
    nlinarith only [hp, mul_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 3)),mul_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 4)),mul_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 2)),mul_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 3)),mul_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 4))]
  · norm_num [q, w, Fin.sum_univ_succ, i, j] at ha hb hab ⊢
    have hp := poly (y 0^2) (y 3^2) (y 1^2) (y 2^2) (y 4^2) (1001/1000 : ℝ)
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      (by linarith) (by norm_num) ha hb hab
    nlinarith only [hp, mul_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 2)),mul_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 4)),mul_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 2)),mul_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 3)),mul_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 4))]
  · norm_num [q, w, Fin.sum_univ_succ, i, j] at ha hb hab ⊢
    have hp := poly (y 0^2) (y 4^2) (y 1^2) (y 2^2) (y 3^2) (1002/1000 : ℝ)
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      (by linarith) (by norm_num) ha hb hab
    nlinarith only [hp, mul_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 2)),mul_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 3)),mul_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 2)),mul_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 3)),mul_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 4))]
  · norm_num [q, w, Fin.sum_univ_succ, i, j] at ha hb hab ⊢
    have hp := poly (y 1^2) (y 2^2) (y 0^2) (y 3^2) (y 4^2) (1003/1000 : ℝ)
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      (by linarith) (by norm_num) ha hb hab
    nlinarith only [hp, mul_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 2)),mul_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 3)),mul_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 4)),mul_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 3)),mul_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 4))]
  · norm_num [q, w, Fin.sum_univ_succ, i, j] at ha hb hab ⊢
    have hp := poly (y 1^2) (y 3^2) (y 0^2) (y 2^2) (y 4^2) (1004/1000 : ℝ)
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      (by linarith) (by norm_num) ha hb hab
    nlinarith only [hp, mul_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 2)),mul_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 3)),mul_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 4)),mul_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 2)),mul_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 4))]
  · norm_num [q, w, Fin.sum_univ_succ, i, j] at ha hb hab ⊢
    have hp := poly (y 1^2) (y 4^2) (y 0^2) (y 2^2) (y 3^2) (1005/1000 : ℝ)
      (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      (by linarith) (by norm_num) ha hb hab
    nlinarith only [hp, mul_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 2)),mul_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 3)),mul_nonneg (sq_nonneg (y 0)) (sq_nonneg (y 4)),mul_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 2)),mul_nonneg (sq_nonneg (y 1)) (sq_nonneg (y 3))]


lemma far (e : Fin 6) (y : Y) (hy : ‖y‖ = 1) :
    |inner ℝ (center e) (q y)| ≤ m e ^ 2 ∧
      (¬ good e y → |inner ℝ (center e) (q y)| < m e ^ 2) := by
  have hsum : y (i e)^2 + y (j e)^2 ≤ 1 := by
    have hh := EuclideanSpace.real_norm_sq_eq y
    rw [hy, one_pow] at hh
    simp [Fin.sum_univ_succ] at hh
    fin_cases e
    · change y 0^2 + y 2^2 ≤ 1
      nlinarith only [hh,sq_nonneg (y 1),sq_nonneg (y 3),sq_nonneg (y 4)]
    · change y 0^2 + y 3^2 ≤ 1
      nlinarith only [hh,sq_nonneg (y 1),sq_nonneg (y 2),sq_nonneg (y 4)]
    · change y 0^2 + y 4^2 ≤ 1
      nlinarith only [hh,sq_nonneg (y 1),sq_nonneg (y 2),sq_nonneg (y 3)]
    · change y 1^2 + y 2^2 ≤ 1
      nlinarith only [hh,sq_nonneg (y 0),sq_nonneg (y 3),sq_nonneg (y 4)]
    · change y 1^2 + y 3^2 ≤ 1
      nlinarith only [hh,sq_nonneg (y 0),sq_nonneg (y 2),sq_nonneg (y 4)]
    · change y 1^2 + y 4^2 ≤ 1
      nlinarith only [hh,sq_nonneg (y 0),sq_nonneg (y 2),sq_nonneg (y 3)]
  rw [cenray, msq]
  let a := y (i e)
  let b := y (j e)
  let c := w e
  change |(a^2+b^2)/2 + 2*c^2*a*b| ≤ 1/2+c^2 ∧
    (¬ (a^2 < 11/20 ∧ b^2 < 11/20 ∧ 9/10 < a^2+b^2) →
      |(a^2+b^2)/2 + 2*c^2*a*b| < 1/2+c^2)
  change a^2+b^2 ≤ 1 at hsum
  have hc : 1 ≤ c^2 := by have := mw e; dsimp [c]; nlinarith
  have h₁ : 0 ≤ c^2*(a-b)^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h₂ : 0 ≤ c^2*(a+b)^2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h₃ : 0 ≤ c^2*(1-a^2-b^2) := mul_nonneg (sq_nonneg _) (by linarith)
  have hneg : -(1/2+c^2) < (a^2+b^2)/2+2*c^2*a*b := by
    nlinarith [sq_nonneg a,sq_nonneg b]
  have hle : (a^2+b^2)/2+2*c^2*a*b ≤ 1/2+c^2 := by nlinarith
  refine ⟨abs_le.mpr ⟨hneg.le,hle⟩, fun hn => abs_lt.mpr ⟨hneg,?_⟩⟩
  by_contra! h
  have hs : a^2+b^2=1 := by nlinarith
  have he : a=b := by
    have hh : (a-b)^2=0 := by
      have hh := mul_nonneg (show 0 ≤ c^2-1 by linarith) (sq_nonneg (a-b))
      nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
  apply hn
  rw [he] at hs ⊢
  constructor
  · linarith
  constructor <;> linarith

set_option maxHeartbeats 3000000 in
lemma localbound (e : Fin 6) : ∀ᶠ x in 𝓝 (center e), ‖T x‖ ≤ m e * ‖x‖ := by
  have hcompact : IsCompact (Set.univ : Set (Metric.sphere (0:Y) 1)) := isCompact_univ
  have h := hcompact.eventually_forall_of_forall_eventually
    (P := fun (x : X) (y : Metric.sphere (0:Y) 1) => |inner ℝ (x) (q y.1)| ≤ m e * ‖x‖)
    (x₀ := center e) (fun y _ => by
      have hy : ‖y.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using y.2
      by_cases hg : good e y.1
      · have hc : Continuous (fun z : X × Metric.sphere (0:Y) 1 => (z.2.1 : Y) (i e)^2) := by fun_prop
        have hd : Continuous (fun z : X × Metric.sphere (0:Y) 1 => (z.2.1 : Y) (j e)^2) := by fun_prop
        have h₁ := (hc.continuousAt (x := (center e,y))).eventually_lt continuousAt_const hg.1
        have h₂ := (hd.continuousAt (x := (center e,y))).eventually_lt continuousAt_const hg.2.1
        have h₃ := continuousAt_const.eventually_lt ((hc.add hd).continuousAt (x := (center e,y))) hg.2.2
        filter_upwards [h₁,h₂,h₃] with z ha hb hab
        have hz : ‖z.2.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using z.2.2
        have hq := qbound e z.2.1 hz ⟨ha,hb,hab⟩
        calc |inner ℝ (z.1) (q z.2.1)| ≤ ‖z.1‖*‖q z.2.1‖ := abs_real_inner_le_norm _ _
          _ ≤ m e * ‖z.1‖ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      · have hf := (far e y.1 hy).2 hg
        have hl : Continuous (fun z : X × Metric.sphere (0:Y) 1 => |inner ℝ (z.1) (q z.2.1)|) :=
          (continuous_fst.inner (cq.comp (continuous_subtype_val.comp continuous_snd))).abs
        have hr : Continuous (fun z : X × Metric.sphere (0:Y) 1 => m e * ‖z.1‖) := by fun_prop
        have hh : |inner ℝ (center e) (q y.1)| < m e * ‖center e‖ := by rwa [nc, ← pow_two]
        exact ((hl.continuousAt (x := (center e,y))).eventually_lt hr.continuousAt hh).mono fun _ h => h.le)
  filter_upwards [h] with x hx
  apply normbound x (m e) (mpos e).le
  intro y hy
  exact hx ⟨y,by simpa [Metric.mem_sphere,dist_zero_right] using hy⟩ (mem_univ _)

lemma value (e : Fin 6) : evalNorm ℝ A (center e) = m e := by
  rw [eval, div_eq_iff (by rw [nc]; exact (mpos e).ne'), nc, ← pow_two]
  apply le_antisymm
  · simpa [nc, pow_two] using (localbound e).self_of_nhds
  · let y : Y := WithLp.toLp 2 (![![1,0,1,0,0],![1,0,0,1,0],![1,0,0,0,1],![0,1,1,0,0],![0,1,0,1,0],![0,1,0,0,1]] e)
    have hs : ‖y‖^2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      fin_cases e <;> norm_num [y,i,j,Fin.sum_univ_succ]
    have hh := (T (center e)).rayleighQuotient_le_norm y
    rw [ContinuousLinearMap.rayleighQuotient,ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_real, real_inner_comm,ray,cenray,hs] at hh
    have h1 : y (i e) = 1 := by fin_cases e <;> rfl
    have h2 : y (j e) = 1 := by fin_cases e <;> rfl
    rw [h1,h2] at hh
    rw [msq]
    have hh' := le_trans (le_abs_self _) hh
    nlinarith only [hh']

lemma peak (e : Fin 6) :
    IsLocalMax (fObj ℝ A) ((@Quotient.mk' _ (rpSetoid 11)) ⟨center e, center_ne e⟩) := by
  have hh : ∀ᶠ x : {x : X // x ≠ 0} in 𝓝 ⟨center e,center_ne e⟩,
      evalNorm ℝ A x.1 ≤ m e := by
    have h := continuous_subtype_val.continuousAt (x := (⟨center e, center_ne e⟩ : {x : X // x ≠ 0})).eventually (localbound e)
    filter_upwards [h] with x hx
    rw [eval, div_le_iff₀ (norm_pos_iff.mpr x.2)]
    exact hx
  obtain ⟨U,hU,ho,hmem⟩ := mem_nhds_iff.mp hh
  apply Filter.Eventually.mono ((openproj U ho).mem_nhds (mem_image_of_mem _ hmem))
  rintro p ⟨x,hx,rfl⟩
  change evalNorm ℝ A x.1 ≤ evalNorm ℝ A (center e)
  rw [value]
  exact hU hx

end OMA.P_mo_448003

open OMA.P_mo_448003

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448003.main) := by
  classical
  intro H
  obtain ⟨S,hS,hmem⟩ := H.1 5 11 (by decide) (by decide) A herm
  have hi : Function.Injective m := by
    intro a b h
    have hh := congrArg (fun x : ℝ => x^2) h
    rw [msq,msq] at hh
    fin_cases a <;> fin_cases b <;> norm_num [w] at hh <;> rfl
  have hsub : Finset.univ.image m ⊆ S := by
    intro v hv
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hv
    have h := hmem ((@Quotient.mk' _ (rpSetoid 11)) ⟨center e,center_ne e⟩) (peak e)
    change evalNorm ℝ A (center e) ∈ S at h
    rwa [value] at h
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin] at h
  omega
