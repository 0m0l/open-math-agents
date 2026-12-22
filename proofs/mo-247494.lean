import OMAStatements.S_mo_247494

namespace OMA.MO247494Proof
open scoped BigOperators
open S_mo_247494
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev EH (ι : Type*) := EuclideanSpace ℂ ι

noncomputable def diag : (ι → ℂ) →ₗ[ℂ] B (EH ι) where
  toFun a := LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 (fun i => a i * x.ofLp i)
    map_add' := by
      intro x y; apply WithLp.ofLp_injective; funext i
      change a i * (x.ofLp i + y.ofLp i) = a i * x.ofLp i + a i * y.ofLp i
      exact mul_add ..
    map_smul' := by
      intro c x; apply WithLp.ofLp_injective; funext i
      change a i * (c * x.ofLp i) = c * (a i * x.ofLp i)
      ring }
  map_add' := by intro a b; ext x i; change (a i + b i) * x.ofLp i = a i * x.ofLp i + b i * x.ofLp i; exact add_mul ..
  map_smul' := by intro c a; ext x i; change (c * a i) * x.ofLp i = c * (a i * x.ofLp i); ring

@[simp] lemma diag_apply (a : ι → ℂ) (x : EH ι) (i : ι) :
    ((diag a) x).ofLp i = a i * x.ofLp i := rfl

noncomputable def entry : B (EH ι) →ₗ[ℂ] (ι → ℂ) where
  toFun T i := (T (EuclideanSpace.single i 1)).ofLp i
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

@[simp] lemma entry_diag (a : ι → ℂ) : entry (diag a) = a := by
  funext i
  change a i * (EuclideanSpace.single i (1 : ℂ)).ofLp i = a i
  simp

lemma norm_entry_le (T : B (EH ι)) (i : ι) : ‖entry T i‖ ≤ ‖T‖ := by
  calc
    _ ≤ ‖T (EuclideanSpace.single i 1)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖T‖ := by simpa using T.le_opNorm (EuclideanSpace.single i 1)

lemma norm_diag_le (a : ι → ℂ) {r : ℝ} (hr : 0 ≤ r) (ha : ∀ i, ‖a i‖ ≤ r) : ‖diag a‖ ≤ r := by
  apply ContinuousLinearMap.opNorm_le_bound _ hr
  intro x
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hr (norm_nonneg x))
  simp only [← pow_two]
  rw [mul_pow, PiLp.norm_sq_eq_of_L2 _ (diag a x), PiLp.norm_sq_eq_of_L2 _ x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [diag_apply, norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (ha i) 2) (sq_nonneg _)

lemma diag_one : diag (1 : ι → ℂ) = 1 := by ext x i; change 1 * _ = _; exact one_mul _

lemma diag_mul (a b : ι → ℂ) : diag a * diag b = diag (a * b) := by
  ext x i
  change a i * (b i * x.ofLp i) = (a i * b i) * x.ofLp i
  exact (mul_assoc ..).symm

lemma diag_star (a : ι → ℂ) : star (diag a) = diag (fun i => star (a i)) := by
  symm
  change diag _ = (diag a).adjoint
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x y
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm, mul_left_comm, mul_assoc]

lemma conj_diag (e : ι ≃ ι) (a : ι → ℂ) :
    Unitary.conjStarAlgAut ℂ (B (EH ι))
      (Unitary.linearIsometryEquiv.symm (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e)) (diag a) =
      diag (fun k => a (e.symm k)) := by
  rw [Unitary.conjStarAlgAut_symm_unitaryLinearIsometryEquiv]
  ext x k
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  simp [Equiv.piCongrLeft']

lemma contractive {Q : B (EH ι) →ₗ[ℂ] B (EH ι)} (hQ : IsCompletelyContractiveProjection Q)
    (T : B (EH ι)) : ‖Q T‖ ≤ ‖T‖ := by
  let M : Matrix (Fin 1) (Fin 1) (B (EH ι)) := fun _ _ => T
  have norm_const (z : EH ι) : ‖(WithLp.toLp 2 (fun _ : Fin 1 => z) : PiLp 2 _)‖ = ‖z‖ := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    exact Real.sqrt_sq (norm_nonneg z)
  have hb : HasBlockNormBound M ‖T‖ := by
    intro x
    simpa only [M, Fin.sum_univ_one, norm_const] using
      (T.le_opNorm (x.ofLp 0)).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x 0) (norm_nonneg T))
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T)
  intro z
  have hf : M.map Q = fun _ _ => Q T := rfl
  have h := hQ.2 1 M ‖T‖ (norm_nonneg T) hb (WithLp.toLp 2 (fun _ => z))
  change ‖(WithLp.toLp 2 (fun i => ∑ j : Fin 1, (M.map Q i j) z) : PiLp 2 _)‖ ≤ _ at h
  simpa only [hf, Fin.sum_univ_one, norm_const] using h

noncomputable def mix (s t : ι → ι) : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) where
  toFun a k := (a (s k) + a (t k)) / 2
  map_add' := by intro a b; funext k; change (_ + _ + (_ + _)) / (2 : ℂ) = _ / 2 + _ / 2; ring
  map_smul' := by
    intro c a; funext k
    change (c * a (s k) + c * a (t k)) / 2 = c * ((a (s k) + a (t k)) / 2)
    ring

@[simp] lemma mix_apply (s t : ι → ι) (a : ι → ℂ) (k : ι) : mix s t a k = (a (s k) + a (t k)) / 2 := rfl

noncomputable def proj (s t : ι → ι) : B (EH ι) →ₗ[ℂ] B (EH ι) := diag.comp ((mix s t).comp entry)

@[simp] lemma proj_apply (s t : ι → ι) (T : B (EH ι)) : proj s t T = diag (mix s t (entry T)) := rfl

lemma coord_sum {α : Type*} (l : Finset α) (v : α → EH ι) (k : ι) :
    (∑ j ∈ l, v j).ofLp k = ∑ j ∈ l, (v j).ofLp k :=
  map_sum (PiLp.proj 2 (𝕜 := ℂ) (fun _ : ι => ℂ) k) _ _

lemma scalarBlock {n : ℕ} (M : Matrix (Fin n) (Fin n) (B (EH ι))) (r : ℝ)
    (h : HasBlockNormBound M r) (k : ι) (v : EH (Fin n)) :
    ‖(WithLp.toLp 2 (fun i => ∑ j : Fin n, entry (M i j) k * v.ofLp j) : EH (Fin n))‖ ≤ r * ‖v‖ := by
  let x : PiLp 2 (fun _ : Fin n => EH ι) := WithLp.toLp 2 (fun j => EuclideanSpace.single k (v.ofLp j))
  have hx : ‖x‖ = ‖v‖ := by
    rw [PiLp.norm_eq_of_L2 x, PiLp.norm_eq_of_L2 v]
    simp [x]
  let y : PiLp 2 (fun _ : Fin n => EH ι) := WithLp.toLp 2 (fun i => ∑ j : Fin n, M i j (x.ofLp j))
  have hcomp : (WithLp.toLp 2 (fun i => ∑ j : Fin n, entry (M i j) k * v.ofLp j) : EH (Fin n)) =
      WithLp.toLp 2 (fun i => (y.ofLp i).ofLp k) := by
    apply WithLp.ofLp_injective
    funext i
    change (∑ j, entry (M i j) k * v.ofLp j) = (∑ j, M i j (EuclideanSpace.single k (v.ofLp j))).ofLp k
    rw [coord_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hs (a : ℂ) : EuclideanSpace.single k a = a • EuclideanSpace.single k (1 : ℂ) := by
      apply WithLp.ofLp_injective; funext l
      simp [PiLp.smul_apply]
    rw [hs, map_smul]
    change _ = v.ofLp j * entry (M i j) k
    exact mul_comm ..
  rw [hcomp, ← hx]
  refine le_trans ?_ (h x)
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2 y]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (y.ofLp i) k) 2)

lemma proj_bound (s t : ι → ι) {n : ℕ} (M : Matrix (Fin n) (Fin n) (B (EH ι))) (r : ℝ)
    (hr : 0 ≤ r) (h : HasBlockNormBound M r) : HasBlockNormBound (M.map (proj s t)) r := by
  intro x
  let y : PiLp 2 (fun _ : Fin n => EH ι) := WithLp.toLp 2 (fun i => ∑ j : Fin n, (proj s t (M i j)) (x.ofLp j))
  change ‖y‖ ≤ r * ‖x‖
  let slice (z : PiLp 2 (fun _ : Fin n => EH ι)) (k : ι) : EH (Fin n) := WithLp.toLp 2 (fun i => (z.ofLp i).ofLp k)
  have hs (z : PiLp 2 (fun _ : Fin n => EH ι)) : ‖z‖ ^ 2 = ∑ k, ‖slice z k‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, slice]
    exact Finset.sum_comm
  have hb (k : ι) : ‖slice y k‖ ≤ r * ‖slice x k‖ := by
    let a : EH (Fin n) := WithLp.toLp 2 (fun i => ∑ j : Fin n, entry (M i j) (s k) * (slice x k).ofLp j)
    let b : EH (Fin n) := WithLp.toLp 2 (fun i => ∑ j : Fin n, entry (M i j) (t k) * (slice x k).ofLp j)
    have he : slice y k = (1 / 2 : ℂ) • (a + b) := by
      apply WithLp.ofLp_injective
      funext i
      simp only [slice, y, coord_sum, proj_apply, diag_apply, PiLp.smul_apply,
        PiLp.add_apply, smul_eq_mul, a, b, mix_apply]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [he, norm_smul]
    have hc : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num [norm_div]
    rw [hc]
    have ha := scalarBlock M r h (s k) (slice x k)
    have hb := scalarBlock M r h (t k) (slice x k)
    have hab := norm_add_le a b
    change ‖a‖ ≤ _ at ha
    change ‖b‖ ≤ _ at hb
    linarith
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg hr (norm_nonneg x))
  simp only [← pow_two]
  rw [mul_pow, hs y, hs x, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb k) 2
end

universe u
abbrev K := ULift.{u} (Fin 6)
abbrev TOp := B (EH K)
abbrev idx (i : Fin 6) : K := ULift.up i
abbrev vertex (i : Fin 4) : K := idx (Fin.castLE (by decide : 4 ≤ 6) i)

def s (k : K) : K := if k.down = 4 then idx 0 else if k.down = 5 then idx 2 else k
def t (k : K) : K := if k.down = 4 then idx 1 else if k.down = 5 then idx 3 else k

lemma src_s (k : K) : ∃ i : Fin 4, s k = vertex i := by
  obtain ⟨k⟩ := k
  fin_cases k <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

lemma src_t (k : K) : ∃ i : Fin 4, t k = vertex i := by
  obtain ⟨k⟩ := k
  fin_cases k <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩

lemma s_vertex (i : Fin 4) : s (vertex i : K) = vertex i := by fin_cases i <;> rfl
lemma t_vertex (i : Fin 4) : t (vertex i : K) = vertex i := by fin_cases i <;> rfl

lemma mix_vertex (a : K → ℂ) (i : Fin 4) : mix s t a (vertex i) = a (vertex i) := by
  rw [mix_apply, s_vertex, t_vertex]; ring

lemma mix_congr {a b : K → ℂ} (h : ∀ i : Fin 4, a (vertex i) = b (vertex i)) : mix s t a = mix s t b := by
  funext k
  obtain ⟨i, hi⟩ := src_s k
  obtain ⟨j, hj⟩ := src_t k
  simp only [mix_apply, hi, hj, h]

lemma mix_idem (a : K → ℂ) : mix s t (mix s t a) = mix s t a := mix_congr (mix_vertex a)

def balanced (a : K → ℂ) : Prop :=
  a (idx 4) = (a (idx 0) + a (idx 1)) / 2 ∧
  a (idx 5) = (a (idx 2) + a (idx 3)) / 2 ∧ a (idx 4) = a (idx 5)

noncomputable def D : Submodule ℂ (K → ℂ) where
  carrier := {a | balanced a}
  zero_mem' := by simp [balanced]
  add_mem' := by
    intro a b ha hb
    change balanced a at ha
    change balanced b at hb
    rcases ha with ⟨ha, ha', ha''⟩
    rcases hb with ⟨hb, hb', hb''⟩
    change balanced (a+b)
    simp only [balanced, Pi.add_apply]
    constructor
    · rw [ha, hb]; ring
    constructor
    · rw [ha', hb']; ring
    · rw [ha'', hb'']
  smul_mem' := by
    intro c a ha
    change balanced a at ha
    rcases ha with ⟨ha, ha', ha''⟩
    change balanced (c • a)
    simp only [balanced, Pi.smul_apply, smul_eq_mul]
    constructor
    · rw [ha]; ring
    constructor
    · rw [ha']; ring
    · rw [ha'']

lemma balanced_mix (a : K → ℂ) (ha : balanced a) : mix s t a = a := by
  funext k
  obtain ⟨k⟩ := k
  fin_cases k
  · change (a (idx 0) + a (idx 0)) / 2 = a (idx 0); ring
  · change (a (idx 1) + a (idx 1)) / 2 = a (idx 1); ring
  · change (a (idx 2) + a (idx 2)) / 2 = a (idx 2); ring
  · change (a (idx 3) + a (idx 3)) / 2 = a (idx 3); ring
  · exact ha.1.symm
  · exact ha.2.1.symm

noncomputable def peak (i : Fin 4) (k : K) : ℂ :=
  if k = vertex i then 1 else if k = idx (![1,0,3,2] i) then 0 else 1 / 2

lemma peak_bal (i : Fin 4) : balanced (peak i : K → ℂ) := by
  fin_cases i <;> norm_num [balanced, peak, ULift.ext_iff, Fin.ext_iff, Fin.castLE, Fin.castLT]

lemma peak_other (i : Fin 4) (k : K) (h : k ≠ vertex i) : ‖peak i k‖ ≤ (1/2 : ℝ) := by
  rw [peak, if_neg h]
  split <;> norm_num [norm_div]

lemma scalar_zero (z : ℂ) (hp : ‖1 + z‖ ≤ 1) (hm : ‖1 - z‖ ≤ 1) : z = 0 := by
  have h := parallelogram_law_with_norm ℂ (1 : ℂ) z
  have hp' := pow_le_pow_left₀ (norm_nonneg _) hp 2
  have hm' := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [norm_one] at h
  have hz : ‖z‖ = 0 := by nlinarith [sq_nonneg ‖z‖]
  exact norm_eq_zero.mp hz

lemma eval_peak {ι : Type*} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ)
    (hf : ∀ a, (∀ k, ‖a k‖ ≤ 1) → ‖f a‖ ≤ 1)
    (p : ι → ℂ) (i : ι) (hpi : p i = 1) (hp : ∀ k ≠ i, ‖p k‖ ≤ (1/2 : ℝ))
    (hfp : f p = 1) (a : ι → ℂ) : f a = a i := by
  let z := a - a i • p
  have hzi : z i = 0 := by simp [z, hpi]
  let R : ℝ := 2 * (‖z‖ + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  let c : ℂ := (R : ℂ)⁻¹
  have hc : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne')
  let w := c • z
  have hwi : w i = 0 := by simp [w, hzi]
  have hw (k : ι) : ‖w k‖ ≤ (1/2 : ℝ) := by
    change ‖c * z k‖ ≤ _
    rw [norm_mul, show ‖c‖ = R⁻¹ by simp [c, norm_inv, abs_of_pos hR], ← div_eq_inv_mul, div_le_iff₀ hR]
    have h := norm_le_pi_norm z k
    dsimp [R]
    linarith
  have hadd : ‖1 + f w‖ ≤ 1 := by
    rw [← hfp, ← map_add]
    apply hf
    intro k
    by_cases hk : k = i
    · subst k; simp [hpi, hwi]
    · change ‖p k + w k‖ ≤ 1
      have ht := norm_add_le (p k) (w k)
      linarith [hp k hk, hw k]
  have hsub : ‖1 - f w‖ ≤ 1 := by
    rw [← hfp, ← map_sub]
    apply hf
    intro k
    by_cases hk : k = i
    · subst k; simp [hpi, hwi]
    · change ‖p k - w k‖ ≤ 1
      have ht := norm_sub_le (p k) (w k)
      linarith [hp k hk, hw k]
  have hz := scalar_zero (f w) hadd hsub
  change f (c • z) = 0 at hz
  rw [map_smul, smul_eq_mul, mul_eq_zero] at hz
  have hfz := hz.resolve_left hc
  simpa [z, hfp, sub_eq_zero] using hfz

noncomputable def V : Submodule ℂ TOp := D.map diag
noncomputable def P : TOp →ₗ[ℂ] TOp := proj s t

lemma balanced_star {a : K → ℂ} (ha : balanced a) : balanced (fun k => star (a k)) := by
  change balanced (fun k => (starRingEnd ℂ) (a k))
  refine ⟨?_, ?_, congrArg (starRingEnd ℂ) ha.2.2⟩
  · simpa only [map_div₀, map_add, map_ofNat] using congrArg (starRingEnd ℂ) ha.1
  · simpa only [map_div₀, map_add, map_ofNat] using congrArg (starRingEnd ℂ) ha.2.1

lemma V_system : IsOperatorSystem (V : Submodule ℂ TOp.{u}) := by
  constructor
  · exact ⟨(1 : K.{u} → ℂ), by change balanced (1 : K.{u} → ℂ); norm_num [balanced], diag_one⟩
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨_, balanced_star ha, (diag_star a).symm⟩

lemma P_idem (x : TOp) : P (P x) = P x := by simp [P, mix_idem]

lemma V_le : (V : Submodule ℂ TOp) ≤ P.range := by
  rintro x ⟨a, ha, rfl⟩
  exact ⟨diag a, by simp [P, balanced_mix a ha]⟩

lemma P_fixed {x : TOp} (hx : x ∈ P.range) : P x = x := by
  obtain ⟨y, rfl⟩ := hx
  exact P_idem y

lemma P_envelope : IsConcreteInjectiveEnvelope V (P : TOp →ₗ[ℂ] TOp) := by
  refine ⟨⟨P_idem, fun _ => proj_bound s t⟩, V_le, ?_⟩
  intro Q hQ hV hle
  have hv (a : K → ℂ) (i : Fin 4) : entry (Q (diag a)) (vertex i) = a (vertex i) := by
    let f : (K → ℂ) →ₗ[ℂ] ℂ := {
      toFun := fun b => entry (Q (diag b)) (vertex i)
      map_add' := by intro b c; simp
      map_smul' := by intro c b; simp }
    have hf (b : K → ℂ) (hb : ∀ k, ‖b k‖ ≤ 1) : ‖f b‖ ≤ 1 :=
      (norm_entry_le _ _).trans ((contractive hQ _).trans (norm_diag_le b zero_le_one hb))
    have hmem : diag (peak i) ∈ Q.range := hV ⟨peak i, peak_bal i, rfl⟩
    have hfix : Q (diag (peak i)) = diag (peak i) := by
      obtain ⟨y, hy⟩ := hmem
      rw [← hy]; exact hQ.1 y
    have hpi : peak i (vertex i : K) = 1 := by simp [peak]
    have hfp : f (peak i) = 1 := by
      change entry (Q (diag (peak i))) (vertex i) = 1
      rw [hfix, entry_diag, hpi]
    exact eval_peak f hf (peak i) (vertex i) hpi (peak_other i) hfp a
  apply le_antisymm hle
  rintro x ⟨y, rfl⟩
  let a := mix s t (entry y)
  change diag a ∈ Q.range
  refine ⟨diag a, ?_⟩
  calc
    Q (diag a) = P (Q (diag a)) := (P_fixed (hle (LinearMap.mem_range_self Q _))).symm
    _ = diag a := congrArg diag ((mix_congr (hv a)).trans (mix_idem (entry y)))

noncomputable def sw : Equiv.Perm K := Equiv.swap (idx 4) (idx 5)
noncomputable def U : unitary TOp :=
  Unitary.linearIsometryEquiv.symm (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ sw)
noncomputable def act : TOp → TOp := Unitary.conjStarAlgAut ℂ TOp U

lemma act_diag (a : K → ℂ) : act (diag a) = diag (fun k => a (sw k)) := by
  simpa only [act, U, sw, Equiv.symm_swap] using conj_diag sw a

lemma act_V : act '' (V : Set TOp) = (V : Set TOp) := by
  have hfix (x : TOp) (hx : x ∈ V) : act x = x := by
    obtain ⟨a, ha, rfl⟩ := hx
    have hab : balanced a := ha
    rw [act_diag]
    exact congrArg diag (funext (Equiv.apply_swap_eq_self hab.2.2))
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [hfix y hy]
  · intro hx
    exact ⟨x, hx, hfix x hx⟩

lemma envelope_le : concreteCStarEnvelope V (P : TOp →ₗ[ℂ] TOp) ≤ P.range := by
  apply sInf_le
  refine ⟨V_le, le_rfl, ?_, ?_, fun x _ y _ => LinearMap.mem_range_self P (x*y)⟩
  · exact Submodule.closed_of_finiteDimensional _
  · rintro x ⟨y, rfl⟩
    let a := mix s t (entry y)
    change star (diag a) ∈ P.range
    rw [diag_star]
    refine ⟨diag (fun k => star (entry y k)), ?_⟩
    simp only [P, proj_apply, entry_diag]
    apply congrArg diag
    funext k
    change ((starRingEnd ℂ) (entry y (s k)) + (starRingEnd ℂ) (entry y (t k))) / 2 =
      (starRingEnd ℂ) ((entry y (s k) + entry y (t k)) / 2)
    rw [map_div₀, map_add, map_ofNat]

set_option maxRecDepth 2048 in
lemma counter : ∃ x : TOp.{u}, x ∈ concreteCStarEnvelope V P ∧ act x ∉ P.range := by
  let X : TOp.{u} := diag (peak 0)
  have hX : X ∈ V := ⟨peak 0, peak_bal 0, rfl⟩
  refine ⟨P (X * X), ?_, ?_⟩
  · change P (X * X) ∈ sInf _
    rw [Submodule.mem_sInf]
    intro W hW
    exact hW.2.2.2.2 X (hW.1 hX) X (hW.1 hX)
  · intro h
    let a : K.{u} → ℂ := mix s t (peak 0 * peak 0)
    have hxa : P (X*X) = diag a := by simp [X, P, diag_mul, a]
    rw [hxa, act_diag] at h
    have hfi := P_fixed h
    simp only [P, proj_apply, entry_diag] at hfi
    have hf := congrFun (congrArg (entry : TOp.{u} →ₗ[ℂ] (K.{u} → ℂ)) hfi) (idx 4)
    simp only [entry_diag] at hf
    have hl : mix s t (fun k => a (sw k)) (idx 4) = (1/2 : ℂ) := by
      change ((((1 : ℂ)*1+1*1)/2) + (((0:ℂ)*0+0*0)/2)) / 2 = _
      ring
    have hr : a (sw (idx 4)) = (1/4 : ℂ) := by
      change (((1/2:ℂ)*(1/2)) + ((1/2:ℂ)*(1/2))) / 2 = _
      ring
    have hh : (1/2 : ℂ) = 1/4 := hl.symm.trans (hf.trans hr)
    norm_num at hh

end OMA.MO247494Proof

open OMA.MO247494Proof OMA.S_mo_247494

theorem OMA.solution : type_of% @OMA.S_mo_247494.main := by
  intro h
  have h' := h (EH K) V V_system P P_envelope U act_V
  obtain ⟨x, hx, hbad⟩ := counter
  have hmem : act x ∈ act '' (concreteCStarEnvelope V P : Set TOp) := ⟨x, hx, rfl⟩
  rcases h' with he | hs
  · have he' : act '' (concreteCStarEnvelope V P : Set TOp) = (concreteCStarEnvelope V P : Set TOp) := he
    have hIn : act x ∈ (concreteCStarEnvelope V P : Set TOp) := by
      rw [← he']
      exact hmem
    exact hbad (envelope_le hIn)
  · exact hbad (hs hmem)
