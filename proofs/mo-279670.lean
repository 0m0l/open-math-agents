import OMAStatements.S_mo_279670
import Mathlib

open MeasureTheory Set

namespace OMA.P279670

theorem quad_bound {K : ℕ} (hK : 0 < K) (e : Fin K → Fin K → ℝ) (he0 : ∀ a b, 0 ≤ e a b)
    (he1 : ∀ a b, e a b ≤ 1 / K) (x : Fin K → ℝ) :
    ∑ a, ∑ b, x a * e a b * x b ≤ ∑ a, x a ^ 2 := by
  have h1 : ∑ a, ∑ b, x a * e a b * x b ≤ ∑ a, ∑ b, |x a| * (1 / (K:ℝ)) * |x b| := by
    apply Finset.sum_le_sum; intro a _; apply Finset.sum_le_sum; intro b _
    calc x a * e a b * x b ≤ |x a * e a b * x b| := le_abs_self _
      _ = |x a| * e a b * |x b| := by rw [abs_mul, abs_mul, abs_of_nonneg (he0 a b)]
      _ ≤ |x a| * (1 / K) * |x b| := by
          gcongr
          exact he1 a b
  have h2 : ∑ a, ∑ b, |x a| * (1 / (K:ℝ)) * |x b| = (1 / K) * (∑ a, |x a|) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have h3 : (∑ a, |x a|) ^ 2 ≤ K * ∑ a, |x a| ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K))) (f := fun a => |x a|)
    simpa using this
  have h4 : ∑ a, |x a| ^ 2 = ∑ a, x a ^ 2 := by simp [sq_abs]
  have hKpos : (0:ℝ) < K := by exact_mod_cast hK
  calc _ ≤ _ := h1
    _ = (1 / K) * (∑ a, |x a|) ^ 2 := h2
    _ ≤ (1 / K) * (K * ∑ a, x a ^ 2) := by rw [← h4]; gcongr
    _ = _ := by field_simp

theorem H_psd {K : ℕ} (hK : 0 < K) (e : Fin K → Fin K → ℝ) (he0 : ∀ a b, 0 ≤ e a b)
    (he1 : ∀ a b, e a b ≤ 1 / K) (hsymm : ∀ a b, e a b = e b a) :
    (Matrix.of fun a b : Fin K => (if a = b then (1:ℝ) / 2 else 0) - e a b / 2).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [hsymm a b]
    by_cases h : a = b
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]
  · have hq := quad_bound hK e he0 he1 x
    have : dotProduct (star x) (Matrix.mulVec (Matrix.of fun a b : Fin K =>
        (if a = b then (1:ℝ) / 2 else 0) - e a b / 2) x) = (1 / 2) * (∑ a, x a ^ 2 - ∑ a, ∑ b, x a * e a b * x b) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, sub_mul, ite_mul,
        zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_sub,
        Finset.mul_sum, Pi.star_apply]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_; ring
      · refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_; ring
    rw [this]
    nlinarith

open scoped MatrixOrder in
theorem gram_realize {K M : ℕ} (hKM : K ≤ M) (G : Matrix (Fin K) (Fin K) ℝ) (hG : G.PosSemidef) :
    ∃ w : Fin K → EuclideanSpace ℝ (Fin M), ∀ i j, inner ℝ (w i) (w j) = G i j := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    (Matrix.nonneg_iff_posSemidef.mpr hG)
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hKM
  refine ⟨fun i => WithLp.toLp 2 (Fin.append (fun k => B k i) (fun _ : Fin r => (0:ℝ))),
    fun i j => ?_⟩
  rw [hB]
  simp [PiLp.inner_apply, Fin.sum_univ_add, Matrix.mul_apply, Matrix.star_eq_conjTranspose]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem exists_lin {ι V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    {v : ι → V} (hv : LinearIndependent ℝ v) (u : ι → W) :
    ∃ T : V →ₗ[ℝ] W, ∀ i, T (v i) = u i := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Finsupp.linearCombination ℝ u).comp hv.repr)
  refine ⟨g, fun i => ?_⟩
  have := LinearMap.congr_fun hg ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
  rw [this, hv.repr_eq_single i _ rfl, Finsupp.linearCombination_single, one_smul]

theorem prof_anti (K : ℕ) (hK : 2 ≤ K) : StrictAntiOn (OMA.S_mo_279670.profile K) (Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  unfold OMA.S_mo_279670.profile
  have hKpos : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  apply Real.sqrt_lt_sqrt
  · positivity
  · have h0 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha two_ne_zero
    have h1 : (K:ℝ) * (1 + a ^ 2) < K * (1 + b ^ 2) := by
      apply mul_lt_mul_of_pos_left _ hKpos; linarith
    have : 1 / ((K:ℝ) * (1 + b ^ 2)) < 1 / (K * (1 + a ^ 2)) :=
      one_div_lt_one_div_of_lt (by positivity) h1
    linarith

theorem realize_main {N M K : ℕ} (hNM : N < M) (hK2 : 2 ≤ K) (hKN : K ≤ N + 1)
    (p : Fin K → OMA.S_mo_279670.Space N) (hp : AffineIndependent ℝ p) :
    OMA.S_mo_279670.realizes M p (OMA.S_mo_279670.profile K) := by
  classical
  have hK : 0 < K := by omega
  have hKpos : (0:ℝ) < K := by exact_mod_cast hK
  let i0 : Fin K := ⟨0, hK⟩
  let e : Fin K → Fin K → ℝ := fun a b =>
    if a = b then 0 else 1 / ((K:ℝ) * (1 + dist (p a) (p b) ^ 2))
  have he0 : ∀ a b, 0 ≤ e a b := by
    intro a b; simp only [e]; split_ifs <;> positivity
  have he1 : ∀ a b, e a b ≤ 1 / K := by
    intro a b; simp only [e]; split_ifs
    · positivity
    · apply one_div_le_one_div_of_le hKpos
      nlinarith [sq_nonneg (dist (p a) (p b))]
  have hsymm : ∀ a b, e a b = e b a := by
    intro a b; simp only [e]
    by_cases h : a = b
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), dist_comm]
  obtain ⟨w, hw⟩ := gram_realize (by omega : K ≤ M) _ (H_psd hK e he0 he1 hsymm)
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ p i0).mp hp
  obtain ⟨T, hT⟩ := exists_lin hli (fun i => w i - w i0)
  have hTi : ∀ i, T (p i) = T (p i0) + (w i - w i0) := by
    intro i
    by_cases h : i = i0
    · subst h; simp
    · have := hT ⟨i, h⟩
      simp only [vsub_eq_sub, map_sub] at this
      rw [← this]; abel
  refine ⟨T, fun i j hij => ?_⟩
  rw [dist_eq_norm, hTi i, hTi j]
  have hsub : T (p i0) + (w i - w i0) - (T (p i0) + (w j - w i0)) = w i - w j := by abel
  rw [hsub]
  have hn : ‖w i - w j‖ ^ 2 = 1 + e i j := by
    rw [@norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hw, hw, hw]
    simp only [Matrix.of_apply, if_true, if_neg hij]
    have h1 : e i i = 0 := by simp [e]
    have h2 : e j j = 0 := by simp [e]
    rw [h1, h2]; ring
  unfold OMA.S_mo_279670.profile
  rw [← Real.sqrt_sq (norm_nonneg (w i - w j)), hn]
  simp only [e, if_neg hij]

theorem cons_affInd {X : Type*} [AddCommGroup X] [Module ℝ X] {n : ℕ} (x : X) (q : Fin n → X)
    (hq : AffineIndependent ℝ q) (hx : x ∉ affineSpan ℝ (range q)) :
    AffineIndependent ℝ (Fin.cons x q : Fin (n+1) → X) := by
  apply AffineIndependent.affineIndependent_of_notMem_span (i := 0)
  · let f : {y : Fin (n+1) // y ≠ 0} ↪ Fin n :=
      ⟨fun y => y.1.pred y.2, fun a b h => Subtype.ext ((Fin.pred_inj).mp h)⟩
    have : (fun y : {y : Fin (n+1) // y ≠ 0} => (Fin.cons x q : Fin (n+1) → X) y) = q ∘ f := by
      funext y
      simp only [Function.comp_apply, f]
      conv_lhs => rw [← Fin.succ_pred y.1 y.2]
      rw [Fin.cons_succ]; rfl
    rw [this]; exact hq.comp_embedding f
  · have : (Fin.cons x q : Fin (n+1) → X) '' {y | y ≠ 0} = range q := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨y.pred hy, ?_⟩
        conv_rhs => rw [← Fin.succ_pred y hy]
        rw [Fin.cons_succ]
      · rintro ⟨j, rfl⟩; exact ⟨j.succ, Fin.succ_ne_zero j, by simp⟩
    rw [this]; simpa using hx

theorem ae_affInd (N : ℕ) : ∀ n, n ≤ N + 1 →
    ∀ᵐ p : Fin n → (Fin N → ℝ), AffineIndependent ℝ p := by
  intro n
  induction n with
  | zero => intro _; exact Filter.Eventually.of_forall fun p => affineIndependent_of_subsingleton ℝ p
  | succ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · haveI : Subsingleton (Fin (0+1)) := inferInstanceAs (Subsingleton (Fin 1))
      exact Filter.Eventually.of_forall fun p => affineIndependent_of_subsingleton ℝ p
    have IH := ih (by omega)
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n+1) => (volume : Measure (Fin N → ℝ))) 0
    have hmeas : MeasurableSet {z : (Fin N → ℝ) × (Fin n → (Fin N → ℝ)) |
        AffineIndependent ℝ (Fin.cons z.1 z.2 : Fin (n+1) → (Fin N → ℝ))} := by
      have ho : IsOpen {p : Fin (n+1) → (Fin N → ℝ) | AffineIndependent ℝ p} :=
        isOpen_setOfPred_affineIndependent
      exact (ho.preimage (continuous_fst.finCons continuous_snd)).measurableSet
    have hprod : ∀ᵐ z ∂((volume : Measure (Fin N → ℝ)).prod
        (Measure.pi fun _ : Fin n => (volume : Measure (Fin N → ℝ)))),
        AffineIndependent ℝ (Fin.cons z.1 z.2 : Fin (n+1) → (Fin N → ℝ)) := by
      rw [Measure.ae_prod_iff_ae_ae hmeas]
      refine (Measure.ae_ae_comm hmeas).mpr ?_
      have IH' : ∀ᵐ q ∂(Measure.pi fun _ : Fin n => (volume : Measure (Fin N → ℝ))),
          AffineIndependent ℝ q := IH
      filter_upwards [IH'] with q hq
      have hne : affineSpan ℝ (range q) ≠ ⊤ := by
        intro htop
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have h1 := finrank_vectorSpan_range_le ℝ q (n := m) (by simp)
        have h2 : vectorSpan ℝ (range q) = ⊤ := by
          rw [← direction_affineSpan, htop, AffineSubspace.direction_top]
        rw [h2, finrank_top, Module.finrank_fin_fun] at h1
        omega
      have h0 := Measure.addHaar_affineSubspace (volume : Measure (Fin N → ℝ)) _ hne
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with x hx
      exact cons_affInd x q hq hx
    have := hmp.quasiMeasurePreserving.ae hprod
    filter_upwards [this] with p hp
    have heq : (Fin.cons (MeasurableEquiv.piFinSuccAbove (fun _ => Fin N → ℝ) 0 p).1
        (MeasurableEquiv.piFinSuccAbove (fun _ => Fin N → ℝ) 0 p).2 : Fin (n+1) → (Fin N → ℝ))
        = p := by
      ext j : 1
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [MeasurableEquiv.piFinSuccAbove_apply]
      · simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
    rw [heq] at hp
    exact hp

theorem toLp_affInd {N K : ℕ} (p : Fin K → Fin N → ℝ) (hp : AffineIndependent ℝ p) :
    AffineIndependent ℝ (fun i => (WithLp.toLp 2 (p i) : OMA.S_mo_279670.Space N)) :=
  hp.map' (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toLinearMap.toAffineMap
    (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.injective

theorem ae_main {N K : ℕ} (hKN : K ≤ N + 1) :
    ∀ᵐ p : Fin K → Fin N → ℝ,
      AffineIndependent ℝ (fun i => (WithLp.toLp 2 (p i) : OMA.S_mo_279670.Space N)) := by
  filter_upwards [ae_affInd N K hKN] with p hp
  exact toLp_affInd p hp

theorem dense_main {N K : ℕ} (hKN : K ≤ N + 1) :
    Dense {p : Fin K → OMA.S_mo_279670.Space N | AffineIndependent ℝ p} := by
  have hD := Measure.dense_of_ae (ae_main (N := N) hKN)
  let Φ : (Fin K → Fin N → ℝ) → (Fin K → OMA.S_mo_279670.Space N) :=
    fun p i => WithLp.toLp 2 (p i)
  have hc : Continuous Φ := continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp (continuous_apply i)
  have hs : Function.Surjective Φ := fun y => ⟨fun i => WithLp.ofLp (y i), by simp [Φ]⟩
  refine (hs.denseRange.dense_image hc hD).mono ?_
  rintro _ ⟨p, hp, rfl⟩
  exact hp

theorem coord_le {N : ℕ} (y : OMA.S_mo_279670.Space N) (k : Fin N) : |y k| ≤ ‖y‖ := by
  have := PiLp.norm_apply_le y k
  simpa [Real.norm_eq_abs] using this

theorem two_coord {N : ℕ} (y : OMA.S_mo_279670.Space N) (a b : Fin N) (hab : a ≠ b) :
    y a ^ 2 + y b ^ 2 ≤ ‖y‖ ^ 2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq]
  have : ∑ k ∈ ({a, b} : Finset (Fin N)), y k ^ 2 ≤ ∑ k, y k ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => sq_nonneg _)
  rwa [Finset.sum_pair hab] at this

theorem norm_le_sum {N : ℕ} (y : OMA.S_mo_279670.Space N) : ‖y‖ ≤ ∑ k, |y k| := by
  have h1 : ‖y‖ ^ 2 ≤ (∑ k, |y k|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun k => |y k|)
      (fun _ _ => abs_nonneg _)
    simpa [sq_abs] using this
  have h2 : 0 ≤ ∑ k, |y k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  nlinarith [norm_nonneg y]

noncomputable def phi {N : ℕ} (y : OMA.S_mo_279670.Space N) : ℝ :=
  ∑ k : Fin N, (((k : ℕ) : ℝ) + 1) * y k

theorem phi_sub {N : ℕ} (a b : OMA.S_mo_279670.Space N) : phi (a - b) = phi a - phi b := by
  simp only [phi, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem phi_bound {N : ℕ} (y : OMA.S_mo_279670.Space N) : |phi y| ≤ (N:ℝ) ^ 2 * ‖y‖ := by
  unfold phi
  calc |∑ k : Fin N, (((k : ℕ) : ℝ) + 1) * y k|
      ≤ ∑ k : Fin N, |(((k : ℕ) : ℝ) + 1) * y k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin N, (N:ℝ) * ‖y‖ := by
        apply Finset.sum_le_sum; intro k _
        rw [abs_mul]
        have hk : (((k : ℕ) : ℝ) + 1) ≤ N := by
          have := k.isLt; exact_mod_cast (by omega : (k:ℕ) + 1 ≤ N)
        have h0 : |(((k : ℕ) : ℝ) + 1)| = ((k : ℕ) : ℝ) + 1 := abs_of_pos (by positivity)
        rw [h0]
        exact mul_le_mul hk (coord_le y k) (abs_nonneg _) (by positivity)
    _ = (N:ℝ) ^ 2 * ‖y‖ := by simp; ring

theorem f_repr {N : ℕ} (f : OMA.S_mo_279670.Space N →L[ℝ] ℝ) (y : OMA.S_mo_279670.Space N) :
    f y = ∑ k, y k * f (EuclideanSpace.single k 1) := by
  classical
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr y]
  simp [map_sum, map_smul, EuclideanSpace.basisFun_apply]

theorem f_bound {N : ℕ} (f : OMA.S_mo_279670.Space N →L[ℝ] ℝ) (y : OMA.S_mo_279670.Space N) :
    |f y| ≤ (∑ k, |f (EuclideanSpace.single k 1)|) * ‖y‖ := by
  rw [f_repr, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (coord_le y k) (abs_nonneg _)

noncomputable def Qf (N K : ℕ) (s : ℝ) (i : Fin K) (k : Fin N) : ℝ :=
  if i.val = 0 then -(s / 4)
  else if i.val = 1 then 0
  else if i.val ≤ N + 1 then (if k.val + 2 = i.val then s else 0)
  else (if k.val + 1 = N then s * ((i.val : ℝ) - 1) / N else 0)

noncomputable def qv (N K : ℕ) (s : ℝ) (i : Fin K) : OMA.S_mo_279670.Space N :=
  WithLp.toLp 2 (Qf N K s i)

theorem qv_apply (N K : ℕ) (s : ℝ) (i : Fin K) (k : Fin N) : qv N K s i k = Qf N K s i k := rfl

theorem Qf_zero {N K : ℕ} (s : ℝ) (i : Fin K) (h : i.val = 0) (k : Fin N) :
    Qf N K s i k = -(s / 4) := by
  unfold Qf; rw [if_pos h]

theorem Qf_one {N K : ℕ} (s : ℝ) (i : Fin K) (h : i.val = 1) (k : Fin N) :
    Qf N K s i k = 0 := by
  unfold Qf; rw [if_neg (by omega), if_pos h]

theorem Qf_mid {N K : ℕ} (s : ℝ) (i : Fin K) (h1 : 2 ≤ i.val) (h2 : i.val ≤ N + 1) (k : Fin N) :
    Qf N K s i k = if k.val + 2 = i.val then s else 0 := by
  unfold Qf; rw [if_neg (by omega), if_neg (by omega), if_pos h2]

/-- the geometric core: a point in the hull of others, closer to `v` than all of them -/
theorem core {N M K : ℕ} (p : Fin K → OMA.S_mo_279670.Space N) (c v j0 : Fin K) (S : Set (Fin K))
    (hc : p c ∈ convexHull ℝ (p '' S)) (hv : v ∈ S) (hj0 : j0 ∈ S) (hj0v : j0 ≠ v) (hcv : c ≠ v)
    (hS : ∀ j ∈ S, j ≠ v → j ≠ c ∧ dist (p c) (p v) < dist (p j) (p v))
    (f : ℝ → ℝ) (hf : StrictAntiOn f (Ici 0)) : ¬ OMA.S_mo_279670.realizes M p f := by
  rintro ⟨T, hT⟩
  set D := dist (T (p c)) (T (p v)) with hD
  have hlt : ∀ j ∈ S, j ≠ v → dist (T (p j)) (T (p v)) < D := by
    intro j hj hjv
    obtain ⟨hjc, hd⟩ := hS j hj hjv
    rw [hT j v hjv, hD, hT c v hcv]
    exact hf (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr dist_nonneg) hd
  have hDpos : 0 < D := lt_of_le_of_lt dist_nonneg (hlt j0 hj0 hj0v)
  have hsub : T '' (p '' S) ⊆ Metric.ball (T (p v)) D := by
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    rw [Metric.mem_ball]
    by_cases hjv : j = v
    · subst hjv; simpa using hDpos
    · exact hlt j hj hjv
  have hmem : T (p c) ∈ convexHull ℝ (T '' (p '' S)) := by
    rw [← LinearMap.image_convexHull]; exact ⟨p c, hc, rfl⟩
  have := convexHull_min hsub (convex_ball _ _) hmem
  rw [Metric.mem_ball] at this
  exact lt_irrefl _ this

theorem Qf_bound {N K : ℕ} (hN : 0 < N) (s : ℝ) (hs : 0 < s) (i : Fin K) (k : Fin N) :
    |Qf N K s i k| ≤ s * K := by
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hi := i.isLt
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hiK : (i.val : ℝ) ≤ K := by exact_mod_cast hi.le
  unfold Qf
  split_ifs with h0 h1 h2 h3 h4
  · rw [abs_neg, abs_of_pos (by positivity)]; nlinarith
  · simp; positivity
  · rw [abs_of_pos hs]; nlinarith
  · simp; positivity
  · have hi2 : (2:ℝ) ≤ i.val := by exact_mod_cast (by omega : 2 ≤ i.val)
    rw [abs_of_nonneg (by apply div_nonneg; nlinarith; positivity)]
    rw [div_le_iff₀ (by positivity)]
    have h5 : (i.val : ℝ) - 1 ≤ K * N := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h5 hs.le]
  · simp; positivity

theorem norm_lemma {N K : ℕ} (hN : 0 < N) (s : ℝ) (hs : 0 < s) (p : Fin K → OMA.S_mo_279670.Space N)
    (hp : ∀ i, dist (p i) (qv N K s i) < s / (8 * ((N:ℝ) + 4) ^ 2)) (i : Fin K) :
    ‖p i‖ < N * K * s + s := by
  have h1 : ‖qv N K s i‖ ≤ N * K * s := by
    refine (norm_le_sum _).trans ?_
    calc ∑ k, |qv N K s i k| ≤ ∑ _k : Fin N, s * K :=
          Finset.sum_le_sum fun k _ => by rw [qv_apply]; exact Qf_bound hN s hs i k
      _ = N * K * s := by simp; ring
  have h2 : ‖p i‖ ≤ ‖qv N K s i‖ + dist (p i) (qv N K s i) := by
    rw [dist_eq_norm]
    calc ‖p i‖ = ‖qv N K s i + (p i - qv N K s i)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  have h3 : s / (8 * ((N:ℝ) + 4) ^ 2) ≤ s := by
    rw [div_le_iff₀ (by positivity)]
    have h6 : (1:ℝ) ≤ 8 * ((N:ℝ) + 4) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h6 hs.le]
  linarith [hp i]

theorem phi_qv_pos {N K : ℕ} (hN : 0 < N) (s : ℝ) (i : Fin K) (hi : 1 ≤ i.val) :
    phi (qv N K s i) = s * ((i.val : ℝ) - 1) := by
  classical
  unfold phi
  simp only [qv_apply, Qf]
  have hi0 : i.val ≠ 0 := by omega
  simp only [hi0, if_false]
  by_cases h1 : i.val = 1
  · simp [h1]
  simp only [h1, if_false]
  by_cases h2 : i.val ≤ N + 1
  · simp only [h2, if_true]
    have hk : i.val - 2 < N := by omega
    rw [Finset.sum_eq_single ⟨i.val - 2, hk⟩]
    · simp only [Fin.val_mk, (by omega : i.val - 2 + 2 = i.val), if_true]
      rw [Nat.cast_sub (by omega : 2 ≤ i.val)]; push_cast; ring
    · intro l _ hl
      have : ¬ (l.val + 2 = i.val) := fun h => hl (Fin.ext (by simp only [Fin.val_mk]; omega))
      simp [this]
    · simp
  · simp only [h2, if_false]
    have hk : N - 1 < N := by omega
    rw [Finset.sum_eq_single ⟨N - 1, hk⟩]
    · simp only [Fin.val_mk, (by omega : N - 1 + 1 = N), if_true]
      rw [Nat.cast_sub (by omega : 1 ≤ N)]
      have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      push_cast; field_simp; ring
    · intro l _ hl
      have : ¬ (l.val + 1 = N) := fun h => hl (Fin.ext (by simp only [Fin.val_mk]; omega))
      simp [this]
    · simp

theorem phi_qv_zero {N K : ℕ} (hN : 0 < N) (s : ℝ) (hs : 0 < s) (i : Fin K) (hi : i.val = 0) :
    phi (qv N K s i) ≤ -(s / 4) := by
  unfold phi
  simp only [qv_apply, Qf, hi, if_true]
  rw [← Finset.sum_mul]
  have : (1:ℝ) ≤ ∑ k : Fin N, (((k : ℕ) : ℝ) + 1) := by
    have := Finset.single_le_sum (f := fun k : Fin N => (((k : ℕ) : ℝ) + 1))
      (fun k _ => by positivity) (Finset.mem_univ (⟨0, hN⟩ : Fin N))
    simpa using this
  nlinarith

theorem inj_lemma {N K : ℕ} (hN : 0 < N) (s : ℝ) (hs : 0 < s) (p : Fin K → OMA.S_mo_279670.Space N)
    (hp : ∀ i, dist (p i) (qv N K s i) < s / (8 * ((N:ℝ) + 4) ^ 2)) : Function.Injective p := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  set η := s / (8 * ((N:ℝ) + 4) ^ 2) with hη
  have hclose : ∀ i, |phi (p i) - phi (qv N K s i)| ≤ (N:ℝ) ^ 2 * η := by
    intro i
    rw [← phi_sub]
    refine (phi_bound _).trans ?_
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hp i).le (by positivity)
  have hsmall : 2 * ((N:ℝ) ^ 2 * η) < s / 4 := by
    rw [hη]
    have h4 : (0:ℝ) < 8 * ((N:ℝ) + 4) ^ 2 := by positivity
    rw [show 2 * ((N:ℝ) ^ 2 * (s / (8 * ((N:ℝ) + 4) ^ 2))) = s * (2 * N ^ 2) / (8 * ((N:ℝ) + 4) ^ 2)
      by ring, div_lt_iff₀ h4]
    nlinarith
  have hgap : ∀ a b : Fin K, a < b → phi (qv N K s a) + s / 4 ≤ phi (qv N K s b) := by
    intro a b hab
    have hab' : a.val < b.val := hab
    rw [phi_qv_pos hN s b (by omega)]
    by_cases ha : a.val = 0
    · have := phi_qv_zero hN s hs a ha
      have : (1:ℝ) ≤ b.val := by exact_mod_cast (by omega : 1 ≤ b.val)
      nlinarith
    · rw [phi_qv_pos hN s a (by omega)]
      have : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast (by omega : a.val + 1 ≤ b.val)
      nlinarith
  have hlt : ∀ a b : Fin K, a < b → phi (p a) < phi (p b) := by
    intro a b hab
    have h1 := abs_le.mp (hclose a); have h2 := abs_le.mp (hclose b)
    have := hgap a b hab
    linarith [h1.1, h1.2, h2.1, h2.2]
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have := hlt a b h; rw [hab] at this; exact lt_irrefl _ this
  · have := hlt b a h; rw [hab] at this; exact lt_irrefl _ this

theorem hull_lemma {N K : ℕ} (hN : 0 < N) (hK : N + 2 ≤ K) (s : ℝ) (hs : 0 < s)
    (p : Fin K → OMA.S_mo_279670.Space N)
    (hp : ∀ i, dist (p i) (qv N K s i) < s / (8 * ((N:ℝ) + 4) ^ 2)) :
    p ⟨1, by omega⟩ ∈
      convexHull ℝ (p '' {i : Fin K | i.val = 0 ∨ (2 ≤ i.val ∧ i.val ≤ N + 1)}) := by
  classical
  set S := {i : Fin K | i.val = 0 ∨ (2 ≤ i.val ∧ i.val ≤ N + 1)} with hSdef
  set η := s / (8 * ((N:ℝ) + 4) ^ 2) with hη
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  by_contra h
  have hcl : IsClosed (convexHull ℝ (p '' S)) :=
    ((S.toFinite.image p).isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, u, hfu, hb⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hcl h
  have hsep : ∀ j ∈ S, f (p ⟨1, by omega⟩) < f (p j) := fun j hj =>
    hfu.trans (hb _ (subset_convexHull ℝ _ ⟨j, hj, rfl⟩))
  set g : Fin N → ℝ := fun k => f (EuclideanSpace.single k 1) with hg
  set G := ∑ k, |g k| with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpert : ∀ i, |f (p i) - f (qv N K s i)| ≤ G * η := by
    intro i
    rw [← map_sub]
    refine (f_bound f _).trans ?_
    rw [← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (hp i).le hG0
  have hfq : ∀ y, f y = ∑ k, y k * g k := fun y => f_repr f y
  have hq1 : f (qv N K s ⟨1, by omega⟩) = 0 := by
    have h := Qf_one (N := N) s (⟨1, by omega⟩ : Fin K) rfl
    rw [hfq]; simp [qv_apply, h]
  have hq0 : f (qv N K s ⟨0, by omega⟩) = -(s / 4) * ∑ k, g k := by
    have h := Qf_zero (N := N) s (⟨0, by omega⟩ : Fin K) rfl
    rw [hfq, Finset.mul_sum]; simp [qv_apply, h]
  have hqk : ∀ k : Fin N, f (qv N K s ⟨k.val + 2, by omega⟩) = s * g k := by
    intro k
    rw [hfq, Finset.sum_eq_single k]
    · rw [qv_apply, Qf_mid s _ (by simp) (by simp only [Fin.val_mk]; omega)]
      simp
    · intro l _ hl
      rw [qv_apply, Qf_mid s _ (by simp) (by simp only [Fin.val_mk]; omega)]
      have h' : (l:ℕ) ≠ k := fun h => hl (Fin.ext h)
      simp [h']
    · simp
  set a := G / (4 * ((N:ℝ) + 4) ^ 2) with ha
  have ha0 : 0 ≤ a := by positivity
  have h2Ga : 2 * (G * η) = s * a := by
    rw [hη, ha]; field_simp; ring
  have hgk : ∀ k, -a < g k := by
    intro k
    have h1 := hsep ⟨k.val + 2, by omega⟩ (by right; simp only [Fin.val_mk]; omega)
    have h2 := abs_le.mp (hpert ⟨1, by omega⟩)
    have h3 := abs_le.mp (hpert ⟨k.val + 2, by omega⟩)
    rw [hq1] at h2; rw [hqk] at h3
    have : s * (-a) < s * g k := by linarith [h2.1, h2.2, h3.1, h3.2]
    exact lt_of_mul_lt_mul_left this hs.le
  have hsum : ∑ k, g k < 4 * a := by
    have h1 := hsep ⟨0, by omega⟩ (by left; rfl)
    have h2 := abs_le.mp (hpert ⟨1, by omega⟩)
    have h3 := abs_le.mp (hpert ⟨0, by omega⟩)
    rw [hq1] at h2; rw [hq0] at h3
    have : s * (∑ k, g k) < s * (4 * a) := by linarith [h2.1, h2.2, h3.1, h3.2]
    exact lt_of_mul_lt_mul_left this hs.le
  have hgk2 : ∀ k, |g k| ≤ ((N:ℝ) + 3) * a := by
    intro k
    have hs1 : g k + a ≤ ∑ l, (g l + a) :=
      Finset.single_le_sum (f := fun l => g l + a) (fun l _ => by linarith [hgk l])
        (Finset.mem_univ k)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hs1
    rw [abs_le]; constructor <;> nlinarith [hgk k]
  have hGle : G ≤ N * (((N:ℝ) + 3) * a) := by
    calc G = ∑ k, |g k| := rfl
      _ ≤ ∑ _k : Fin N, ((N:ℝ) + 3) * a := Finset.sum_le_sum fun k _ => hgk2 k
      _ = N * (((N:ℝ) + 3) * a) := by simp
  have hGle2 : G ≤ G / 4 := by
    refine hGle.trans ?_
    rw [ha]
    have h4 : (0:ℝ) < 4 * ((N:ℝ) + 4) ^ 2 := by positivity
    rw [show (N:ℝ) * (((N:ℝ) + 3) * (G / (4 * ((N:ℝ) + 4) ^ 2))) =
      ((N:ℝ) * ((N:ℝ) + 3) * G) / (4 * ((N:ℝ) + 4) ^ 2) by ring, div_le_iff₀ h4]
    nlinarith [mul_le_mul_of_nonneg_left (show (N:ℝ) * ((N:ℝ) + 3) ≤ ((N:ℝ) + 4) ^ 2 by nlinarith) hG0]
  have hG00 : G = 0 := by linarith
  have hf0 : ∀ y, f y = 0 := by
    intro y
    have := f_bound f y
    rw [← hG, hG00, zero_mul] at this
    exact abs_nonpos_iff.mp this
  have := hsep ⟨0, by omega⟩ (by left; rfl)
  rw [hf0, hf0] at this
  exact lt_irrefl _ this

theorem dist_lemma {N K : ℕ} (hN : 0 < N) (hK : N + 2 ≤ K) (s : ℝ) (hs : 0 < s)
    (p : Fin K → OMA.S_mo_279670.Space N)
    (hp : ∀ i, dist (p i) (qv N K s i) < s / (8 * ((N:ℝ) + 4) ^ 2)) (j : Fin K)
    (hj : j.val = 0 ∨ (3 ≤ j.val ∧ j.val ≤ N + 1)) :
    dist (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) < dist (p j) (p ⟨2, by omega⟩) := by
  classical
  set η := s / (8 * ((N:ℝ) + 4) ^ 2) with hη
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hηs : 4 * η < s / 4 := by
    rw [hη]
    have h4 : (0:ℝ) < 8 * ((N:ℝ) + 4) ^ 2 := by positivity
    rw [show 4 * (s / (8 * ((N:ℝ) + 4) ^ 2)) = (4 * s) / (8 * ((N:ℝ) + 4) ^ 2) by ring,
      div_lt_iff₀ h4]
    have h16 : (16:ℝ) ≤ ((N:ℝ) + 4) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h16 hs.le]
  -- center to v
  have hcv : dist (qv N K s ⟨1, by omega⟩) (qv N K s ⟨2, by omega⟩) ≤ s := by
    rw [dist_eq_norm]
    refine (norm_le_sum _).trans (le_of_eq ?_)
    rw [Finset.sum_eq_single (⟨0, hN⟩ : Fin N)]
    · rw [PiLp.sub_apply, qv_apply, qv_apply, Qf_one s _ rfl, Qf_mid s _ le_rfl (by simp only [Fin.val_mk]; omega)]
      simp [abs_of_pos hs]
    · intro l _ hl
      have hl0 : l.val ≠ 0 := fun h => hl (Fin.ext h)
      rw [PiLp.sub_apply, qv_apply, qv_apply, Qf_one s _ rfl, Qf_mid s _ le_rfl (by simp only [Fin.val_mk]; omega)]
      simp [hl0]
    · simp
  have hjv : 5 * s / 4 ≤ dist (qv N K s j) (qv N K s ⟨2, by omega⟩) := by
    rw [dist_eq_norm]
    rcases hj with h0 | ⟨h3, h4⟩
    · have := coord_le (qv N K s j - qv N K s ⟨2, by omega⟩) ⟨0, hN⟩
      rw [PiLp.sub_apply, qv_apply, qv_apply, Qf_zero s _ h0, Qf_mid s _ le_rfl (by simp only [Fin.val_mk]; omega)]
        at this
      simp only [Fin.val_mk, zero_add, if_true] at this
      rw [show -(s / 4) - s = -(5 * s / 4) by ring, abs_neg, abs_of_pos (by positivity)] at this
      exact this
    · have hb : j.val - 2 < N := by omega
      have := two_coord (qv N K s j - qv N K s ⟨2, by omega⟩) ⟨0, hN⟩ ⟨j.val - 2, hb⟩
        (fun h => by simp [Fin.ext_iff] at h; omega)
      rw [PiLp.sub_apply, PiLp.sub_apply, qv_apply, qv_apply, qv_apply, qv_apply,
        Qf_mid s _ (by omega) h4, Qf_mid s _ (by omega) h4, Qf_mid s _ le_rfl (by simp only [Fin.val_mk]; omega),
        Qf_mid s _ le_rfl (by simp only [Fin.val_mk]; omega)] at this
      have c1 : ¬ ((⟨0, hN⟩ : Fin N).val + 2 = j.val) := by simp; omega
      have c2 : ((⟨j.val - 2, hb⟩ : Fin N).val + 2 = j.val) := by simp; omega
      have c3 : ((⟨0, hN⟩ : Fin N).val + 2 = (⟨2, by omega⟩ : Fin K).val) := by simp
      have c4 : ¬ ((⟨j.val - 2, hb⟩ : Fin N).val + 2 = (⟨2, by omega⟩ : Fin K).val) := by
        simp; omega
      rw [if_neg c1, if_pos c2, if_pos c3, if_neg c4] at this
      nlinarith [norm_nonneg (qv N K s j - qv N K s ⟨2, by omega⟩)]
  have t1 := dist_triangle4 (p ⟨1, by omega⟩) (qv N K s ⟨1, by omega⟩) (qv N K s ⟨2, by omega⟩)
    (p ⟨2, by omega⟩)
  have t2 := dist_triangle4 (qv N K s j) (p j) (p ⟨2, by omega⟩) (qv N K s ⟨2, by omega⟩)
  have e1 := hp ⟨1, by omega⟩
  have e2 := hp ⟨2, by omega⟩
  have e3 := hp j
  rw [dist_comm] at e2 e3
  rw [dist_comm (qv N K s j) (p j)] at t2
  rw [dist_comm (p ⟨2, by omega⟩) (qv N K s ⟨2, by omega⟩)] at t2
  have e2' := hp ⟨2, by omega⟩
  have e4 := hp j
  linarith

theorem part_c {N M K : ℕ} (hN : 0 < N) (hK : N + 2 ≤ K) (R : ℝ) (hR : 0 < R) :
    ∃ U : Set (Fin K → OMA.S_mo_279670.Space N), IsOpen U ∧ U.Nonempty ∧ ∀ p ∈ U,
      Function.Injective p ∧ (∀ i, ‖p i‖ < R) ∧
      ∀ f : ℝ → ℝ, StrictAntiOn f (Ici 0) → ¬ OMA.S_mo_279670.realizes M p f := by
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hKr : (0:ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  set s : ℝ := R / (2 * N * K) with hs_def
  have hs : 0 < s := by positivity
  refine ⟨{p | ∀ i, dist (p i) (qv N K s i) < s / (8 * ((N:ℝ) + 4) ^ 2)}, ?_,
    ⟨qv N K s, fun i => by simp only [dist_self]; positivity⟩, ?_⟩
  · simp only [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt ((continuous_apply i).dist continuous_const) continuous_const
  · intro p hp
    refine ⟨inj_lemma hN s hs p hp, fun i => ?_, fun f hf => ?_⟩
    · have := norm_lemma hN s hs p hp i
      have h2 : (N:ℝ) * K * s = R / 2 := by rw [hs_def]; field_simp
      have h3 : s ≤ R / 2 := by
        rw [← h2]
        have : (1:ℝ) ≤ N * K := by
          have : (1:ℝ) ≤ N := by exact_mod_cast hN
          have : (1:ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
          nlinarith
        nlinarith
      linarith
    · refine core p ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨0, by omega⟩
        {i : Fin K | i.val = 0 ∨ (2 ≤ i.val ∧ i.val ≤ N + 1)} (hull_lemma hN hK s hs p hp)
        (by right; simp only [Fin.val_mk]; omega) (by left; rfl)
        (fun h => by simp [Fin.ext_iff] at h) (fun h => by simp [Fin.ext_iff] at h) ?_ f hf
      intro j hj hjv
      refine ⟨fun h => by subst h; simp at hj, dist_lemma hN hK s hs p hp j ?_⟩
      rcases hj with h | ⟨h1, h2⟩
      · left; exact h
      · right; refine ⟨?_, h2⟩
        by_contra h3
        exact hjv (Fin.ext (by simp only [Fin.val_mk]; omega))

end OMA.P279670

theorem OMA.solution : type_of% @OMA.S_mo_279670.main := by
  intro N M K hN hNM
  refine ⟨?_, ?_, ?_⟩
  · intro hK p f
    refine ⟨0, fun i j hij => absurd (Fin.ext ?_) hij⟩
    have := i.isLt; have := j.isLt; omega
  · intro hK2 hKN
    exact ⟨OMA.P279670.prof_anti K hK2,
      fun p hp => OMA.P279670.realize_main hNM hK2 hKN p hp,
      isOpen_setOfPred_affineIndependent, OMA.P279670.dense_main hKN, OMA.P279670.ae_main hKN⟩
  · intro hK R hR
    exact OMA.P279670.part_c hN hK R hR
