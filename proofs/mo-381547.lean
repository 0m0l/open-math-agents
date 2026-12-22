import OMAStatements.S_mo_381547

open OMA.S_mo_381547

namespace OMA.P_mo_381547

variable {F B : Type*} [MetricSpace F] [NormedAddCommGroup B] [NormedSpace ℝ B]

abbrev pt (f : F) (b : B) : Total F B := WithLp.toLp 2 (f,b)

lemma dsq (x y : Total F B) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal)]
  norm_num [← Real.sqrt_eq_rpow, Real.sq_sqrt, add_nonneg, sq_nonneg]

lemma samebase (M : ℝ) (hM : ∀ f g : F, dist f g ≤ M) (x y : Total F B) :
    x.snd = y.snd ↔ ∀ z : Total F B, dist x z ^ 2 - dist y z ^ 2 ≤ M ^ 2 := by
  constructor
  · intro h z
    rw [dsq, dsq, h]
    have h1 := hM x.fst z.fst
    have h2 := dist_nonneg (x := x.fst) (y := z.fst)
    have h3 := sq_nonneg (dist y.fst z.fst)
    nlinarith
  · intro h
    by_contra hn
    let d := ‖x.snd - y.snd‖
    have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    let t := (M ^ 2 + 1) / d ^ 2
    have ht : 0 ≤ t := by positivity
    have ht2 : t * d ^ 2 = M ^ 2 + 1 := by
      dsimp [t]
      field_simp
    let z := pt y.fst (y.snd - t • (x.snd - y.snd))
    have hx : dist x.snd z.snd = (1 + t) * d := by
      change dist x.snd (y.snd - t • (x.snd - y.snd)) = _
      rw [dist_eq_norm, show x.snd - (y.snd - t • (x.snd - y.snd)) =
        (1 + t) • (x.snd - y.snd) by rw [add_smul, one_smul]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hy : dist y.snd z.snd = t * d := by
      change dist y.snd (y.snd - t • (x.snd - y.snd)) = _
      rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    have H := h z
    rw [dsq, dsq, hx, hy] at H
    change dist x.fst y.fst ^ 2 + _ - (dist y.fst y.fst ^ 2 + _) ≤ _ at H
    rw [dist_self] at H
    nlinarith [sq_nonneg d, sq_nonneg (dist x.fst y.fst)]

lemma preserve (M : ℝ) (hM : ∀ f g : F, dist f g ≤ M)
    (e : Total F B ≃ᵢ Total F B) (x y : Total F B) (h : x.snd = y.snd) :
    (e x).snd = (e y).snd := by
  apply (samebase M hM _ _).mpr
  intro z
  obtain ⟨w, rfl⟩ := e.surjective z
  simpa only [e.dist_eq] using (samebase M hM x y).mp h w

noncomputable def bm (f₀ : F) (e : Total F B ≃ᵢ Total F B) (b : B) : B := (e (pt f₀ b)).snd

lemma bm_eq (M : ℝ) (hM : ∀ f g : F, dist f g ≤ M) (f₀ : F) (e : Total F B ≃ᵢ Total F B) (x : Total F B) :
    bm f₀ e x.snd = (e x).snd := preserve M hM e _ _ rfl

lemma bm_le (f₀ : F) (e : Total F B ≃ᵢ Total F B) (b c : B) :
    dist (bm f₀ e b) (bm f₀ e c) ≤ dist b c := by
  have h := congrArg (fun r : ℝ => r ^ 2) (e.dist_eq (pt f₀ b) (pt f₀ c))
  simp only [dsq, bm, show (pt f₀ b).fst = f₀ from rfl,
    show (pt f₀ c).fst = f₀ from rfl, dist_self, zero_pow (by decide : 2 ≠ 0), zero_add] at h
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  change dist (e (pt f₀ b)).snd (e (pt f₀ c)).snd ^ 2 ≤ dist b c ^ 2
  change _ = dist b c ^ 2 at h
  linarith [sq_nonneg (dist (e (pt f₀ b)).fst (e (pt f₀ c)).fst)]

lemma bm_inv (M : ℝ) (hM : ∀ f g : F, dist f g ≤ M) (f₀ : F) (e : Total F B ≃ᵢ Total F B) (b : B) :
    bm f₀ e.symm (bm f₀ e b) = b := by
  change bm f₀ e.symm (e (pt f₀ b)).snd = b
  rw [bm_eq M hM f₀, e.symm_apply_apply]
  rfl

lemma bm_dist (M : ℝ) (hM : ∀ f g : F, dist f g ≤ M) (f₀ : F) (e : Total F B ≃ᵢ Total F B) (b c : B) :
    dist (bm f₀ e b) (bm f₀ e c) = dist b c := by
  apply le_antisymm (bm_le f₀ e b c)
  simpa only [bm_inv M hM] using bm_le f₀ e.symm (bm f₀ e b) (bm f₀ e c)

noncomputable def fm (e : Total F B ≃ᵢ Total F B) (f : F) : F := (e (pt f 0)).fst

lemma fm_eq (M : ℝ) (hM : ∀ f g : F, dist f g ≤ M) (f₀ : F) (e : Total F B ≃ᵢ Total F B) (x : Total F B) :
    fm e x.fst = (e x).fst := by
  have h := congrArg (fun r : ℝ => r ^ 2) (e.dist_eq (pt x.fst (0 : B)) x)
  simp only [dsq, ← bm_eq M hM f₀ e, bm_dist M hM f₀ e] at h
  change dist (fm e x.fst) (e x).fst ^ 2 + dist (0 : B) x.snd ^ 2 =
    dist x.fst x.fst ^ 2 + dist (0 : B) x.snd ^ 2 at h
  rw [dist_self] at h
  apply eq_of_dist_eq_zero
  nlinarith [dist_nonneg (x := fm e x.fst) (y := (e x).fst)]

lemma fm_dist (M : ℝ) (hM : ∀ f g : F, dist f g ≤ M) (f₀ : F) (e : Total F B ≃ᵢ Total F B) (f g : F) :
    dist (fm e f) (fm e g) = dist f g := by
  have h := congrArg (fun r : ℝ => r ^ 2) (e.dist_eq (pt f (0 : B)) (pt g 0))
  simp only [dsq, ← bm_eq M hM f₀ e, bm_dist M hM f₀ e] at h
  change dist (fm e f) (fm e g) ^ 2 + dist (0 : B) 0 ^ 2 =
    dist f g ^ 2 + dist (0 : B) 0 ^ 2 at h
  exact le_antisymm ((sq_le_sq₀ dist_nonneg dist_nonneg).mp (by linarith))
    ((sq_le_sq₀ dist_nonneg dist_nonneg).mp (by linarith))

lemma fm_inv (M : ℝ) (hM : ∀ f g : F, dist f g ≤ M) (f₀ : F) (e : Total F B ≃ᵢ Total F B) (f : F) :
    fm e.symm (fm e f) = f := by
  change fm e.symm (e (pt f 0)).fst = f
  rw [fm_eq M hM f₀, e.symm_apply_apply]
  rfl

noncomputable def fe (M : ℝ) (hM : ∀ f g : F, dist f g ≤ M) (f₀ : F) (e : Total F B ≃ᵢ Total F B) : F ≃ᵢ F :=
  ⟨⟨fm e, fm e.symm, fm_inv M hM f₀ e, fm_inv M hM f₀ e.symm⟩,
    Isometry.of_dist_eq (fm_dist M hM f₀ e)⟩

noncomputable def be (M : ℝ) (hM : ∀ f g : F, dist f g ≤ M) (f₀ : F) (e : Total F B ≃ᵢ Total F B) : B ≃ᵢ B :=
  ⟨⟨bm f₀ e, bm f₀ e.symm, bm_inv M hM f₀ e, bm_inv M hM f₀ e.symm⟩,
    Isometry.of_dist_eq (bm_dist M hM f₀ e)⟩

end OMA.P_mo_381547

open OMA.P_mo_381547

theorem OMA.solution : type_of% @OMA.S_mo_381547.main := by
  intro F B _ _ _ ⟨M,hM⟩ ⟨f₀⟩
  classical
  let pmap : ((F ≃ᵢ F) × (B ≃ᵢ B)) → (Total F B ≃ᵢ Total F B) :=
    fun p => p.1.withLpProdCongr 2 p.2
  have hb : Function.Bijective pmap := by
    constructor
    · intro p q h
      apply Prod.ext
      · apply IsometryEquiv.ext
        intro f
        exact congrArg WithLp.fst (congrArg (fun e : Total F B ≃ᵢ Total F B => e (pt f 0)) h)
      · apply IsometryEquiv.ext
        intro b
        exact congrArg WithLp.snd (congrArg (fun e : Total F B ≃ᵢ Total F B => e (pt f₀ b)) h)
    · intro e
      refine ⟨(fe M hM f₀ e, be M hM f₀ e), ?_⟩
      apply IsometryEquiv.ext
      intro x
      apply (WithLp.ext_iff 2).mpr
      exact Prod.ext (fm_eq M hM f₀ e x) (bm_eq M hM f₀ e x)
  refine ⟨{ Equiv.ofBijective pmap hb with map_mul' := ?_ }, ?_⟩
  · intro p q
    apply IsometryEquiv.ext
    intro x
    rfl
  · intro p x
    rfl
