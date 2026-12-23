import OMAStatements.S_mo_458180
import Mathlib

-- Credit: @Oceanswave

/-!
# Disproof of `mo-458180`: `c₀` satisfies property `(*)` while its unitization is not monotone complete

Take the non-unital commutative C*-algebra `A = C₀(ℕ, ℂ)` of complex sequences vanishing at
infinity. A self-adjoint element of `A` is a real-valued sequence in `c₀`, and `LE' a b` holds
iff `(a n).re ≤ (b n).re` for all `n` (taking pointwise nonnegative square roots, which still
vanish at infinity). For any increasing net `f : ι → A` of self-adjoint elements bounded above
by a self-adjoint `b ∈ A`, fixing any `i₀ : ι` sandwiches `s n := ⨆ i, (f i n).re` between
`(f i₀ n).re` and `(b n).re`, so `s` vanishes at infinity by the squeeze theorem and gives the
self-adjoint supremum in `A`. Thus `PropStar C₀(ℕ, ℂ)` holds.

In `Unitization ℂ C₀(ℕ, ℂ)`, consider the increasing norm-bounded sequence `f k = inr (e k)`
where `e k n = 1` for even `n ≤ k` and `0` otherwise. Any self-adjoint upper bound `s = (c, a)`
satisfies `c + (a n).re ≥ 1` on even `n` and `c + (a n).re ≥ 0` on all `n`; letting even
`n → ∞` forces `c.re ≥ 1`, so for some large odd `M` we have `c.re + (a M).re > 1 / 2`.
Subtracting `(1 / 4) * δ_M` yields a strictly smaller self-adjoint upper bound `t`, showing
`f` has no supremum in `Unitization ℂ C₀(ℕ, ℂ)`.
-/

open scoped ZeroAtInfty

private def mkC0 (g : ℕ → ℂ) (hg : Filter.Tendsto g Filter.atTop (nhds 0)) : C₀(ℕ, ℂ) where
  toFun := g
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    exact hg

private lemma c0_tendsto_zero (a : C₀(ℕ, ℂ)) :
    Filter.Tendsto (fun n : ℕ => a n) Filter.atTop (nhds 0) := by
  have h := zero_at_infty a
  rwa [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h

private lemma c0_re_tendsto_zero (a : C₀(ℕ, ℂ)) :
    Filter.Tendsto (fun n : ℕ => (a n).re) Filter.atTop (nhds 0) := by
  have h : Filter.Tendsto (Complex.re ∘ fun n : ℕ => a n) Filter.atTop (nhds (Complex.re 0)) :=
    (Complex.continuous_re.tendsto 0).comp (c0_tendsto_zero a)
  simpa only [Function.comp_def, Complex.zero_re] using h

private lemma complex_star_eq_self_iff (z : ℂ) : star z = z ↔ z.im = 0 := by
  rw [Complex.star_def, Complex.ext_iff, Complex.conj_re, Complex.conj_im]
  constructor
  · intro ⟨_, him⟩
    linarith
  · intro him
    exact ⟨rfl, by linarith⟩

private lemma isSelfAdjoint_c0_iff (a : C₀(ℕ, ℂ)) :
    IsSelfAdjoint a ↔ ∀ n : ℕ, (a n).im = 0 := by
  rw [isSelfAdjoint_iff, DFunLike.ext_iff]
  constructor
  · intro h n
    exact (complex_star_eq_self_iff (a n)).mp (h n)
  · intro h n
    exact (complex_star_eq_self_iff (a n)).mpr (h n)

private lemma complex_star_mul_self_re (z : ℂ) :
    (star z * z).re = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma le'_c0_iff {a b : C₀(ℕ, ℂ)} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    OMA.S_mo_458180.LE' a b ↔ ∀ n : ℕ, (a n).re ≤ (b n).re := by
  have hai := (isSelfAdjoint_c0_iff a).mp ha
  have hbi := (isSelfAdjoint_c0_iff b).mp hb
  constructor
  · rintro ⟨z, hz⟩ n
    have hzn : b n - a n = star (z n) * z n := by
      have h1 : (b - a) n = (star z * z) n := congrArg (fun f : C₀(ℕ, ℂ) => f n) hz
      exact h1
    have hre : (b n).re - (a n).re = (z n).re ^ 2 + (z n).im ^ 2 := by
      rw [← Complex.sub_re, hzn, complex_star_mul_self_re]
    nlinarith
  · intro hle
    have hdiff_re : Filter.Tendsto (fun n : ℕ => (b n).re - (a n).re) Filter.atTop (nhds 0) := by
      have h1 := c0_re_tendsto_zero (b - a)
      simpa only [ZeroAtInftyContinuousMap.sub_apply, Complex.sub_re] using h1
    have hsqrt : Filter.Tendsto (fun n : ℕ => Real.sqrt ((b n).re - (a n).re)) Filter.atTop
        (nhds 0) := by
      have h1 := (Real.continuous_sqrt.tendsto 0).comp hdiff_re
      simpa only [Function.comp_def, Real.sqrt_zero] using h1
    have hg : Filter.Tendsto (fun n : ℕ => ((Real.sqrt ((b n).re - (a n).re) : ℝ) : ℂ))
        Filter.atTop (nhds 0) := by
      have h1 := (Complex.continuous_ofReal.tendsto 0).comp hsqrt
      simpa only [Function.comp_def, Complex.ofReal_zero] using h1
    refine ⟨mkC0 _ hg, ?_⟩
    refine DFunLike.ext _ _ fun n => Complex.ext ?_ ?_
    · change (b n - a n).re = (star ((Real.sqrt ((b n).re - (a n).re) : ℝ) : ℂ) *
        ((Real.sqrt ((b n).re - (a n).re) : ℝ) : ℂ)).re
      rw [Complex.sub_re, complex_star_mul_self_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_pow two_ne_zero, add_zero, Real.sq_sqrt (sub_nonneg.mpr (hle n))]
    · change (b n - a n).im = (star ((Real.sqrt ((b n).re - (a n).re) : ℝ) : ℂ) *
        ((Real.sqrt ((b n).re - (a n).re) : ℝ) : ℂ)).im
      rw [Complex.sub_im, hai n, hbi n, sub_self, Complex.star_def, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring

private lemma propStar_c0 : OMA.S_mo_458180.PropStar C₀(ℕ, ℂ) := by
  intro ι _ _ hne f b hf_sa hb_sa _hmono hb_ub
  obtain ⟨i₀⟩ := hne
  have : Nonempty ι := ⟨i₀⟩
  have hle_b : ∀ i n, (f i n).re ≤ (b n).re := fun i =>
    (le'_c0_iff (hf_sa i) hb_sa).mp (hb_ub i)
  have hbdd : ∀ n : ℕ, BddAbove (Set.range fun i : ι => (f i n).re) := fun n =>
    ⟨(b n).re, by rintro _ ⟨i, rfl⟩; exact hle_b i n⟩
  let r : ℕ → ℝ := fun n => ⨆ i : ι, (f i n).re
  have hr_ge : ∀ i n, (f i n).re ≤ r n := fun i n => le_ciSup (hbdd n) i
  have hr_le : ∀ n, r n ≤ (b n).re := fun n => ciSup_le fun i => hle_b i n
  have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (c0_re_tendsto_zero (f i₀)) (c0_re_tendsto_zero b)
      (fun n => hr_ge i₀ n) hr_le
  have hs_tendsto : Filter.Tendsto (fun n : ℕ => (r n : ℂ)) Filter.atTop (nhds 0) := by
    have h1 := (Complex.continuous_ofReal.tendsto 0).comp hr_tendsto
    simpa only [Function.comp_def, Complex.ofReal_zero] using h1
  let s : C₀(ℕ, ℂ) := mkC0 (fun n => (r n : ℂ)) hs_tendsto
  have hs_sa : IsSelfAdjoint s := (isSelfAdjoint_c0_iff s).mpr fun n => Complex.ofReal_im (r n)
  refine ⟨s, hs_sa, ?_, ?_⟩
  · intro i
    exact (le'_c0_iff (hf_sa i) hs_sa).mpr fun n => hr_ge i n
  · intro t ht_sa ht_ub
    refine (le'_c0_iff hs_sa ht_sa).mpr fun n => ?_
    exact ciSup_le fun i => (le'_c0_iff (hf_sa i) ht_sa).mp (ht_ub i) n

private lemma unitization_fst_sub {R A : Type*} [AddGroup R] [AddGroup A]
    (x y : Unitization R A) : (x - y).fst = x.fst - y.fst := by
  rw [sub_eq_add_neg, Unitization.fst_add, Unitization.fst_neg, ← sub_eq_add_neg]

private lemma unitization_snd_sub {R A : Type*} [AddGroup R] [AddGroup A]
    (x y : Unitization R A) : (x - y).snd = x.snd - y.snd := by
  rw [sub_eq_add_neg, Unitization.snd_add, Unitization.snd_neg, ← sub_eq_add_neg]

private lemma isSelfAdjoint_unit_iff (x : Unitization ℂ C₀(ℕ, ℂ)) :
    IsSelfAdjoint x ↔ x.fst.im = 0 ∧ ∀ n : ℕ, (x.snd n).im = 0 := by
  rw [isSelfAdjoint_iff]
  constructor
  · intro hx
    have hfst : star x.fst = x.fst := by
      have h1 := congrArg (fun u : Unitization ℂ C₀(ℕ, ℂ) => u.fst) hx
      rwa [Unitization.fst_star] at h1
    have hsnd : star x.snd = x.snd := by
      have h1 := congrArg (fun u : Unitization ℂ C₀(ℕ, ℂ) => u.snd) hx
      rwa [Unitization.snd_star] at h1
    exact ⟨(complex_star_eq_self_iff x.fst).mp hfst,
      (isSelfAdjoint_c0_iff x.snd).mp hsnd⟩
  · rintro ⟨hfst, hsnd⟩
    refine Unitization.ext ?_ ?_
    · rw [Unitization.fst_star]
      exact (complex_star_eq_self_iff x.fst).mpr hfst
    · rw [Unitization.snd_star]
      exact (isSelfAdjoint_c0_iff x.snd).mpr hsnd

private lemma le'_unit_eval_le {x y : Unitization ℂ C₀(ℕ, ℂ)}
    (h : OMA.S_mo_458180.LE' x y) (n : ℕ) :
    (x.fst + x.snd n).re ≤ (y.fst + y.snd n).re := by
  obtain ⟨z, hz⟩ := h
  have hfst : y.fst - x.fst = star z.fst * z.fst := by
    have h1 := congrArg (fun u : Unitization ℂ C₀(ℕ, ℂ) => u.fst) hz
    rwa [unitization_fst_sub, Unitization.fst_mul, Unitization.fst_star] at h1
  have hsnd : y.snd n - x.snd n =
      star z.fst * z.snd n + z.fst * star (z.snd n) + star (z.snd n) * z.snd n := by
    have h1 := congrArg (fun u : Unitization ℂ C₀(ℕ, ℂ) => u.snd n) hz
    rw [unitization_snd_sub, Unitization.snd_mul, Unitization.fst_star, Unitization.snd_star] at h1
    simpa only [ZeroAtInftyContinuousMap.sub_apply, ZeroAtInftyContinuousMap.add_apply,
      ZeroAtInftyContinuousMap.smul_apply, ZeroAtInftyContinuousMap.mul_apply,
      ZeroAtInftyContinuousMap.star_apply, smul_eq_mul] using h1
  have hsum : (y.fst + y.snd n) - (x.fst + x.snd n) =
      star (z.fst + z.snd n) * (z.fst + z.snd n) := by
    calc
      (y.fst + y.snd n) - (x.fst + x.snd n) = (y.fst - x.fst) + (y.snd n - x.snd n) := by ring
      _ = star z.fst * z.fst +
            (star z.fst * z.snd n + z.fst * star (z.snd n) + star (z.snd n) * z.snd n) := by
          rw [hfst, hsnd]
      _ = (star z.fst + star (z.snd n)) * (z.fst + z.snd n) := by ring
      _ = star (z.fst + z.snd n) * (z.fst + z.snd n) := by rw [star_add]
  have hre : (y.fst + y.snd n).re - (x.fst + x.snd n).re =
      (z.fst + z.snd n).re ^ 2 + (z.fst + z.snd n).im ^ 2 := by
    rw [← Complex.sub_re, hsum, complex_star_mul_self_re]
  nlinarith

private lemma le'_unit_of_re_le {x y : Unitization ℂ C₀(ℕ, ℂ)}
    (hx : IsSelfAdjoint x) (hy : IsSelfAdjoint y)
    (hfst : x.fst.re ≤ y.fst.re)
    (heval : ∀ n : ℕ, (x.fst + x.snd n).re ≤ (y.fst + y.snd n).re) :
    OMA.S_mo_458180.LE' x y := by
  obtain ⟨hx_fst, hx_snd⟩ := (isSelfAdjoint_unit_iff x).mp hx
  obtain ⟨hy_fst, hy_snd⟩ := (isSelfAdjoint_unit_iff y).mp hy
  let c : ℝ := y.fst.re - x.fst.re
  let d : ℕ → ℝ := fun n => (y.snd n).re - (x.snd n).re
  have hc0 : 0 ≤ c := sub_nonneg.mpr hfst
  have hcd0 : ∀ n : ℕ, 0 ≤ c + d n := fun n => by
    have h1 := heval n
    rw [Complex.add_re, Complex.add_re] at h1
    dsimp only [c, d]
    linarith
  have hd_tendsto : Filter.Tendsto d Filter.atTop (nhds 0) := by
    have h1 := c0_re_tendsto_zero (y.snd - x.snd)
    simpa only [ZeroAtInftyContinuousMap.sub_apply, Complex.sub_re] using h1
  let r : ℝ := Real.sqrt c
  have hsqrt_tendsto : Filter.Tendsto (fun n : ℕ => Real.sqrt (c + d n) - r) Filter.atTop
      (nhds 0) := by
    have hadd : Filter.Tendsto (fun n : ℕ => c + d n) Filter.atTop (nhds c) := by
      simpa only [add_zero] using tendsto_const_nhds.add hd_tendsto
    have hs : Filter.Tendsto (fun n : ℕ => Real.sqrt (c + d n)) Filter.atTop (nhds r) :=
      (Real.continuous_sqrt.tendsto c).comp hadd
    simpa only [sub_self] using hs.sub (tendsto_const_nhds (x := r))
  have hg_tendsto : Filter.Tendsto (fun n : ℕ => ((Real.sqrt (c + d n) - r : ℝ) : ℂ))
      Filter.atTop (nhds 0) := by
    have h1 := (Complex.continuous_ofReal.tendsto 0).comp hsqrt_tendsto
    simpa only [Function.comp_def, Complex.ofReal_zero] using h1
  let w : C₀(ℕ, ℂ) := mkC0 (fun n => ((Real.sqrt (c + d n) - r : ℝ) : ℂ)) hg_tendsto
  let z : Unitization ℂ C₀(ℕ, ℂ) := Unitization.inl (r : ℂ) + Unitization.inr w
  have hz_fst : z.fst = (r : ℂ) := by
    dsimp only [z]
    rw [Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero]
  have hz_snd : z.snd = w := by
    dsimp only [z]
    rw [Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add]
  refine ⟨z, Unitization.ext ?_ ?_⟩
  · rw [unitization_fst_sub, Unitization.fst_mul, Unitization.fst_star, hz_fst]
    refine Complex.ext ?_ ?_
    · rw [Complex.sub_re, complex_star_mul_self_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_pow two_ne_zero, add_zero]
      dsimp only [r]
      rw [Real.sq_sqrt hc0]
    · rw [Complex.sub_im, hy_fst, hx_fst, sub_self, Complex.star_def, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
  · rw [unitization_snd_sub, Unitization.snd_mul, Unitization.fst_star, Unitization.snd_star,
      hz_fst, hz_snd]
    refine DFunLike.ext _ _ fun n => Complex.ext ?_ ?_
    · change (y.snd n - x.snd n).re =
        (star (r : ℂ) * w n + (r : ℂ) * star (w n) + star (w n) * w n).re
      have hw_re : (w n).re = Real.sqrt (c + d n) - r := Complex.ofReal_re _
      have hw_im : (w n).im = 0 := Complex.ofReal_im _
      have hsq_c : r ^ 2 = c := Real.sq_sqrt hc0
      have hsq_cd : Real.sqrt (c + d n) ^ 2 = c + d n := Real.sq_sqrt (hcd0 n)
      have hd_eq : d n = (y.snd n).re - (x.snd n).re := rfl
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.star_def,
        Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, hw_re, hw_im]
      nlinarith
    · change (y.snd n - x.snd n).im =
        (star (r : ℂ) * w n + (r : ℂ) * star (w n) + star (w n) * w n).im
      have hw_im : (w n).im = 0 := Complex.ofReal_im _
      simp only [Complex.sub_im, hy_snd n, hx_snd n, sub_self, Complex.add_im, Complex.mul_im,
        Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        hw_im]
      ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_458180.main) := by
  intro hmain
  have hmc : OMA.S_mo_458180.MonotoneComplete (Unitization ℂ C₀(ℕ, ℂ)) :=
    hmain C₀(ℕ, ℂ) propStar_c0
  let e : ℕ → C₀(ℕ, ℂ) := fun k =>
    mkC0 (fun n => if n ≤ k ∧ n % 2 = 0 then (1 : ℂ) else 0) <|
      tendsto_const_nhds.congr' <| Filter.eventually_atTop.mpr ⟨k + 1, fun n hn => by
        dsimp only
        rw [if_neg (by omega : ¬ (n ≤ k ∧ n % 2 = 0))]⟩
  let f : ℕ → Unitization ℂ C₀(ℕ, ℂ) := fun k => Unitization.inr (e k)
  have hf_sa : ∀ k : ℕ, IsSelfAdjoint (f k) := fun k => by
    refine (isSelfAdjoint_unit_iff (f k)).mpr ⟨?_, fun n => ?_⟩
    · change (0 : ℂ).im = 0
      exact Complex.zero_im
    · change (if n ≤ k ∧ n % 2 = 0 then (1 : ℂ) else 0).im = 0
      split_ifs
      · exact Complex.one_im
      · exact Complex.zero_im
  have hf_mono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → OMA.S_mo_458180.LE' (f k₁) (f k₂) := by
    intro k₁ k₂ hk
    refine le'_unit_of_re_le (hf_sa k₁) (hf_sa k₂) (le_refl _) fun n => ?_
    change (0 + (if n ≤ k₁ ∧ n % 2 = 0 then (1 : ℂ) else 0)).re ≤
      (0 + (if n ≤ k₂ ∧ n % 2 = 0 then (1 : ℂ) else 0)).re
    rw [zero_add, zero_add]
    by_cases h1 : n ≤ k₁ ∧ n % 2 = 0
    · have h2 : n ≤ k₂ ∧ n % 2 = 0 := ⟨le_trans h1.1 hk, h1.2⟩
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1]
      split_ifs
      · rw [Complex.zero_re, Complex.one_re]; norm_num
      · exact le_refl _
  have hf_bdd : ∃ C : ℝ, ∀ k : ℕ, ‖f k‖ ≤ C := by
    refine ⟨1, fun k => ?_⟩
    dsimp only [f]
    rw [Unitization.norm_inr, ← (e k).norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le zero_le_one).mpr fun n => ?_
    change ‖if n ≤ k ∧ n % 2 = 0 then (1 : ℂ) else 0‖ ≤ 1
    split_ifs
    · rw [norm_one]
    · rw [norm_zero]; norm_num
  obtain ⟨s, hs_sa, hs_ub, hs_min⟩ := hmc ℕ f hf_sa hf_mono hf_bdd
  have hs_eval : ∀ k n : ℕ, (e k n).re ≤ (s.fst + s.snd n).re := fun k n => by
    have h1 := le'_unit_eval_le (hs_ub k) n
    change (0 + e k n).re ≤ (s.fst + s.snd n).re at h1
    rwa [zero_add] at h1
  have hs_even : ∀ n : ℕ, n % 2 = 0 → (1 : ℝ) ≤ s.fst.re + (s.snd n).re := by
    intro n hn
    have h1 := hs_eval n n
    have henn : e n n = 1 := if_pos ⟨le_refl n, hn⟩
    rw [henn, Complex.one_re, Complex.add_re] at h1
    exact h1
  have hs_fst_ge : (1 : ℝ) ≤ s.fst.re := by
    by_contra hlt
    push Not at hlt
    let ε : ℝ := (1 - s.fst.re) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (c0_re_tendsto_zero s.snd) ε hε
    have hdist := hN (2 * N) (by omega)
    rw [Real.dist_eq, sub_zero] at hdist
    have habs := abs_lt.mp hdist
    have hev := hs_even (2 * N) (by omega)
    dsimp only [ε] at habs
    linarith
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (c0_re_tendsto_zero s.snd) (1 / 2) (by norm_num)
  let M : ℕ := 2 * N₁ + 1
  have hM_dist := hN₁ M (by omega)
  rw [Real.dist_eq, sub_zero] at hM_dist
  have hM_abs := abs_lt.mp hM_dist
  have hM_odd : M % 2 ≠ 0 := by omega
  let δ : C₀(ℕ, ℂ) :=
    mkC0 (fun n => if n = M then ((1 / 4 : ℝ) : ℂ) else 0) <|
      tendsto_const_nhds.congr' <| Filter.eventually_atTop.mpr ⟨M + 1, fun n hn => by
        dsimp only
        rw [if_neg (by omega : n ≠ M)]⟩
  let t : Unitization ℂ C₀(ℕ, ℂ) := s - Unitization.inr δ
  have ht_fst : t.fst = s.fst := by
    dsimp only [t]
    rw [unitization_fst_sub, Unitization.fst_inr, sub_zero]
  have ht_snd : t.snd = s.snd - δ := by
    dsimp only [t]
    rw [unitization_snd_sub, Unitization.snd_inr]
  have ht_sa : IsSelfAdjoint t := by
    obtain ⟨hsf, hss⟩ := (isSelfAdjoint_unit_iff s).mp hs_sa
    refine (isSelfAdjoint_unit_iff t).mpr ⟨?_, fun n => ?_⟩
    · rw [ht_fst]; exact hsf
    · rw [ht_snd, ZeroAtInftyContinuousMap.sub_apply, Complex.sub_im, hss n]
      change 0 - (if n = M then ((1 / 4 : ℝ) : ℂ) else 0).im = 0
      split_ifs
      · rw [Complex.ofReal_im, sub_self]
      · rw [Complex.zero_im, sub_self]
  have ht_ub : ∀ k : ℕ, OMA.S_mo_458180.LE' (f k) t := by
    intro k
    refine le'_unit_of_re_le (hf_sa k) ht_sa ?_ fun n => ?_
    · rw [ht_fst]
      change (0 : ℂ).re ≤ s.fst.re
      rw [Complex.zero_re]
      linarith
    · rw [ht_fst, ht_snd, ZeroAtInftyContinuousMap.sub_apply]
      change (0 + e k n).re ≤ (s.fst + (s.snd n - δ n)).re
      rw [zero_add, Complex.add_re, Complex.sub_re]
      by_cases hnM : n = M
      · subst hnM
        have hekM : e k M = 0 := if_neg (fun h => hM_odd h.2)
        have hδM : δ M = ((1 / 4 : ℝ) : ℂ) := if_pos rfl
        rw [hekM, hδM, Complex.zero_re, Complex.ofReal_re]
        linarith
      · have hδn : δ n = 0 := if_neg hnM
        rw [hδn, Complex.zero_re, sub_zero, ← Complex.add_re]
        exact hs_eval k n
  have hst : OMA.S_mo_458180.LE' s t := hs_min t ht_sa ht_ub
  have hle_M := le'_unit_eval_le hst M
  rw [ht_fst, ht_snd, ZeroAtInftyContinuousMap.sub_apply, Complex.add_re, Complex.add_re,
    Complex.sub_re] at hle_M
  have hδM : δ M = ((1 / 4 : ℝ) : ℂ) := if_pos rfl
  rw [hδM, Complex.ofReal_re] at hle_M
  linarith
