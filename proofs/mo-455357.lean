import OMAStatements.S_mo_455357
open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_455357.main := by
  intro X Q P u Z W V mono cover restrict localP noise single pair passage
  have bound (n) (x) (hx : x ∈ Q n) : |u n x| ≤ W x := by
    apply abs_le.mpr
    constructor
    · by_contra! h
      obtain ⟨p,_,h1,h2⟩ := single n (-1) (Or.inr rfl) ⟨x,hx,by linarith⟩
      have nv : u n p + Z p < 0 := by linarith [(abs_le.mp (noise p).1).2]
      have h3 := pow_nonneg (neg_nonneg.mpr nv.le) 3
      linarith
    · by_contra! h
      obtain ⟨p,_,h1,h2⟩ := single n 1 (Or.inl rfl) ⟨x,hx,by linarith⟩
      have pv : 0 < u n p + Z p := by linarith [(abs_le.mp (noise p).1).1]
      linarith [pow_pos pv 3]
  have estimate (x : X) (δ : ℝ) (hδ : 0 < δ) :
      ∃ n, ∀ f g, P n f → P n g → (∀ p ∈ Q n, |f p| ≤ W p) →
        (∀ p ∈ Q n, |g p| ≤ W p) → f x - g x < δ := by
    obtain ⟨N,hN⟩ := cover x
    have vp := (noise x).2
    let ε := δ / 2 / V x
    obtain ⟨n,hn,h⟩ := ((eventually_ge_atTop N).and
      (pair ε (div_pos (half_pos hδ) vp))).exists
    refine ⟨n, ?_⟩
    intro f g pf pg bf bg
    by_contra! bad
    have small : ε * V x = δ/2 := div_mul_cancel₀ _ vp.ne'
    obtain ⟨p,_,h1,h2⟩ := h f g pf pg bf bg ⟨x,mono hn hN,by linarith⟩
    have hp := mul_pos (show 0 < ε from div_pos (half_pos hδ) vp) (noise p).2
    have lt : g p + Z p < f p + Z p := by linarith
    have cube := (show Odd 3 by decide).strictMono_pow lt
    exact (sub_pos.mp h2).asymm cube
  have cauchy (x) : CauchySeq (fun n => u n x) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N,h⟩ := estimate x δ hδ
    refine ⟨N, ?_⟩
    intro m hm n hn
    have b (k) (hk : N ≤ k) (p) (hp : p ∈ Q N) := bound k p (mono hk hp)
    have pm := restrict N m hm _ (localP m)
    have pn := restrict N n hn _ (localP n)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [h _ _ pn pm (b n hn) (b m hm)], h _ _ pm pn (b m hm) (b n hn)⟩
  choose f limit using fun x => cauchySeq_tendsto_of_complete (cauchy x)
  have ok := passage f limit bound
  have bf (x) : |f x| ≤ W x := by
    obtain ⟨N,h⟩ := cover x
    exact le_of_tendsto (limit x).abs ((eventually_ge_atTop N).mono fun n hn =>
      bound n x (mono hn h))
  refine ⟨bound, f, limit, ok, bf, ?_⟩
  intro g pg bg
  funext x
  by_contra ne
  obtain ⟨N,h⟩ := estimate x |g x - f x| (abs_pos.mpr (sub_ne_zero.mpr ne))
  have a := h g f (pg N) (ok N) (fun p _ => bg p) (fun p _ => bf p)
  have b := h f g (ok N) (pg N) (fun p _ => bf p) (fun p _ => bg p)
  rcases le_total (f x) (g x) with l | l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)] at a
    exact a.false
  · rw [abs_of_nonpos (sub_nonpos.mpr l)] at b
    linarith
