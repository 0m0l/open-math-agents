import OMAReductions.R_arxiv_2109_03767_R1

-- Reduction arxiv-2109.03767.R1.H3.R1 of step arxiv-2109.03767.R1.H3
-- Credit: @Hallfred

namespace OMA.R_arxiv_2109_03767_R1_H3_R1

open OMA.S_arxiv_2109_03767 Filter Asymptotics

/- Distinguish one index. A pair containing it has k-1 possible partners,
and a triple containing it has choose(k-1,2) choices. We only need a
one-sided estimate on the residual after removing these two products.
The pair term propagates the sign by induction. The triple term alone
provides the required size. Neither an asymptotic for the residual nor
an upper bound on the odd moments is assumed. -/

/-- Cubic input, weaker than the asymptotic in de la Bretèche, 2410.02480v2. -/
def H1 : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℕ in atTop,
    c * ((h:ℝ) * Real.log h ^ 2) ≤ R 3 h

/-- Signed lower bound from the even moment main term, including order two. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℕ in atTop,
    c * ((h:ℝ) * Real.log h)^m ≤ (-1:ℝ)^m * R (2*m) h

/-- Only the adverse part of the residual needs control. The products
include overlapping tuples, so their correction is part of this estimate. -/
def H3 : Prop := ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε → ∀ᶠ h : ℕ in atTop,
    -ε * (((h:ℝ) * Real.log h)^m * ((h:ℝ) * Real.log h ^ 2)) ≤
      (-1:ℝ)^m * (R (2*m+3) h -
        (2*(m:ℝ)+2) * R 2 h * R (2*m+1) h -
        ((2*m+2).choose 2 : ℝ) * R 3 h * R (2*m) h)

lemma signed (cub : H1) (ev : H2) (res : H3) (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℕ in atTop,
      c * (((h:ℝ) * Real.log h)^m * ((h:ℝ) * Real.log h ^ 2)) ≤
        (-1:ℝ)^m * R (2*m+3) h := by
  obtain ⟨b,hb,hcub⟩ := cub
  induction m with
  | zero => simpa using (show ∃ c : ℝ, 0 < c ∧ ∀ᶠ h : ℕ in atTop,
      c * ((h:ℝ) * Real.log h ^ 2) ≤ R 3 h from ⟨b,hb,hcub⟩)
  | succ m ih =>
    obtain ⟨a,ha,he⟩ := ev (m+1) (by omega)
    obtain ⟨d,hd,hq⟩ := ev 1 le_rfl
    obtain ⟨p,hp,hi⟩ := ih
    let t : ℝ := ((2*(m+1)+2).choose 2 : ℝ)
    have ht : 0 < t := by
      unfold t
      exact_mod_cast Nat.choose_pos (by omega : 2 ≤ 2*(m+1)+2)
    let c := t*b*a/2
    have hc : 0 < c := by unfold c; positivity
    refine ⟨c,hc,?_⟩
    filter_upwards [hcub, he, hq, hi, res (m+1) (by omega) c hc,
      eventually_ge_atTop (1:ℕ)] with h h3 heven h2 hold herr hh
    have hl := Real.log_nonneg (show (1:ℝ) ≤ h by exact_mod_cast hh)
    have hneg : 0 ≤ -R 2 h := by
      simp only [pow_one, mul_one, neg_one_mul] at h2
      exact le_trans (by positivity) h2
    have hprev : 0 ≤ (-1:ℝ)^m * R (2*m+3) h := le_trans (by positivity) hold
    have hpair := mul_nonneg (show (0:ℝ) ≤ 2*((m:ℝ)+1)+2 by positivity)
      (mul_nonneg hneg hprev)
    have htri := mul_le_mul_of_nonneg_left
      (mul_le_mul h3 heven (by positivity) (le_trans (by positivity) h3)) ht.le
    rw [show 2*(m+1)+1 = 2*m+3 by omega, Nat.cast_succ] at herr
    change -c * _ ≤ _ * (_ - _ - t * _ * _) at herr
    rw [pow_succ (-1:ℝ)] at herr htri ⊢
    dsimp only [c] at herr ⊢
    linear_combination herr + hpair + htri

lemma transfer {s f g : ℕ → ℝ} {K : ℝ}
    (hs : Tendsto s atTop atTop) (hf : s =O[atTop] f)
    (err : ∀ h : ℕ, 1 ≤ h → |f h - g h| ≤ K / (h:ℝ)^2) :
    s =O[atTop] g := by
  have hb : (fun _ : ℕ => K) =o[atTop] s := by
    rw [isLittleO_const_left]
    exact Or.inr (tendsto_norm_atTop_atTop.comp hs)
  have hd : (fun h => f h - g h) =o[atTop] s := by
    refine (IsBigO.of_bound' ?_).trans_isLittleO hb
    filter_upwards [eventually_ge_atTop (1:ℕ)] with h hh
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact (err h hh).trans ((div_le_div_of_nonneg_right (le_abs_self K)
      (sq_nonneg _)).trans (div_le_self (abs_nonneg K)
        (one_le_pow₀ (by exact_mod_cast hh))))
  have hd2 : (g - f) =o[atTop] f := by
    rw [← neg_sub]
    exact (hd.trans_isBigO hf).neg_left
  exact hf.trans hd2.isEquivalent.symm.isTheta.isBigO

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2109_03767_R1.H3 := by
  intro cub ev res k hk h5
  obtain ⟨m,rfl⟩ : ∃ m, k = 2*m+3 := by
    obtain ⟨j,hj⟩ := hk
    exact ⟨j-1,by omega⟩
  let s := fun h : ℕ => (h:ℝ)^((2*m+3-1)/2) * Real.log h ^ ((2*m+3+1)/2)
  have hs : Tendsto s atTop atTop := by
    have hn := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
    exact ((tendsto_pow_atTop (show (2*m+3-1)/2 ≠ 0 by omega)).comp hn).atTop_mul_atTop₀
      ((tendsto_pow_atTop (show (2*m+3+1)/2 ≠ 0 by omega)).comp (Real.tendsto_log_atTop.comp hn))
  have low : s =O[atTop] R (2*m+3) := by
    obtain ⟨c,hc,hl⟩ := signed cub ev res m
    refine IsBigO.of_bound (1/c) ?_
    filter_upwards [hl,eventually_ge_atTop (1:ℕ)] with h he hh
    have hlog := Real.log_nonneg (show (1:ℝ) ≤ h by exact_mod_cast hh)
    have eq : s h = ((h:ℝ)*Real.log h)^m * ((h:ℝ)*Real.log h^2) := by
      unfold s
      rw [show (2*m+3-1)/2=m+1 by omega, show (2*m+3+1)/2=m+2 by omega,
        mul_pow, pow_succ, pow_add]
      ring
    rw [eq, Real.norm_of_nonneg (by positivity),div_mul_eq_mul_div,one_mul,le_div_iff₀ hc,mul_comm]
    refine he.trans ((le_abs_self _).trans ?_)
    simp [abs_mul, Real.norm_eq_abs]
  exact transfer hs low (OMA.R_arxiv_2109_03767_R1.finiteMoment_error (2*m+3))

end OMA.R_arxiv_2109_03767_R1_H3_R1
