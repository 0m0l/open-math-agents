import OMAStatements.S_mo_126546

open OMA.S_mo_126546 Set

namespace BinomialPutParity

private theorem up_pos {u : ℝ} (hu : 0 < u) : 0 < upProb u := by unfold upProb; positivity

private theorem down_pos {u : ℝ} (hu : 0 < u) : 0 < downProb u := by unfold downProb; positivity

private theorem weights {u : ℝ} (hu : 0 < u) : upProb u + downProb u = 1 := by
  unfold upProb downProb
  field_simp

private theorem stock_mean {u : ℝ} (hu : 0 < u) (s : ℝ) :
    upProb u*(s*u) + downProb u*(s/u) = s := by
  unfold upProb downProb
  field_simp; ring

private theorem step_ge {u : ℝ} (hu : 0 < u) {f g : ℝ → ℝ} (h : ∀ s, f s ≤ g s) (s : ℝ) :
    step u f s ≤ step u g s :=
  add_le_add (mul_le_mul_of_nonneg_left (h _) (up_pos hu).le)
    (mul_le_mul_of_nonneg_left (h _) (down_pos hu).le)

private theorem continuation_dominates {u : ℝ} (hu : 0 < u) (s : ℝ) :
    payoff s ≤ step u payoff s := by
  apply max_le
  · have hp := mul_le_mul_of_nonneg_left (le_max_left (1-s*u) 0) (up_pos hu).le
    have hq := mul_le_mul_of_nonneg_left (le_max_left (1-s/u) 0) (down_pos hu).le
    unfold step payoff
    nlinarith only [hp, hq, stock_mean hu s, weights hu]
  · exact add_nonneg (mul_nonneg (up_pos hu).le (le_max_right _ _))
      (mul_nonneg (down_pos hu).le (le_max_right _ _))

private theorem european_dominates {u : ℝ} (hu : 0 < u) (n : ℕ) (s : ℝ) :
    payoff s ≤ european u n s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    exact (continuation_dominates hu s).trans (step_ge hu ih s)

theorem american_eq {u : ℝ} (hu : 0 < u) (n : ℕ) (s : ℝ) :
    american u n s = european u n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change max (payoff s) (step u (american u n) s) = european u (n+1) s
    rw [show american u n = european u n from funext ih]
    exact max_eq_right (european_dominates hu (n+1) s)

private noncomputable def terminal (u : ℝ) (z : ℤ) : ℝ := payoff (u^z)

private theorem zpow_up {u : ℝ} (hu : 0 < u) (z : ℤ) : u^(z+1) = u^z*u := by
  rw [zpow_add₀ hu.ne', zpow_one]

private theorem zpow_down {u : ℝ} (hu : 0 < u) (z : ℤ) : u^(z-1) = u^z/u := by
  rw [zpow_sub₀ hu.ne', zpow_one]

private theorem european_lattice {u : ℝ} (hu : 0 < u) (n : ℕ) (z : ℤ) :
    european u n (u^z) = lattice u n (terminal u) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [european, step, lattice, ← zpow_up hu, ← zpow_down hu, ih]

private theorem lattice_extend (u : ℝ) (n : ℕ) (f : ℤ → ℝ) (z : ℤ) :
    lattice u (n+1) f z = lattice u n (lattice u 1 f) z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change upProb u * lattice u (n+1) f (z+1) +
      downProb u * lattice u (n+1) f (z-1) =
      upProb u * lattice u n (lattice u 1 f) (z+1) +
      downProb u * lattice u n (lattice u 1 f) (z-1)
    rw [ih, ih]

private theorem lattice_sub (u : ℝ) (n : ℕ) (f g : ℤ → ℝ) (z : ℤ) :
    lattice u n (fun x => f x - g x) z = lattice u n f z - lattice u n g z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [lattice, ih]; ring

private theorem lattice_scale (u : ℝ) (n : ℕ) (c : ℝ) (f : ℤ → ℝ) (z : ℤ) :
    lattice u n (fun x => c*f x) z = c*lattice u n f z := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih => simp only [lattice, ih]; ring

private theorem lattice_nonnegative {u : ℝ} (hu : 0 < u) (n : ℕ) {g : ℤ → ℝ}
    (hg : ∀ z, 0 ≤ g z) (z : ℤ) : 0 ≤ lattice u n g z := by
  induction n generalizing z with
  | zero => exact hg z
  | succ n ih =>
    exact add_nonneg (mul_nonneg (up_pos hu).le (ih _)) (mul_nonneg (down_pos hu).le (ih _))

private theorem strike_nonnegative (z : ℤ) : 0 ≤ atStrike z := by
  unfold atStrike
  split <;> norm_num

private theorem odd_zero (u : ℝ) (n : ℕ) (z : ℤ) (h : (z+(n : ℤ))%2 ≠ 0) :
    lattice u n atStrike z = 0 := by
  induction n generalizing z with
  | zero =>
    have hz : z ≠ 0 := by intro he; subst z; norm_num at h
    simp [lattice, atStrike, hz]
  | succ n ih =>
    simp only [lattice, ih (z+1) (by omega), ih (z-1) (by omega), mul_zero, add_zero]

private theorem central_positive {u : ℝ} (hu : 0 < u) (k : ℕ) : 0 < centralMass u k := by
  induction k with
  | zero => norm_num [centralMass, lattice, atStrike]
  | succ k ih =>
    have h1 : 0 < lattice u ((2*k)+1) atStrike 1 := by
      change 0 < upProb u * lattice u (2*k) atStrike 2 +
        downProb u * lattice u (2*k) atStrike 0
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (up_pos hu).le (lattice_nonnegative hu _ strike_nonnegative _))
        (mul_pos (down_pos hu) ih)
    rw [centralMass, show 2*(k+1) = (2*k+1)+1 by omega]
    change 0 < upProb u * lattice u (2*k+1) atStrike 1 +
      downProb u * lattice u (2*k+1) atStrike (-1)
    exact add_pos_of_pos_of_nonneg (mul_pos (up_pos hu) h1)
      (mul_nonneg (down_pos hu).le (lattice_nonnegative hu _ strike_nonnegative _))

private theorem one_step_gain {u : ℝ} (hu : 1 < u) (z : ℤ) :
    lattice u 1 (terminal u) z - terminal u z = ((u-1)/(u+1))*atStrike z := by
  have hu0 : 0 < u := by linarith
  by_cases hz : z = 0
  · subst z
    have hd : u⁻¹ ≤ 1 := by
      rw [← one_div]
      exact (div_le_iff₀ hu0).mpr (by simpa using hu.le)
    simp only [lattice, terminal, zero_add, zero_sub, zpow_one, zpow_neg_one, zpow_zero,
      payoff, sub_self, max_self, atStrike, if_true, mul_one, sub_zero]
    rw [max_eq_right (by linarith : 1-u ≤ 0), max_eq_left (sub_nonneg.mpr hd)]
    unfold upProb downProb
    field_simp; ring
  · rw [← european_lattice hu0]
    simp only [european, step, ← zpow_up hu0, ← zpow_down hu0, terminal,
      atStrike, if_neg hz, mul_zero]
    by_cases hn : z < 0
    · have hu' := zpow_le_one_of_nonpos₀ hu.le (show z+1 ≤ 0 by omega)
      have hd' := zpow_le_one_of_nonpos₀ hu.le (show z-1 ≤ 0 by omega)
      have hs := zpow_le_one_of_nonpos₀ hu.le hn.le
      simp only [payoff, max_eq_left (sub_nonneg.mpr hu'), max_eq_left (sub_nonneg.mpr hd'),
        max_eq_left (sub_nonneg.mpr hs)]
      rw [zpow_up hu0, zpow_down hu0]
      nlinarith only [stock_mean hu0 (u^z), weights hu0]
    · have hp : 0 < z := by omega
      have hu' := one_le_zpow₀ hu.le (show 0 ≤ z+1 by omega)
      have hd' := one_le_zpow₀ hu.le (show 0 ≤ z-1 by omega)
      have hs := one_le_zpow₀ hu.le hp.le
      simp [payoff, max_eq_right (sub_nonpos.mpr hu'), max_eq_right (sub_nonpos.mpr hd'),
        max_eq_right (sub_nonpos.mpr hs)]

private theorem horizon_gain {u : ℝ} (hu : 1 < u) (n : ℕ) :
    european u (n+1) 1 - european u n 1 =
      ((u-1)/(u+1))*lattice u n atStrike 0 := by
  have hu0 : 0 < u := by linarith
  have hl (k : ℕ) : european u k 1 = lattice u k (terminal u) 0 :=
    by simpa only [zpow_zero] using european_lattice hu0 k 0
  rw [hl, hl, lattice_extend, ← lattice_sub]
  simp_rw [one_step_gain hu]
  rw [lattice_scale]

theorem exact_parity (u : ℝ) (hu : 1 < u) (k : ℕ) :
    0 < centralMass u k ∧
    american u (2*k+2) 1 = american u (2*k+1) 1 ∧
    american u (2*k+1) 1 - american u (2*k) 1 = centralMass u k * ((u-1)/(u+1)) := by
  have hu0 : 0 < u := by linarith
  refine ⟨central_positive hu0 k, ?_, ?_⟩
  · simp only [american_eq hu0]
    apply sub_eq_zero.mp
    rw [horizon_gain hu (2*k+1), odd_zero u (2*k+1) 0 (by omega), mul_zero]
  · simp only [american_eq hu0, horizon_gain hu, centralMass, mul_comm]

private theorem payoff_convex : ConvexOn ℝ univ payoff := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  change max (1-(a*x+b*y)) 0 ≤ a*payoff x + b*payoff y
  apply max_le
  · have hx := mul_le_mul_of_nonneg_left (le_max_left (1-x) 0) ha
    have hy := mul_le_mul_of_nonneg_left (le_max_left (1-y) 0) hb
    unfold payoff
    nlinarith only [hx,hy,hab]
  · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))

private theorem step_convex {u : ℝ} (hu : 0 < u) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ univ f) : ConvexOn ℝ univ (step u f) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have h1 := hf.2 (mem_univ (x*u)) (mem_univ (y*u)) ha hb hab
  have h2 := hf.2 (mem_univ (x/u)) (mem_univ (y/u)) ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  unfold step
  rw [show (a*x+b*y)*u = a*(x*u)+b*(y*u) by ring,
    show (a*x+b*y)/u = a*(x/u)+b*(y/u) by ring]
  have hp := mul_le_mul_of_nonneg_left h1 (up_pos hu).le
  have hq := mul_le_mul_of_nonneg_left h2 (down_pos hu).le
  nlinarith only [hp,hq]

private theorem european_convex {u : ℝ} (hu : 0 < u) (n : ℕ) :
    ConvexOn ℝ univ (european u n) := by
  induction n with
  | zero => exact payoff_convex
  | succ n ih => exact step_convex hu ih

private theorem step_spread {u v s : ℝ} (hu : 1 < u) (huv : u ≤ v) (hs : 0 ≤ s)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) : step u f s ≤ step v f s := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := hu0.trans_le huv
  rcases eq_or_lt_of_le hs with hzero | hs'
  · rw [← hzero]
    unfold step
    simp only [zero_mul, zero_div]
    rw [← add_mul, ← add_mul, weights hu0, weights hv0]
  · let l := s/v
    let r := s*v
    have hlo : l < s := (div_lt_iff₀ hv0).mpr (by nlinarith only [hs', hu.trans_le huv])
    have hhi : s ≤ r := by dsimp [r]; nlinarith only [hs, hu.trans_le huv]
    have hlr : l < r := hlo.trans_le hhi
    let chord (x : ℝ) := ((r-x)/(r-l))*f l + ((x-l)/(r-l))*f r
    have hch (x : ℝ) (hl : l ≤ x) (hr : x ≤ r) : f x ≤ chord x := by
      let a := (r-x)/(r-l)
      let b := (x-l)/(r-l)
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hr) (sub_pos.mpr hlr).le
      have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hl) (sub_pos.mpr hlr).le
      have hd : r-l ≠ 0 := (sub_pos.mpr hlr).ne'
      have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
      have hsx : a*l+b*r=x := by dsimp [a,b]; field_simp; ring
      have h := hf.2 (mem_univ l) (mem_univ r) ha hb hab
      simp only [smul_eq_mul, hsx] at h
      exact h
    have hline (w : ℝ) (hw : 0 < w) : step w chord s = chord s := by
      unfold step
      calc
        _ = ((r*(upProb w+downProb w)-(upProb w*(s*w)+downProb w*(s/w)))/(r-l))*f l
            + (((upProb w*(s*w)+downProb w*(s/w))-l*(upProb w+downProb w))/(r-l))*f r := by
          dsimp [chord]
          ring
        _ = _ := by rw [stock_mean hw, weights hw]; simp [chord]
    have hup : l ≤ s*u := hlo.le.trans (by nlinarith only [hs, hu])
    have hup' : s*u ≤ r := mul_le_mul_of_nonneg_left huv hs
    have hd : l ≤ s/u := div_le_div_of_nonneg_left hs hu0 huv
    have hd' : s/u ≤ r := ((div_le_iff₀ hu0).mpr (by nlinarith only [hs, hu])).trans hhi
    have hstep : step u f s ≤ step u chord s :=
      add_le_add
        (mul_le_mul_of_nonneg_left (hch _ hup hup') (up_pos hu0).le)
        (mul_le_mul_of_nonneg_left (hch _ hd hd') (down_pos hu0).le)
    have h_l : chord l = f l := by simp [chord, (sub_pos.mpr hlr).ne']
    have h_r : chord r = f r := by simp [chord, (sub_pos.mpr hlr).ne']
    calc
      _ ≤ step u chord s := hstep
      _ = chord s := hline u hu0
      _ = step v chord s := (hline v hv0).symm
      _ = step v f s := by
        change upProb v*chord r + downProb v*chord l = upProb v*f r + downProb v*f l
        rw [h_r, h_l]

private theorem mixed_bound {u v : ℝ} (hu : 1 < u) (huv : u ≤ v) (n : ℕ) (z : ℤ) :
    lattice u n (fun j => step v payoff (u^j)) z ≤ european v (n+1) (u^z) := by
  have hu0 : 0 < u := by linarith
  have hv0 : 0 < v := hu0.trans_le huv
  induction n generalizing z with
  | zero => exact le_rfl
  | succ n ih =>
    calc
      _ ≤ upProb u * european v (n+1) (u^(z+1)) +
          downProb u * european v (n+1) (u^(z-1)) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih _) (up_pos hu0).le)
          (mul_le_mul_of_nonneg_left (ih _) (down_pos hu0).le)
      _ = step u (european v (n+1)) (u^z) := by rw [zpow_up hu0, zpow_down hu0]; rfl
      _ ≤ _ := step_spread hu huv (zpow_nonneg hu0.le _) (european_convex hv0 _)

private theorem strike_step {u : ℝ} (hu : 1 < u) : step u payoff 1 = (u-1)/(u+1) := by
  have hu0 : 0 < u := by linarith
  have h := one_step_gain hu 0
  rw [← european_lattice hu0] at h
  simpa [terminal, payoff, atStrike, european] using h

private theorem odd_price_strict {u v : ℝ} (hu : 1 < u) (huv : u < v) (k : ℕ) :
    european u (2*k+1) 1 < european v (2*k+1) 1 := by
  have hu0 : 0 < u := by linarith
  have hv : 1 < v := hu.trans huv
  let f (z : ℤ) := step u payoff (u^z)
  let g (z : ℤ) := step v payoff (u^z)
  let d := g 0 - f 0
  have hd : 0 < d := by
    unfold d f g
    rw [zpow_zero, strike_step hu, strike_step hv]
    apply sub_pos.mpr
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only [huv]
  have hdom (z : ℤ) : 0 ≤ g z - f z - d*atStrike z := by
    by_cases hz : z = 0
    · simp [hz, atStrike, d]
    · have h := step_spread hu huv.le (zpow_nonneg hu0.le z) payoff_convex
      simpa [atStrike, hz, g, f] using sub_nonneg.mpr h
  have h := lattice_nonnegative hu0 (2*k) hdom 0
  rw [lattice_sub, lattice_sub, lattice_scale] at h
  have hstrict : lattice u (2*k) f 0 < lattice u (2*k) g 0 := by
    have hp := mul_pos hd (central_positive hu0 k)
    change 0 < d*lattice u (2*k) atStrike 0 at hp
    linarith only [h, hp]
  have heq : lattice u 1 (terminal u) = f :=
    funext fun z => (european_lattice hu0 1 z).symm
  have hleft : european u (2*k+1) 1 = lattice u (2*k) f 0 := by
    rw [← heq, ← lattice_extend]
    simpa only [zpow_zero] using european_lattice hu0 (2*k+1) 0
  rw [hleft]
  exact hstrict.trans_le (by simpa only [g, zpow_zero] using mixed_bound hu huv.le (2*k) 0)

theorem scaled_parity (a : ℝ) (ha : 0 < a) (k : ℕ) :
    american (scaledUp a (2*k+2)) (2*k+2) 1 <
      american (scaledUp a (2*k+1)) (2*k+1) 1 := by
  let u := scaledUp a (2*k+2)
  let v := scaledUp a (2*k+1)
  have huv (n : ℕ) (hn : 0 < n) : 1 < scaledUp a n := by
    unfold scaledUp
    exact Real.one_lt_exp_iff.mpr (div_pos ha (Real.sqrt_pos.2 (by exact_mod_cast hn)))
  have hu : 1 < u := huv _ (by omega)
  have hv : 1 < v := huv _ (by omega)
  have hle : u < v := by
    apply Real.exp_lt_exp.mpr
    refine div_lt_div_of_pos_left ha ?_ ?_
    · apply Real.sqrt_pos.mpr
      exact_mod_cast (show 0 < 2*k+1 by omega)
    · apply Real.sqrt_lt_sqrt (by positivity)
      exact_mod_cast (show 2*k+1 < 2*k+2 by omega)
  change american u (2*k+2) 1 < american v (2*k+1) 1
  rw [(exact_parity u hu k).2.1, american_eq (by linarith : 0 < u),
    american_eq (by linarith : 0 < v)]
  exact odd_price_strict hu hle k

end BinomialPutParity

theorem OMA.solution : type_of% @OMA.S_mo_126546.main :=
  ⟨fun _ hu => BinomialPutParity.american_eq (lt_trans (by norm_num) hu),
    BinomialPutParity.exact_parity, BinomialPutParity.scaled_parity⟩
