import OMAStatements.S_mo_394033

open OMA.S_mo_394033
open Set Filter MeasureTheory

namespace OMA.P_mo_394033

noncomputable section

def S (x y : ℝ) := x^2 + y^2
def L (s : ℝ) := Real.log (1 + 1/s)
def D (s : ℝ) := 1 / (s * (1+s))
def E (s : ℝ) := (1+2*s) / (s*(1+s))^2
def U (z : Plane) := z.1*z.2*L (S z.1 z.2)
def P (z : Plane) := z.2*(L (S z.1 z.2)-2*z.1^2*D (S z.1 z.2))
def Q (z : Plane) := P (z.2,z.1)
def H (x y : ℝ) := x*y*(-6*D (S x y)+4*x^2*E (S x y))
def J (x y : ℝ) := L (S x y)-2*S x y*D (S x y)+4*x^2*y^2*E (S x y)
def N (z : Plane) := 1+P z^2+Q z^2
def A (z : Plane) := ((1+Q z^2)*H z.1 z.2-P z*Q z*J z.1 z.2)/(Real.sqrt (N z))^3

theorem spos (x y : ℝ) (hy : y ≠ 0) : 0 < S x y :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)

theorem symmS (x y : ℝ) : S y x = S x y := add_comm _ _

theorem dL {s : ℝ} (hs : 0 < s) : HasDerivAt L (-D s) s := by
  have h := (hasDerivAt_const s (1 : ℝ)).div (hasDerivAt_id s) hs.ne'
  have hpos : 0 < 1 + 1/s := by positivity
  convert (h.const_add 1).log hpos.ne' using 1 <;> try rfl
  simp only [D, id_eq, Pi.div_apply]
  field_simp [hs.ne', show 1+s ≠ 0 by positivity]
  <;> ring

theorem dD {s : ℝ} (hs : 0 < s) : HasDerivAt D (-E s) s := by
  have h := (hasDerivAt_id s).mul ((hasDerivAt_id s).const_add 1)
  convert (hasDerivAt_const s (1 : ℝ)).div h (show s*(1+s) ≠ 0 by positivity) using 1 <;> try rfl
  simp only [E, id_eq, Pi.mul_apply]
  ring

theorem dS (x y : ℝ) : HasDerivAt (fun t => S t y) (2*x) x := by
  simpa [S] using ((hasDerivAt_id x).pow 2).add_const (y^2)

theorem dU (x y : ℝ) : HasDerivAt (fun t => U (t,y)) (P (x,y)) x := by
  by_cases hy : y = 0
  · subst y
    simpa [U, P] using hasDerivAt_const x (0 : ℝ)
  convert ((hasDerivAt_id x).mul_const y).mul ((dL (spos x y hy)).comp x (dS x y)) using 1 <;> try rfl
  simp [P, Function.comp_def] <;> ring

theorem dP (x y : ℝ) (hy : y ≠ 0) : HasDerivAt (fun t => P (t,y)) (H x y) x := by
  have h := dS x y
  have hd := (dD (spos x y hy)).comp x h
  have hl := (dL (spos x y hy)).comp x h
  have hp := (((hasDerivAt_id x).pow 2).const_mul 2).mul hd
  convert (hl.sub hp).const_mul y using 1 <;> try rfl
  simp [P, H, Function.comp_def] <;> ring

theorem dQ (x y : ℝ) (hy : y ≠ 0) : HasDerivAt (fun t => Q (t,y)) (J x y) x := by
  have h := dS x y
  have hd := (dD (spos x y hy)).comp x h
  have hl := (dL (spos x y hy)).comp x h
  convert (hasDerivAt_id x).mul (hl.sub (hd.const_mul (2*y^2))) using 1 <;> try rfl
  · funext t
    simp only [Q, P, symmS, Function.comp_apply, Pi.mul_apply, Pi.sub_apply, id_eq]
  · simp only [J, S, Function.comp_apply, Pi.sub_apply, id_eq]
    ring

theorem sqrtN (z : Plane) : (Real.sqrt (N z))^2 = N z :=
  Real.sq_sqrt (by unfold N; positivity)

theorem dA (x y : ℝ) : HasDerivAt (fun t => component P Q (t,y)) (A (x,y)) x := by
  by_cases hy : y = 0
  · subst y
    simpa [component, A, P, H] using hasDerivAt_const x (0 : ℝ)
  have hp := dP x y hy
  have hq := dQ x y hy
  have hn : 0 < N (x,y) := by unfold N; positivity
  have hr : 0 < Real.sqrt (N (x,y)) := Real.sqrt_pos.2 hn
  have hd := (((hp.pow 2).const_add 1).add (hq.pow 2)).sqrt hn.ne'
  convert hp.div hd hr.ne' using 1 <;> try rfl
  let v := Real.sqrt (N (x,y))
  let p := P (x,y)
  let q := Q (x,y)
  let h := H x y
  let j := J x y
  change ((1+q^2)*h-p*q*j)/v^3 = (h*v-p*((2*p^1*h+2*q^1*j)/(2*v)))/v^2
  have hh : 1+q^2 = v^2-p^2 := by
    change 1+q^2 = (Real.sqrt (N (x,y)))^2-p^2
    rw [sqrtN]
    change 1+q^2 = 1+p^2+q^2-p^2
    ring
  rw [hh]
  field_simp [show v ≠ 0 from hr.ne'] <;> ring

theorem weak (y : ℝ) : WeakLine (fun t => component P Q (t,y)) (fun t => A (t,y)) := by
  have h : Continuous (fun t => A (t,y)) := by
    by_cases hy : y = 0
    · subst y
      simpa [A, H, P] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    have hs (x : ℝ) : 0 < S x y := spos x y hy
    have hn (x : ℝ) : 0 < N (x,y) := by unfold N; positivity
    have hP : Continuous (fun t => P (t,y)) := continuous_iff_continuousAt.2 fun x => (dP x y hy).continuousAt
    have hQ : Continuous (fun t => Q (t,y)) := continuous_iff_continuousAt.2 fun x => (dQ x y hy).continuousAt
    have hL : Continuous (fun t => L (S t y)) := continuous_iff_continuousAt.2 fun x =>
      (dL (hs x)).continuousAt.comp' (f := fun t => S t y) (dS x y).continuousAt
    have hD : Continuous (fun t => D (S t y)) := continuous_iff_continuousAt.2 fun x =>
      (dD (hs x)).continuousAt.comp' (f := fun t => S t y) (dS x y).continuousAt
    have hE : Continuous (fun t => E (S t y)) := by
      unfold E
      exact (by unfold S; fun_prop : Continuous fun t => 1+2*S t y).div
        (by unfold S; fun_prop) (fun x => by have := hs x; positivity)
    have hN : Continuous (fun t => N (t,y)) := by unfold N; fun_prop
    have hH : Continuous (fun t => H t y) := by unfold H; fun_prop
    have hJ : Continuous (fun t => J t y) := by unfold J S at *; fun_prop
    unfold A
    exact (by fun_prop : Continuous fun t =>
      (1+Q (t,y)^2)*H t y-P (t,y)*Q (t,y)*J t y).div
      (hN.sqrt.pow 3) (fun x => pow_ne_zero _ (Real.sqrt_pos.2 (hn x)).ne')
  refine ⟨h, fun x => dA x y, fun a b φ φ' hφ' dφ => ?_⟩
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (continuous_iff_continuousAt.2 (fun x => (dA x y).continuousAt)).continuousOn
    (continuous_iff_continuousAt.2 (fun x => (dφ x).continuousAt)).continuousOn
    (fun x _ => dA x y) (fun x _ => dφ x) (h.intervalIntegrable _ _) (hφ'.intervalIntegrable _ _)

theorem lpos {s : ℝ} (hs : 0 < s) : 0 ≤ L s :=
  Real.log_nonneg (le_add_of_nonneg_right (by positivity : 0 ≤ 1/s))

theorem dlBounds {s : ℝ} (hs : 0 < s) :
    0 ≤ D s ∧ 0 ≤ E s ∧ s*D s ≤ 1 ∧ s^2*E s ≤ 1 := by
  unfold D E
  have ha : 0 < s*(1+s) := by positivity
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_one ha]; nlinarith
  · rw [← mul_div_assoc, div_le_one (sq_pos_of_pos ha)]
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg s)]

theorem logBound {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (k : ℕ) :
    s * L s ^ k ≤ 2 * k.factorial := by
  have h := Real.pow_div_factorial_le_exp (L s) (lpos hs) k
  have he : Real.exp (L s) = 1+1/s := Real.exp_log (by positivity)
  rw [he] at h
  have hh := (div_le_iff₀ (show 0 < (k.factorial : ℝ) by positivity)).1 h
  calc
    _ ≤ s * ((1+1/s) * k.factorial) := mul_le_mul_of_nonneg_left hh hs.le
    _ = (s+1)*k.factorial := by field_simp [hs.ne']
    _ ≤ _ := by gcongr; linarith

theorem pBound {x y : ℝ} (hs : 0 < S x y) :
    |P (x,y)| ≤ |y| *(L (S x y)+2) := by
  obtain ⟨hd, _, hd', _⟩ := dlBounds hs
  have hx : x^2 ≤ S x y := by unfold S; nlinarith
  have hh := mul_le_mul_of_nonneg_right hx hd
  rw [P, abs_mul]
  gcongr
  rw [abs_le]
  constructor <;> nlinarith [lpos hs, mul_nonneg (sq_nonneg x) hd]

theorem boundA (x y : ℝ) : |A (x,y)| ≤ 70 := by
  by_cases hy : y = 0
  · subst y; simp [A, P, H]
  let s := S x y
  have hs : 0 < s := spos x y hy
  have hl := lpos hs
  obtain ⟨hd, he, hd', he'⟩ := dlBounds hs
  have hx : x^2 ≤ s := by dsimp [s, S]; nlinarith
  have hab : |x*y| ≤ s/2 := by
    dsimp [s, S]; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x+y), sq_nonneg (x-y)]
  have hab' : x^2*y^2 ≤ s^2/4 := by
    have h := pow_le_pow_left₀ (abs_nonneg (x*y)) hab 2
    rw [sq_abs] at h
    nlinarith
  have hH : |H x y| ≤ 5 := by
    have h1 := mul_le_mul_of_nonneg_right hab hd
    have h3 : |x*y| *x^2*E s ≤ 1/2 := by
      calc
        _ ≤ (s/2*s)*E s := by gcongr
        _ = s^2*E s/2 := by ring
        _ ≤ _ := by linarith
    change |x*y*(-6*D s+4*x^2*E s)| ≤ 5
    have hh : |-6*D s+4*x^2*E s| ≤ 6*D s+4*x^2*E s := by
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg (sq_nonneg x) he]
    rw [abs_mul]
    calc
      _ ≤ |x*y| * (6*D s+4*x^2*E s) := mul_le_mul_of_nonneg_left hh (abs_nonneg _)
      _ ≤ 5 := by nlinarith
  have hJ : |J x y| ≤ L s+3 := by
    have h1 := mul_le_mul_of_nonneg_right hab' he
    change |L s-2*s*D s+4*x^2*y^2*E s| ≤ _
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hs.le hd,
      mul_nonneg (mul_nonneg (sq_nonneg x) (sq_nonneg y)) he]
  let p := P (x,y)
  let q := Q (x,y)
  let v := Real.sqrt (N (x,y))
  have hv : 0 < v := Real.sqrt_pos.2 (by unfold N; positivity)
  have hv2 : v^2 = 1+p^2+q^2 := sqrtN _
  have hv1 : 1 ≤ v := by nlinarith [sq_nonneg p, sq_nonneg q]
  have hv3 : v^2 ≤ v^3 := by nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.2 hv1)]
  have hpq : |p*q| ≤ v^2 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (p+q), sq_nonneg (p-q)]
  have hmain : |(1+q^2)*H x y| ≤ 5*v^3 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1+q^2)]
    calc
      _ ≤ (1+q^2)*5 := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg p]
  have hmix : |p*q*J x y| ≤ 65*v^3 := by
    rw [abs_mul]
    by_cases hsmall : s ≤ 1
    · have hp := pBound hs
      have hq : |q| ≤ |x| *(L s+2) := by
        simpa [q, Q, symmS] using (pBound (x := y) (y := x) (by rwa [symmS]))
      have h1 := logBound hs hsmall 1
      have h2 := logBound hs hsmall 2
      have h3 := logBound hs hsmall 3
      norm_num [Nat.factorial] at h1 h2 h3
      calc
        _ ≤ (|y| *(L s+2))*(|x| *(L s+2))*(L s+3) := by rw [abs_mul]; gcongr
        _ = |x*y| *(L s+2)^2*(L s+3) := by rw [abs_mul]; ring
        _ ≤ (s/2)*(L s+2)^2*(L s+3) := by gcongr
        _ ≤ 65 := by nlinarith
        _ ≤ _ := by nlinarith
    · have hL : L s ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show 0 < 1+1/s by positivity)
        have hi : 1/s ≤ 1 := (div_le_one hs).2 (le_of_not_ge hsmall)
        unfold L
        linarith
      calc
        _ ≤ v^2*(L s+3) := by gcongr
        _ ≤ v^2*4 := by gcongr; linarith
        _ ≤ _ := by nlinarith
  change |((1+q^2)*H x y-p*q*J x y)/v^3| ≤ 70
  rw [abs_div, abs_of_pos (pow_pos hv _), div_le_iff₀ (pow_pos hv _)]
  have htri := abs_add_le ((1+q^2)*H x y) (-(p*q*J x y))
  rw [← sub_eq_add_neg, abs_neg] at htri
  linarith

end
end OMA.P_mo_394033

namespace OMA.P_mo_394033

theorem contParts : Continuous (fun z : Plane => z.2*L (S z.1 z.2)) ∧
    Continuous (fun z : Plane => z.2*(2*z.1^2*D (S z.1 z.2))) := by
  have hc : Continuous (fun z : Plane => S z.1 z.2) := by unfold S; fun_prop
  have aux (z : Plane) (hz : z ≠ 0) : 0 < S z.1 z.2 := by
    by_contra! hn
    apply hz
    apply Prod.ext
    · change z.1 = 0
      by_contra h
      unfold S at hn
      linarith [sq_pos_of_ne_zero h, sq_nonneg z.2]
    · change z.2 = 0
      by_contra h
      unfold S at hn
      linarith [sq_pos_of_ne_zero h, sq_nonneg z.1]
  have hL (z : Plane) (hz : z ≠ 0) :
      ContinuousAt (fun z : Plane => L (S z.1 z.2)) z :=
    (dL (aux z hz)).continuousAt.comp' (f := fun z : Plane => S z.1 z.2) hc.continuousAt
  have hD (z : Plane) (hz : z ≠ 0) :
      ContinuousAt (fun z : Plane => D (S z.1 z.2)) z :=
    (dD (aux z hz)).continuousAt.comp' (f := fun z : Plane => S z.1 z.2) hc.continuousAt
  constructor <;> apply continuous_iff_continuousAt.2 <;> intro z <;> by_cases hz : z = 0
  · subst z
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1/2) (ε^4/96), lt_min (by norm_num) (by positivity), ?_⟩
    intro z hz
    by_cases hn : z = 0
    · subst z; simpa using hε
    have hs := aux z hn
    rw [dist_zero_right, lt_min_iff] at hz
    have hx : |z.1| ≤ ‖z‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
    have hy : |z.2| ≤ ‖z‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
    have hx' : z.1^2 ≤ ‖z‖^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hy' : z.2^2 ≤ ‖z‖^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
    have hs' : S z.1 z.2 ≤ 2*‖z‖ := by unfold S; nlinarith [norm_nonneg z]
    have h4 := logBound hs (show S z.1 z.2 ≤ 1 by linarith [hz.1]) 4
    norm_num [Nat.factorial] at h4
    simp only [Prod.snd_zero, zero_mul, Real.dist_eq, sub_zero, abs_mul,
      abs_of_nonneg (lpos hs)]
    by_contra! hn'
    have hpow := pow_le_pow_left₀ hε.le hn' 4
    have hyy : z.2^2 ≤ S z.1 z.2 := by unfold S; nlinarith
    have hyy' := mul_le_mul hyy hy' (sq_nonneg z.2) (by positivity : 0 ≤ S z.1 z.2)
    have hh := mul_le_mul_of_nonneg_right hyy' (show 0 ≤ L (S z.1 z.2)^4 by positivity)
    have hh' := mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖z‖)
    rw [mul_pow] at hpow
    have hp : |z.2|^4 = z.2^2*z.2^2 := by rw [show (4:ℕ) = 2*2 by decide, pow_mul, sq_abs, pow_two]
    rw [hp] at hpow
    have hnrm : ‖z‖^2 ≤ ‖z‖ := by
      nlinarith [mul_nonneg (norm_nonneg z) (show 0 ≤ 1-‖z‖ by linarith [hz.1])]
    nlinarith [hz.2]
  · exact continuous_snd.continuousAt.mul (hL z hz)
  · subst z
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε/2, by positivity, ?_⟩
    intro z hz
    by_cases hn : z = 0
    · subst z; simpa using hε
    rw [dist_zero_right] at hz
    have hs := aux z hn
    obtain ⟨hd, _, hd', _⟩ := dlBounds hs
    have hx : z.1^2 ≤ S z.1 z.2 := by unfold S; nlinarith
    have hh := mul_le_mul_of_nonneg_right hx hd
    have hy : |z.2| ≤ ‖z‖ := by simp [Prod.norm_def, Real.norm_eq_abs]
    simp only [Prod.snd_zero, zero_mul, Real.dist_eq, sub_zero, abs_mul,
      abs_of_nonneg (show 0 ≤ (2:ℝ) by norm_num), abs_of_nonneg (sq_nonneg z.1), abs_of_nonneg hd, abs_pow, sq_abs]
    calc
      _ ≤ |z.2| *2 := by
        have he : 2*z.1^2*D (S z.1 z.2) ≤ 2 := by linarith
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left he (abs_nonneg z.2)
      _ < _ := by linarith
  · exact continuous_snd.continuousAt.mul
      (((continuousAt_const.mul (continuous_fst.continuousAt.pow 2))).mul (hD z hz))

theorem tooSteep (r C : ℝ) (hr : 0 < r) :
    ∃ z : Plane, 0 < ‖z‖ ∧ ‖z‖ < r ∧ C*‖z‖ < |P z-P 0| := by
  let t := min (r/2) (1/(2*(1+Real.exp C)))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htr : t < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht' := (le_div_iff₀ (show 0 < 2*(1+Real.exp C) by positivity)).1
    (min_le_right (r/2) (1/(2*(1+Real.exp C))))
  have he := Real.exp_pos C
  have ht1 : t < 1 := by nlinarith [mul_pos ht he]
  have hte : t^2*Real.exp C < 1 := by
    nlinarith [mul_pos (mul_pos ht he) (sub_pos.2 ht1)]
  have hl : C < L (t^2) := by
    unfold L
    apply (Real.lt_log_iff_exp_lt (by positivity)).2
    have hh := (lt_div_iff₀ (sq_pos_of_pos ht)).2 (by simpa [mul_comm] using hte :
      Real.exp C * t^2 < 1)
    linarith
  refine ⟨(0,t), ?_⟩
  have hnorm : ‖((0:ℝ),t)‖ = t := by simp [Prod.norm_def, Real.norm_eq_abs, abs_of_pos ht, ht.le]
  rw [hnorm]
  simp [P, S, abs_mul, abs_of_pos ht, abs_of_nonneg (lpos (sq_pos_of_pos ht))]
  exact ⟨ht, htr, by nlinarith [mul_pos ht (sub_pos.2 hl)]⟩

def shift (u : Plane → ℝ) (hu : Continuous u) : (Plane × ℝ) ≃ₜ (Plane × ℝ) where
  toFun z := (z.1,z.2-u z.1)
  invFun z := (z.1,z.2+u z.1)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem epi (u : Plane → ℝ) (hu : Continuous u) :
    IsOpen (epigraph u) ∧ IsConnected (epigraph u) ∧
      frontier (epigraph u) = {z : Plane × ℝ | u z.1 = z.2} := by
  let e := shift u hu
  have he : epigraph u = e ⁻¹' (univ ×ˢ Ioi (0:ℝ)) := by
    ext z
    simp [e, shift, epigraph, sub_pos]
  rw [he, ← e.preimage_frontier, frontier_univ_prod_eq]
  refine ⟨(isOpen_univ.prod isOpen_Ioi).preimage e.continuous,
    ?_, ?_⟩
  · rw [← e.image_symm]
    exact (isConnected_univ.prod isConnected_Ioi).image _ e.symm.continuous.continuousOn
  · ext z
    simp [e, shift, frontier_Ioi, sub_eq_zero, eq_comm]

end OMA.P_mo_394033

open OMA.P_mo_394033

theorem OMA.solution : type_of% @OMA.S_mo_394033.main := by
  have hu : Continuous U := by
    unfold U
    convert continuous_fst.mul contParts.1 using 1
    ext z
    simp only [Pi.mul_apply, Pi.sub_apply]
    ring
  have hp : Continuous P := by
    unfold P
    convert contParts.1.sub contParts.2 using 1
    ext z
    simp only [Pi.mul_apply, Pi.sub_apply]
    ring
  have hq : Continuous Q := hp.comp (continuous_snd.prodMk continuous_fst)
  obtain ⟨ho, hc, hf⟩ := epi U hu
  refine ⟨U,P,Q,A,fun z => A (z.2,z.1),ho,hc,hf,hu,hp,hq,?_,tooSteep,weak,?_,?_⟩
  · intro x y
    refine ⟨dU x y, ?_⟩
    convert dU y x using 1
    · ext t
      simp [U, symmS, mul_comm]
    · rfl
  · intro x
    simpa [component, Q] using weak x
  · rintro ⟨x,y⟩
    refine ⟨boundA x y,boundA y x,?_⟩
    rw [abs_div, abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
    linarith [boundA x y, boundA y x, abs_add_le (A (x,y)) (A (y,x))]
