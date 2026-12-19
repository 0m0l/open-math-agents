import OMAStatements.S_mo_369607
import Mathlib

namespace OMA.Aux369607
open Filter OMA.S_mo_369607
open scoped Topology ComplexConjugate
def j (n : ℕ) : ℕ := 2*n+1
def J (k : ℤ) : ℤ := 2*k+1
noncomputable def xval (s : ℝ) (k : ℤ) : ℝ := s ^ J k
noncomputable def d (s : ℝ) (k : ℤ) : ℝ := xval s k / (1 - xval s k ^ 4)
noncomputable def acoef (s : ℝ) (k : ℤ) : ℝ := xval s k ^ 2 / (1 - xval s k ^ 4)

lemma jpos (n : ℕ) : 0 < j n := by unfold j; omega
lemma Jnat (n : ℕ) : J (n:ℤ) = (j n : ℤ) := by simp [J,j]
lemma Jneg (n : ℕ) : J (-((n:ℤ)+1)) = -(j n : ℤ) := by simp [J,j]; ring
lemma xnat (s : ℝ) (n : ℕ) : xval s n = s ^ j n := by simp [xval,Jnat]
lemma xneg (s : ℝ) (n : ℕ) : xval s (-((n:ℤ)+1)) = (s ^ j n)⁻¹ := by rw [xval,Jneg,zpow_neg,zpow_natCast]
lemma four_ne {s : ℝ} (hs : 0 < s) (hs' : s < 1) {m : ℤ} (hm : m ≠ 0) :
    1 - (s^m)^4 ≠ 0 := by
  intro h
  have h1 : s^(m*4) = 1 := by rw [zpow_mul]; simpa using (sub_eq_zero.mp h).symm
  have := (zpow_eq_one_iff_right₀ hs.le hs'.ne).mp h1
  omega

lemma dn {s : ℝ} (hs : 0 < s) (hs' : s < 1) (n : ℕ) :
    d s (-((n:ℤ)+1)) = -(s^(j n))^3 / (1-(s^j n)^4) := by
  have h : 0 < s^j n := by positivity
  have h' := pow_lt_one₀ hs.le hs' (jpos n).ne'
  simp only [d,xneg]
  field_simp <;> ring_nf <;> rw [← inv_neg] <;> congr 1 <;> ring

lemma an {s : ℝ} (hs : 0 < s) (hs' : s < 1) (n : ℕ) :
    acoef s (-((n:ℤ)+1)) = -acoef s (n:ℤ) := by
  have h : 0 < s^j n := by positivity
  simp only [acoef,xneg,xnat]
  field_simp <;> ring_nf <;> rw [← inv_neg] <;> congr 1 <;> ring

lemma sum_pow (s : ℝ) (hs : 0 < s) (hs' : s < 1) : Summable (fun n : ℕ => s^j n) :=
  (summable_geometric_of_lt_one hs.le hs').comp_injective (show Function.Injective j by intro a b h; unfold j at h; omega)

lemma base_sum {s : ℝ} (hs : 0 < s) (hs' : s < 1) (r : ℕ) (hr : 0 < r) :
    Summable (fun n : ℕ => (s^j n)^r / (1-(s^j n)^4)) := by
  apply Summable.of_nonneg_of_le _ _ ((sum_pow s hs hs').div_const (1-s))
  · intro n
    have hh := pow_lt_one₀ (pow_nonneg hs.le (j n)) (pow_lt_one₀ hs.le hs' (jpos n).ne') (by decide : 4 ≠ 0)
    positivity
  · intro n
    have hx : s^j n ≤ s := by simpa using pow_le_pow_of_le_one hs.le hs'.le (show 1 ≤ j n from jpos n)
    have hy : 0 ≤ s^j n := pow_nonneg hs.le _
    have hx' := hx.trans hs'.le
    have hb (i : ℕ) (hi : 0 < i) : (s^j n)^i ≤ s^j n := by
      simpa using pow_le_pow_of_le_one hy hx' (show 1 ≤ i from hi)
    exact div_le_div₀ hy (hb r hr) (sub_pos.mpr hs') (sub_le_sub_left ((hb 4 (by decide)).trans hx) _)

lemma ds {s : ℝ} (hs : 0 < s) (hs' : s < 1) : Summable (d s) := by
  apply Summable.of_nat_of_neg_add_one
  · simpa only [d,xnat,pow_one] using base_sum hs hs' 1 (by decide)
  · simpa only [dn hs hs',neg_div] using (base_sum hs hs' 3 (by decide)).neg

lemma acs {s : ℝ} (hs : 0 < s) (hs' : s < 1) : HasSum (acoef s) 0 := by
  have h : Summable (fun n : ℕ => acoef s (n:ℤ)) := by
    simpa only [acoef,xnat] using base_sum hs hs' 2 (by decide)
  let v : ℝ := ∑' n : ℕ, acoef s n
  have hp : HasSum (fun n : ℕ => acoef s (n:ℤ)) v := h.hasSum
  have hn : HasSum (fun n : ℕ => acoef s (-((n:ℤ)+1))) (-v) := by
    simpa only [an hs hs'] using hp.neg
  have ht : HasSum (acoef s) (v + -v) := hp.of_nat_of_neg_add_one hn
  simpa using ht

lemma corr {s : ℝ} (hs : 0 < s) (hs' : s < 1) (h : ℤ) (hh : h ≠ 0) :
    HasSum (fun k : ℤ => d s (k+h)*d s k) 0 := by
  let b := s^(2*h)
  have hb : 1-b^4 ≠ 0 := four_ne hs hs' (by omega : 2*h ≠ 0)
  have ham := acs hs hs'
  have has : HasSum (fun k => acoef s (k+h)) 0 :=
    (Equiv.addRight h).hasSum_iff.mpr ham
  have comb := (ham.mul_left (b/(1-b^4))).sub (has.mul_left (b^3/(1-b^4)))
  simp only [mul_zero, sub_zero] at comb
  apply comb.congr_fun
  intro k
  have he : xval s (k+h) = xval s k * b := by
    simp only [xval, J, b, ← zpow_add₀ hs.ne']
    congr 1 <;> ring
  have h1 : 1 - xval s k ^4 ≠ 0 := four_ne hs hs' (by unfold J; omega)
  have h2 : 1 - (xval s k*b)^4 ≠ 0 := he ▸ (show 1-xval s (k+h)^4 ≠ 0 from four_ne hs hs' (by unfold J; omega))
  simp only [acoef,d,he,mul_pow] at ⊢
  rw [mul_pow] at h2
  field_simp [h1,h2,hb] <;> ring

lemma odd_geom {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    HasSum (fun n => x^j n) (x/(1-x^2)) := by
  have ht : x^2 < 1 := pow_lt_one₀ hx.le hx' (by decide)
  convert! (hasSum_geometric_of_lt_one (sq_nonneg x) ht).mul_left x using 1
  · ext n
    rw [j,pow_add,pow_mul,pow_one]; ring

lemma weighted_geom {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    HasSum (fun n => (j n : ℝ) * x^j n) ((x+x^3)/(1-x^2)^2) := by
  have ht : x^2 < 1 := pow_lt_one₀ hx.le hx' (by decide)
  have hr : ‖x^2‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg x)]
  have H := ((hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left (2*x)).add (odd_geom hx hx')
  convert! H using 1
  · ext n
    simp only [j,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,pow_add,pow_mul,pow_one]
    ring
  · field_simp <;> ring

noncomputable def energy (s : ℝ) : ℝ := ∑' k : ℤ, d s k ^ 2

lemma d2s {s : ℝ} (hs : 0 < s) (hs' : s < 1) : Summable (fun k => d s k ^ 2) := by
  have T := summable_mul_of_summable_norm (ds hs hs').norm (ds hs hs').norm
  simpa only [Function.comp_def, ← sq] using T.comp_injective (i := fun k : ℤ => (k,k))
    (fun k l h => congrArg Prod.fst h)

lemma energy_pos {s : ℝ} (hs : 0 < s) (hs' : s < 1) : 0 < energy s := by
  apply (d2s hs hs').tsum_pos (fun k => sq_nonneg _) 0
  have hh : s^4 < 1 := pow_lt_one₀ hs.le hs' (by decide)
  simp [d,xval,J]
  positivity

set_option maxHeartbeats 1200000 in
lemma energy_eq {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    energy s = ∑' n : ℕ, (j n : ℝ) * acoef s n := by
  let t (n : ℕ) := s ^ j n
  have ht (n) : 0 < t n := pow_pos hs _
  have ht' (n) : t n < 1 := pow_lt_one₀ hs.le hs' (jpos n).ne'
  let grid (k n : ℕ) := (j n : ℝ)*(t k ^ 2)^j n
  have row (k : ℕ) : HasSum (grid k) (d s k ^ 2 + d s (-((k:ℤ)+1)) ^ 2) := by
    have h := weighted_geom (sq_pos_of_pos (ht k)) (pow_lt_one₀ (ht k).le (ht' k) (by decide : 2 ≠ 0))
    convert! h using 1
    rw [dn hs hs']
    simp only [d,xnat,t]
    have hp : 1 - (s ^ j k)^4 ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ (ht k).le (ht' k) (by decide : 4 ≠ 0)).ne'
    generalize s^j k = u at hp ⊢
    rw [show (u^2)^2 = u^4 by ring]
    field_simp <;> ring
  have col (n : ℕ) : HasSum (fun k => grid k n) ((j n : ℝ)*acoef s n) := by
    have h := (odd_geom (sq_pos_of_pos (ht n)) (pow_lt_one₀ (ht n).le (ht' n) (by decide : 2 ≠ 0))).mul_left (j n : ℝ)
    convert! h using 1
    · ext k
      simp only [grid,t,←pow_mul]
      congr 2 <;> ring
    · simp only [acoef,xnat,t,←pow_mul]
      ring_nf
  have h1 : Summable (fun n : ℕ => d s (n:ℤ)^2) := (d2s hs hs').comp_injective Nat.cast_injective
  have h2 : Summable (fun n : ℕ => d s (-((n:ℤ)+1))^2) := (d2s hs hs').comp_injective (i := fun n : ℕ => -((n:ℤ)+1)) (by intro a b h; dsimp at h; omega)
  have H : Summable (Function.uncurry grid) := (summable_prod_of_nonneg (fun i => by
    change 0 ≤ (j i.2:ℝ) * (t i.1^2)^j i.2
    positivity)).mpr ⟨fun k => (row k).summable, by
      exact (h1.add h2).congr (fun k => (row k).tsum_eq.symm)⟩
  calc
    energy s = ∑' k : ℕ, (d s (k:ℤ)^2 + d s (-((k:ℤ)+1))^2) := by
      exact (tsum_of_nat_of_neg_add_one (f := fun k : ℤ => d s k ^ 2) h1 h2).trans (h1.tsum_add h2).symm
    _ = ∑' k, ∑' n, grid k n := tsum_congr (fun k => (row k).tsum_eq.symm)
    _ = ∑' n, ∑' k, grid k n := H.tsum_comm.symm
    _ = _ := tsum_congr (fun n => (col n).tsum_eq)

noncomputable def term (s : ℝ) (v : ℂ) (k : ℤ) : ℂ := (d s k : ℂ)*v^J k
noncomputable def fourier (s : ℝ) (v : ℂ) : ℂ := ∑' k, term s v k

lemma term_sum {s : ℝ} (hs : 0 < s) (hs' : s < 1) {v : ℂ} (hv : ‖v‖ = 1) :
    Summable (fun k => ‖term s v k‖) := by
  simpa only [term,norm_mul,norm_zpow,hv,one_zpow,mul_one,Complex.norm_real] using (ds hs hs').norm

def diffs : ℤ × ℤ ≃ ℤ × ℤ where
  toFun := fun p => (p.2+p.1,p.2)
  invFun := fun p => (p.1-p.2,p.2)
  left_inv := by intro p; ext <;> simp <;> omega
  right_inv := by intro p; ext <;> simp <;> omega

set_option maxHeartbeats 1200000 in
lemma boundary_energy {s : ℝ} (hs : 0 < s) (hs' : s < 1) {v : ℂ} (hv : ‖v‖ = 1) :
    ‖fourier s v‖^2 = energy s := by
  let F := term s v
  have hf := term_sum hs hs' hv
  have hg : Summable (fun k => ‖conj (F k)‖) := by simpa only [Complex.norm_conj] using hf
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hvc : conj v = v⁻¹ := by
    apply mul_left_cancel₀ hv0
    rw [mul_inv_cancel₀ hv0, Complex.mul_conj',hv]
    norm_num
  let H (p : ℤ × ℤ) := F p.1 * conj (F p.2)
  have hsum : Summable H := summable_mul_of_summable_norm (f := F) (g := fun k => conj (F k)) hf hg
  have hprod (h k : ℤ) :
      H (diffs (h,k)) = ((d s (k+h)*d s k : ℝ):ℂ)*v^(2*h) := by
    change ((d s (k+h):ℂ)*v^J (k+h))*conj ((d s k:ℂ)*v^J k) = _
    rw [map_mul,map_zpow₀,Complex.conj_ofReal,hvc,←zpow_neg_one,←zpow_mul,
      show (-1:ℤ)*J k = -J k by ring]
    push_cast
    calc
      _ = ((d s (k+h):ℂ)*d s k)*(v^(J (k+h))*v^(-J k)) := by ring
      _ = _ := by rw [←zpow_add₀ hv0]; congr 2; unfold J; ring
  have hrows (h : ℤ) : (∑' k, H (diffs (h,k))) = if h=0 then (energy s:ℂ) else 0 := by
    by_cases hh : h=0
    · subst h
      simpa only [hprod,add_zero,mul_zero,zpow_zero,mul_one,if_pos rfl,ite_true,←sq,energy] using
        (Complex.hasSum_ofReal.mpr (d2s hs hs').hasSum).tsum_eq
    · have hz := (Complex.hasSum_ofReal.mpr (corr hs hs' h hh)).mul_right (v^(2*h))
      simpa only [hprod,if_neg hh,Complex.ofReal_zero,zero_mul] using hz.tsum_eq
  apply Complex.ofReal_injective
  calc
    ((‖fourier s v‖^2:ℝ):ℂ) = fourier s v * conj (fourier s v) := by rw [Complex.mul_conj']; push_cast; rfl
    _ = ∑' p, H p := by rw [fourier,Complex.conj_tsum]; exact tsum_mul_tsum_of_summable_norm (f := F) (g := fun k => conj (F k)) hf hg
    _ = ∑' p, H (diffs p) := (diffs.tsum_eq H).symm
    _ = ∑' h : ℤ, ∑' k : ℤ, H (diffs (h,k)) := (diffs.summable_iff.mpr hsum).tsum_prod
    _ = _ := by rw [tsum_eq_single 0 (fun h hh => by rw [hrows,if_neg hh])]; simp [hrows]

noncomputable def jouk (w : ℂ) : ℂ := (w+w⁻¹)/2
noncomputable def T (m : ℕ) (z : ℂ) : ℂ := (Polynomial.Chebyshev.T ℂ (m:ℤ)).eval z

lemma T_jouk {w : ℂ} (hw : w ≠ 0) (m : ℕ) :
    T m (jouk w) = (w^m + (w^m)⁻¹)/2 := by
  induction m using Nat.twoStepInduction with
  | zero => simp [T]
  | one => simp [T,jouk]
  | more n ih ih' =>
    have ha : T (n+2) (jouk w) = 2*jouk w*T (n+1) (jouk w) - T n (jouk w) := by
      simp [T,Polynomial.Chebyshev.T_add_two]
    rw [ha,ih,ih']
    simp only [jouk,pow_add,pow_one]
    field_simp <;> ring

lemma coef_eq {s : ℝ} (hs : 0 < s) (hs' : s < 1) (n : ℕ) :
    c s⁻¹ n = acoef s n := by
  rw [c,acoef,xnat,show 4*n+2=2*j n by unfold j; omega]
  rw [show (-(4*(n:ℤ)+2)) = -((2*j n:ℕ):ℤ) by simp [j];ring]
  simp only [zpow_neg,zpow_natCast,inv_pow,inv_inv]
  rw [mul_comm 2 (j n),pow_mul]
  generalize h : s^j n = x
  have hx : 0 < x := h ▸ pow_pos hs _
  have hx' : x < 1 := h ▸ pow_lt_one₀ hs.le hs' (jpos n).ne'
  have hz : 1-x^4 ≠ 0 := sub_ne_zero.mpr (pow_lt_one₀ hx.le hx' (by decide : 4 ≠ 0)).ne'
  have he : (x^2)⁻¹ - x^2 = (1-x^4)/x^2 := by field_simp <;> ring
  rw [he]
  field_simp <;> ring

lemma sign_sq (n : ℕ) : ((-1:ℂ)^n)^2 = 1 := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
lemma ipow (n : ℕ) : Complex.I ^ j n = (-1:ℂ)^n * Complex.I := by
  simp only [j,pow_add,pow_one,pow_mul,Complex.I_sq]

noncomputable def kter (r : ℝ) (m : ℕ) (z : ℂ) : ℂ := ((-1:ℂ)^m*(c r m:ℂ))*T (j m) z

lemma series_kter (r : ℝ) (z : ℂ) : series r z = ∑' m, kter r m z := by
  apply tsum_congr
  intro n
  simp [kter,T,j]

lemma field_pair (x a v : ℂ) (hx : x ≠ 0) (ha : a^2 = 1) (hv : v ≠ 0) :
    2*(a*(x^2/(1-x^4))*((x⁻¹*(a*Complex.I)*v+(x⁻¹*(a*Complex.I)*v)⁻¹)/2)) =
    Complex.I*((x/(1-x^4))*v + (-x^3/(1-x^4))*v⁻¹) := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  by_cases hz : 1-x^4 = 0
  · simp [hz]
  · field_simp [Complex.I_ne_zero] <;> ring_nf <;> simp only [ha,Complex.I_sq] <;> ring

lemma dp (s : ℝ) (n : ℕ) : d s (n:ℤ) = s^j n / (1-(s^j n)^4) := by rw [d,xnat]

lemma kter_pair {s : ℝ} (hs : 0 < s) (hs' : s < 1) {v : ℂ} (hv : v ≠ 0) (n : ℕ) :
    2 * kter s⁻¹ n (jouk ((s:ℂ)⁻¹ * Complex.I * v)) =
      Complex.I*(term s v (n:ℤ) + term s v (-((n:ℤ)+1))) := by
  have hsc : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  simp only [kter,T_jouk (mul_ne_zero (mul_ne_zero (inv_ne_zero hsc) Complex.I_ne_zero) hv),
    mul_pow,inv_pow,ipow,term,Jnat,Jneg,zpow_natCast,zpow_neg,dn hs hs',dp,coef_eq hs hs',acoef,xnat]
  push_cast
  exact field_pair ((s:ℂ)^j n) ((-1:ℂ)^n) (v^j n) (pow_ne_zero _ hsc) (sign_sq _) (pow_ne_zero _ hv)

lemma series_boundary {s : ℝ} (hs : 0 < s) (hs' : s < 1) {v : ℂ} (hv : ‖v‖ = 1) :
    2 * series s⁻¹ (jouk ((s:ℂ)⁻¹*Complex.I*v)) = Complex.I*fourier s v := by
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have H := (term_sum hs hs' hv).of_norm
  have h1 : Summable (fun n : ℕ => term s v (n:ℤ)) := H.comp_injective Nat.cast_injective
  have h2 : Summable (fun n : ℕ => term s v (-((n:ℤ)+1))) :=
    H.comp_injective (i := fun n : ℕ => -((n:ℤ)+1)) (by intro a b h; dsimp at h; omega)
  rw [series_kter,fourier,tsum_of_nat_of_neg_add_one (f := term s v) h1 h2,←h1.tsum_add h2,
    ←tsum_mul_left,←tsum_mul_left]
  exact tsum_congr (kter_pair hs hs' hv0)

noncomputable def scale (a b : ℝ) : ℂ →ₗ[ℝ] ℂ where
  toFun z := ⟨z.re/a,z.im/b⟩
  map_add' z w := by apply Complex.ext <;> simp [add_div]
  map_smul' t z := by apply Complex.ext <;> simp <;> ring

lemma ell_pre (a b : ℝ) : Ellipse a b = (scale a b) ⁻¹' Metric.ball 0 1 := by
  ext z
  change ((z.re/a)^2 + (z.im/b)^2 < 1) ↔ _
  rw [Set.mem_preimage,mem_ball_zero_iff]
  have he : ‖scale a b z‖^2 = (z.re/a)^2 + (z.im/b)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; change (z.re/a)*(z.re/a)+(z.im/b)*(z.im/b)=_; ring
  rw [←he]
  exact sq_lt_one_iff₀ (norm_nonneg (scale a b z))

lemma ell_cont (a b : ℝ) : Continuous (scale a b) := (scale a b).continuous_of_finiteDimensional
lemma ell_open (a b : ℝ) : IsOpen (Ellipse a b) := by rw [ell_pre]; exact Metric.isOpen_ball.preimage (ell_cont a b)
lemma ell_conn (a b : ℝ) : IsPreconnected (Ellipse a b) := by
  rw [ell_pre]
  exact ((convex_ball (0:ℂ) 1).linear_preimage (scale a b)).isPreconnected

lemma ell_bdd {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Bornology.IsBounded (Ellipse a b) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨a+b,fun z hz => ?_⟩
  rw [ell_pre,Set.mem_preimage,mem_ball_zero_iff] at hz
  have hr := (Complex.abs_re_le_norm (scale a b z)).trans hz.le
  have hi := (Complex.abs_im_le_norm (scale a b z)).trans hz.le
  change |z.re/a| ≤ 1 at hr
  change |z.im/b| ≤ 1 at hi
  rw [abs_div,abs_of_pos ha,div_le_iff₀ ha,one_mul] at hr
  rw [abs_div,abs_of_pos hb,div_le_iff₀ hb,one_mul] at hi
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hr hi)

lemma ell_param {s a b : ℝ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hA : s⁻¹ + s = 2*a) (hB : s⁻¹ - s = 2*b) {z : ℂ} (hz : z ∈ frontier (Ellipse a b)) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ z = jouk ((s:ℂ)⁻¹ * Complex.I * v) := by
  let u := scale a b z
  have he : Ellipse a b = {w : ℂ | ‖scale a b w‖ < 1} := by
    rw [ell_pre]; ext; simp
  have hu : ‖u‖ = 1 := frontier_lt_subset_eq (ell_cont a b).norm continuous_const (he ▸ hz)
  have hc : u⁻¹ = conj u := by
    rw [Complex.inv_def,Complex.normSq_eq_norm_sq,hu]; simp
  refine ⟨(-Complex.I)*u,by simp [hu],?_⟩
  have hid : (s:ℂ)⁻¹ * Complex.I * (-Complex.I*u) = (s:ℂ)⁻¹ * u := by
    calc
      _ = -(((s:ℂ)⁻¹*u)*Complex.I^2) := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [hid,jouk,mul_inv_rev,inv_inv,hc,←Complex.ofReal_inv]
  have hre : a * u.re = z.re := by change a*(z.re/a)=_; field_simp
  have him : b * u.im = z.im := by change b*(z.im/b)=_; field_simp
  apply Complex.ext
  · simp only [Complex.div_ofNat_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,Complex.conj_im,mul_zero,zero_mul,sub_zero]
    nlinarith [congrArg (fun r : ℝ => r * u.re) hA]
  · simp only [Complex.div_ofNat_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.conj_re,Complex.conj_im,mul_zero,zero_mul,zero_add,add_zero]
    nlinarith [congrArg (fun r : ℝ => r * u.im) hB]

lemma ell_axes {s a b : ℝ} (hs : 0 < s) (hs' : s < 1) (h : a^2-b^2 = 1)
    (hb : 0 < b) (hA : s⁻¹ + s = 2*a) : s⁻¹ - s = 2*b := by
  have hi : 1 < s⁻¹ := (one_lt_inv₀ hs).mpr hs'
  have he := congrArg (fun r : ℝ => r^2) hA
  nlinarith [inv_mul_cancel₀ hs.ne',sq_nonneg (s⁻¹-s-2*b)]

lemma kter_diff (r : ℝ) (m : ℕ) : Differentiable ℂ (kter r m) := by
  unfold kter T
  fun_prop

lemma kter_bound {s a b : ℝ} (hs : 0 < s) (hs' : s < 1) (ha : 0 < a) (hb : 0 < b)
    (hA : s⁻¹+s=2*a) (hB : s⁻¹-s=2*b) (n : ℕ) {z : ℂ} (hz : z ∈ closure (Ellipse a b)) :
    ‖kter s⁻¹ n z‖ ≤ ‖d s (n:ℤ)‖ + ‖d s (-((n:ℤ)+1))‖ := by
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (ell_bdd ha hb) (kter_diff _ _).diffContOnCl _ hz
  intro w hw
  obtain ⟨v,hv,rfl⟩ := ell_param hs ha hb hA hB hw
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hl := congrArg norm (kter_pair hs hs' hv0 n)
  simp only [norm_mul,Complex.norm_two,Complex.norm_I,one_mul] at hl
  have hn (k : ℤ) : ‖term s v k‖ = ‖d s k‖ := by simp only [term,norm_mul,norm_zpow,hv,one_zpow,mul_one,Complex.norm_real]
  have hh := norm_add_le (term s v (n:ℤ)) (term s v (-((n:ℤ)+1)))
  rw [hn,hn] at hh
  linarith [norm_nonneg (kter s⁻¹ n (jouk ((s:ℂ)⁻¹ * Complex.I * v)))]

lemma series_reg {s a b : ℝ} (hs : 0 < s) (hs' : s < 1) (ha : 0 < a) (hb : 0 < b)
    (hA : s⁻¹+s=2*a) (hB : s⁻¹-s=2*b) : DiffContOnCl ℂ (series s⁻¹) (Ellipse a b) := by
  let M (n : ℕ) := ‖d s (n:ℤ)‖ + ‖d s (-((n:ℤ)+1))‖
  have H := (ds hs hs').norm
  have hM : Summable M := (H.comp_injective (i := fun n : ℕ => (n:ℤ)) Nat.cast_injective).add
    (H.comp_injective (i := fun n : ℕ => -((n:ℤ)+1)) (by intro a b h; dsimp at h; omega))
  rw [show series s⁻¹ = (fun z => ∑' m, kter s⁻¹ m z) from funext (series_kter _)]
  constructor
  · exact Complex.differentiableOn_tsum_of_summable_norm hM (fun n => (kter_diff _ n).differentiableOn)
      (ell_open a b) (fun n z hz => kter_bound hs hs' ha hb hA hB n (subset_closure hz))
  · exact continuousOn_tsum (fun n => (kter_diff _ n).continuous.continuousOn) hM
      (fun n z hz => kter_bound hs hs' ha hb hA hB n hz)

lemma series_zero (r : ℝ) : series r 0 = 0 := by
  rw [series_kter]
  have hh (n : ℕ) : kter r n 0 = 0 := by
    simp only [kter,T,Polynomial.Chebyshev.T_eval_zero_of_odd ℂ (show Odd (j n:ℤ) by
      exact ⟨(n:ℤ),by simp [j]⟩),mul_zero]
  simp only [hh,tsum_zero]

lemma solve_ellipse {s a b : ℝ} (hs : 0 < s) (hs' : s < 1) (ha : 0 < a) (hb : 0 < b)
    (hA : s⁻¹+s=2*a) (hB : s⁻¹-s=2*b) {z : ℂ} (hz : z ∈ Ellipse a b) : ‖h s⁻¹ z‖ < 1 := by
  let L := Real.sqrt (energy s)
  have hL : 0 < L := Real.sqrt_pos.mpr (energy_pos hs hs')
  have hL2 : L^2 = energy s := Real.sq_sqrt (energy_pos hs hs').le
  have reg := series_reg hs hs' ha hb hA hB
  have hbd (w : ℂ) (hw : w ∈ frontier (Ellipse a b)) : ‖series s⁻¹ w‖ ≤ L/2 := by
    obtain ⟨v,hv,rfl⟩ := ell_param hs ha hb hA hB hw
    have he := congrArg norm (series_boundary hs hs' hv)
    simp only [norm_mul,Complex.norm_two,Complex.norm_I,one_mul] at he
    nlinarith [boundary_energy hs hs' hv, congrArg (fun t : ℝ => t^2) he,
      norm_nonneg (series s⁻¹ (jouk ((s:ℂ)⁻¹*Complex.I*v)))]
  have hall (w : ℂ) (hw : w ∈ Ellipse a b) := Complex.norm_le_of_forall_mem_frontier_norm_le
    (ell_bdd ha hb) reg hbd (subset_closure hw)
  have hstrict : ‖series s⁻¹ z‖ < L/2 := by
    by_contra! hneg
    have hm : IsMaxOn (norm ∘ series s⁻¹) (Ellipse a b) z := fun w hw => (hall w hw).trans hneg
    have hz0 : (0:ℂ) ∈ Ellipse a b := by simp [Ellipse]
    have hzero := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (ell_conn a b) (ell_open a b)
      reg.differentiableOn hz hm hz0
    change series s⁻¹ 0 = series s⁻¹ z at hzero
    rw [series_zero] at hzero
    rw [←hzero,norm_zero] at hneg
    linarith
  have hp : hprime s⁻¹ = 2*L := by
    rw [hprime,show (∑' n : ℕ, (2*(n:ℝ)+1)*c s⁻¹ n) = energy s from by
      rw [energy_eq hs hs']; apply tsum_congr; intro n; simp [j,coef_eq hs hs']]
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
    norm_num [L]
  rw [h,hp,norm_mul,norm_div]
  simp only [Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,abs_of_pos (show 0 < 2*L by positivity)]
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
  linarith

end OMA.Aux369607

open OMA.Aux369607
theorem OMA.solution : type_of% @OMA.S_mo_369607.main := by
  intro a b ha hb hab r hr hsum z hz
  have hr0 : 0 < r := by linarith
  have hs := inv_pos.mpr hr0
  have hs' : r⁻¹ < 1 := (inv_lt_one₀ hr0).mpr hr
  have hA : (r⁻¹)⁻¹+r⁻¹=2*a := by simpa using hsum
  simpa only [inv_inv] using solve_ellipse hs hs' ha hb hA (ell_axes hs hs' hab hb hA) hz

