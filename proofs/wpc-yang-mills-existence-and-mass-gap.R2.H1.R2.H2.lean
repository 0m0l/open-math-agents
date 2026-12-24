import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R2
import Mathlib
-- Credit: @longvvy

/-!
Sample at r = 2⁻ⁿ. For each prescribed b > 0, finitely many differences
f(n+1) - a f(n) reduce the sequence to O(bⁿ). This property survives sums
and products. With b < 1, a sequence tending to zero then decays exponentially,
even if some of the differences have a = 1.

For a mode, first take differences on the energy density to gain integrable
moments. Then take differences on the exponential to exploit those moments.
This avoids computing coefficients of any logarithmic terms.
-/

noncomputable section
open MeasureTheory Filter Set Asymptotics
open scoped Topology
open OMA.S_wpc_yang_mills_existence_and_mass_gap
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R2
namespace Wick

abbrev Seq := ℕ → ℝ
def D (a : ℝ) (f : Seq) : Seq := fun n => f (n+1) - a * f n
def Bound (b : ℝ) (f : Seq) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ n, |f n| ≤ C * b^n

inductive Rec (b : ℝ) : Seq → Prop
  | base {f} : Bound b f → Rec b f
  | step {f} (a : ℝ) : Rec b (D a f) → Rec b f

variable {b c : ℝ} {f g : Seq}

lemma Bound.weaken (h : Bound b f) (hb : 0 < b) (hbc : b ≤ c) : Bound c f := by
  obtain ⟨C,hC,H⟩ := h
  exact ⟨C,hC,fun n => (H n).trans (by gcongr)⟩

lemma Bound.shift (h : Bound b f) (hb : 0 < b) : Bound b (fun n => f (n+1)) := by
  obtain ⟨C,hC,H⟩ := h
  exact ⟨C*b,by positivity,fun n => (H (n+1)).trans_eq (by rw [pow_succ]; ring)⟩

lemma Bound.diff (h : Bound b f) (hb : 0 < b) (a : ℝ) : Bound b (D a f) := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨C*b+|a| * C,by positivity,fun n => (abs_sub _ _).trans ?_⟩
  rw [abs_mul]
  exact (add_le_add (H (n+1)) (mul_le_mul_of_nonneg_left (H n) (abs_nonneg a))).trans_eq
    (by rw [pow_succ]; ring)

lemma Rec.diff (h : Rec b f) (hb : 0 < b) (a : ℝ) : Rec b (D a f) := by
  induction h with
  | base h => exact .base (h.diff hb a)
  | @step f c _ ih =>
    apply Rec.step c
    rwa [show D c (D a f) = D a (D c f) by ext n; simp only [D]; ring]

lemma Rec.scale (h : Rec b f) (_hb : 0 < b) (a : ℝ) : Rec b (fun n => a*f n) := by
  induction h with
  | @base f h =>
    obtain ⟨C,hC,H⟩ := h
    apply Rec.base
    refine ⟨(|a|+1)*C,by positivity,fun n => ?_⟩
    rw [abs_mul,mul_assoc]
    gcongr
    · linarith
    · exact H n
  | @step f c _ ih =>
    apply Rec.step c
    convert ih using 1
    ext n
    simp only [D]
    ring

lemma Rec.addBound (h : Rec b f) (hb : 0 < b) (hg : Bound b g) :
    Rec b (fun n => f n + g n) := by
  induction h generalizing g with
  | base h =>
    obtain ⟨C,hC,H⟩ := h
    obtain ⟨A,hA,G⟩ := hg
    exact .base ⟨C+A,by positivity,fun n => (abs_add_le _ _).trans
      ((add_le_add (H n) (G n)).trans_eq (add_mul _ _ _).symm)⟩
  | @step f a _ ih =>
    apply Rec.step a
    convert ih (hg.diff hb a) using 1
    ext n
    simp only [D]
    ring

lemma Rec.add (h : Rec b f) (hb : 0 < b) (hg : Rec b g) :
    Rec b (fun n => f n + g n) := by
  induction hg generalizing f with
  | base hg => exact h.addBound hb hg
  | @step g a _ ih =>
    apply Rec.step a
    convert ih (h.diff hb a) using 1
    ext n
    simp only [D]
    ring

lemma Rec.shift (h : Rec b f) (hb : 0 < b) : Rec b (fun n => f (n+1)) := by
  induction h with
  | base h => exact .base (h.shift hb)
  | step a _ ih => exact .step a ih

lemma Rec.mul_aux {u v B : ℝ} (hu : 0 < u) (hv : 0 < v) (hb : 0 < b)
    (hB : 0 < B) (huv : u * B ≤ b) (hvu : B * v ≤ b)
    (h : Rec u f) (k : Rec v g) (hf : Bound B f) (hg : Bound B g) :
    Rec b (fun n => f n * g n) := by
  induction h generalizing g with
  | base h =>
    obtain ⟨C,hC,H⟩ := h
    obtain ⟨A,hA,G⟩ := hg
    apply Rec.base
    refine Bound.weaken (b := u*B) ?_ (by positivity) huv
    refine ⟨C*A,by positivity,fun n => ?_⟩
    rw [abs_mul,mul_pow,mul_mul_mul_comm]
    exact mul_le_mul (H n) (G n) (abs_nonneg _) (by positivity)
  | @step f a _ ih =>
    induction k with
    | base k =>
      obtain ⟨C,hC,H⟩ := hf
      obtain ⟨A,hA,G⟩ := k
      apply Rec.base
      refine Bound.weaken (b := B*v) ?_ (by positivity) hvu
      refine ⟨C*A,by positivity,fun n => ?_⟩
      rw [abs_mul,mul_pow,mul_mul_mul_comm]
      exact mul_le_mul (H n) (G n) (abs_nonneg _) (by positivity)
    | @step g d k j =>
      apply Rec.step (a*d)
      have h1 := ih ((Rec.step d k).shift hv) (hf.diff hB a) (hg.shift hB)
      have h2 := (j (hg.diff hB d)).scale hb a
      convert h1.add hb h2 using 1
      ext n
      simp only [D]
      ring

lemma forward {a : ℝ} (h : Bound b (D a f)) (hb : 0 < b) (hbc : b ≤ c)
    (ha : |a| < c) : Bound c f := by
  obtain ⟨C,hC,H⟩ := h.weaken hb hbc
  let A := max (|f 0|+1) (C/(c-|a|))
  have hA : |f 0|+1 ≤ A := le_max_left _ _
  have hAC : C ≤ A*(c-|a|) := (div_le_iff₀ (by linarith)).mp (le_max_right _ _)
  have hc : 0 < c := hb.trans_le hbc
  refine ⟨A,by linarith [abs_nonneg (f 0)],fun n => ?_⟩
  induction n with
  | zero => rw [pow_zero,mul_one]; linarith
  | succ n ih =>
    have eq : f (n+1) = D a f n + a*f n := by simp [D]
    rw [eq,pow_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (H n) (mul_le_mul_of_nonneg_left ih (abs_nonneg _))).trans ?_
    linarith [mul_le_mul_of_nonneg_right hAC (pow_nonneg hc.le n)]

def Good (f : Seq) : Prop := ∀ b : ℝ, 0 < b → Rec b f

lemma Good.growth (h : Good f) : ∃ b, 0 < b ∧ Bound b f := by
  have H := h 1 one_pos
  clear h
  induction H with
  | base e => exact ⟨1,one_pos,e⟩
  | step a _ ih =>
    obtain ⟨b,hb,e⟩ := ih
    exact ⟨b+|a|,by positivity,forward e hb (by simp) (by linarith)⟩

lemma Good.mul (h : Good f) (k : Good g) : Good (fun n => f n * g n) := by
  obtain ⟨u,hu,U⟩ := h.growth
  obtain ⟨v,hv,V⟩ := k.growth
  intro b hb
  have hp : 0 < u+v := by positivity
  have ht : 0 < b/(u+v) := by positivity
  exact Rec.mul_aux ht ht hb hp (div_mul_cancel₀ _ hp.ne').le
    (mul_div_cancel₀ _ hp.ne').le (h _ ht) (k _ ht)
    (U.weaken hu (by linarith)) (V.weaken hv (by linarith))

lemma Good.add (h : Good f) (k : Good g) : Good (fun n => f n + g n) :=
  fun b hb => (h b hb).add hb (k b hb)

lemma geom (a C : ℝ) : Good (fun n => C*a^n) := by
  intro b hb
  apply Rec.step a
  apply Rec.base
  refine ⟨1,one_pos,fun n => ?_⟩
  simp only [D,pow_succ]
  rw [show C*(a^n*a)-a*(C*a^n) = 0 by ring,abs_zero]
  positivity

lemma const (C : ℝ) : Good (fun _ => C) := by simpa using geom 1 C

lemma decay (h : Rec b f) (hb : 0 < b) (hb' : b < 1)
    (lim : Tendsto f atTop (𝓝 0)) : ∃ c, 0 < c ∧ c < 1 ∧ Bound c f := by
  induction h with
  | base h => exact ⟨b,hb,hb',h⟩
  | @step f a _ ih =>
    have ld : Tendsto (D a f) atTop (𝓝 0) := by
      unfold D
      simpa [Function.comp_def] using
        (lim.comp (tendsto_add_atTop_nat 1)).sub (lim.const_mul a)
    obtain ⟨c,hc,hc',H⟩ := ih ld
    rcases lt_or_ge |a| 1 with ha|ha
    · obtain ⟨d,hd,hd'⟩ := exists_between (max_lt hc' ha)
      exact ⟨d,hc.trans (max_lt_iff.mp hd).1,hd',forward H hc
        (max_lt_iff.mp hd).1.le (max_lt_iff.mp hd).2⟩
    obtain ⟨C,hC,H⟩ := H
    let A := C/(1-c)
    have hA : 0 < A := div_pos hC (by linarith)
    have e : A*(1-c) = C := div_mul_cancel₀ _ (by linarith)
    -- For |a| ≥ 1 use the terminal value at infinity to bound f backwards.
    have m : Monotone (fun n => |f n| - A*c^n) := by
      apply monotone_nat_of_le_succ
      intro n
      have t := abs_sub (f (n+1)) (D a f n)
      rw [show f (n+1) - D a f n = a*f n by simp [D],abs_mul] at t
      simp only [pow_succ]
      linarith [mul_le_mul_of_nonneg_right ha (abs_nonneg (f n)), H n,
        congrArg (fun x => x * c^n) e]
    have L := lim.abs.sub ((tendsto_pow_atTop_nhds_zero_of_lt_one hc.le hc').const_mul A)
    simp only [abs_zero,mul_zero,sub_zero] at L
    exact ⟨c,hc,hc',A,hA,fun n => sub_nonpos.mp (m.ge_of_tendsto L n)⟩

lemma vanish (h : Good f) (lim : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2 * f n) atTop (𝓝 0) := by
  obtain ⟨c,hc,hc',C,_,H⟩ :=
    decay (h (1/2) (by norm_num)) (by norm_num) (by norm_num) lim
  have L := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hc.le hc').const_mul C
  rw [mul_zero] at L
  apply squeeze_zero_norm (fun n => ?_) L
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (H n) (sq_nonneg _)

-- Divided differences remove one power at a time at either end of the integral.
def Nice (g : ℝ → ℝ) : Prop :=
  AnalyticAt ℝ g 0 ∧ ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → |g x| ≤ C

lemma Nice.next {g : ℝ → ℝ} (h : Nice g) (a : ℝ) :
    ∃ G, Nice G ∧ ∀ x, a*(g (x/2) - g x) = x * G x := by
  let F : ℝ → ℝ := fun x => a*(g (x/2) - g x)
  have hg := h.1
  have half : AnalyticAt ℝ (fun x : ℝ => x/2) 0 := by fun_prop
  have ha : AnalyticAt ℝ F 0 := by
    have hh : AnalyticAt ℝ (fun x : ℝ => g (x/2)) 0 :=
      (show AnalyticAt ℝ g ((0:ℝ)/2) by simpa using hg).comp (f := fun x : ℝ => x/2) half
    exact analyticAt_const.mul (hh.sub hg)
  let G := dslope F 0
  have hG : AnalyticAt ℝ G 0 := by
    obtain ⟨p,hp⟩ := ha
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  have eq : ∀ x, a*(g (x/2) - g x) = x * G x := by
    intro x
    simpa [G,F] using (sub_smul_dslope F 0 x).symm
  refine ⟨G,⟨hG,?_⟩,eq⟩
  obtain ⟨C,hC,H⟩ := h.2
  have loc : ∀ᶠ x in 𝓝 (0:ℝ), |G x| < |G 0|+1 :=
    hG.continuousAt.abs.eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp loc
  refine ⟨max (|G 0|+1) (|a| * (C+C)/δ),lt_max_of_lt_left (by positivity),fun x hx => ?_⟩
  rcases lt_or_ge x δ with hx'|hx'
  · exact le_max_of_le_left (hδ' (y := x) (by simpa [Real.dist_eq,abs_of_pos hx])).le
  apply le_max_of_le_right
  apply (le_div_iff₀ hδ).mpr
  calc
    _ ≤ |G x| * x := by gcongr
    _ = |a*(g (x/2) - g x)| := by rw [eq,abs_mul,abs_of_pos hx,mul_comm]
    _ ≤ _ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
        (add_le_add (H _ (by positivity)) (H _ hx))) (abs_nonneg _)

def Tail (F : ℝ → ℝ) (k : ℤ) : Prop :=
  Continuous F ∧ ∃ g, Nice g ∧ ∀ u, 0 < u → F u = u^k * g u⁻¹

lemma Tail.next {F : ℝ → ℝ} {k : ℤ} (h : Tail F k) :
    Tail (fun u => 2*F (2*u) - (2*2^k)*F u) (k-1) := by
  obtain ⟨hc,g,hg,e⟩ := h
  obtain ⟨G,hG,E⟩ := hg.next (2*2^k)
  refine ⟨by fun_prop,G,hG,fun u hu => ?_⟩
  dsimp only
  rw [e _ (by positivity),e _ hu,mul_zpow,show (2*u)⁻¹ = u⁻¹/2 by ring,
    zpow_sub₀ hu.ne',zpow_one,div_eq_mul_inv (u^k) u, mul_assoc (u^k) u⁻¹,← E]
  ring

lemma tailInt {F : ℝ → ℝ} (hc : Continuous F) (h : IntegrableOn F (Ioi 1)) :
    IntegrableOn F (Ioi 0) := by
  apply ((hc.integrableOn_Icc (a := 0) (b := 1)).union h).mono_set
  intro x hx
  rcases le_or_gt x 1 with hl|hl
  · exact Or.inl ⟨le_of_lt hx,hl⟩
  · exact Or.inr hl

lemma Tail.expInt {F : ℝ → ℝ} {k : ℤ} (h : Tail F k) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u => F u * Real.exp (-r*u)) (Ioi 0) := by
  obtain ⟨hc,g,⟨_,C,hC,H⟩,e⟩ := h
  apply tailInt (by fun_prop)
  have hi : IntegrableOn (fun x : ℝ => x^k.toNat * Real.exp (-r*x)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (k.toNat:ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k.toNat]) one_pos hr
  refine Integrable.mono' ((hi.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul C)
    (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hx1 : 1 < x := hx
  have hx0 : 0 < x := by linarith
  have le : x^k ≤ x^k.toNat := by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ hx1.le (by omega)
  rw [Real.norm_eq_abs,e _ hx0,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _),
    abs_of_pos (by positivity : 0 < x^k),mul_left_comm C,mul_assoc]
  exact mul_le_mul le (mul_le_mul_of_nonneg_right (H _ (by positivity)) (by positivity))
    (by positivity) (by positivity)

lemma Tail.moment {F : ℝ → ℝ} {k : ℤ} (h : Tail F k) {j : ℕ} (hj : k+j ≤ -2) :
    IntegrableOn (fun u => |F u| * u^j) (Ioi 0) := by
  obtain ⟨hc,g,⟨_,C,hC,H⟩,e⟩ := h
  apply tailInt (by fun_prop)
  have hi := integrableOn_Ioi_rpow_of_lt (a := ((-2:ℤ):ℝ)) (by norm_num) one_pos
  refine Integrable.mono' (hi.const_mul C) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hx1 : 1 < x := hx
  have hx0 : 0 < x := by linarith
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ |F x| * x^j),e _ hx0,
    abs_mul,abs_of_pos (by positivity : 0 < x^k),mul_comm (x^k),mul_assoc,
    ← zpow_natCast,← zpow_add₀ hx0.ne',Real.rpow_intCast]
  exact mul_le_mul (H _ (by positivity)) (zpow_le_zpow_right₀ hx1.le hj)
    (by positivity) hC.le

def R (n : ℕ) : ℝ := (1/2:ℝ)^n
lemma rp (n : ℕ) : 0 < R n := by unfold R; positivity
lemma rs (n : ℕ) : R (n+1) = R n / 2 := by unfold R; rw [pow_succ]; ring

def lap (F L : ℝ → ℝ) : Seq := fun n => ∫ u in Ioi (0:ℝ), F u * L (R n * u)

-- Once the Nth moment exists, differences raise the vanishing order j to N.
lemma smallLap {F L : ℝ → ℝ} {N j : ℕ}
    (moment : IntegrableOn (fun u => |F u| * u^N) (Ioi 0))
    (hi : ∀ n, IntegrableOn (fun u => F u * L (R n * u)) (Ioi (0:ℝ)))
    (hj : j ≤ N) (h : ∃ g, Nice g ∧ ∀ x : ℝ, 0 < x → L x = x^j*g x)
    (hb : 0 < b) (hN : R N ≤ b) : Rec b (lap F L) := by
  obtain ⟨g,hg,e⟩ := h
  rcases hj.eq_or_lt with he|hl
  · subst j
    obtain ⟨_,C,hC,H⟩ := hg
    let A := ∫ u in Ioi (0:ℝ), |F u| * u^N
    apply Rec.base
    refine ⟨C*(|A|+1),by positivity,fun n => ?_⟩
    have p := rp n
    have h1 : |lap F L n| ≤ (R n ^ N * C) * A := by
      unfold lap A
      rw [← Real.norm_eq_abs,← integral_const_mul]
      apply norm_integral_le_of_norm_le (moment.const_mul _)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu' : 0 < u := hu
      rw [Real.norm_eq_abs,e _ (by positivity),abs_mul,abs_mul,
        abs_of_pos (by positivity : 0 < (R n * u)^N),mul_pow]
      calc
        _ ≤ |F u| * (R n^N * u^N * C) := by gcongr; exact H _ (by positivity)
        _ = _ := by ring
    refine h1.trans ?_
    rw [show R n ^ N = R N ^ n by unfold R; rw [← pow_mul,← pow_mul,mul_comm]]
    calc
      _ ≤ (b^n * C) * (|A|+1) := by
        have := rp N
        exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self A] : A ≤ |A|+1)
          (by positivity) |>.trans (by gcongr)
      _ = _ := by ring

  · let a := (1/2:ℝ)^j
    let M := fun x : ℝ => L (x/2) - a*L x
    have E (n : ℕ) : (fun u => F u * M (R n*u)) =
        fun u => F u * L (R (n+1)*u) - a*(F u * L (R n*u)) := by
      ext u
      simp only [M,rs,div_mul_eq_mul_div]
      ring
    have si : ∀ n, IntegrableOn (fun u => F u * M (R n*u)) (Ioi (0:ℝ)) := by
      intro n
      rw [E]
      exact (hi (n+1)).sub ((hi n).const_mul _)
    apply Rec.step a
    rw [show D a (lap F L) = lap F M by
      ext n
      unfold D lap
      rw [E,integral_sub (hi _) ((hi _).const_mul _),integral_const_mul]]
    obtain ⟨G,hG,q⟩ := hg.next a
    refine smallLap (j := j+1) moment si hl ⟨G,hG,?_⟩ hb hN
    intro x hx
    unfold M
    rw [e _ (by positivity), e _ hx,show x/2 = x*(1/2) by ring,mul_pow,pow_succ,
      mul_assoc (x^j) x,← q,show x*(1/2) = x/2 by ring]
    unfold a
    ring
termination_by N-j

def K (x : ℝ) := Real.exp (-x)

-- Substituting 2u transfers a shift in n to a dilation of the density.
lemma lapStep {F : ℝ → ℝ} {k : ℤ} (h : Tail F k) :
    D (2*2^k) (lap F K) = lap (fun u => 2*F (2*u) - 2*2^k*F u) K := by
  ext n
  let a : ℝ := 2*2^k
  let G := fun u => 2*F (2*u) - a*F u
  have hi : IntegrableOn (fun u => F u * K (R n*u)) (Ioi 0) := by
    simpa only [K,neg_mul] using h.expInt (rp n)
  have gi : IntegrableOn (fun u => G u * K (R n*u)) (Ioi 0) := by
    simpa only [K,neg_mul] using h.next.expInt (rp n)
  suffices lap G K n + a * lap F K n = lap F K (n+1) from (sub_eq_iff_eq_add.mpr this.symm)
  unfold lap
  rw [← integral_const_mul,← integral_add gi (hi.const_mul _)]
  let q := fun u => F u * K (R (n+1)*u)
  calc
    _ = ∫ u in Ioi (0:ℝ), 2*q (2*u) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      dsimp only [q,G]
      rw [rs,show R n/2*(2*u) = R n*u by ring]
      ring
    _ = _ := by
      rw [integral_const_mul,integral_comp_mul_left_Ioi q 0 two_pos,mul_zero,smul_eq_mul,
        ← mul_assoc,mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_mul]

lemma lapRec {F : ℝ → ℝ} {k : ℤ} (h : Tail F k) (N m : ℕ) (hm : k+N+2 ≤ m)
    (hb : 0 < b) (hN : R N ≤ b) : Rec b (lap F K) := by
  induction m generalizing F k with
  | zero =>
    apply smallLap (j := 0) (h.moment (j := N) (by omega)) _ (Nat.zero_le N) _ hb hN
    · intro n
      simpa only [K,neg_mul] using h.expInt (rp n)
    · refine ⟨K,⟨?_,1,one_pos,?_⟩,by simp⟩
      · exact (analyticAt_id.neg).rexp
      · intro x hx
        rw [K,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
        linarith
  | succ m ih =>
    apply Rec.step (2*2^k)
    rw [lapStep h]
    exact ih h.next (by omega)

lemma lapGood {F : ℝ → ℝ} {k : ℤ} (h : Tail F k) : Good (lap F K) := by
  intro b hb
  obtain ⟨N,hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually (gt_mem_nhds hb)).exists
  exact lapRec h N (k+N+2).toNat (by omega) hb (le_of_lt hN)

lemma polar (f : Space → ℝ) (A : Space → ℝ) (B : ℝ → ℝ)
    (h : ∀ x : Space, ‖x‖ = 1 → ∀ t : ℝ, 0 < t → f (t • x) = A x * B t) :
    (∫ x, f x) = (∫ x : Metric.sphere (0:Space) 1, A x ∂(volume : Measure Space).toSphere) *
      ∫ t in Ioi (0:ℝ), t^2 * B t := by
  let μ : Measure Space := volume
  let e := homeomorphUnitSphereProd Space
  let a : Metric.sphere (0:Space) 1 → ℝ := fun x => A x
  let q : Ioi (0:ℝ) → ℝ := fun t => B t
  have dim : Module.finrank ℝ Space = 3 := by simp [Space,SpaceAxis]
  calc
    _ = ∫ x : ({(0)}ᶜ : Set Space), f x ∂(μ.comap (↑)) := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton]
    _ = ∫ z, a z.1 * q z.2 ∂μ.toSphere.prod (Measure.volumeIoiPow
        (Module.finrank ℝ Space - 1)) := by
      rw [← μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _) (fun z => a z.1 * q z.2)]
      apply integral_congr_ae
      filter_upwards with x
      have E : (e x).2.val • (e x).1.val = x.val := by
        rw [← homeomorphUnitSphereProd_symm_apply_coe]
        exact congrArg Subtype.val (e.symm_apply_apply x)
      exact (congrArg f E.symm).trans (h _ (by simp)
        _ (e x).2.property)
    _ = _ := by
      rw [integral_prod_mul,dim,show (3:ℕ)-1 = 2 by decide]
      congr 1
      simp only [Measure.volumeIoiPow,ENNReal.ofReal,q]
      rw [integral_withDensity_eq_integral_smul,
        integral_subtype_comap measurableSet_Ioi fun t => Real.toNNReal (t^2) • B t,
        setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_]
      · rw [NNReal.smul_def,Real.coe_toNNReal _ (sq_nonneg _),smul_eq_mul]
      · exact (measurable_subtype_coe.pow_const _).real_toNNReal

def density (m : Hierarchy.Mode) (u : ℝ) :=
  u^m.timeOrder * (Real.sqrt (u^2 - (m.mass:ℝ)^2))^(m.spatialOrder+1)

lemma densityTail (m : Hierarchy.Mode) :
    Tail (density m) (↑(m.timeOrder + (m.spatialOrder+1))) := by
  let w := fun x : ℝ => 1 - (m.mass:ℝ)^2 * x^2
  have hw : AnalyticAt ℝ w 0 := by unfold w; fun_prop
  have hp : 0 < w 0 := by simp [w]
  have ha : AnalyticAt ℝ (fun x => Real.sqrt (w x)) 0 := by
    apply ((hw.log hp).mul (analyticAt_const (v := (1/2:ℝ)))).rexp.congr
    filter_upwards [hw.continuousAt.eventually (lt_mem_nhds hp)] with x hx
    simp [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (show 0 < w x from hx)]
  refine ⟨by unfold density; fun_prop,_,⟨ha.fun_pow (m.spatialOrder+1),1,one_pos,?_⟩,?_⟩
  · intro x _
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (w x) ^ (m.spatialOrder+1))]
    exact pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (by unfold w; exact sub_le_self _ (by positivity)))
  · intro u hu
    have e : u^2 - (m.mass:ℝ)^2 = u^2 * w u⁻¹ := by unfold w; field_simp
    dsimp only [density]
    rw [e,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hu.le,mul_pow,zpow_natCast,pow_add]
    ring

def energy (m : Hierarchy.Mode) (t : ℝ) := Real.sqrt ((m.mass:ℝ)^2+t^2)

lemma changeEnergy (m : Hierarchy.Mode) (r : ℝ) :
    (∫ u in Ioi (0:ℝ), density m u * K (r*u)) =
      ∫ t in Ioi (0:ℝ), t^2 * (1 / energy m t * energy m t^m.timeOrder *
        t^m.spatialOrder * Real.exp (-r*energy m t)) := by
  let a : ℝ := m.mass
  have ha : 0 ≤ a := m.mass.coe_nonneg
  have E (t : ℝ) : energy m t ^ 2 = a^2+t^2 := Real.sq_sqrt (by positivity)
  have P (t : ℝ) (ht : 0 < t) : a < energy m t := by
    unfold energy
    exact Real.lt_sqrt_of_sq_lt (by change a^2 < a^2+t^2; nlinarith)
  have im : energy m '' Ioi 0 = Ioi a := by
    ext u
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact P t ht
    · intro hu
      have huu : a < u := hu
      have ht : 0 < u^2-a^2 := by nlinarith
      refine ⟨Real.sqrt (u^2-a^2),Real.sqrt_pos.mpr ht,?_⟩
      change Real.sqrt (a^2+Real.sqrt (u^2-a^2)^2) = u
      rw [Real.sq_sqrt ht.le,add_sub_cancel,Real.sqrt_sq (by linarith)]
  have inj : InjOn (energy m) (Ioi 0) := by
    intro x hx y hy e
    have hh := E x
    rw [e,E] at hh
    nlinarith [show 0 < x from hx,show 0 < y from hy]
  have der : ∀ t ∈ Ioi (0:ℝ), HasDerivWithinAt (energy m) (t/energy m t) (Ioi 0) t := by
    intro t ht
    have ht' : 0 < t := ht
    have d := (((hasDerivAt_id' t).pow 2).const_add (a^2)).sqrt
      (by change a^2+t^2 ≠ 0; positivity)
    have dd := d.hasDerivWithinAt (s := Ioi (0:ℝ))
    simp only [Nat.cast_ofNat,show (2:ℕ)-1 = 1 by decide,pow_one,mul_one] at dd
    rw [show t/energy m t = 2*t/(2*Real.sqrt (a^2+t^2)) by unfold energy a; ring]
    exact dd
  have sub : (∫ u in Ioi a, density m u * K (r*u)) =
      ∫ u in Ioi (0:ℝ), density m u * K (r*u) := by
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi ha)
    intro u hu
    have hl : 0 < u := hu.1
    have hh : u ≤ a := le_of_not_gt hu.2
    have hz : Real.sqrt (u^2 - (m.mass:ℝ)^2) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (by change u^2-a^2 ≤ 0; nlinarith)
    simp [density,hz]
  rw [← sub,← im,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi der inj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have ep := ha.trans_lt (P t ht)
  have eq : energy m t ^ 2 - (m.mass:ℝ)^2 = t^2 := by rw [E]; unfold a; ring
  simp only [smul_eq_mul,abs_of_pos (div_pos ht' ep),density,eq,Real.sqrt_sq ht'.le,
    K,neg_mul]
  rw [pow_succ]
  ring

lemma modeGood (m : Hierarchy.Mode) : Good (fun n => ∫ p, m.kernel (R n) p) := by
  let A : Space → ℝ := fun p => m.numerator p / 2
  let C := ∫ x : Metric.sphere (0:Space) 1, A x ∂(volume : Measure Space).toSphere
  have eq : (fun n => ∫ p, m.kernel (R n) p) = fun n => C * lap (density m) K n := by
    ext n
    unfold lap
    rw [changeEnergy]
    apply polar
    intro x hx t ht
    simp only [Hierarchy.Mode.kernel,norm_smul,Real.norm_eq_abs,abs_of_pos ht,hx,mul_one,
      m.homogeneous x t ht,A,energy]
    ring
  rw [eq]
  exact (const C).mul (lapGood (densityTail m))

lemma trackGood (t : Hierarchy.Track) (s : Finset (Fin t.n)) :
    Good (fun n => ∏ i ∈ s, ∫ p, (t.modes i).kernel (R n) p) := by
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (modeGood _).mul ih

lemma profileGood (terms : List (ℂ × Hierarchy.Track)) :
    Good (fun n => (Hierarchy.wickProfile terms (R n)).re) := by
  induction terms with
  | nil => simpa [Hierarchy.wickProfile] using const 0
  | cons w ws ih =>
    have h := ((const w.1.re).mul (trackGood w.2 Finset.univ)).add ih
    simpa only [Hierarchy.wickProfile,List.map_cons,List.sum_cons,Complex.add_re,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero] using h

lemma noLimit (terms : List (ℂ × Hierarchy.Track)) (a : ℝ) (ha : 0 < a)
    (h : Tendsto (fun r : ℝ => (r^8*(Real.log r⁻¹)^2) • Hierarchy.wickProfile terms r)
        (𝓝[>] 0) (𝓝 (a:ℂ))) : False := by
  have rt : Tendsto R atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num),Eventually.of_forall rp⟩
  let f := fun n => R n ^ 8 * (Hierarchy.wickProfile terms (R n)).re
  have good : Good f := by
    have gr : Good (fun n => R n^8) := by
      convert geom ((1/2:ℝ)^8) 1 using 1
      ext n
      unfold R
      rw [one_mul,← pow_mul,← pow_mul,mul_comm]
    exact gr.mul (profileGood terms)
  have L : Tendsto (fun n : ℕ => (Real.log 2)^2 * ((n:ℝ)^2 * f n)) atTop (𝓝 a) := by
    have t := Complex.continuous_re.continuousAt.tendsto.comp (h.comp rt)
    rw [Complex.ofReal_re] at t
    apply t.congr
    intro n
    change ((R n^8*(Real.log (R n)⁻¹)^2) • Hierarchy.wickProfile terms (R n)).re = _
    rw [Complex.smul_re,smul_eq_mul,show (R n)⁻¹ = (2:ℝ)^n by simp [R,← inv_pow],Real.log_pow]
    unfold f
    ring
  have hf : Tendsto f atTop (𝓝 0) := by
    have t := (L.div_const ((Real.log 2)^2)).div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    apply t.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
    simp only [Function.comp_apply]
    field_simp
  have v := (vanish good hf).const_mul ((Real.log 2)^2)
  rw [mul_zero] at v
  exact ha.ne' (tendsto_nhds_unique L v)

end Wick

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R2_H1_R2.H2 := by
  intro terms _ a ha h
  exact Wick.noLimit terms a ha h
