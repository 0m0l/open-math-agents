import OMAStatements.S_mo_376612

/-!
Source: https://mathoverflow.net/questions/376612
Credit: @Cameron-Lyons (Codex)

Use Hirzebruch's four elliptic curves in the equianharmonic product.
See F. Hirzebruch, Chern numbers of algebraic surfaces: an example
(Math. Ann. 266, 1984), and M. Stover and G. Urzúa, Rigid surfaces
arbitrarily close to the Bogomolov–Miyaoka–Yau line (Amer. J. Math. 2022),
https://preprint.press.jhu.edu/ajm/sites/default/files/AJM-stover-urzua-FINAL_0.pdf .
The change here is to use an index m lattice with just m centres and
weights 1,-1,k,-k modulo m, where m = k²+1.

The infinite product gives an entire function with a simple zero at
each period. Four pullbacks give the components of the graph blowup.
An integral quadratic correction to the logarithm of their product
gives the factors of automorphy for the root. In the graph cone, t is
a nonzero vector of homogeneous coordinates. The extra coordinate w
satisfies w^m = ∏ tᵢ^aᵢ and has weight two. We quotient by the scalar
and period actions. The cone uses all directions over each centre.

For the analytic structure we normalize in coordinates. The blowup
separates the four curves. A patch chooses two rows p,q with the p-th
direction nonzero, allowing only the q-th direction to vanish. In the
resulting chart the torus map is o + x·(a+y^m b). A local root of the
nonvanishing factor reduces normalization to the coprime power map.
In transitions between charts over the same branch we explicitly
cancel powers of y before division, including at y = 0.

Finally we count the points on each exceptional fibre in a given
direction and compute the Chern representatives from the derivatives
in these charts. The ordinary direction (1,-1) contributes m points,
and each of the four special directions contributes one.
-/

namespace OMA.S_mo_376612
noncomputable section
open Set Complex Topology Filter
open scoped ContDiff Manifold

abbrev Label := Fin 4

def cycle (τ : ℂ) (u : Coeff) : ℂ := (u.1 : ℂ) + u.2 * τ

def character (z : ℂ) : ℂ := Complex.exp (z * (2 * Real.pi * Complex.I))

def phase (τ : ℂ) (u : Coeff) (z : ℂ) : ℂ :=
  ((u.2 : ℂ) - u.2 * ((u.2 : ℂ) - 1) * τ) / 2 - u.2 * z

def thetaDivisor (τ : ℂ) (h : ℂ → ℂ) : Prop :=
  Differentiable ℂ h ∧ (∀ z, h z = 0 ↔ z ∈ range (cycle τ)) ∧
    (∀ u, deriv h (cycle τ u) ≠ 0) ∧
    ∀ u z, h (z + cycle τ u) = character (phase τ u z) * h z

abbrev RPair := ℝ × ℝ
abbrev RealPeriod := RPair × RPair
abbrev Pencil := Label → Plane →ₗ[ℂ] ℂ

def enter (u : Period) : RealPeriod :=
  ((u.1.1, u.1.2), (u.2.1, u.2.2))

def fullPeriods (l : PeriodMap) : Prop :=
  (∃ b : RealPeriod ≃ₜ Plane, ∀ u, b (enter u) = l u) ∧
    Function.Injective l ∧ CompactSpace (Torus l) ∧ ConnectedSpace (Torus l) ∧
    DiscreteTopology l.range

def divisor (l : PeriodMap) (f : Pencil) (i : Label) : Set (Torus l) :=
  project l '' (f i).ker

def arrangement (τ : ℂ) (l : PeriodMap) (f : Pencil) (r : ℕ) : Prop :=
  0 < τ.im ∧ fullPeriods l ∧ 0 < r ∧
    (∀ i, range ((f i) ∘ l) = range (cycle τ) ∧
      IsConnected (divisor l f i) ∧
      ∀ z, project l z ∈ divisor l f i ↔ f i z ∈ range (cycle τ)) ∧
    (∃ centres : Set (Torus l), centres.ncard = r ∧
      ∀ i j, i ≠ j → divisor l f i ∩ divisor l f j = centres ∧
        ∀ z, f i z = 0 → f j z = 0 → z = 0)

def productSection (f : Pencil) (a : Label → ℕ) (h : ℂ → ℂ) (z : Plane) : ℂ :=
  ∏ i, h (f i z) ^ a i

def descent (l : PeriodMap) (s : Plane → ℂ) (m : ℕ) (g : Period → Plane → ℂ) : Prop :=
  Differentiable ℂ s ∧
    (∀ u, Differentiable ℂ (g u)) ∧ (∀ u z, g u z ≠ 0) ∧
    (∀ z, g 0 z = 1) ∧
    (∀ u v z, g (u+v) z = g u (z+l v) * g v z) ∧
    (∀ u z, s (z+l u) = g u z ^ m * s z)

abbrev Direction := Label → ℂ
abbrev Cone := Plane × Direction
abbrev Ambient := Cone × ℂ
abbrev DataMap := Plane → Direction
abbrev Transitions := Period → Plane → Direction
abbrev RootFactors := Period → Plane → ℂ

def components (f : Pencil) (h : ℂ → ℂ) (z : Plane) : Direction := fun i => h (f i z)

def graphPart (H : DataMap) : Set Cone :=
  (fun p : Plane × ℂ => (p.1,p.2 • H p.1)) '' ((H ⁻¹' {0})ᶜ ×ˢ ({0} : Set ℂ)ᶜ)

def blownUp (H : DataMap) : Set Cone :=
  {p | p ∈ closure (graphPart H) ∧ p.2 ≠ 0}

def monomial (a : Label → ℕ) (t : Direction) : ℂ := ∏ i, t i ^ a i

def upstairs (H : DataMap) (a : Label → ℕ) (m : ℕ) : Set Ambient :=
  {p | p.1 ∈ blownUp H ∧ p.2 ^ m = monomial a p.1.2}

def moveBase (l : PeriodMap) (b : Transitions) (u : Period) (c : ℂ) (p : Cone) : Cone :=
  (p.1 + l u,c • (b u p.1 * p.2))

def movePoint (l : PeriodMap) (b : Transitions) (g : RootFactors) (e : ℕ)
    (u : Period) (c : ℂ) (x : Ambient) : Ambient :=
  (moveBase l b u c x.1,c ^ e * g u x.1.1 * x.2)

def gluing (l : PeriodMap) (H : DataMap) (a : Label → ℕ) (m : ℕ)
    (b : Transitions) (g : RootFactors) : Prop :=
  (∀ u i, Differentiable ℂ (fun z => b u z i)) ∧ (∀ u z i, b u z i ≠ 0) ∧
  (∀ z i, b 0 z i = 1) ∧
  (∀ u v z i, b (u+v) z i = b u (z+l v) i * b v z i) ∧
  (∀ u z, H (z+l u) = b u z * H z) ∧
  (∀ u z, g u z ^ m = monomial a (b u z))

def compactModel (l : PeriodMap) (H : DataMap) (a : Label → ℕ) (m e : ℕ)
    (b : Transitions) (g : RootFactors) : Prop :=
  ∃ s : Setoid (upstairs H a m),
    (∀ x y, s.r x y ↔ ∃ u c, c ≠ 0 ∧ movePoint l b g e u c x.val = y.val) ∧
      CompactSpace (Quotient s) ∧ ConnectedSpace (Quotient s) ∧ T2Space (Quotient s)

open Filter

lemma char_ne (z : ℂ) : character z ≠ 0 := exp_ne_zero _

lemma char_add (x y : ℂ) : character (x + y) = character x * character y := by
  rw [character,add_mul,exp_add]
  rfl

lemma char_neg (x : ℂ) : character (-x) = (character x)⁻¹ := by
  simp [character, exp_neg]

lemma char_one (x : ℂ) : character x = 1 ↔ ∃ k : ℤ, x = k := by
  rw [character,exp_eq_one_iff]
  have h : 2 * (Real.pi : ℂ) * I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  simp only [mul_left_inj' h]

lemma char_int (k : ℤ) : character k = 1 := (char_one _).mpr ⟨k,rfl⟩

lemma char_pow (z : ℂ) (m : ℕ) : character ((m : ℂ)*z) = character z ^ m := by
  simp only [character,mul_assoc,exp_nat_mul]

lemma char_half : character (1/2) = -1 := by
  rw [character,show (1:ℂ)/2 * (2 * (Real.pi:ℂ)* I) = Real.pi * I by ring,exp_pi_mul_I]

lemma char_small {τ : ℂ} (ht : 0 < τ.im) : ‖character τ‖ < 1 := by
  rw [character,norm_exp,Real.exp_lt_one_iff]
  simp [Complex.mul_re,Complex.mul_im]
  exact mul_pos ht (by positivity)

lemma char_d : Differentiable ℂ character := by
  unfold character
  fun_prop

/-- One half of the theta product. -/
def poch (q z : ℂ) : ℂ := ∏' n : ℕ, (1 + -(q ^ n * z))

lemma poch_sum {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    Summable (fun n : ℕ => ‖-(q ^ n * z)‖) := by
  simpa only [norm_neg,norm_mul,norm_pow] using
    (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_right ‖z‖

lemma poch_shift {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) :
    poch q z = (1-z) * poch q (q*z) := by
  have h : Multipliable (fun n : ℕ => 1 + -(q ^ (n+1) * z)) := by
    exact multipliable_one_add_of_summable ((summable_nat_add_iff 1).mpr (poch_sum hq z))
  unfold poch
  rw [tprod_eq_zero_mul' (f := fun n : ℕ => 1 + -(q ^ n * z)) h]
  simp only [pow_zero,one_mul,pow_succ,mul_assoc,sub_eq_add_neg]

lemma poch_ne {q : ℂ} (hq : ‖q‖ < 1) (z : ℂ) (h : ∀ n : ℕ, q ^ n * z ≠ 1) :
    poch q z ≠ 0 := by
  refine tprod_one_add_ne_zero_of_summable (fun n => ?_) (poch_sum hq z)
  change 1 + -(q ^ n * z) ≠ 0
  rw [← sub_eq_add_neg]
  exact sub_ne_zero.mpr (h n).symm

/-- Normal convergence on compact sets gives an entire function of the second variable. -/
lemma poch_d {q : ℂ} (hq : ‖q‖ < 1) : Differentiable ℂ (poch q) := by
  have hp : HasProdLocallyUniformlyOn (fun n : ℕ => fun z => 1 + -(q ^ n * z))
      (poch q) univ := by
    apply hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ
    intro K _ hc
    rcases K.eq_empty_or_nonempty with he | he
    · simp [hasProdUniformlyOn_iff_tendstoUniformlyOn, he, tendstoUniformlyOn_empty]
    obtain ⟨x,_,_,hb⟩ := hc.exists_sSup_image_eq_and_ge he
      (show ContinuousOn (fun z : ℂ => ‖z‖) K by fun_prop)
    refine ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_right ‖x‖).hasProdUniformlyOn_nat_one_add
      (f := fun n z => -(q^n*z)) hc (.of_forall fun n z hz => ?_) (fun _ => by fun_prop)
    simp only [norm_neg,norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (hb z hz) (by positivity)
  rw [← differentiableOn_univ]
  rw [hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn] at hp
  refine hp.differentiableOn (.of_forall fun s => ?_) isOpen_univ
  rw [← Finset.prod_fn s (fun (i : ℕ) (z : ℂ) => 1 + -(q ^ i * z))]
  exact DifferentiableOn.finsetProd (fun _ _ => by fun_prop)

def theta (τ z : ℂ) : ℂ :=
  poch (character τ) (character z) * poch (character τ) (character τ * character (-z))

lemma theta_d {τ : ℂ} (ht : 0 < τ.im) : Differentiable ℂ (theta τ) := by
  have hd := poch_d (char_small ht)
  unfold theta
  have hc := char_d
  fun_prop

lemma theta_step {τ : ℂ} (ht : 0 < τ.im) (z : ℂ) :
    theta τ (z+τ) = character (1/2 - z) * theta τ z := by
  have hz := char_ne z
  have hq := char_ne τ
  unfold theta
  rw [char_add,char_neg,char_add,
    show character τ * (character z * character τ)⁻¹ = (character z)⁻¹ by field_simp,
    char_neg, sub_eq_add_neg, char_add, char_half, char_neg,
    poch_shift (char_small ht) (character z)⁻¹, poch_shift (char_small ht) (character z),
    mul_comm (character z) (character τ)]
  field_simp
  ring

/-- Translations by the two generating periods, iterated in both directions. -/
lemma theta_translate {τ : ℂ} (ht : 0 < τ.im) (u : Coeff) (z : ℂ) :
    theta τ (z + cycle τ u) = character (phase τ u z) * theta τ z := by
  obtain ⟨a,b⟩ := u
  have hi : theta τ (z + (a : ℂ)) = theta τ z := by
    simp only [theta,char_neg,char_add,char_int,mul_one]
  induction b using Int.induction_on with
  | zero => simpa [phase,cycle,character] using hi
  | succ n ih =>
    rw [show z + cycle τ (a,(n:ℤ)+1) = z + cycle τ (a,(n:ℤ)) + τ by
          simp only [cycle]; push_cast; ring, theta_step ht, ih, ← mul_assoc, ← char_add,
      show 1/2 - (z + cycle τ (a,(n:ℤ))) + phase τ (a,(n:ℤ)) z =
        phase τ (a,(n:ℤ)+1) z + ((-a : ℤ):ℂ) by simp only [phase,cycle]; push_cast; ring,
      char_add,char_int,mul_one]
  | pred n ih =>
    let b := -(n:ℤ)-1
    have h := theta_step ht (z + cycle τ (a,b))
    rw [show z + cycle τ (a,b) + τ = z + cycle τ (a,-(n:ℤ)) by
          simp only [b,cycle]; push_cast; ring, ih] at h
    apply mul_left_cancel₀ (char_ne (1/2 - (z + cycle τ (a,b))))
    rw [← h, ← mul_assoc, ← char_add,
      show 1/2 - (z + cycle τ (a,b)) + phase τ (a,b) z =
        phase τ (a,-(n:ℤ)) z + ((-a : ℤ):ℂ) by simp only [b,phase,cycle]; push_cast; ring,
      char_add,char_int,mul_one]

lemma theta_factor {τ : ℂ} (ht : 0 < τ.im) (z : ℂ) :
    theta τ z = (1-character z) * (poch (character τ) (character τ * character z) *
      poch (character τ) (character τ * character (-z))) := by
  rw [theta,poch_shift (char_small ht) (character z),mul_assoc]

lemma theta_zero {τ : ℂ} (ht : 0 < τ.im) : theta τ 0 = 0 := by
  rw [theta_factor ht,show character 0 = 1 by simp [character],sub_self,zero_mul]

lemma theta_zeros {τ : ℂ} (ht : 0 < τ.im) (z : ℂ) :
    theta τ z = 0 ↔ z ∈ range (cycle τ) := by
  constructor
  · intro hz
    by_contra hn
    refine mul_ne_zero (poch_ne (char_small ht) _ ?_)
      (poch_ne (char_small ht) _ ?_) hz
    · intro n he
      rw [← char_pow,← char_add,char_one] at he
      obtain ⟨a,ha⟩ := he
      exact hn ⟨(a,-(n:ℤ)),by simp only [cycle];push_cast;linear_combination -ha⟩
    · intro n he
      rw [← char_pow,← char_add,← char_add,char_one] at he
      obtain ⟨a,ha⟩ := he
      exact hn ⟨(-a,(n:ℤ)+1),by simp only [cycle];push_cast;linear_combination ha⟩
  · rintro ⟨u,rfl⟩
    simpa only [zero_add,theta_zero ht,mul_zero] using theta_translate ht u 0

/-- Remove the initial linear factor before differentiating the product. -/
lemma theta_simple {τ : ℂ} (ht : 0 < τ.im) : deriv (theta τ) 0 ≠ 0 := by
  let r := 2 * (Real.pi : ℂ) * I
  have hr : r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hq := char_small ht
  have hne : poch (character τ) (character τ) ≠ 0 := by
    apply poch_ne hq
    intro n he
    rw [← pow_succ] at he
    have hs := pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero n)
    rw [← norm_pow,he,norm_one] at hs
    exact lt_irrefl _ hs
  have hc : HasDerivAt character r 0 := by
    have hh := ((hasDerivAt_id' (0 : ℂ)).mul_const r).cexp
    simp only [zero_mul, exp_zero, one_mul] at hh
    exact hh
  have hg : Differentiable ℂ (fun z => poch (character τ) (character τ * character z) *
      poch (character τ) (character τ * character (-z))) := by
    have hd := poch_d hq
    have he := char_d
    fun_prop
  have he := ((hc.const_sub 1).fun_mul (hg 0).hasDerivAt).deriv
  rw [show theta τ = _ from funext (theta_factor ht),he]
  simp [show character 0 = 1 by simp [character],hr,hne]

lemma all_theta {τ : ℂ} (ht : 0 < τ.im) : thetaDivisor τ (theta τ) := by
  refine ⟨theta_d ht,theta_zeros ht,fun u => ?_,theta_translate ht⟩
  have hμ : Differentiable ℂ (fun z => character (phase τ u z)) := by
    unfold phase
    have hc := char_d
    fun_prop
  have hd := ((hμ 0).hasDerivAt.fun_mul ((theta_d ht) 0).hasDerivAt).deriv
  rw [← show (fun z => theta τ (z + cycle τ u)) = _ from funext (theta_translate ht u)] at hd
  have hf := (((theta_d ht) (0 + cycle τ u)).hasDerivAt.comp 0
    ((hasDerivAt_id' (0:ℂ)).add_const (cycle τ u))).deriv
  rw [Function.comp_def] at hf
  change deriv (fun z => theta τ (z + cycle τ u)) 0 = _ at hf
  rw [hf,zero_add,mul_one,theta_zero ht,mul_zero,zero_add] at hd
  rw [hd]
  exact mul_ne_zero (char_ne _) (theta_simple ht)

def orderOfCover (k : ℕ) := k^2+1

/-- The periods satisfying b = k(c+d) modulo m form the desired sublattice. -/
def expand (k : ℕ) (u : Period) : Period :=
  ((u.1.1,(orderOfCover k : ℤ)*u.1.2 + (k : ℤ)*(u.2.1+u.2.2)),u.2)

def embed (τ : ℂ) : PeriodMap where
  toFun u := (cycle τ u.1,cycle τ u.2)
  map_zero' := by simp [cycle]
  map_add' u v := by ext <;> simp [cycle] <;> ring

lemma embed_apply (τ : ℂ) (u : Period) : embed τ u = (cycle τ u.1,cycle τ u.2) := rfl

def lattice (τ : ℂ) (k : ℕ) : PeriodMap where
  toFun u := embed τ (expand k u)
  map_zero' := by simp [expand,embed_apply,cycle]
  map_add' u v := by
    rw [← map_add]
    congr 1
    ext <;> simp [expand]
    ring

lemma lattice_apply (τ : ℂ) (k : ℕ) (u : Period) :
    lattice τ k u = embed τ (expand k u) := rfl

lemma ord_pos (k : ℕ) : 0 < orderOfCover k := Nat.succ_pos _

def coordinates (τ z : ℂ) : RPair :=
  (z.re - z.im / τ.im * τ.re, z.im / τ.im)

def evaluate (τ : ℂ) (x : RPair) : ℂ := (x.1:ℂ) + x.2 * τ

lemma coordinates_evaluate {τ : ℂ} (ht : 0 < τ.im) (x : RPair) :
    coordinates τ (evaluate τ x) = x := by
  ext <;> simp [coordinates,evaluate,ne_of_gt ht]

lemma evaluate_coordinates {τ : ℂ} (ht : 0 < τ.im) (z : ℂ) :
    evaluate τ (coordinates τ z) = z := by
  apply Complex.ext <;> simp [coordinates,evaluate,ne_of_gt ht]

def spaceCoordinates (τ : ℂ) (k : ℕ) (z : Plane) : RealPeriod :=
  let x := coordinates τ z.1
  let y := coordinates τ z.2
  ((x.1, (x.2 - k*(y.1+y.2)) / orderOfCover k),y)

def spacePoint (τ : ℂ) (k : ℕ) (u : RealPeriod) : Plane :=
  (evaluate τ (u.1.1,orderOfCover k * u.1.2 + k*(u.2.1+u.2.2)),evaluate τ u.2)

def basisHomeo {τ : ℂ} (ht : 0 < τ.im) (k : ℕ) : RealPeriod ≃ₜ Plane where
  toFun := spacePoint τ k
  invFun := spaceCoordinates τ k
  left_inv u := by
    have h : (orderOfCover k : ℝ) ≠ 0 := by exact_mod_cast (ord_pos k).ne'
    simp [spacePoint,spaceCoordinates,coordinates_evaluate ht,h]
  right_inv z := by
    have h : (orderOfCover k : ℝ) ≠ 0 := by exact_mod_cast (ord_pos k).ne'
    simp [spacePoint,spaceCoordinates,mul_div_cancel₀ _ h,evaluate_coordinates ht]
  continuous_toFun := by unfold spacePoint evaluate; fun_prop
  continuous_invFun := by unfold spaceCoordinates coordinates; fun_prop

lemma basis_period {τ : ℂ} (ht : 0 < τ.im) (k : ℕ) (u : Period) :
    basisHomeo ht k (enter u) = lattice τ k u := by
  change spacePoint τ k _ = _
  simp [spacePoint,enter,lattice_apply,embed_apply,expand,cycle,evaluate]

lemma period_injective {τ : ℂ} (ht : 0 < τ.im) (k : ℕ) :
    Function.Injective (lattice τ k) := by
  intro u v h
  rw [← basis_period ht,← basis_period ht] at h
  have ha := (basisHomeo ht k).injective h
  simpa [enter,Prod.ext_iff] using ha

lemma embed_injective {τ : ℂ} (ht : 0 < τ.im) :
    Function.Injective (embed τ) := by
  have h : lattice τ 0 = embed τ := by
    ext u <;> simp [lattice_apply,embed_apply,expand,orderOfCover,cycle]
  rw [← h]
  exact period_injective ht 0

lemma integer_small (n : ℤ) : ‖(n:ℝ)‖ < 1 ↔ n = 0 := by
  rw [Real.norm_eq_abs,← Int.cast_abs,← Int.cast_one,Int.cast_lt,Int.abs_lt_one_iff]

lemma discrete_periods {τ : ℂ} (ht : 0 < τ.im) (k : ℕ) :
    DiscreteTopology (lattice τ k).range := by
  let b := basisHomeo ht k
  refine discreteTopology_iff_isOpen_singleton_zero.mpr
    ⟨b '' Metric.ball 0 1, b.isOpenMap _ Metric.isOpen_ball, ?_⟩
  ext x
  rw [mem_preimage,mem_singleton_iff,Subtype.ext_iff]
  obtain ⟨v,hv⟩ := x.property
  change lattice τ k v = (x : Plane) at hv
  rw [← hv, ← basis_period ht]
  have h : b 0 = 0 := by
    have hh : enter 0 = 0 := by ext <;> simp [enter]
    rw [← hh]
    exact (basis_period ht k _).trans (map_zero _)
  change b (enter v) ∈ b '' Metric.ball 0 1 ↔ b (enter v) = 0
  rw [b.injective.mem_set_image,Metric.mem_ball,dist_zero_right,
    ← h,b.injective.eq_iff]
  simp only [enter,Prod.norm_def,max_lt_iff,integer_small]
  simp

lemma basis_diff {τ : ℂ} (ht : 0 < τ.im) (k : ℕ) (u v : RealPeriod) :
    basisHomeo ht k (u-v) = basisHomeo ht k u - basisHomeo ht k v := by
  change spacePoint τ k (u-v) = spacePoint τ k u - spacePoint τ k v
  apply Prod.ext <;> simp [spacePoint,evaluate] <;> ring

lemma project_eq (l : PeriodMap) (z w : Plane) :
    project l z = project l w ↔ ∃ u, l u = -z + w := QuotientAddGroup.eq

lemma floor_bound (x : ℝ) : ‖x - ↑⌊x⌋‖ ≤ 1 := by
  change ‖Int.fract x‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (Int.fract_nonneg x)]
  exact (Int.fract_lt_one x).le

lemma fundamental {τ : ℂ} (ht : 0 < τ.im) (k : ℕ) :
    ∃ K : Set Plane, IsCompact K ∧ ∀ z, ∃ u, z + lattice τ k u ∈ K := by
  let b := basisHomeo ht k
  refine ⟨b '' Metric.closedBall 0 1, (isCompact_closedBall _ _).image b.continuous, ?_⟩
  intro z
  obtain ⟨t,rfl⟩ := b.surjective z
  let v : Period := ((⌊t.1.1⌋,⌊t.1.2⌋),(⌊t.2.1⌋,⌊t.2.2⌋))
  refine ⟨-v,t-enter v,?_,?_⟩
  · simp only [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,
      Prod.fst_sub,Prod.snd_sub,enter,v]
    exact ⟨⟨floor_bound _,floor_bound _⟩,floor_bound _,floor_bound _⟩
  · dsimp only [b]
    rw [basis_diff,basis_period,map_neg,sub_eq_add_neg]

lemma compact_torus {τ : ℂ} (ht : 0 < τ.im) (k : ℕ) :
    CompactSpace (Torus (lattice τ k)) := by
  obtain ⟨K,hK,h⟩ := fundamental ht k
  have he : project (lattice τ k) '' K = univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨u,hu⟩ := h z
    refine ⟨_,hu,(project_eq _ _ _).mpr ⟨-u,?_⟩⟩
    rw [map_neg]
    abel
  have hp : Continuous (project (lattice τ k)) := QuotientAddGroup.continuous_mk
  exact ⟨he ▸ hK.image hp⟩

lemma full_periods {τ : ℂ} (ht : 0 < τ.im) (k : ℕ) : fullPeriods (lattice τ k) :=
  ⟨⟨basisHomeo ht k,basis_period ht k⟩,period_injective ht k,compact_torus ht k,
    QuotientAddGroup.mk_surjective.connectedSpace QuotientAddGroup.continuous_mk,discrete_periods ht k⟩

def pencil (τ : ℂ) (i : Label) : Plane →ₗ[ℂ] ℂ where
  toFun z := ![z.1,z.2,z.2-z.1,z.2-τ*z.1] i
  map_add' z w := by fin_cases i <;> simp <;> ring
  map_smul' a z := by fin_cases i <;> simp <;> ring

lemma pencil_apply (τ : ℂ) (i : Label) (z : Plane) :
    pencil τ i z = ![z.1,z.2,z.2-z.1,z.2-τ*z.1] i := rfl

def row (i : Label) (u : Period) : Coeff :=
  ![u.1,u.2,(u.2.1-u.1.1,u.2.2-u.1.2),(u.2.1+u.1.2,u.2.2-u.1.1-u.1.2)] i

lemma row_add (i : Label) (u v : Period) : row i (u+v) = row i u + row i v := by
  fin_cases i <;> ext <;> simp [row] <;> ring

lemma row_cycle {τ : ℂ} (ht : τ^2 = τ-1) (i : Label) (u : Period) :
    pencil τ i (embed τ u) = cycle τ (row i u) := by
  fin_cases i <;> simp [pencil_apply,embed_apply,cycle,row]
  · ring
  linear_combination -(u.1.2 : ℂ) * ht

/-- All four period maps are onto. Thus there is only one component for each slope. -/
lemma row_onto (k : ℕ) (i : Label) (v : Coeff) :
    ∃ u, row i (expand k u) = v := by
  obtain ⟨a,b⟩ := v
  fin_cases i
  · refine ⟨((a,b),(-(k:ℤ)*b,0)),?_⟩
    simp [row,expand,orderOfCover]
    ring
  · exact ⟨((0,0),(a,b)),rfl⟩
  · refine ⟨((-(a+b),0),(-b,b)),?_⟩
    simp [row,expand]
  · refine ⟨((-(a+b),0),(a,-a)),?_⟩
    simp [row,expand]

lemma lattice_values {τ : ℂ} (ht : τ^2 = τ-1) (k : ℕ) (i : Label) :
    range ((pencil τ i) ∘ lattice τ k) = range (cycle τ) := by
  ext z
  simp only [mem_range,Function.comp_apply,lattice_apply,row_cycle ht]
  refine ⟨fun ⟨u,hu⟩ => ⟨_,hu⟩,?_⟩
  rintro ⟨x,rfl⟩
  obtain ⟨u,hu⟩ := row_onto k i x
  exact ⟨u,by rw [hu]⟩

lemma connected_line (l : PeriodMap) (f : Pencil) (i : Label) :
    IsConnected (divisor l f i) := by
  have h : IsConnected ((f i).ker : Set Plane) := by
    have he : range (fun v : (f i).ker => (v : Plane)) = ((f i).ker : Set Plane) := by
      ext v
      exact ⟨fun ⟨w,hw⟩ => hw ▸ w.property,fun h => ⟨⟨v,h⟩,rfl⟩⟩
    rw [← he]
    exact isConnected_range continuous_subtype_val
  exact h.image _ QuotientAddGroup.continuous_mk.continuousOn

lemma line_member (l : PeriodMap) (f : Pencil) (i : Label) (z : Plane) :
    project l z ∈ divisor l f i ↔ f i z ∈ range ((f i) ∘ l) := by
  constructor
  · rintro ⟨w,hw,he⟩
    obtain ⟨v,hv⟩ := (project_eq l _ _).mp he
    change f i w = 0 at hw
    exact ⟨v,by rw [Function.comp_apply,hv,map_add,map_neg,hw,neg_zero,zero_add]⟩
  · rintro ⟨v,hv⟩
    change f i (l v) = f i z at hv
    exact ⟨z-l v,by change f i (z-l v) = 0; rw [map_sub,hv,sub_self],
      (project_eq _ _ _).mpr ⟨v,by abel⟩⟩

/-- Any two rows have unit determinant over the hexagonal period ring. -/
lemma recover_pair {τ : ℂ} (ht : τ^2 = τ-1)
    (S : Set ℂ) (ha : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hs : ∀ x ∈ S, ∀ y ∈ S, x - y ∈ S) (hm : ∀ x ∈ S, τ*x ∈ S)
    (z : Plane) (i j : Label) (hij : i ≠ j)
    (hi : pencil τ i z ∈ S) (hj : pencil τ j z ∈ S) : z.1 ∈ S ∧ z.2 ∈ S := by
  have h03 (hx : z.1 ∈ S) (hx' : z.2-τ*z.1 ∈ S) : z.1 ∈ S ∧ z.2 ∈ S :=
    ⟨hx,by simpa using ha _ hx' _ (hm _ hx)⟩
  have h02 (hx : z.1 ∈ S) (hx' : z.2-z.1 ∈ S) : z.1 ∈ S ∧ z.2 ∈ S :=
    ⟨hx,by simpa using ha _ hx' _ hx⟩
  have h12 (hy : z.2 ∈ S) (hx' : z.2-z.1 ∈ S) : z.1 ∈ S ∧ z.2 ∈ S :=
    ⟨by simpa using hs _ hy _ hx',hy⟩
  have h13 (hy : z.2 ∈ S) (hx' : z.2-τ*z.1 ∈ S) : z.1 ∈ S ∧ z.2 ∈ S := by
    have h : τ*z.1 ∈ S := by simpa using hs _ hy _ hx'
    have he : τ*z.1-τ*(τ*z.1) = z.1 := by linear_combination -z.1 * ht
    exact ⟨he ▸ hs _ h _ (hm _ h),hy⟩
  have h23 (h : z.2-z.1 ∈ S) (h' : z.2-τ*z.1 ∈ S) : z.1 ∈ S ∧ z.2 ∈ S := by
    have he : τ*((z.2-τ*z.1)-(z.2-z.1)) = z.1 := by linear_combination -z.1 * ht
    exact h02 (he ▸ hm _ (hs _ h' _ h)) h
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact ⟨hi,hj⟩
    | exact ⟨hj,hi⟩
    | exact h02 hi hj
    | exact h02 hj hi
    | exact h03 hi hj
    | exact h03 hj hi
    | exact h12 hi hj
    | exact h12 hj hi
    | exact h13 hi hj
    | exact h13 hj hi
    | exact h23 hi hj
    | exact h23 hj hi

lemma transverse {τ : ℂ} (ht : τ^2 = τ-1) (i j : Label) (hij : i ≠ j)
    (z : Plane) (hi : pencil τ i z = 0) (hj : pencil τ j z = 0) : z = 0 := by
  have h := recover_pair ht {0} (by simp) (by simp) (by simp) z i j hij hi hj
  exact Prod.ext h.1 h.2

lemma recover_period {τ : ℂ} (ht : τ^2 = τ-1) (i j : Label) (hij : i ≠ j)
    (z : Plane) (hi : pencil τ i z ∈ range (cycle τ))
    (hj : pencil τ j z ∈ range (cycle τ)) : z ∈ range (embed τ) := by
  have h := recover_pair ht (range (cycle τ)) ?_ ?_ ?_ z i j hij hi hj
  · obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := h
    exact ⟨(a,b),Prod.ext ha hb⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact ⟨a+b,by simp [cycle];ring⟩
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact ⟨a-b,by simp [cycle];ring⟩
  · rintro _ ⟨a,rfl⟩
    refine ⟨(-a.2,a.1+a.2),?_⟩
    simp only [cycle]
    push_cast
    linear_combination -(a.2:ℂ)*ht

def centre (τ : ℂ) (k : ℕ) : Set (Torus (lattice τ k)) := range (project (lattice τ k) ∘ embed τ)

lemma meet {τ : ℂ} (ht : τ^2 = τ-1) (k : ℕ) (i j : Label) (hij : i ≠ j) :
    divisor (lattice τ k) (pencil τ) i ∩ divisor (lattice τ k) (pencil τ) j =
      centre τ k := by
  ext x
  constructor
  · obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
    change project _ z ∈ _ ∩ _ → _
    rw [mem_inter_iff,line_member,line_member,lattice_values ht,lattice_values ht]
    intro h
    obtain ⟨u,rfl⟩ := recover_period ht i j hij z h.1 h.2
    exact ⟨u,rfl⟩
  · rintro ⟨v,rfl⟩
    rw [Function.comp_apply,mem_inter_iff,line_member,line_member,lattice_values ht,
      lattice_values ht,row_cycle ht,row_cycle ht]
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

def difference (k : ℕ) (u : Period) : ℤ := u.1.2-(k:ℤ)*(u.2.1+u.2.2)

lemma expand_range (k : ℕ) (u : Period) :
    (∃ v, expand k v = u) ↔ (orderOfCover k : ℤ) ∣ difference k u := by
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨v.1.2,by simp [difference,expand]⟩
  · rintro ⟨t,ht⟩
    unfold difference at ht
    exact ⟨((u.1.1,t),u.2),by simp [expand,← ht]⟩

lemma same_centre {τ : ℂ} (ht : 0 < τ.im) (k : ℕ) (u v : Period) :
    project (lattice τ k) (embed τ u) = project (lattice τ k) (embed τ v) ↔
      (difference k u : ZMod (orderOfCover k)) = difference k v := by
  rw [project_eq,← map_neg,← map_add]
  simp only [lattice_apply,(embed_injective ht).eq_iff]
  rw [expand_range,← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have he : difference k (-u+v) = -(difference k u)+difference k v := by
    simp [difference]
    ring
  rw [he,Int.cast_add,Int.cast_neg,neg_add_eq_zero]

/-- The common centre is parametrized by the one cyclic residue. -/
lemma centre_card {τ : ℂ} (ht : 0 < τ.im) (k : ℕ) :
    (centre τ k).ncard = orderOfCover k := by
  let m := orderOfCover k
  let : NeZero m := ⟨(ord_pos k).ne'⟩
  let r : ZMod m → Period := fun a => ((0,a.val),(0,0))
  have hr (a : ZMod m) : (difference k (r a) : ZMod m) = a := by
    simp [difference,r]
  let y := fun a => project (lattice τ k) (embed τ (r a))
  have hy (a b : ZMod m) : y a = y b ↔ a = b := by
    change project _ _ = project _ _ ↔ _
    rw [same_centre ht,hr,hr]
  have he : centre τ k = range y := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      refine ⟨(difference k u : ZMod m),?_⟩
      rw [Function.comp_apply]
      unfold y
      rw [same_centre ht,hr]
    · rintro ⟨a,rfl⟩
      exact ⟨r a,rfl⟩
  rw [he,ncard_range_of_injective (fun _ _ => (hy _ _).mp),Nat.card_eq_fintype_card,ZMod.card]

lemma arrangement_ok {τ : ℂ} (h : 0 < τ.im) (ht : τ^2 = τ-1) (k : ℕ) :
    arrangement τ (lattice τ k) (pencil τ) (orderOfCover k) := by
  refine ⟨h,full_periods h k,ord_pos k,fun i =>
    ⟨lattice_values ht k i,connected_line _ _ _,fun z => ?_⟩,centre τ k,centre_card h k,
    fun i j hij => ⟨meet ht k i j hij,transverse ht i j hij⟩⟩
  rw [line_member,lattice_values ht]

def weights (k : ℕ) : Label → ℕ :=
  ![1,k^2,k,orderOfCover k-k]

def qform (k : ℕ) (u v : Period) : ℤ :=
  ∑ i, (weights k i : ℤ) * (row i (expand k u)).2 * (row i (expand k v)).1

def detPair (u v : Coeff) : ℤ := u.1*v.2-u.2*v.1

def reduced (k : ℕ) (u v : Period) : ℤ :=
  detPair u.1 v.1 - (k : ℤ)*(u.1.2*v.2.2-u.2.2*v.1.2) +
    detPair (row 3 (expand k u)) (row 3 (expand k v))

lemma small_weight (k : ℕ) : k ≤ k^2 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) k]

/-- Divisibility of the alternating part on the chosen lattice. -/
lemma alternating (k : ℕ) (u v : Period) :
    qform k v u - qform k u v = (orderOfCover k : ℤ) * reduced k u v := by
  have hk : k ≤ orderOfCover k := Nat.le_succ_of_le (small_weight k)
  simp [qform,weights,reduced,detPair,Fin.sum_univ_succ,row,expand,Int.ofNat_sub hk]
  simp only [orderOfCover,Nat.cast_add,Nat.cast_pow,Nat.cast_one]
  ring

lemma expand_add (k : ℕ) (u v : Period) : expand k (u+v) = expand k u + expand k v := by
  ext <;> simp [expand]
  ring

lemma polarization (k : ℕ) (u v : Period) :
    qform k (u+v) (u+v) = qform k u u + qform k v v + qform k u v + qform k v u := by
  simp only [qform,← Finset.sum_add_distrib,expand_add,row_add,Prod.fst_add,Prod.snd_add]
  exact Finset.sum_congr rfl (fun i _ => by ring)

def correction (k : ℕ) (u : Period) : ℤ := ((k:ℤ)^2 / 2) * qform k u u

/-- The symmetric correction cancels the whole two-cocycle modulo m. -/
lemma correction_add {k : ℕ} (hk : Even k) (u v : Period) :
    qform k u v + correction k (u+v) - correction k u - correction k v =
      (orderOfCover k : ℤ) * (qform k u v + ((k:ℤ)^2/2) * reduced k u v) := by
  have h : 2 * ((k:ℤ)^2/2) + 1 = orderOfCover k := by
    have hd : 2 ∣ (k:ℤ)^2 := by
      obtain ⟨a,ha⟩ := hk
      rw [ha]
      push_cast
      exact ⟨2*(a:ℤ)^2,by ring⟩
    rw [Int.mul_ediv_cancel' hd]
    simp [orderOfCover]
  unfold correction
  rw [polarization]
  linear_combination ((k:ℤ)^2/2) * alternating k u v + qform k u v * h

def jointPhase (τ : ℂ) (k : ℕ) (u : Period) (z : Plane) : ℂ :=
  ∑ i, (weights k i : ℂ) * phase τ (row i (expand k u)) (pencil τ i z)

def factor (τ : ℂ) (k : ℕ) (u : Period) (z : Plane) : ℂ :=
  character ((jointPhase τ k u z + (correction k u : ℂ)) / orderOfCover k)

lemma phase_add (τ : ℂ) (u v : Coeff) (z : ℂ) :
    phase τ (u+v) z = phase τ u (z+cycle τ v) + phase τ v z + (u.2 : ℂ)*v.1 := by
  simp [phase,cycle]
  ring

lemma jointPhase_add {τ : ℂ} (ht : τ^2 = τ-1) (k : ℕ) (u v : Period) (z : Plane) :
    jointPhase τ k (u+v) z = jointPhase τ k u (z+lattice τ k v) +
      jointPhase τ k v z + (qform k u v : ℂ) := by
  simp only [jointPhase,qform,expand_add,row_add,phase_add,map_add,lattice_apply,
    row_cycle ht,Int.cast_sum,Int.cast_mul,Int.cast_natCast,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

lemma descent_law {τ : ℂ} (ht : τ^2 = τ-1) {k : ℕ} (hk : Even k) (u v : Period) (z : Plane) :
    factor τ k (u+v) z = factor τ k u (z+lattice τ k v) * factor τ k v z := by
  have hm : (orderOfCover k : ℂ) ≠ 0 := by exact_mod_cast (ord_pos k).ne'
  obtain ⟨t,he⟩ : ∃ t : ℤ, (qform k u v : ℂ) + correction k (u+v) -
      correction k u - correction k v = (orderOfCover k : ℂ) * t :=
    ⟨qform k u v + ((k:ℤ)^2/2) * reduced k u v,by exact_mod_cast correction_add hk u v⟩
  unfold factor
  rw [← char_add,← mul_one (character (_ + _)),← char_int t,← char_add]
  congr 1
  rw [jointPhase_add ht]
  field_simp
  linear_combination he

lemma power_law (τ : ℂ) (k : ℕ) (u : Period) (z : Plane) :
    factor τ k u z ^ orderOfCover k = character (jointPhase τ k u z) := by
  have hm : (orderOfCover k : ℂ) ≠ 0 := by exact_mod_cast (ord_pos k).ne'
  rw [factor,← char_pow,mul_div_cancel₀ _ hm,char_add,char_int,mul_one]

lemma char_sum (c : Label → ℂ) : character (∑ i, c i) = ∏ i, character (c i) := by
  simp only [character,Finset.sum_mul,exp_sum]

lemma section_translate {τ : ℂ} (ht : τ^2 = τ-1) {h : ℂ → ℂ}
    (hh : thetaDivisor τ h) (k : ℕ) (u : Period) (z : Plane) :
    productSection (pencil τ) (weights k) h (z+lattice τ k u) =
      factor τ k u z ^ orderOfCover k * productSection (pencil τ) (weights k) h z := by
  rw [power_law]
  simp only [productSection,map_add,lattice_apply,row_cycle ht,hh.2.2.2,jointPhase,
    char_sum,char_pow,mul_pow,Finset.prod_mul_distrib]

lemma section_entire {h : ℂ → ℂ} (hh : Differentiable ℂ h) (f : Pencil) (w : Label → ℕ) :
    Differentiable ℂ (productSection f w h) := by
  have hf (i : Label) : Differentiable ℂ (f i) := (f i).toContinuousLinearMap.differentiable
  unfold productSection
  fun_prop

lemma factor_entire (τ : ℂ) (k : ℕ) (u : Period) :
    Differentiable ℂ (factor τ k u) := by
  have hf (i : Label) : Differentiable ℂ (pencil τ i) := (pencil τ i).toContinuousLinearMap.differentiable
  have hc := char_d
  unfold factor jointPhase phase
  fun_prop

lemma have_descent {τ : ℂ} (ht : τ^2 = τ-1) {h : ℂ → ℂ} (hh : thetaDivisor τ h)
    {k : ℕ} (hk : Even k) :
    descent (lattice τ k) (productSection (pencil τ) (weights k) h)
      (orderOfCover k) (factor τ k) := by
  refine ⟨section_entire hh.1 _ _,factor_entire τ k,fun _ _ => char_ne _,?_,
    descent_law ht hk,section_translate ht hh k⟩
  intro z
  have he := descent_law ht hk 0 0 z
  rw [zero_add,map_zero,add_zero] at he
  exact mul_left_cancel₀ (show factor τ k 0 z ≠ 0 from char_ne _)
    (by rw [mul_one]; exact he.symm)

def multipliers (τ : ℂ) (k : ℕ) (u : Period) (z : Plane) : Direction :=
  fun i => character (phase τ (row i (expand k u)) (pencil τ i z))

lemma glue_law {τ : ℂ} (ht : τ^2 = τ-1) {h : ℂ → ℂ} (hh : thetaDivisor τ h)
    (k : ℕ) : gluing (lattice τ k) (components (pencil τ) h) (weights k) (orderOfCover k)
      (multipliers τ k) (factor τ k) := by
  have law (u v : Period) (z : Plane) (i : Label) :
      multipliers τ k (u+v) z i =
        multipliers τ k u (z+lattice τ k v) i * multipliers τ k v z i := by
    simp only [multipliers,lattice_apply,map_add,row_cycle ht,expand_add,row_add,phase_add]
    rw [char_add,char_add,← Int.cast_mul,char_int,mul_one]
  refine ⟨?_,fun _ _ _ => char_ne _,?_,law,?_,?_⟩
  · intro u i
    have hf : Differentiable ℂ (pencil τ i) := (pencil τ i).toContinuousLinearMap.differentiable
    have hc := char_d
    unfold multipliers phase
    fun_prop
  · intro z i
    have he := law 0 0 z i
    rw [zero_add,map_zero,add_zero] at he
    exact mul_left_cancel₀ (show multipliers τ k 0 z i ≠ 0 from char_ne _)
      (by rw [mul_one]; exact he.symm)
  · intro u z
    ext i : 1
    simp only [components,multipliers,lattice_apply,map_add,row_cycle ht,hh.2.2.2,Pi.mul_apply]
  · intro u z
    rw [power_law]
    simp only [jointPhase,char_sum,char_pow,monomial,multipliers]

lemma power_proper {m : ℕ} (hm : 0 < m) : IsProperMap (fun w : ℂ => w^m) := by
  have h : 0 < ((Polynomial.X : Polynomial ℂ)^m).degree := by
    rw [Polynomial.degree_X_pow]
    exact_mod_cast hm
  simpa using Polynomial.isProperMap_eval _ h

def graphMap (a : Label → ℕ) (p : Cone) : Ambient := (p,monomial a p.2)

def rootMap (m : ℕ) : Ambient → Ambient := Prod.map id (fun w : ℂ => w^m)

lemma graph_continuous (a : Label → ℕ) : Continuous (graphMap a) := by
  unfold graphMap monomial
  fun_prop

lemma preimage_graph (a : Label → ℕ) (m : ℕ) (S : Set Cone) (x : Ambient) :
    x ∈ rootMap m ⁻¹' (graphMap a '' S) ↔ x.1 ∈ S ∧ x.2^m = monomial a x.1.2 := by
  constructor
  · rintro ⟨p,hp,h⟩
    have hx : p = x.1 := congrArg Prod.fst h
    subst p
    exact ⟨hp,(congrArg Prod.snd h).symm⟩
  · rintro ⟨hp,he⟩
    exact ⟨x.1,hp,Prod.ext rfl he.symm⟩

/-- A clopen subset has clopen image, and a singleton fibre cannot meet both parts. -/
lemma connected_from_fibre {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (ho : IsOpenMap f) (hc : IsClosedMap f)
    (S : Set Y) (hS : IsConnected S)
    (x : X) (hx : f x ∈ S) (hu : ∀ z, f z = f x → z = x) :
    IsConnected (f ⁻¹' S) := by
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp hS
  have he (A : Set (f ⁻¹' S)) (K : Set X) (hK : Subtype.val ⁻¹' K = A) :
      Subtype.val ⁻¹' (f '' K) = (fun y : (f ⁻¹' S) => (⟨f y.val,y.property⟩ : S)) '' A := by
    subst A
    ext y
    constructor
    · rintro ⟨z,hz,hzy⟩
      exact ⟨⟨z,show f z ∈ S by rw [hzy];exact y.property⟩,hz,Subtype.ext hzy⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,hz,rfl⟩
  have hxA (A : Set (f ⁻¹' S)) (ha : IsClopen A) (hne : A.Nonempty) :
      (⟨x,hx⟩ : (f ⁻¹' S)) ∈ A := by
    let p : (f ⁻¹' S) → S := fun y => ⟨f y.val,y.property⟩
    obtain ⟨U,hU,hue⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp ha.isOpen
    obtain ⟨K,hK,hke⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp ha.isClosed
    have ha' : IsClopen (p '' A) :=
      ⟨(he A K hke) ▸ (hc K hK).preimage continuous_subtype_val,
        (he A U hue) ▸ (ho U hU).preimage continuous_subtype_val⟩
    have hp : (⟨f x,hx⟩ : S) ∈ p '' A := ha'.eq_univ (hne.image p) ▸ mem_univ _
    obtain ⟨z,hz,heq⟩ := hp
    exact show (⟨x,hx⟩ : (f ⁻¹' S)) ∈ A from
      (show z = ⟨x,hx⟩ from Subtype.ext (hu _ (congrArg Subtype.val heq))) ▸ hz
  refine ⟨⟨x,hx⟩,isPreconnected_iff_preconnectedSpace.mpr ?_⟩
  rw [preconnectedSpace_iff_clopen]
  intro A ha
  by_cases heA : A = ∅
  · exact Or.inl heA
  · right
    by_contra h
    exact (hxA (Aᶜ) ha.compl ((ne_univ_iff_exists_notMem A).mp h)) (hxA A ha (nonempty_iff_ne_empty.mpr heA))

lemma graph_subset (H : DataMap) : graphPart H ⊆ blownUp H := by
  intro p hp
  refine ⟨subset_closure hp,?_⟩
  obtain ⟨⟨z,c⟩,⟨hz,hc⟩,rfl⟩ := hp
  exact smul_ne_zero (show c ≠ 0 from hc) (show H z ≠ 0 from hz)

lemma connected_base (H : DataMap) (hc : Continuous H) (hz : (H ⁻¹' {0}).Countable) :
    IsConnected (blownUp H) := by
  have hR : 1 < Module.rank ℝ Plane := by
    rw [rank_prod,Complex.rank_real_complex]
    norm_num
  have hC : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex];norm_num
  have ha := hz.isConnected_compl_of_one_lt_rank hR
  have hb := isConnected_compl_singleton_of_one_lt_rank hC (0:ℂ)
  have hg : IsConnected (graphPart H) := (ha.prod hb).image _
    (continuous_fst.prodMk (continuous_snd.smul (hc.comp continuous_fst))).continuousOn
  exact hg.subset_closure (graph_subset H) (fun _ hp => hp.1)

lemma countable_centres {τ : ℂ} (ht : τ^2 = τ-1) {h : ℂ → ℂ} (hh : thetaDivisor τ h) :
    ((components (pencil τ) h) ⁻¹' {0}).Countable := by
  refine (countable_range (embed τ)).mono ?_
  intro z hz
  change components (pencil τ) h z = 0 at hz
  exact recover_period ht 0 1 (by decide) z ((hh.2.1 _).mp (congrFun hz 0))
    ((hh.2.1 _).mp (congrFun hz 1))

lemma nonempty_branch {τ : ℂ} (ht : 0 < τ.im) {h : ℂ → ℂ} (hh : thetaDivisor τ h)
    (k : ℕ) : ∃ p ∈ blownUp (components (pencil τ) h), monomial (weights k) p.2 = 0 := by
  have hne : (1/2 : ℂ) ∉ range (cycle τ) := by
    rintro ⟨⟨a,b⟩,he⟩
    have him := congrArg Complex.im he
    norm_num [cycle] at him
    have hb : b = 0 := by simpa [ht.ne'] using him
    rw [hb] at he
    norm_num [cycle] at he
    have h2 : 2*a = 1 := by
      have h' : 2*(a:ℂ) = 1 := by rw [he];norm_num
      exact_mod_cast h'
    omega
  let H := components (pencil τ) h
  let z : Plane := (0,1/2)
  have hn : H z ≠ 0 := fun he => hne ((hh.2.1 _).mp (congrFun he 1))
  have h0 : H z 0 = 0 := (hh.2.1 _).mpr ⟨(0,0),by simp [cycle,pencil_apply,z]⟩
  refine ⟨(z,H z),graph_subset _ ⟨(z,1),⟨hn,one_ne_zero⟩,by simp [H]⟩,?_⟩
  exact Finset.prod_eq_zero (Finset.mem_univ 0) (by simp [h0,weights])

lemma connected_upstairs {τ : ℂ} (ht : 0 < τ.im) (he : τ^2 = τ-1)
    {h : ℂ → ℂ} (hh : thetaDivisor τ h) (k : ℕ) :
    ConnectedSpace (upstairs (components (pencil τ) h) (weights k) (orderOfCover k)) := by
  let H := components (pencil τ) h
  have hH : Continuous H := by
    have hd := hh.1.continuous
    have hf (i : Label) : Continuous (pencil τ i) := (pencil τ i).continuous_of_finiteDimensional
    unfold H components
    fun_prop
  let m := orderOfCover k
  let : NeZero m := ⟨(ord_pos k).ne'⟩
  have ho : IsOpenMap (rootMap m) := IsOpenMap.id.prodMap (isOpenQuotientMap_pow m).isOpenMap
  have hc : IsClosedMap (rootMap m) :=
    (isProperMap_id.prodMap (power_proper (ord_pos k))).isClosedMap
  have hb := (connected_base H hH (countable_centres he hh)).image _
    (graph_continuous (weights k)).continuousOn
  obtain ⟨p,hp,h0⟩ := nonempty_branch ht hh k
  have hx : rootMap m (p,0) ∈ graphMap (weights k) '' blownUp H :=
    ⟨p,hp,Prod.ext rfl (h0.trans (zero_pow (NeZero.ne m)).symm)⟩
  have hu (z : Ambient) (hz : rootMap m z = rootMap m (p,0)) : z = (p,0) := by
    have hz' : z.2^m = 0^m := congrArg Prod.snd hz
    rw [zero_pow (NeZero.ne m)] at hz'
    have hzp : z.1 = p := congrArg Prod.fst hz
    exact Prod.ext hzp (eq_zero_of_pow_eq_zero hz')
  have heq : upstairs H (weights k) m =
      rootMap m ⁻¹' (graphMap (weights k) '' blownUp H) :=
    Set.ext fun x => (preimage_graph _ _ _ x).symm
  exact isConnected_iff_connectedSpace.mp
    (heq.symm ▸ connected_from_fibre _ ho hc _ hb _ hx hu)

section Changes
variable {l : PeriodMap} {H : DataMap} {a : Label → ℕ} {m e : ℕ}
  {b : Transitions} {g : RootFactors}

lemma direction_ne {t w : Direction} (h : ∀ i, t i ≠ 0) (hw : w ≠ 0) : t * w ≠ 0 := by
  intro he
  apply hw
  exact funext fun i => (mul_eq_zero.mp (congrFun he i)).resolve_left (h i)

lemma change_continuous (hg : gluing l H a m b g) (u : Period) (c : ℂ) :
    Continuous (moveBase l b u c) := by
  have hb : Continuous (b u) := continuous_pi (fun i => (hg.1 u i).continuous)
  exact (continuous_fst.add continuous_const).prodMk
    (((hb.comp continuous_fst).mul continuous_snd).const_smul c)

lemma change_graph (hg : gluing l H a m b g) (u : Period) {c : ℂ} (hc : c ≠ 0) :
    MapsTo (moveBase l b u c) (graphPart H) (graphPart H) := by
  rintro _ ⟨⟨z,d⟩,⟨hz,hd⟩,rfl⟩
  change H z ≠ 0 at hz
  change d ≠ 0 at hd
  have he := hg.2.2.2.2.1 u z
  have hn : H (z+l u) ≠ 0 := he ▸ direction_ne (hg.2.1 u z) hz
  refine ⟨(z+l u,c*d),⟨hn,mul_ne_zero hc hd⟩,Prod.ext rfl ?_⟩
  change (c*d) • H (z+l u) = c • (b u z * d • H z)
  rw [he,mul_smul,mul_smul_comm]

lemma change_base (hg : gluing l H a m b g) (u : Period) {c : ℂ} (hc : c ≠ 0) :
    MapsTo (moveBase l b u c) (blownUp H) (blownUp H) :=
  fun x hx => ⟨map_mem_closure (change_continuous hg u c) hx.1 (change_graph hg u hc),
    smul_ne_zero hc (direction_ne (hg.2.1 u x.1) hx.2)⟩

lemma homogeneous (a : Label → ℕ) (c : ℂ) (s t : Direction) :
    monomial a (c • (s*t)) = c ^ (∑ i, a i) * monomial a s * monomial a t := by
  simp only [monomial,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,mul_pow,
    Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,mul_assoc]

lemma change_upstairs (hg : gluing l H a m b g) (ha : ∑ i, a i = e*m)
    (u : Period) {c : ℂ} (hc : c ≠ 0) :
    MapsTo (movePoint l b g e u c) (upstairs H a m) (upstairs H a m) := by
  intro x hx
  refine ⟨change_base hg u hc hx.1,?_⟩
  change (c ^ e * g u x.1.1 * x.2)^m = monomial a (c • (b u x.1.1 * x.1.2))
  rw [homogeneous,ha,pow_mul,mul_pow,mul_pow,hx.2,hg.2.2.2.2.2]

lemma change_id (hg : gluing l H a m b g) (hg0 : ∀ z, g 0 z = 1)
    (e : ℕ) (x : Ambient) : movePoint l b g e 0 1 x = x := by
  have hb : b 0 x.1.1 = 1 := funext (hg.2.2.1 x.1.1)
  simp [movePoint,moveBase,hb,hg0]

lemma change_comp (hg : gluing l H a m b g)
    (hcoc : ∀ u v z, g (u+v) z = g u (z+l v) * g v z)
    (e : ℕ) (u v : Period) (c d : ℂ) (x : Ambient) :
    movePoint l b g e u c (movePoint l b g e v d x) = movePoint l b g e (u+v) (c*d) x := by
  have hb : b (u+v) x.1.1 = b u (x.1.1+l v)*b v x.1.1 := funext (hg.2.2.2.1 u v x.1.1)
  apply Prod.ext
  · apply Prod.ext
    · simp only [movePoint,moveBase,map_add]
      abel
    · funext i
      simp only [movePoint,moveBase,hb,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
      ring
  · simp only [movePoint,moveBase,hcoc,mul_pow]
    ring

end Changes

/-- Eliminate the nonzero scalar in the relation by cross multiplication. -/
lemma scale_iff (e : ℕ) {t v : Direction} (ht : t ≠ 0) (hv : v ≠ 0) (w y : ℂ) :
    (∃ c : ℂ, c ≠ 0 ∧ c • t = v ∧ c^e*w = y) ↔
      (∀ i j, v i * t j = t i * v j) ∧ (∀ i, y * t i ^ e = v i ^ e * w) := by
  constructor
  · rintro ⟨c,_,rfl,rfl⟩
    constructor
    · intro i j; simp only [Pi.smul_apply,smul_eq_mul];ring
    · intro i; simp only [Pi.smul_apply,smul_eq_mul,mul_pow];ring
  · rintro ⟨h,h'⟩
    obtain ⟨i,hi⟩ : ∃ i, t i ≠ 0 := by
      by_contra! he
      exact ht (funext he)
    have he : (v i / t i) • t = v := by
      funext j
      rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,div_eq_iff hi,h i j,mul_comm]
    refine ⟨_,fun hn => hv (by rw [← he,hn,zero_smul]),he,?_⟩
    rw [div_pow,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ hi),h' i]

lemma closed_scales {X : Type} [TopologicalSpace X] (e : ℕ)
    {t v : X → Direction} {w y : X → ℂ} (ht : Continuous t) (hv : Continuous v)
    (hw : Continuous w) (hy : Continuous y) (hn : ∀ x, t x ≠ 0) (hn' : ∀ x, v x ≠ 0) :
    IsClosed {x | ∃ c : ℂ, c ≠ 0 ∧ c • t x = v x ∧ c^e * w x = y x} := by
  simp_rw [scale_iff e (hn _) (hn' _)]
  rw [ofPred_and]
  apply IsClosed.inter
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop)

/-- Only finitely many translates can arise for bounded differences. -/
lemma finite_shifts {l : PeriodMap} (hl : fullPeriods l) (K : Set Plane)
    (hK : IsCompact K) : (l ⁻¹' K).Finite := by
  let : DiscreteTopology l.range := hl.2.2.2.2
  have he : IsClosed (l.range : Set Plane) := AddSubgroup.isClosed_of_discrete
  have hf := (he.isClosedEmbedding_subtypeVal.isProperMap.isCompact_preimage hK).finite_of_discrete
  have hi : Function.Injective l.rangeRestrict := fun _ _ h => hl.2.1 (congrArg Subtype.val h)
  exact (hf.preimage (f := l.rangeRestrict) hi.injOn)

section QuotientModel
variable {l : PeriodMap} {H : DataMap} {a : Label → ℕ} {m e : ℕ}
  {b : Transitions} {g : RootFactors}

def related (l : PeriodMap) (b : Transitions) (g : RootFactors) (e : ℕ) (x y : Ambient) :=
  ∃ u c, c ≠ 0 ∧ movePoint l b g e u c x = y

lemma closed_shift (hg : gluing l H a m b g) (hd : ∀ u, Continuous (g u)) (e : ℕ)
    (u : Period) : IsClosed {p : upstairs H a m × upstairs H a m |
      ∃ c, c ≠ 0 ∧ movePoint l b g e u c p.1.val = p.2.val} := by
  let t : (upstairs H a m × upstairs H a m) → Direction := fun p => b u p.1.val.1.1 * p.1.val.1.2
  let w : (upstairs H a m × upstairs H a m) → ℂ := fun p => g u p.1.val.1.1 * p.1.val.2
  have hb : Continuous (b u) := continuous_pi (fun i => (hg.1 u i).continuous)
  have ht : Continuous t := by unfold t; fun_prop
  have hw : Continuous w := by unfold w; fun_prop
  have hs := closed_scales e ht (show Continuous (fun p : (upstairs H a m × upstairs H a m) => p.2.val.1.2) by fun_prop)
    hw (show Continuous (fun p : (upstairs H a m × upstairs H a m) => p.2.val.2) by fun_prop)
    (fun p => direction_ne (hg.2.1 _ _) p.1.property.1.2) (fun p => p.2.property.1.2)
  have he : IsClosed {p : (upstairs H a m × upstairs H a m) | p.1.val.1.1 + l u = p.2.val.1.1} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  convert he.inter hs using 1
  ext p
  constructor
  · rintro ⟨c,hc,h⟩
    have heq := Prod.ext_iff.mp h
    have heq' := Prod.ext_iff.mp heq.1
    exact ⟨heq'.1,c,hc,heq'.2,(mul_assoc _ _ _).symm.trans heq.2⟩
  · rintro ⟨hz,c,hc,ht',hw'⟩
    exact ⟨c,hc,Prod.ext (Prod.ext hz ht') ((mul_assoc _ _ _).trans hw')⟩

lemma relation_closed (hl : fullPeriods l) (hg : gluing l H a m b g)
    (hd : ∀ u, Continuous (g u)) (e : ℕ) :
    IsClosed {p : upstairs H a m × upstairs H a m | related l b g e p.1.val p.2.val} := by
  let d : (upstairs H a m × upstairs H a m) → Plane := fun p => p.2.val.1.1 - p.1.val.1.1
  have hd' : Continuous d := by unfold d;fun_prop
  unfold related
  rw [ofPred_exists]
  refine LocallyFinite.isClosed_iUnion ?_ (closed_shift hg hd e)
  intro x
  let K := Metric.closedBall (d x) 1
  refine ⟨d ⁻¹' K,hd'.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ zero_lt_one),
    (finite_shifts hl K (isCompact_closedBall _ _)).subset ?_⟩
  rintro u ⟨p,⟨c,_,he⟩,hp⟩
  have h : p.1.val.1.1 + l u = p.2.val.1.1 := congrArg (fun x : Ambient => x.1.1) he
  have hf : d p = l u := by unfold d;rw [← h,add_sub_cancel_left]
  exact show l u ∈ K from hf ▸ (show d p ∈ K from hp)

def orbits (H : DataMap) (m : ℕ) (e : ℕ) (hg : gluing l H a m b g)
    (hg0 : ∀ z, g 0 z = 1)
    (hcoc : ∀ u v z, g (u+v) z = g u (z+l v) * g v z) :
    Setoid (upstairs H a m) where
  r x y := related l b g e x.val y.val
  iseqv := by
    refine ⟨fun x => ⟨0,1,one_ne_zero,change_id hg hg0 e _⟩,?_,?_⟩
    · rintro x y ⟨u,c,hc,h⟩
      refine ⟨-u,c⁻¹,inv_ne_zero hc,?_⟩
      rw [← h,change_comp hg hcoc,neg_add_cancel,inv_mul_cancel₀ hc,change_id hg hg0]
    · rintro x y z ⟨u,c,hc,h⟩ ⟨v,d,hd,h'⟩
      refine ⟨v+u,d*c,mul_ne_zero hd hc,?_⟩
      rw [← change_comp hg hcoc,h,h']

lemma continuous_move (hg : gluing l H a m b g) (hd : ∀ u, Continuous (g u)) (e : ℕ)
    (u : Period) (c : ℂ) : Continuous (movePoint l b g e u c) := by
  exact ((change_continuous hg u c).comp continuous_fst).prodMk
    ((continuous_const.mul ((hd u).comp (continuous_fst.comp continuous_fst))).mul
      continuous_snd)

lemma quotient_open (hg : gluing l H a m b g) (hd : ∀ u, Continuous (g u))
    (ha : ∑ i, a i = e*m) (s : Setoid (upstairs H a m))
    (hs : ∀ x y, s.r x y ↔ related l b g e x.val y.val) :
    IsOpenQuotientMap (Quotient.mk s) := by
  refine ⟨Quotient.mk_surjective,continuous_quot_mk,?_⟩
  intro U hU
  apply isOpen_coinduced.mpr
  let shift (u : Period) (c : ℂ) (hc : c ≠ 0) : upstairs H a m → upstairs H a m :=
    fun x => ⟨movePoint l b g e u c x.val,change_upstairs hg ha u hc x.property⟩
  have hsh (u : Period) (c : ℂ) (hc : c ≠ 0) : Continuous (shift u c hc) :=
    ((continuous_move hg hd e u c).comp continuous_subtype_val).subtype_mk _
  have hsat : (Quotient.mk s) ⁻¹' (Quotient.mk s '' U) =
      ⋃ (u : Period) (c : ℂ) (hc : c ≠ 0), shift u c hc ⁻¹' U := by
    ext x
    simp only [mem_preimage,mem_image,mem_iUnion]
    constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨u,c,hc,h⟩ := (hs x y).mp (Quotient.exact he.symm)
      exact ⟨u,c,hc,show shift u c hc x ∈ U by
        rw [show shift u c hc x = y from Subtype.ext h];exact hy⟩
    · rintro ⟨u,c,hc,h⟩
      exact ⟨shift u c hc x,h,(Quotient.sound ((hs x _).mpr ⟨u,c,hc,rfl⟩)).symm⟩
  change IsOpen (Quotient.mk s ⁻¹' (Quotient.mk s '' U))
  rw [hsat]
  exact isOpen_iUnion fun u => isOpen_iUnion fun c => isOpen_iUnion fun hc =>
    hU.preimage (hsh u c hc)

lemma hausdorff_quotient (hl : fullPeriods l) (hg : gluing l H a m b g)
    (hd : ∀ u, Continuous (g u)) (ha : ∑ i, a i = e*m)
    (s : Setoid (upstairs H a m)) (hs : ∀ x y, s.r x y ↔ related l b g e x.val y.val) :
    T2Space (Quotient s) := by
  rw [t2Space_iff_of_isOpenQuotientMap (quotient_open hg hd ha s hs)]
  have he (x y : upstairs H a m) : Quotient.mk s x = Quotient.mk s y ↔
      related l b g e x.val y.val := ⟨fun h => (hs x y).mp (Quotient.exact h),
        fun h => Quotient.sound ((hs x y).mpr h)⟩
  simp_rw [he]
  exact relation_closed hl hg hd e

/-- Every orbit has a representative with bounded base point and direction of norm one. -/
lemma compact_quotient (hm : 0 < m) (hg : gluing l H a m b g)
    (ha : ∑ i, a i = e*m)
    (hK : ∃ K : Set Plane, IsCompact K ∧ ∀ z, ∃ u, z + l u ∈ K)
    (s : Setoid (upstairs H a m)) (hs : ∀ x y, s.r x y ↔ related l b g e x.val y.val) :
    CompactSpace (Quotient s) := by
  obtain ⟨K,hK,hF⟩ := hK
  let S : Set Cone := (K ×ˢ Metric.sphere 0 1) ∩ closure (graphPart H)
  have hS : IsCompact S := (hK.prod (isCompact_sphere _ _)).inter_right isClosed_closure
  let T := rootMap m ⁻¹' (graphMap a '' S)
  have hp : IsProperMap (rootMap m) := isProperMap_id.prodMap (power_proper hm)
  have hT : IsCompact T := hp.isCompact_preimage (hS.image (graph_continuous a))
  have hi : T ⊆ upstairs H a m := by
    intro x hx
    obtain ⟨⟨⟨_,hn⟩,hb⟩,he⟩ := (preimage_graph _ _ _ x).mp hx
    exact ⟨⟨hb,fun h => by simp [h] at hn⟩,he⟩
  let q : T → Quotient s := fun x => Quotient.mk s ⟨x.val,hi x.property⟩
  have hq : Continuous q := continuous_quot_mk.comp (continuous_subtype_val.subtype_mk _)
  have hs' : Function.Surjective q := by
    intro y
    obtain ⟨x,rfl⟩ := Quotient.mk_surjective y
    obtain ⟨u,hu⟩ := hF x.val.1.1
    let v := b u x.val.1.1 * x.val.1.2
    have hv : v ≠ 0 := direction_ne (hg.2.1 _ _) x.property.1.2
    let c := (‖v‖ : ℂ)⁻¹
    have hc : c ≠ 0 := inv_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv))
    let w := movePoint l b g e u c x.val
    have hw : w ∈ upstairs H a m := change_upstairs hg ha u hc x.property
    have hn : w.1.2 ∈ Metric.sphere (0:Direction) 1 := by
      rw [Metric.mem_sphere,dist_zero_right]
      change ‖c • v‖ = 1
      rw [norm_smul]
      simp [c,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hw' : w ∈ T := (preimage_graph _ _ _ w).mpr ⟨⟨⟨hu,hn⟩,hw.1.1⟩,hw.2⟩
    exact ⟨⟨w,hw'⟩,(Quotient.sound ((hs x _).mpr ⟨u,c,hc,rfl⟩)).symm⟩
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT
  exact hs'.compactSpace hq

lemma build_model (hl : fullPeriods l) (hm : 0 < m) (hg : gluing l H a m b g)
    (ha : ∑ i, a i = e*m) (hK : ∃ K : Set Plane, IsCompact K ∧ ∀ z, ∃ u, z + l u ∈ K)
    (hcone : ConnectedSpace (upstairs H a m)) {s : Plane → ℂ} (hd : descent l s m g) :
    compactModel l H a m e b g := by
  let R := orbits H m e hg hd.2.2.2.1 hd.2.2.2.2.1
  have hR (x y : upstairs H a m) : R.r x y ↔ related l b g e x.val y.val := Iff.rfl
  have hc (u : Period) : Continuous (g u) := (hd.2.1 u).continuous
  let : ConnectedSpace (upstairs H a m) := hcone
  exact ⟨R,hR,compact_quotient hm hg ha hK R hR,
    (Quotient.mk_surjective (s := R)).connectedSpace continuous_quot_mk,
    hausdorff_quotient hl hg hc ha R hR⟩

end QuotientModel

def coprimePower (m a : ℕ) : Prop := ∃ b d : ℕ, a*b = m*d+1

/-- Explicit normalization using Bézout exponents. -/
lemma normalize_pair {m a : ℕ} (hm : 0 < m) (ha : 0 < a) (h : coprimePower m a)
    {y w : ℂ} (he : w^m = y^a) : ∃! t : ℂ, t^m = y ∧ t^a = w := by
  obtain ⟨b,d,hd⟩ := h
  by_cases h0 : y = 0
  · subst y
    rw [zero_pow ha.ne'] at he
    have hw := eq_zero_of_pow_eq_zero he
    subst w
    exact ⟨0,⟨zero_pow hm.ne',zero_pow ha.ne'⟩,fun t ht => eq_zero_of_pow_eq_zero ht.1⟩
  have hbm : b*a = m*d+1 := (mul_comm b a).trans hd
  refine ⟨w^b/y^d,⟨?_,?_⟩,?_⟩
  · rw [div_pow,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ h0)),← pow_mul,
      mul_comm b m,pow_mul,he,← pow_mul,hd,pow_succ,← pow_mul, mul_comm d m,mul_comm y]
  · rw [div_pow,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ h0)),← pow_mul,hbm,pow_succ,
      pow_mul,he,← pow_mul,← pow_mul,mul_comm a d,mul_comm w]
  · rintro t ⟨hy,hw⟩
    rw [eq_div_iff (pow_ne_zero _ h0),← hy,← hw,← pow_mul,← pow_mul,hd,pow_succ,mul_comm t]

def cuspMap (m a : ℕ) (t : ℂ) : Plane := (t^m,t^a)

lemma cusp_injective {m a : ℕ} (hm : 0 < m) (ha : 0 < a) (h : coprimePower m a) :
    Function.Injective (cuspMap m a) := by
  intro t u he
  have hv : (u^a)^m = (u^m)^a := by rw [← pow_mul,← pow_mul,mul_comm]
  exact (normalize_pair hm ha h hv).unique
    ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩ ⟨rfl,rfl⟩

lemma cusp_proper {m : ℕ} (hm : 0 < m) (a : ℕ) : IsProperMap (cuspMap m a) := by
  rw [isProperMap_iff_tendsto_cocompact]
  refine ⟨by unfold cuspMap; fun_prop,?_⟩
  simp only [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
  have hp := (isProperMap_iff_tendsto_cocompact.mp (power_proper hm)).2
  simp only [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded] at hp
  exact tendsto_atTop_mono (fun z => by simp [cuspMap,Prod.norm_def]) hp

def normalize (m a : ℕ) : Plane → ℂ := Function.invFun (cuspMap m a)

lemma normalize_unique {m a : ℕ} (hm : 0 < m) (ha : 0 < a) (h : coprimePower m a)
    {y w t : ℂ} (hy : t^m = y) (hw : t^a = w) : normalize m a (y,w) = t := by
  subst y w
  exact Function.leftInverse_invFun (cusp_injective hm ha h) t

lemma normalize_apply {m a : ℕ} (hm : 0 < m) (ha : 0 < a) (h : coprimePower m a)
    {y w : ℂ} (he : w^m = y^a) :
    (normalize m a (y,w))^m = y ∧ (normalize m a (y,w))^a = w := by
  obtain ⟨t,⟨hy,hw⟩,_⟩ := normalize_pair hm ha h he
  rw [normalize_unique hm ha h hy hw]
  exact ⟨hy,hw⟩

lemma normalize_cont {m a : ℕ} (hm : 0 < m) (ha : 0 < a) (h : coprimePower m a) :
    ContinuousOn (normalize m a) {p : Plane | p.2 ^ m = p.1 ^ a} := by
  have hc := cusp_proper hm a
  have hi := Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hc.continuous
    (cusp_injective hm ha h) hc.isClosedMap
  apply hi.isEmbedding.isInducing.continuousOn_iff.mpr
  exact continuousOn_id.congr (fun p hp =>
    Prod.ext (normalize_apply hm ha h hp).1 (normalize_apply hm ha h hp).2)

lemma nonzero_fibres {m : ℕ} (hm : 0 < m) (z : ℂ) (hz : z ≠ 0) :
    {w : ℂ | w^m = z}.ncard = m := by
  classical
  have hw := Complex.isPrimitiveRoot_exp m hm.ne'
  have he : {w : ℂ | w^m = z} = (↑(Polynomial.nthRoots m z).toFinset : Set ℂ) := by
    ext x
    rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_nthRoots hm]
    rfl
  rw [he,ncard_coe_finset,Multiset.toFinset_card_of_nodup (hw.nthRoots_nodup hz),
    hw.card_nthRoots,if_pos (IsAlgClosed.exists_pow_nat_eq z hm)]

lemma analytic_linear (f : Plane →ₗ[ℂ] ℂ) : ContDiff ℂ ω f :=
  f.toContinuousLinearMap.contDiff

def unitAt (h : ℂ → ℂ) (f : Pencil) (o z : Plane) (i : Label) : ℂ :=
  dslope h (f i o) (f i z)

def atCentre (h : ℂ → ℂ) (f : Pencil) (o : Plane) : Prop := ∀ i, h (f i o) = 0

def goodUnits (h : ℂ → ℂ) (f : Pencil) (o z : Plane) : Prop :=
  ∀ i, unitAt h f o z i ≠ 0

lemma analytic_unit {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (f : Pencil) (o : Plane) (i : Label) : ContDiff ℂ ω (fun z => unitAt h f o z i) := by
  have hd : Differentiable ℂ (dslope h (f i o)) := by
    rw [← differentiableOn_univ,Complex.differentiableOn_dslope Filter.univ_mem]
    exact hh.differentiableOn
  exact hd.contDiff.comp (analytic_linear _)

lemma analytic_units {h : ℂ → ℂ} (hh : Differentiable ℂ h)
    (f : Pencil) (o : Plane) : ContDiff ℂ ω (unitAt h f o) :=
  contDiff_pi.mpr (analytic_unit hh f o)

lemma unit_factor {h : ℂ → ℂ} {f : Pencil} {o : Plane} (ho : atCentre h f o)
    (z : Plane) (i : Label) : f i (z-o) * unitAt h f o z i = h (f i z) := by
  rw [map_sub,unitAt,← smul_eq_mul,sub_smul_dslope,ho,sub_zero]

lemma unit_ok {τ : ℂ} {h : ℂ → ℂ} (hh : thetaDivisor τ h)
    {f : Pencil} {o : Plane} (ho : atCentre h f o) (z : Plane) (i : Label)
    (hz : h (f i z) = 0 → f i z = f i o) : unitAt h f o z i ≠ 0 := by
  intro he
  have hz' : h (f i z) = 0 := by rw [← unit_factor ho,he,mul_zero]
  unfold unitAt at he
  rw [hz hz',dslope_same] at he
  obtain ⟨a,ha⟩ := (hh.2.1 _).mp (ho i)
  rw [← ha] at he
  exact hh.2.2.1 a he

/-- Find a period point through which all the vanishing lifted lines pass. -/
lemma choose_centre {τ : ℂ} (ht : τ^2 = τ-1) {h : ℂ → ℂ} (hh : thetaDivisor τ h)
    (z : Plane) : ∃ o, atCentre h (pencil τ) o ∧ goodUnits h (pencil τ) o z := by
  have centre_ok (u : Period) : atCentre h (pencil τ) (embed τ u) := by
    intro i
    rw [row_cycle ht]
    exact (hh.2.1 _).mpr ⟨_,rfl⟩
  by_cases h2 : ∃ i j, i ≠ j ∧ h (pencil τ i z) = 0 ∧ h (pencil τ j z) = 0
  · obtain ⟨i,j,hij,hi,hj⟩ := h2
    obtain ⟨u,rfl⟩ := recover_period ht i j hij z ((hh.2.1 _).mp hi) ((hh.2.1 _).mp hj)
    exact ⟨_,centre_ok u,fun s => unit_ok hh (centre_ok u) _ s (fun _ => rfl)⟩
  by_cases h1 : ∃ i, h (pencil τ i z) = 0
  · obtain ⟨i,hi⟩ := h1
    obtain ⟨v,hv⟩ := (hh.2.1 _).mp hi
    obtain ⟨u,hu⟩ := row_onto 0 i v
    refine ⟨_,centre_ok (expand 0 u),fun j => unit_ok hh (centre_ok (expand 0 u)) _ j ?_⟩
    intro hj
    have hij : i = j := by_contra fun hn => h2 ⟨i,j,hn,hi,hj⟩
    rw [← hij,row_cycle ht,hu,hv]
  exact ⟨_,centre_ok 0,fun i => unit_ok hh (centre_ok 0) _ i
    (fun hi => (h1 ⟨i,hi⟩).elim)⟩

lemma open_units {h : ℂ → ℂ} (hh : Differentiable ℂ h) (f : Pencil) (o : Plane) :
    IsOpen {z | goodUnits h f o z} := by
  simp only [goodUnits,ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_ne.preimage (analytic_unit hh f o i).continuous

structure Frame (f : Pencil) where
  o : Plane
  p : Label
  q : Label
  ne : p ≠ q
  inv : Plane →ₗ[ℂ] Plane
  h1 : ∀ u, f p (inv u) = u.1
  h2 : ∀ u, f q (inv u) = u.2
  hi : ∀ z, inv (f p z,f q z) = z

def frame {τ : ℂ} (ht : τ^2 = τ-1) (o : Plane) (p q : Label) (hpq : p ≠ q) :
    Frame (pencil τ) := by
  let D := (pencil τ p).prod (pencil τ q)
  have hd : Function.Injective D :=
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun z he =>
      transverse ht p q hpq z (congrArg Prod.fst he) (congrArg Prod.snd he)))
  let E := LinearEquiv.ofBijective D ⟨hd,LinearMap.injective_iff_surjective.mp hd⟩
  exact ⟨o,p,q,hpq,E.symm.toLinearMap,
    fun v => congrArg Prod.fst (E.apply_symm_apply v),
    fun v => congrArg Prod.snd (E.apply_symm_apply v),
    fun z => E.symm_apply_apply z⟩

section FrameCoordinates
variable {f : Pencil} (F : Frame f) (h : ℂ → ℂ)

def axis (r : ℂ) : Plane := F.inv (1,r)
def baseCoord (u : Plane) : Plane := F.o + u.1 • axis F u.2

def dirCoord (u : Plane) (i : Label) : ℂ :=
  f i (axis F u.2) * unitAt h f F.o (baseCoord F u) i

def coneCoord (u : Plane) : Cone := (baseCoord F u,dirCoord F h u)

def ratio (x : Cone) (i : Label) := x.2 i / unitAt h f F.o x.1 i
def readBase (x : Cone) : Plane :=
  (f F.p (x.1-F.o),ratio F h x F.q / ratio F h x F.p)

def goodOpen (x : Cone) : Prop := goodUnits h f F.o x.1 ∧ x.2 F.p ≠ 0

lemma analytic_coord : ContDiff ℂ ω (baseCoord F) := by
  have hD : ContDiff ℂ ω F.inv := F.inv.toContinuousLinearMap.contDiff
  unfold baseCoord axis
  fun_prop

lemma analytic_dir (hh : Differentiable ℂ h) : ContDiff ℂ ω (dirCoord F h) := by
  have hD : ContDiff ℂ ω F.inv := F.inv.toContinuousLinearMap.contDiff
  have hf (i : Label) := analytic_linear (f i)
  have hg (i : Label) := analytic_unit hh f F.o i
  have hb := analytic_coord F
  apply contDiff_pi.mpr
  intro i
  exact (by
    change ContDiff ℂ ω (fun u : Plane =>
      f i (F.inv (1,u.2)) * unitAt h f F.o (baseCoord F u) i)
    exact ((hf i).comp (hD.comp (contDiff_const.prodMk contDiff_snd))).mul ((hg i).comp hb))

lemma analytic_cone (hh : Differentiable ℂ h) : ContDiff ℂ ω (coneCoord F h) :=
  (analytic_coord F).prodMk (analytic_dir F h hh)

lemma ratio_ne {x : Cone} (hx : goodOpen F h x) : ratio F h x F.p ≠ 0 :=
  div_ne_zero hx.2 (hx.1 _)

lemma analytic_ratio (hh : Differentiable ℂ h) {x : Cone} (hx : goodOpen F h x) (i : Label) :
    ContDiffAt ℂ ω (fun y => ratio F h y i) x := by
  have hu : ContDiff ℂ ω (fun y : Cone => unitAt h f F.o y.1 i) :=
    (analytic_unit hh f F.o i).comp contDiff_fst
  have ht : ContDiff ℂ ω (fun y : Cone => y.2) := contDiff_snd
  exact ((contDiffAt_pi.mp ht.contDiffAt) i).div hu.contDiffAt (hx.1 i)

lemma analytic_read (hh : Differentiable ℂ h) {x : Cone} (hx : goodOpen F h x) :
    ContDiffAt ℂ ω (readBase F h) x :=
  ((analytic_linear (f F.p)).contDiffAt.comp x (contDiffAt_fst.sub contDiffAt_const)).prodMk
    ((analytic_ratio F h hh hx F.q).div (analytic_ratio F h hh hx F.p) (ratio_ne F h hx))

lemma good_open (hh : Differentiable ℂ h) : IsOpen {x | goodOpen F h x} :=
  ((open_units hh f F.o).preimage continuous_fst).inter
    (isOpen_ne.preimage ((continuous_apply F.p).comp continuous_snd))

lemma axis_p (y : ℂ) : f F.p (axis F y) = 1 := F.h1 _
lemma axis_q (y : ℂ) : f F.q (axis F y) = y := F.h2 _

lemma base_p (u : Plane) : f F.p (baseCoord F u-F.o) = u.1 := by
  rw [baseCoord,add_sub_cancel_left,map_smul,axis_p,smul_eq_mul,mul_one]

lemma dir_p (u : Plane) : dirCoord F h u F.p = unitAt h f F.o (baseCoord F u) F.p := by
  rw [dirCoord,axis_p,one_mul]

lemma dir_q (u : Plane) :
    dirCoord F h u F.q = u.2 * unitAt h f F.o (baseCoord F u) F.q := by
  rw [dirCoord,axis_q]

lemma cone_factor (ho : atCentre h f F.o) (u : Plane) :
    components f h (baseCoord F u) = u.1 • dirCoord F h u := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul,dirCoord]
  change h (f i (baseCoord F u)) = _
  rw [← unit_factor ho,show baseCoord F u - F.o = u.1 • axis F u.2 by
    rw [baseCoord,add_sub_cancel_left],map_smul,smul_eq_mul,mul_assoc]

lemma scale_ratio (u : Plane) (hu : goodUnits h f F.o (baseCoord F u)) (c : ℂ) (i : Label) :
    ratio F h (baseCoord F u, c • dirCoord F h u) i = c * f i (axis F u.2) := by
  simp only [ratio,Pi.smul_apply,smul_eq_mul,dirCoord]
  rw [div_eq_iff (hu i),mul_assoc]

lemma read_scale (u : Plane) (hu : goodUnits h f F.o (baseCoord F u)) {c : ℂ} (hc : c ≠ 0) :
    readBase F h (baseCoord F u, c • dirCoord F h u) = u := by
  simp only [readBase,scale_ratio F h u hu,axis_q,axis_p,base_p,mul_one,mul_div_cancel_left₀ _ hc]

lemma graph_rec (ho : atCentre h f F.o) (x : Cone)
    (hx : x ∈ graphPart (components f h)) (hg : goodOpen F h x) :
    (baseCoord F (readBase F h x),ratio F h x F.p • dirCoord F h (readBase F h x)) = x := by
  obtain ⟨⟨z,c⟩,⟨_,hc⟩,rfl⟩ := hx
  change c ≠ 0 at hc
  change goodOpen F h (z,c • components f h z) at hg
  have hr (i : Label) : ratio F h (z,c • components f h z) i = c * f i (z-F.o) := by
    simp only [ratio,Pi.smul_apply,smul_eq_mul,components]
    rw [div_eq_iff (hg.1 i),mul_assoc,unit_factor ho]
  have hn := ratio_ne F h hg
  rw [hr] at hn
  have hp : f F.p (z-F.o) ≠ 0 := right_ne_zero_of_mul hn
  let u : Plane := (f F.p (z-F.o),f F.q (z-F.o)/f F.p (z-F.o))
  have he : readBase F h (z,c • components f h z) = u := by
    simp only [readBase,hr,mul_div_mul_left _ _ hc,u]
  have hb : baseCoord F u = z := by
    have hu : u.1 • ((1,u.2) : Plane) = (f F.p (z-F.o),f F.q (z-F.o)) := by
      exact Prod.ext (mul_one _) (mul_div_cancel₀ _ hp)
    rw [baseCoord,axis,← map_smul,hu,F.hi,add_sub_cancel]
  have hH := cone_factor F h ho u
  rw [hb] at hH
  change (baseCoord F (readBase F h (z,c • components f h z)),
    ratio F h (z,c • components f h z) F.p • dirCoord F h (readBase F h (z,c • components f h z))) =
      (z,c • components f h z)
  rw [he,hr,hb,hH,mul_smul]

/-- Extend the affine reconstruction to all exceptional directions by continuity. -/
lemma recover_cone (hh : Differentiable ℂ h) (ho : atCentre h f F.o)
    (x : Cone) (hx : x ∈ blownUp (components f h)) (hg : goodOpen F h x) :
    (baseCoord F (readBase F h x),ratio F h x F.p • dirCoord F h (readBase F h x)) = x := by
  let S := graphPart (components f h)
  have : (𝓝[S] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx.1
  have hu := (analytic_read F h hh hg).continuousAt
  have hr := (analytic_ratio F h hh hg F.p).continuousAt
  have hd := ((analytic_dir F h hh).continuous.continuousAt.comp hu)
  have hb := ((analytic_coord F).continuous.continuousAt.comp hu)
  have hc : ContinuousAt (fun y => (baseCoord F (readBase F h y),
      ratio F h y F.p • dirCoord F h (readBase F h y))) x := hb.prodMk (hr.smul hd)
  refine tendsto_nhds_unique_of_eventuallyEq (hc.continuousWithinAt (s := S))
    (continuousAt_id.continuousWithinAt (s := S)) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      ((good_open F h hh).mem_nhds hg)] with y hy hy'
  exact graph_rec F h ho y hy hy'

lemma graph_coord (ho : atCentre h f F.o) (u : Plane) (hn : u.1 ≠ 0)
    (hd : dirCoord F h u ≠ 0) : coneCoord F h u ∈ graphPart (components f h) := by
  have he := cone_factor F h ho u
  have h0 : components f h (baseCoord F u) ≠ 0 := he ▸ smul_ne_zero hn hd
  refine ⟨(baseCoord F u,u.1⁻¹),⟨h0,inv_ne_zero hn⟩,Prod.ext rfl ?_⟩
  change u.1⁻¹ • components f h (baseCoord F u) = dirCoord F h u
  rw [he,inv_smul_smul₀ hn]

lemma dir_ne (u : Plane) (hu : goodUnits h f F.o (baseCoord F u)) : dirCoord F h u ≠ 0 := by
  intro he
  exact hu F.p ((dir_p F h u).symm.trans (congrFun he F.p))

lemma forward_cone (hh : Differentiable ℂ h) (ho : atCentre h f F.o) (u : Plane)
    (hu : goodUnits h f F.o (baseCoord F u)) : coneCoord F h u ∈ blownUp (components f h) := by
  have hd := dir_ne F h u hu
  by_cases hn : u.1 ≠ 0
  · exact graph_subset _ (graph_coord F h ho u hn hd)
  obtain ⟨x,y⟩ := u
  change ¬ x ≠ 0 at hn
  have hx := not_not.mp hn
  subst x
  have hc : Continuous (fun t : ℂ => coneCoord F h (t,y)) :=
    (analytic_cone F h hh).continuous.comp (continuous_id.prodMk continuous_const)
  have ht : Tendsto (fun t : ℂ => coneCoord F h (t,y)) (𝓝[≠] 0) (𝓝 (coneCoord F h (0,y))) :=
    hc.continuousAt.continuousWithinAt
  refine ⟨mem_closure_of_tendsto ht ?_,hd⟩
  have he : ∀ᶠ t in 𝓝[≠] (0:ℂ), dirCoord F h (t,y) ≠ 0 :=
    (continuous_snd.continuousAt.tendsto.comp ht).eventually_ne hd
  filter_upwards [self_mem_nhdsWithin,he] with t ht' ht''
  exact graph_coord F h ho (t,y) ht' ht''

lemma direction_pattern {x : Cone} (hh : Differentiable ℂ h) (ho : atCentre h f F.o)
    (hx : x ∈ blownUp (components f h)) (hg : goodOpen F h x) (i : Label) :
    x.2 i = ratio F h x F.p * (f i (axis F (readBase F h x).2) *
      unitAt h f F.o (baseCoord F (readBase F h x)) i) := by
  exact (congrFun (congrArg Prod.snd (recover_cone F h hh ho x hx hg)) i).symm

end FrameCoordinates

/-- Two vanishing direction coordinates would kill a nonzero tangent vector. -/
lemma unique_zero {τ : ℂ} (ht : τ^2 = τ-1) {h : ℂ → ℂ} (hh : thetaDivisor τ h)
    (x : Cone) (hx : x ∈ blownUp (components (pencil τ) h)) (i j : Label)
    (hi : x.2 i = 0) (hj : x.2 j = 0) : i = j := by
  obtain ⟨o,ho,hu⟩ := choose_centre ht hh x.1
  obtain ⟨p,hp⟩ : ∃ p, x.2 p ≠ 0 := by
    by_contra! he
    exact hx.2 (funext he)
  let F := frame ht o p i (fun he => hp (he ▸ hi))
  have hg : goodOpen F h x := ⟨hu,hp⟩
  let u := readBase F h x
  have hv := congrArg Prod.fst (recover_cone F h hh.1 ho x hx hg)
  change baseCoord F u = x.1 at hv
  have hz (t : Label) (ht' : x.2 t = 0) : pencil τ t (axis F u.2) = 0 := by
    have ht'' := (direction_pattern F h hh.1 ho hx hg t).symm.trans ht'
    have hn : unitAt h (pencil τ) F.o (baseCoord F u) t ≠ 0 := hv ▸ hu t
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ht'').resolve_left (ratio_ne F h hg))).resolve_right hn
  by_contra hij
  have h0 := transverse ht i j hij _ (hz i hi) (hz j hj)
  have h1 := axis_p F u.2
  rw [h0,map_zero] at h1
  exact zero_ne_one h1

lemma pick_frame {τ : ℂ} (ht : τ^2 = τ-1) {h : ℂ → ℂ} (hh : thetaDivisor τ h)
    (x : Cone) (hx : x ∈ blownUp (components (pencil τ) h)) :
    ∃ F : Frame (pencil τ), atCentre h (pencil τ) F.o ∧ goodOpen F h x ∧
      ∀ i, i ≠ F.q → x.2 i ≠ 0 := by
  obtain ⟨o,ho,hu⟩ := choose_centre ht hh x.1
  obtain ⟨p,hp⟩ : ∃ p, x.2 p ≠ 0 := by
    by_contra! he
    exact hx.2 (funext he)
  by_cases ha : ∃ q, x.2 q = 0
  · obtain ⟨q,hq⟩ := ha
    refine ⟨frame ht o p q (fun he => hp (he ▸ hq)),ho,⟨hu,hp⟩,fun i hi he => ?_⟩
    exact hi (unique_zero ht hh x hx i q he hq)
  obtain ⟨q,hq⟩ := exists_ne p
  exact ⟨frame ht o p q (Ne.symm hq),ho,⟨hu,hp⟩,fun i _ he => ha ⟨i,he⟩⟩

lemma small_neighborhood {l : PeriodMap} (hl : fullPeriods l) (x : Plane) :
    ∃ V : Set Plane, IsOpen V ∧ x ∈ V ∧
      ∀ z ∈ V, ∀ u, z + l u ∈ V → u = 0 := by
  let : DiscreteTopology l.range := hl.2.2.2.2
  obtain ⟨W,hW,he⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp
    (isOpen_discrete ({0} : Set l.range))
  have h0 : (0 : Plane) ∈ W := by
    exact (Set.ext_iff.mp he 0).mpr (mem_singleton _)
  have ho : IsOpen {p : Plane × Plane | p.2 - p.1 ∈ W} :=
    hW.preimage (continuous_snd.sub continuous_fst)
  obtain ⟨U,V,hU,hx,hV,hy,h⟩ := mem_nhds_prod_iff'.mp
    (ho.mem_nhds (show (x,x) ∈ _ by simpa using h0))
  refine ⟨U ∩ V,hU.inter hV,⟨hx,hy⟩,fun z hz u hu => ?_⟩
  have hu' : z + l u - z ∈ W := h (show (z,z+l u) ∈ U ×ˢ V from ⟨hz.1,hu.2⟩)
  rw [add_sub_cancel_left] at hu'
  have hx' : l.rangeRestrict u ∈ ({0} : Set l.range) := he ▸ hu'
  have hu0 : l u = 0 := congrArg Subtype.val (show l.rangeRestrict u = 0 from hx')
  exact hl.2.1 (hu0.trans (map_zero l).symm)

def regularWeights (m e : ℕ) (a : Label → ℕ) :=
  1 < m ∧ (∑ i, a i) = e*m ∧ ∀ i, 0 < a i ∧ a i < m ∧ coprimePower m (a i)

/-- A holomorphic choice of root on a rotated slit plane. -/
def rootValue (m : ℕ) (r z : ℂ) : ℂ := r * exp (log (z/r^m)/(m:ℂ))

lemma root_power {m : ℕ} (hm : 0 < m) {r z : ℂ} (hr : r ≠ 0)
    (hz : z/r^m ∈ slitPlane) : rootValue m r z ^ m = z := by
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [rootValue,mul_pow,← exp_nat_mul,mul_div_cancel₀ _ hm',
    exp_log (slitPlane_ne_zero hz),mul_div_cancel₀ _ (pow_ne_zero _ hr)]

lemma root_ne {m : ℕ} {r : ℂ} (hr : r ≠ 0) (z : ℂ) : rootValue m r z ≠ 0 :=
  mul_ne_zero hr (exp_ne_zero _)

lemma analytic_root {m : ℕ} {r z : ℂ} (hz : z/r^m ∈ slitPlane) :
    ContDiffAt ℂ ω (rootValue m r) z := by
  have h1 : ContDiffAt ℂ ω (fun u : ℂ => log (u/r^m)) z :=
    (Complex.contDiffAt_log hz).comp z (contDiffAt_id.div_const (r^m))
  unfold rootValue
  have he : ContDiff ℂ ω Complex.exp := differentiable_exp.contDiff
  exact contDiffAt_const.mul (he.contDiffAt.comp _ (h1.div_const _))

section PowerPatch
variable {f : Pencil} (F : Frame f) (h : ℂ → ℂ) (a : Label → ℕ)

def otherFactor (u : Plane) (i : Label) : ℂ :=
  if i = F.q then unitAt h f F.o (baseCoord F u) i else dirCoord F h u i

def unitProduct (u : Plane) : ℂ := monomial a (otherFactor F h u)

lemma analytic_product (hh : Differentiable ℂ h) : ContDiff ℂ ω (unitProduct F h a) := by
  unfold unitProduct monomial
  apply contDiff_prod
  intro i _
  apply ContDiff.pow
  unfold otherFactor
  by_cases he : i = F.q
  · simp only [if_pos he]
    exact (analytic_unit hh f F.o i).comp (analytic_coord F)
  · simp only [if_neg he]
    exact contDiff_pi.mp (analytic_dir F h hh) i

lemma monomial_split (u : Plane) :
    monomial a (dirCoord F h u) = u.2 ^ a F.q * unitProduct F h a u := by
  have he (i : Label) : dirCoord F h u i ^ a i =
      (if F.q = i then u.2 ^ a F.q else (1:ℂ)) * otherFactor F h u i ^ a i := by
    by_cases hi : i = F.q
    · subst i
      simp [otherFactor,dir_q,mul_pow]
    · simp [otherFactor,hi,Ne.symm hi]
  simp only [monomial,unitProduct,he,Finset.prod_mul_distrib]
  simp

lemma choice_nonzero {x : Cone} (hh : Differentiable ℂ h) (ho : atCentre h f F.o)
    (hx : x ∈ blownUp (components f h)) (hg : goodOpen F h x)
    (hn : ∀ i, i ≠ F.q → x.2 i ≠ 0) : unitProduct F h a (readBase F h x) ≠ 0 := by
  have he := recover_cone F h hh ho x hx hg
  unfold unitProduct monomial
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply pow_ne_zero
  unfold otherFactor
  split_ifs with hi
  · have h1 : baseCoord F (readBase F h x) = x.1 := congrArg Prod.fst he
    rw [h1]
    exact hg.1 _
  · have h2 : ratio F h x F.p * dirCoord F h (readBase F h x) i = x.2 i :=
      congrFun (congrArg Prod.snd he) i
    exact right_ne_zero_of_mul (h2.symm ▸ hn i hi)

end PowerPatch

structure Patch (l : PeriodMap) (f : Pencil) (h : ℂ → ℂ) where
  F : Frame f
  centre : atCentre h f F.o
  V : Set Plane
  op : IsOpen V
  unique : ∀ z ∈ V, ∀ u, z + l u ∈ V → u = 0
  r : ℂ
  nr : r ≠ 0

section LocalModels

variable {l : PeriodMap} {f : Pencil} {h : ℂ → ℂ} (P : Patch l f h)
  (a : Label → ℕ) (m : ℕ)

def strip : Set Plane :=
  {u | baseCoord P.F u ∈ P.V ∧ goodUnits h f P.F.o (baseCoord P.F u) ∧
    unitProduct P.F h a u/P.r^m ∈ slitPlane}

def branchUnit (u : Plane) := rootValue m P.r (unitProduct P.F h a u)

def downCoord (s : Plane) : Plane := (s.1,s.2^m)

def domain : Set Plane := downCoord m ⁻¹' strip P a m

def liftPoint (s : Plane) : Ambient :=
  (coneCoord P.F h (downCoord m s),s.2^a P.F.q * branchUnit P a m (downCoord m s))

lemma strip_open (hh : Differentiable ℂ h) : IsOpen (strip P a m) := by
  have hb := (analytic_coord P.F).continuous
  exact (P.op.preimage hb).inter (((open_units hh f P.F.o).preimage hb).inter
    (isOpen_slitPlane.preimage ((analytic_product P.F h a hh).continuous.div_const _)))

lemma down_analytic : ContDiff ℂ ω (downCoord m) := by unfold downCoord; fun_prop

lemma domain_open (hh : Differentiable ℂ h) : IsOpen (domain P a m) :=
  (strip_open P a m hh).preimage (down_analytic m).continuous

lemma unit_power (hm : 0 < m) {u : Plane} (hu : u ∈ strip P a m) :
    branchUnit P a m u ^ m = unitProduct P.F h a u := root_power hm P.nr hu.2.2

lemma unit_ne (u : Plane) : branchUnit P a m u ≠ 0 := root_ne P.nr _

lemma unit_smooth (hh : Differentiable ℂ h) {u : Plane} (hu : u ∈ strip P a m) :
    ContDiffAt ℂ ω (branchUnit P a m) u :=
  (analytic_root hu.2.2).comp u (analytic_product _ _ _ hh).contDiffAt

lemma lift_smooth (hh : Differentiable ℂ h) {s : Plane} (hs : s ∈ domain P a m) :
    ContDiffAt ℂ ω (liftPoint P a m) s :=
  ((analytic_cone P.F h hh).comp (down_analytic m)).contDiffAt.prodMk
    ((contDiffAt_snd.pow _).mul ((unit_smooth P a m hh hs).comp s
      (down_analytic m).contDiffAt))

lemma lift_in (hh : Differentiable ℂ h) (hm : 0 < m) {s : Plane} (hs : s ∈ domain P a m) :
    liftPoint P a m s ∈ upstairs (components f h) a m := by
  change downCoord m s ∈ strip P a m at hs
  refine ⟨forward_cone P.F h hh P.centre _ hs.2.1,?_⟩
  change (s.2^a P.F.q * branchUnit P a m (downCoord m s))^m =
    monomial a (dirCoord P.F h (downCoord m s))
  rw [mul_pow,unit_power P a m hm hs,monomial_split,← pow_mul,mul_comm (a P.F.q) m,pow_mul]
  rfl

lemma no_extra_zero (hm : 0 < m) (hw : ∀ i, 0 < a i)
    {u : Plane} (hu : u ∈ strip P a m) (i : Label) (hi : i ≠ P.F.q) :
    dirCoord P.F h u i ≠ 0 := by
  intro he
  have hz : unitProduct P.F h a u = 0 := by
    unfold unitProduct monomial
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [otherFactor,if_neg hi,he,zero_pow (hw i).ne'])
  exact pow_ne_zero m (unit_ne P a m u) ((unit_power P a m hm hu).trans hz)

lemma lift_good {s : Plane} (hs : s ∈ domain P a m) :
    goodOpen P.F h (liftPoint P a m s).1 := by
  change downCoord m s ∈ strip P a m at hs
  refine ⟨hs.2.1,?_⟩
  change dirCoord P.F h (downCoord m s) P.F.p ≠ 0
  rw [dir_p]
  exact hs.2.1 _

def admission : Set Ambient := {x | goodOpen P.F h x.1 ∧ readBase P.F h x.1 ∈ strip P a m}

def reading (e : ℕ) (x : Ambient) : Plane :=
  let u := readBase P.F h x.1
  (u.2,x.2 / (ratio P.F h x.1 P.F.p ^ e * branchUnit P a m u))

def extract (e : ℕ) (x : Ambient) : Plane :=
  ((readBase P.F h x.1).1,normalize m (a P.F.q) (reading P a m e x))

def rescale (e : ℕ) (c : ℂ) (x : Ambient) : Ambient :=
  ((x.1.1,c • x.1.2),c^e*x.2)

lemma admission_open (hh : Differentiable ℂ h) : IsOpen (admission P a m) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h1 := ((good_open P.F h hh).preimage
    (continuous_fst (X := Cone) (Y := ℂ))).mem_nhds hx.1
  have hc : ContinuousAt (fun y : Ambient => readBase P.F h y.1) x :=
    (analytic_read P.F h hh hx.1).continuousAt.comp continuousAt_fst
  exact inter_mem h1 (hc.preimage_mem_nhds ((strip_open P a m hh).mem_nhds hx.2))

lemma reading_smooth (hh : Differentiable ℂ h) (e : ℕ) {x : Ambient}
    (hg : x ∈ admission P a m) : ContDiffAt ℂ ω (reading P a m e) x := by
  have hu : ContDiffAt ℂ ω (fun y : Ambient => readBase P.F h y.1) x :=
    (analytic_read P.F h hh hg.1).comp x contDiffAt_fst
  have hd : ContDiffAt ℂ ω (fun y : Ambient => ratio P.F h y.1 P.F.p) x :=
    (analytic_ratio P.F h hh hg.1 _).comp x contDiffAt_fst
  have hc := (unit_smooth P a m hh hg.2).comp x hu
  exact hu.snd.prodMk (contDiffAt_snd.div ((hd.pow e).mul hc)
      (mul_ne_zero (pow_ne_zero e (ratio_ne P.F h hg.1)) (unit_ne P a m _)))

lemma mono_scale (e : ℕ) (ha : ∑ i, a i = e*m) (d : ℂ) (t : Direction) :
    monomial a (d • t) = (d ^ e)^m * monomial a t := by
  simp only [monomial,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,ha,pow_mul]

lemma reading_ok (hh : Differentiable ℂ h) {e : ℕ} (hw : regularWeights m e a)
    {x : Ambient} (hx : x ∈ upstairs (components f h) a m) (hg : x ∈ admission P a m) :
    (reading P a m e x).2 ^ m = (reading P a m e x).1 ^ a P.F.q := by
  have hd : x.1.2 = ratio P.F h x.1 P.F.p • dirCoord P.F h (readBase P.F h x.1) :=
    (congrArg Prod.snd (recover_cone P.F h hh P.centre _ hx.1 hg.1)).symm
  have hn := mul_ne_zero (pow_ne_zero e (ratio_ne P.F h hg.1))
    (unit_ne P a m (readBase P.F h x.1))
  have he := hx.2
  rw [hd,mono_scale a m e hw.2.1,monomial_split] at he
  simp only [reading]
  rw [div_pow,div_eq_iff (pow_ne_zero _ hn),mul_pow,unit_power P a m (by have := hw.1;omega)
    hg.2,he]
  ring

lemma extract_continuous (hh : Differentiable ℂ h) {e : ℕ} (hw : regularWeights m e a) :
    ContinuousOn (extract P a m e) (admission P a m ∩ upstairs (components f h) a m) := by
  have hm : 0 < m := by have := hw.1; omega
  have hq := hw.2.2 P.F.q
  have ht : ContinuousOn (reading P a m e) (admission P a m ∩ upstairs (components f h) a m) :=
    fun x hx => (reading_smooth P a m hh e hx.1).continuousAt.continuousWithinAt
  have he := (normalize_cont hm hq.1 hq.2.2).comp ht (fun _ hx => reading_ok P a m hh hw hx.2 hx.1)
  exact (show ContinuousOn (fun x : Ambient => (readBase P.F h x.1).1)
    (admission P a m ∩ upstairs (components f h) a m) from fun x hx =>
      ((analytic_read P.F h hh hx.1.1).continuousAt.comp continuousAt_fst).fst.continuousWithinAt
    ).prodMk he

/-- Normalize the projective coordinate, then invert the coprime power map. -/
lemma extract_ok (hh : Differentiable ℂ h) {e : ℕ} (hw : regularWeights m e a)
    {x : Ambient} (hx : x ∈ upstairs (components f h) a m) (hg : x ∈ admission P a m) :
    extract P a m e x ∈ domain P a m ∧
      rescale e (ratio P.F h x.1 P.F.p) (liftPoint P a m (extract P a m e x)) = x := by
  have hm : 0 < m := by have := hw.1; omega
  have hq := hw.2.2 P.F.q
  have hnorm := normalize_apply hm hq.1 hq.2.2 (reading_ok P a m hh hw hx hg)
  have hd : downCoord m (extract P a m e x) = readBase P.F h x.1 :=
    Prod.ext rfl hnorm.1
  have hr : (extract P a m e x).2 ^ a P.F.q = (reading P a m e x).2 := hnorm.2
  refine ⟨show downCoord m (extract P a m e x) ∈ strip P a m from hd.symm ▸ hg.2,?_⟩
  simp only [rescale,liftPoint,hd,hr,coneCoord,reading]
  apply Prod.ext
  · exact recover_cone P.F h hh P.centre _ hx.1 hg.1
  · have hd' := ratio_ne P.F h hg.1
    have ht := unit_ne P a m (readBase P.F h x.1)
    dsimp only
    field_simp

lemma rescale_read {s : Plane} (hs : s ∈ domain P a m) {c : ℂ} (hc : c ≠ 0) (e : ℕ) :
    readBase P.F h (rescale e c (liftPoint P a m s)).1 = downCoord m s ∧
    ratio P.F h (rescale e c (liftPoint P a m s)).1 P.F.p = c := by
  change downCoord m s ∈ strip P a m at hs
  refine ⟨read_scale P.F h _ hs.2.1 hc,?_⟩
  have he := scale_ratio P.F h (downCoord m s) hs.2.1 c P.F.p
  rw [axis_p,mul_one] at he
  exact he

lemma rescale_admit {s : Plane} (hs : s ∈ domain P a m) {c : ℂ} (hc : c ≠ 0) (e : ℕ) :
    rescale e c (liftPoint P a m s) ∈ admission P a m := by
  have hg := lift_good P a m hs
  refine ⟨⟨hg.1,mul_ne_zero hc hg.2⟩,?_⟩
  rw [(rescale_read P a m hs hc e).1]
  exact hs

lemma extract_rescale {s : Plane} (hs : s ∈ domain P a m) {c : ℂ} (hc : c ≠ 0)
    {e : ℕ} (hw : regularWeights m e a) :
    extract P a m e (rescale e c (liftPoint P a m s)) = s := by
  have hm : 0 < m := by have := hw.1; omega
  have hq := hw.2.2 P.F.q
  obtain ⟨hb,hd⟩ := rescale_read P a m hs hc e
  simp only [extract,reading,hb,hd]
  refine Prod.ext rfl ?_
  apply normalize_unique hm hq.1 hq.2.2 (t := s.2) rfl
  change s.2 ^ a P.F.q = c^e * (s.2^a P.F.q * branchUnit P a m (downCoord m s)) /
    (c^e * branchUnit P a m (downCoord m s))
  have hn := unit_ne P a m (downCoord m s)
  field_simp

lemma lift_extract {s : Plane} (hs : s ∈ domain P a m) {e : ℕ} (hw : regularWeights m e a) :
    extract P a m e (liftPoint P a m s) = s := by
  simpa only [rescale,one_smul,one_pow,one_mul,Prod.mk.eta] using
    extract_rescale P a m hs (c := 1) one_ne_zero hw

lemma lift_admit {s : Plane} (hs : s ∈ domain P a m) :
    liftPoint P a m s ∈ admission P a m := by
  simpa only [rescale,one_smul,one_pow,one_mul,Prod.mk.eta] using
    rescale_admit P a m hs (c := 1) one_ne_zero 1

end LocalModels

lemma patch_cover {l : PeriodMap} (hl : fullPeriods l) {τ : ℂ} (ht : τ^2 = τ-1)
    {h : ℂ → ℂ} (hh : thetaDivisor τ h) {a : Label → ℕ} {m : ℕ} (hm : 0 < m)
    {x : Ambient} (hx : x ∈ upstairs (components (pencil τ) h) a m) :
    ∃ P : Patch l (pencil τ) h, x ∈ admission P a m := by
  obtain ⟨F,ho,hg,hn⟩ := pick_frame ht hh x.1 hx.1
  obtain ⟨V,hV,hxV,hv⟩ := small_neighborhood hl x.1.1
  let u := readBase F h x.1
  have he : baseCoord F u = x.1.1 :=
    congrArg Prod.fst (recover_cone F h hh.1 ho _ hx.1 hg)
  have hp : unitProduct F h a u ≠ 0 := choice_nonzero F h a hh.1 ho hx.1 hg hn
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (unitProduct F h a u) hm
  have hr' : r ≠ 0 := fun hz => hp (hr.symm.trans (by rw [hz,zero_pow hm.ne']))
  refine ⟨⟨F,ho,V,hV,hv,r,hr'⟩,hg,?_⟩
  change baseCoord F u ∈ V ∧ goodUnits h (pencil τ) F.o (baseCoord F u) ∧
    unitProduct F h a u / r^m ∈ slitPlane
  rw [he,hr,div_self hp]
  exact ⟨hxV,hg.1,one_mem_slitPlane⟩

lemma weights_ok {k : ℕ} (hk : 2 ≤ k) : regularWeights (orderOfCover k) 2 (weights k) := by
  have hp := small_weight k
  have hm : k ≤ orderOfCover k := Nat.le_succ_of_le hp
  refine ⟨by unfold orderOfCover;omega,?_,?_⟩
  · simp [weights,Fin.sum_univ_succ,orderOfCover]
    omega
  have h1 : k * (orderOfCover k-k) = orderOfCover k * (k-1)+1 := by
    rw [Nat.mul_sub,Nat.mul_sub,mul_one,mul_comm k (orderOfCover k)]
    have h : k*k = k^2 := by ring
    have h2 := Nat.mul_le_mul_left (orderOfCover k) hk
    unfold orderOfCover at *
    omega
  intro i
  fin_cases i <;> simp [weights,coprimePower]
  · unfold orderOfCover;omega
  · refine ⟨by omega,by unfold orderOfCover;omega,k^2,k^2-1,?_⟩
    rw [Nat.mul_sub,mul_one]
    have he : orderOfCover k * k^2 = k^2*k^2 + k^2 := by unfold orderOfCover;ring
    have h2 : 1 ≤ k^2*k^2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    unfold orderOfCover at *
    omega
  · exact ⟨by omega,by unfold orderOfCover;omega,orderOfCover k-k,k-1,h1⟩
  · exact ⟨by unfold orderOfCover;omega,by unfold orderOfCover;omega,
      k,k-1,(mul_comm _ _).trans h1⟩

lemma factors_smooth (τ : ℂ) (k : ℕ) (u : Period) :
    ContDiff ℂ ω (multipliers τ k u) ∧ ContDiff ℂ ω (factor τ k u) := by
  have hc : ContDiff ℂ ω character := char_d.contDiff
  have hf (i : Label) := analytic_linear (pencil τ i)
  constructor
  · apply contDiff_pi.mpr
    intro i
    unfold multipliers phase
    fun_prop
  · unfold factor jointPhase phase
    fun_prop

/-- Cancel before division. The identity is valid even when the parameter v vanishes. -/
lemma normalize_factored {m a b d : ℕ} (hm : 0 < m) (ha : 0 < a)
    (hab : a*b = m*d+1) {y w v A B : ℂ} (hA : A ≠ 0)
    (he : w^m = y^a) (hy : y = v^m * A) (hw : w = v^a * B) :
    normalize m a (y,w) = v*B^b/A^d := by
  have hn := normalize_apply hm ha ⟨b,d,hab⟩ he
  let t := normalize m a (y,w)
  change t = _
  by_cases hv : v = 0
  · have h0 : t^m = 0 := by rw [show t^m = y from hn.1,hy,hv,zero_pow hm.ne',zero_mul]
    simp [eq_zero_of_pow_eq_zero h0,hv]
  have hb : t^a = v^a * B := hn.2.trans hw
  have hc : t^m = v^m * A := hn.1.trans hy
  have ht : (v^m * A)^d * t = (v^a * B)^b := by
    rw [← hb,← hc,← pow_mul,← pow_mul,hab,pow_succ]
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,hab,pow_succ] at ht
  rw [eq_div_iff (pow_ne_zero _ hA)]
  apply mul_left_cancel₀ (pow_ne_zero (m*d) hv)
  linear_combination ht

structure Family where
  l : PeriodMap
  f : Pencil
  h : ℂ → ℂ
  a : Label → ℕ
  m : ℕ
  e : ℕ
  b : Transitions
  g : RootFactors
  eqv : Setoid (upstairs (components f h) a m)
  entire : Differentiable ℂ h
  reg : regularWeights m e a
  glue : gluing l (components f h) a m b g
  smooth : ∀ u, ContDiff ℂ ω (b u) ∧ ContDiff ℂ ω (g u)
  desc : descent l (productSection f a h) m g
  rel : ∀ x y, eqv.r x y ↔ related l b g e x.val y.val
  cover : ∀ x : upstairs (components f h) a m, ∃ P : Patch l f h, x.val ∈ admission P a m
  inhabited : Nonempty (upstairs (components f h) a m)

namespace Family
variable (D : Family)

abbrev Space := Quotient D.eqv
abbrev Raw := ↥(upstairs (components D.f D.h) D.a D.m)
abbrev Window := Patch D.l D.f D.h
abbrev send : D.Raw → D.Space := Quotient.mk D.eqv

lemma positive : 0 < D.m := lt_trans Nat.zero_lt_one D.reg.1

lemma open_map : IsOpenQuotientMap D.send :=
  quotient_open D.glue (fun u => (D.smooth u).2.continuous) D.reg.2.1 D.eqv D.rel

lemma equivalent (x y : D.Raw) : D.send x = D.send y ↔
    related D.l D.b D.g D.e x.val y.val :=
  ⟨fun he => (D.rel x y).mp (Quotient.exact he),fun he => Quotient.sound ((D.rel x y).mpr he)⟩

lemma scalar_move (x : Ambient) (c : ℂ) :
    movePoint D.l D.b D.g D.e 0 c x = rescale D.e c x := by
  have hb : D.b 0 x.1.1 = 1 := funext (D.glue.2.2.1 x.1.1)
  simp [movePoint,moveBase,rescale,hb,D.desc.2.2.2.1]

lemma holomorphic_move (u : Period) (c : ℂ) : ContDiff ℂ ω (movePoint D.l D.b D.g D.e u c) := by
  obtain ⟨hb,hg⟩ := D.smooth u
  unfold movePoint moveBase
  fun_prop

variable (P Q : D.Window)

abbrev sheet := liftPoint P D.a D.m
abbrev region := domain P D.a D.m
abbrev admitted := admission P D.a D.m
abbrev inversePoint := extract P D.a D.m D.e

lemma sheet_mem {s} (hs : s ∈ D.region P) :
    D.sheet P s ∈ upstairs (components D.f D.h) D.a D.m :=
  lift_in P D.a D.m D.entire D.positive hs

def shifted (u : Period) (c : ℂ) (s : Plane) : Ambient :=
  movePoint D.l D.b D.g D.e u c (D.sheet P s)

lemma shifted_mem (u : Period) {c : ℂ} (hc : c ≠ 0) {s} (hs : s ∈ D.region P) :
    D.shifted P u c s ∈ upstairs (components D.f D.h) D.a D.m :=
  change_upstairs D.glue D.reg.2.1 u hc (D.sheet_mem P hs)

lemma shifted_smooth (u : Period) (c : ℂ) {s} (hs : s ∈ D.region P) :
    ContDiffAt ℂ ω (D.shifted P u c) s :=
  (D.holomorphic_move u c).contDiffAt.comp s (lift_smooth P D.a D.m D.entire hs)

def parameter (s : Plane) : ℂ := if Q.F.q = P.F.q then s.2 else 1

def reducedDir (s : Plane) : ℂ := otherFactor P.F D.h (downCoord D.m s) Q.F.q

def reducedWord (s : Plane) : ℂ :=
  if Q.F.q = P.F.q then branchUnit P D.a D.m (downCoord D.m s) else (D.sheet P s).2

lemma dir_decomp (s : Plane) :
    (D.sheet P s).1.2 Q.F.q = (D.parameter P Q s)^D.m * D.reducedDir P Q s := by
  change dirCoord P.F D.h (downCoord D.m s) Q.F.q = _
  by_cases he : Q.F.q = P.F.q
  · simp only [parameter,reducedDir,otherFactor,he,if_true,dir_q,downCoord]
  · simp [parameter,reducedDir,otherFactor,he]

lemma word_decomp (s : Plane) :
    (D.sheet P s).2 = (D.parameter P Q s)^D.a Q.F.q * D.reducedWord P Q s := by
  by_cases he : Q.F.q = P.F.q
  · simp only [parameter,reducedWord,he,if_true]
    rfl
  · simp [parameter,reducedWord,he]

lemma dir_unit {s : Plane} (hs : s ∈ D.region P) : D.reducedDir P Q s ≠ 0 := by
  change downCoord D.m s ∈ strip P D.a D.m at hs
  unfold reducedDir otherFactor
  split_ifs with he
  · exact hs.2.1 _
  · exact no_extra_zero P D.a D.m D.positive (fun i => (D.reg.2.2 i).1) hs _ he

lemma parameter_smooth : ContDiff ℂ ω (D.parameter P Q) := by
  unfold parameter
  by_cases he : Q.F.q = P.F.q
  · simpa only [if_pos he] using (show ContDiff ℂ ω (fun z : Plane => z.2) from contDiff_snd)
  · simp only [if_neg he]; exact contDiff_const

lemma dir_smooth : ContDiff ℂ ω (D.reducedDir P Q) := by
  unfold reducedDir otherFactor
  by_cases he : Q.F.q = P.F.q
  · simp only [if_pos he]
    exact ((analytic_unit D.entire D.f P.F.o Q.F.q).comp (analytic_coord _)).comp
      (down_analytic _)
  · simp only [if_neg he]
    exact (contDiff_pi.mp (analytic_dir P.F D.h D.entire) _).comp (down_analytic _)

lemma word_smooth {s : Plane} (hs : s ∈ D.region P) :
    ContDiffAt ℂ ω (D.reducedWord P Q) s := by
  unfold reducedWord
  by_cases he : Q.F.q = P.F.q
  · simp only [if_pos he]
    exact (unit_smooth P D.a D.m D.entire hs).comp s (down_analytic _).contDiffAt
  · simp only [if_neg he]
    exact (lift_smooth P D.a D.m D.entire hs).snd

variable (u : Period) (c : ℂ)

def adjustY (s : Plane) : ℂ :=
  let x := D.shifted P u c s
  c * (D.b u (D.sheet P s).1.1 Q.F.q * D.reducedDir P Q s) /
    unitAt D.h D.f Q.F.o x.1.1 Q.F.q / ratio Q.F D.h x.1 Q.F.p

def adjustW (s : Plane) : ℂ :=
  let x := D.shifted P u c s
  (c ^ D.e * D.g u (D.sheet P s).1.1 * D.reducedWord P Q s) /
    (ratio Q.F D.h x.1 Q.F.p ^ D.e * branchUnit Q D.a D.m (readBase Q.F D.h x.1))

lemma adjust_y_eq (s : Plane) :
    (reading Q D.a D.m D.e (D.shifted P u c s)).1 =
      (D.parameter P Q s)^D.m * D.adjustY P Q u c s := by
  let x := D.shifted P u c s
  have he : x.1.2 Q.F.q = c * (D.b u (D.sheet P s).1.1 Q.F.q * (D.sheet P s).1.2 Q.F.q) := rfl
  change x.1.2 Q.F.q / unitAt D.h D.f Q.F.o x.1.1 Q.F.q / ratio Q.F D.h x.1 Q.F.p = _
  rw [he,D.dir_decomp P Q s]
  unfold adjustY
  dsimp only [x]
  ring

lemma adjust_w_eq (s : Plane) :
    (reading Q D.a D.m D.e (D.shifted P u c s)).2 =
      (D.parameter P Q s)^D.a Q.F.q * D.adjustW P Q u c s := by
  let x := D.shifted P u c s
  have he : x.2 = c ^ D.e * D.g u (D.sheet P s).1.1 * (D.sheet P s).2 := rfl
  change x.2 / (ratio Q.F D.h x.1 Q.F.p ^ D.e * branchUnit Q D.a D.m (readBase Q.F D.h x.1)) = _
  rw [he,D.word_decomp P Q s]
  unfold adjustW
  dsimp only [x]
  ring

lemma adjust_ne (hc : c ≠ 0) {s : Plane} (hs : s ∈ D.region P)
    (ht : D.shifted P u c s ∈ D.admitted Q) : D.adjustY P Q u c s ≠ 0 :=
  div_ne_zero (div_ne_zero (mul_ne_zero hc
    (mul_ne_zero (D.glue.2.1 _ _ _) (D.dir_unit P Q hs))) (ht.1.1 _))
    (ratio_ne Q.F D.h ht.1)

lemma adjust_smooth {s : Plane} (hs : s ∈ D.region P)
    (ht : D.shifted P u c s ∈ D.admitted Q) :
    ContDiffAt ℂ ω (D.adjustY P Q u c) s ∧ ContDiffAt ℂ ω (D.adjustW P Q u c) s := by
  have hz := (lift_smooth P D.a D.m D.entire hs).fst.fst
  have hx := D.shifted_smooth P u c hs
  have hu := (analytic_unit D.entire D.f Q.F.o Q.F.q).contDiffAt.comp s hx.fst.fst
  have hp := (analytic_ratio Q.F D.h D.entire ht.1 Q.F.p).comp s hx.fst
  have hb := (contDiff_pi.mp (D.smooth u).1 Q.F.q).contDiffAt.comp s hz
  have hg := (D.smooth u).2.contDiffAt.comp s hz
  have hR := (analytic_read Q.F D.h D.entire ht.1).comp s hx.fst
  have hw := (unit_smooth Q D.a D.m D.entire ht.2).comp s hR
  have hn := ratio_ne Q.F D.h ht.1
  exact ⟨((contDiffAt_const.mul (hb.mul (D.dir_smooth P Q).contDiffAt)).div hu
    (ht.1.1 Q.F.q)).div hp hn,
    ((contDiffAt_const.mul hg).mul (D.word_smooth P Q hs)).div ((hp.pow D.e).mul hw)
      (mul_ne_zero (pow_ne_zero D.e hn) (unit_ne Q D.a D.m _))⟩

lemma eventually_admitted {s : Plane} (hs : s ∈ D.region P)
    (ht : D.shifted P u c s ∈ D.admitted Q) :
    ∀ᶠ t in 𝓝 s, t ∈ D.region P ∧ D.shifted P u c t ∈ D.admitted Q :=
  inter_mem ((domain_open P D.a D.m D.entire).mem_nhds hs)
    ((D.shifted_smooth P u c hs).continuousAt.preimage_mem_nhds
      ((admission_open Q D.a D.m D.entire).mem_nhds ht))

/-- The remaining denominator is a unit throughout a neighborhood of the overlap point. -/
lemma transition_smooth (hc : c ≠ 0) {s : Plane} (hs : s ∈ D.region P)
    (ht : D.shifted P u c s ∈ D.admitted Q) :
    ContDiffAt ℂ ω (fun t => D.inversePoint Q (D.shifted P u c t)) s := by
  have hx := D.shifted_smooth P u c hs
  have hR := (analytic_read Q.F D.h D.entire ht.1).comp s hx.fst
  have hq := D.reg.2.2 Q.F.q
  obtain ⟨b,d,hbd⟩ := hq.2.2
  obtain ⟨hA,hB⟩ := D.adjust_smooth P Q u c hs ht
  have hn := D.adjust_ne P Q u c hc hs ht
  have hz : ContDiffAt ℂ ω (fun t =>
      D.parameter P Q t*(D.adjustW P Q u c t)^b/(D.adjustY P Q u c t)^d) s :=
    ((D.parameter_smooth P Q).contDiffAt.mul (hB.pow b)).div (hA.pow d) (pow_ne_zero _ hn)
  refine (hR.fst.prodMk hz).congr_of_eventuallyEq ?_
  filter_upwards [D.eventually_admitted P Q u c hs ht] with t h
  exact Prod.ext rfl (normalize_factored D.positive hq.1 hbd
    (D.adjust_ne P Q u c hc h.1 h.2) (reading_ok Q D.a D.m D.entire D.reg
      (D.shifted_mem P u hc h.1) h.2) (D.adjust_y_eq P Q u c t) (D.adjust_w_eq P Q u c t))

end Family

namespace Family
variable (D : Family) (P Q : D.Window)

def point (s : Plane) : D.Raw := by
  classical
  exact if hs : s ∈ D.region P then ⟨D.sheet P s,D.sheet_mem P hs⟩ else Classical.choice D.inhabited

def uniformize : Plane → D.Space := D.send ∘ D.point P

lemma point_eq {s} (hs : s ∈ D.region P) : (D.point P s).val = D.sheet P s := by
  simp [point,hs]

lemma continuous_chart : ContinuousOn (D.uniformize P) (D.region P) := by
  have hp : ContinuousOn (D.point P) (D.region P) := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    have he : ContinuousOn (D.sheet P) (D.region P) :=
      fun _ hs => (lift_smooth P D.a D.m D.entire hs).continuousAt.continuousWithinAt
    exact he.congr fun _ hs => D.point_eq P hs
  exact D.open_map.continuous.comp_continuousOn hp

lemma same_window {s t : Plane} (hs : s ∈ D.region P) (ht : t ∈ D.region P) (u : Period)
    {c : ℂ} (hc : c ≠ 0) (he : D.shifted P u c s = D.sheet P t) : s = t := by
  have h1 : (D.sheet P s).1.1 ∈ P.V := (show downCoord D.m s ∈ strip P D.a D.m from hs).1
  have h2 : (D.sheet P t).1.1 ∈ P.V := (show downCoord D.m t ∈ strip P D.a D.m from ht).1
  have hu : u = 0 := P.unique _ h1 u (by rw [← he] at h2; exact h2)
  unfold shifted at he
  rw [hu,D.scalar_move] at he
  have h := extract_rescale P D.a D.m hs hc D.reg
  rw [he,lift_extract P D.a D.m ht D.reg] at h
  exact h.symm

lemma chart_inj : InjOn (D.uniformize P) (D.region P) := by
  intro s hs t ht he
  obtain ⟨u,c,hc,h⟩ := (D.equivalent (D.point P s) (D.point P t)).mp he
  rw [D.point_eq P hs,D.point_eq P ht] at h
  exact D.same_window P hs ht u hc h

lemma inverse_send {x : D.Raw} (hx : x.val ∈ D.admitted P) :
    D.inversePoint P x.val ∈ D.region P ∧
    D.uniformize P (D.inversePoint P x.val) = D.send x := by
  obtain ⟨hs,he⟩ := extract_ok P D.a D.m D.entire D.reg x.property hx
  refine ⟨hs,(D.equivalent (D.point P _) x).mpr ⟨0,_,ratio_ne P.F D.h hx.1,?_⟩⟩
  rw [D.point_eq P hs,D.scalar_move]
  exact he

/-- Images of open sets are open by extracting the parameter before projection. -/
lemma image_open : IsOpenMap ((D.region P).domRestrict (D.uniformize P)) := by
  intro U hU
  obtain ⟨A,hA,h⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hU
  subst U
  let S : Set D.Raw := Subtype.val ⁻¹' D.admitted P
  have hS : IsOpen S := (admission_open P D.a D.m D.entire).preimage continuous_subtype_val
  let r : D.Raw → Plane := fun x => D.inversePoint P x.val
  have hr : ContinuousOn r S := (extract_continuous P D.a D.m D.entire D.reg).comp
    continuous_subtype_val.continuousOn (fun x hx => ⟨hx,x.property⟩)
  have hV := D.open_map.isOpenMap _ (hr.isOpen_inter_preimage hS hA)
  convert hV using 1
  ext y
  constructor
  · rintro ⟨s,hA',rfl⟩
    refine ⟨D.point P s.val,⟨?_,?_⟩,rfl⟩
    · change (D.point P s.val).val ∈ D.admitted P
      rw [D.point_eq P s.property]
      exact lift_admit P D.a D.m s.property
    · change extract P D.a D.m D.e (D.point P s.val).val ∈ A
      rw [D.point_eq P s.property,lift_extract P D.a D.m s.property D.reg]
      exact hA'
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    obtain ⟨hs,he⟩ := D.inverse_send P (x := x) hx
    exact ⟨⟨_,hs⟩,hx',he⟩

def plot : OpenPartialHomeomorph Plane D.Space :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((D.chart_inj P).toPartialEquiv (D.uniformize P) (D.region P))
    (D.continuous_chart P) (D.image_open P) (domain_open P D.a D.m D.entire)

lemma plot_apply (s : Plane) : D.plot P s = D.uniformize P s := rfl
lemma plot_source : (D.plot P).source = D.region P := rfl
lemma plot_target : (D.plot P).target = D.uniformize P '' D.region P := rfl

lemma plot_cover (y : D.Space) : ∃ P : D.Window, y ∈ (D.plot P).target := by
  obtain ⟨x,rfl⟩ := D.open_map.surjective y
  obtain ⟨P,hP⟩ := D.cover x
  obtain ⟨hs,he⟩ := D.inverse_send P (x := x) hP
  exact ⟨P,_,hs,he⟩

lemma chart_inverse {x : D.Raw} (hx : x.val ∈ D.admitted Q) :
    (D.plot Q).symm (D.send x) = D.inversePoint Q x.val := by
  obtain ⟨hs,he⟩ := D.inverse_send Q (x := x) hx
  rw [← he]
  exact (D.plot Q).left_inv hs

lemma shifted_chart (u : Period) {c : ℂ} (hc : c ≠ 0)
    {t : Plane} (ht : t ∈ D.region P) (ht' : D.shifted P u c t ∈ D.admitted Q) :
    (D.plot Q).symm (D.plot P t) = D.inversePoint Q (D.shifted P u c t) := by
  let x : D.Raw := ⟨D.shifted P u c t,D.shifted_mem P u hc ht⟩
  have he : D.plot P t = D.send x := by
    apply (D.equivalent (D.point P t) x).mpr
    refine ⟨u,c,hc,?_⟩
    rw [D.point_eq P ht]
    rfl
  rw [he]
  exact D.chart_inverse Q (x := x) ht'

lemma holomorphic_transition {s : Plane} (hs : s ∈ D.region P)
    (ht : D.plot P s ∈ (D.plot Q).target) :
    ContDiffAt ℂ ω (fun t => (D.plot Q).symm (D.plot P t)) s := by
  rw [D.plot_target] at ht
  obtain ⟨t,ht,he⟩ := ht
  obtain ⟨u,c,hc,he'⟩ := (D.equivalent (D.point P s) (D.point Q t)).mp he.symm
  rw [D.point_eq P hs,D.point_eq Q ht] at he'
  have h : D.shifted P u c s ∈ D.admitted Q := by
    unfold shifted
    rw [he']
    exact lift_admit Q D.a D.m ht
  apply (D.transition_smooth P Q u c hc hs h).congr_of_eventuallyEq
  filter_upwards [D.eventually_admitted P Q u c hs h] with r hr
  exact D.shifted_chart P Q u hc hr.1 hr.2

abbrev charts : ChartedSpace Plane D.Space where
  atlas := range (fun P => (D.plot P).symm)
  chartAt x := (D.plot (D.plot_cover x).choose).symm
  mem_chart_source x := (D.plot_cover x).choose_spec
  chart_mem_atlas x := ⟨(D.plot_cover x).choose,rfl⟩

lemma complex_manifold :
    letI := D.charts
    IsManifold 𝓘(ℂ,Plane) ω D.Space := by
  let := D.charts
  apply isManifold_of_contDiffOn
  intro E E' hE hE' x hx
  change E ∈ range (fun P => (D.plot P).symm) at hE
  change E' ∈ range (fun P => (D.plot P).symm) at hE'
  obtain ⟨P,rfl⟩ := hE
  obtain ⟨Q,rfl⟩ := hE'
  exact (D.holomorphic_transition P Q (s := x) hx.1.1 hx.1.2).contDiffWithinAt

end Family

lemma derivative_shift {τ : ℂ} {h : ℂ → ℂ} (hh : thetaDivisor τ h)
    (u : Coeff) {z : ℂ} (hz : h z = 0) :
    deriv h (z+cycle τ u) = character (phase τ u z) * deriv h z := by
  have hμ : Differentiable ℂ (fun z => character (phase τ u z)) := by
    unfold phase
    have hc := char_d
    fun_prop
  have hd := ((hμ z).hasDerivAt.fun_mul (hh.1 z).hasDerivAt).deriv
  rw [← show (fun w => h (w + cycle τ u)) = _ from funext (hh.2.2.2 u)] at hd
  have hf := ((hh.1 (z+cycle τ u)).hasDerivAt.comp z
    ((hasDerivAt_id' z).add_const (cycle τ u))).deriv
  rw [Function.comp_def] at hf
  change deriv (fun w => h (w + cycle τ u)) z = _ at hf
  rw [hf,mul_one,hz,mul_zero,zero_add] at hd
  exact hd

lemma centres_iff {τ : ℂ} (ht : τ^2 = τ-1) {h : ℂ → ℂ} (hh : thetaDivisor τ h)
    (k : ℕ) (z : Plane) :
    atCentre h (pencil τ) z ↔ project (lattice τ k) z ∈ centre τ k := by
  constructor
  · intro hz
    obtain ⟨w,rfl⟩ := recover_period ht 0 1 (by decide) z
      ((hh.2.1 _).mp (hz 0)) ((hh.2.1 _).mp (hz 1))
    exact ⟨w,rfl⟩
  · rintro ⟨u,hu⟩ i
    obtain ⟨v,hv⟩ := (project_eq (lattice τ k) (embed τ u) z).mp hu
    have he : z = embed τ (u+expand k v) := by
      rw [map_add,← lattice_apply,hv]
      abel
    rw [he,row_cycle ht]
    exact (hh.2.1 _).mpr ⟨_,rfl⟩

lemma uniform_count {X Y : Type} (S : Set X) (T : Set Y) (f : X → Y)
    (hT : T.Finite) (hs : MapsTo f S T) (r : ℕ) (hr : 0 < r)
    (hf : ∀ y ∈ T, {x ∈ S | f x = y}.ncard = r) : S.ncard = T.ncard * r := by
  classical
  let V (y : Y) := {x ∈ S | f x = y}
  have he : S = ⋃ y ∈ T, V y := by
    ext x
    simp only [mem_iUnion,V,mem_ofPred]
    exact ⟨fun hx => ⟨_,hs hx,hx,rfl⟩,fun ⟨_,_,hx,_⟩ => hx⟩
  have hd : T.PairwiseDisjoint V := by
    intro y hy z hz hne
    exact disjoint_left.mpr fun _ h₁ h₂ => hne (h₁.2.symm.trans h₂.2)
  have hV (y : Y) (hy : y ∈ T) : (V y).Finite :=
    finite_of_ncard_pos (by change 0 < {x ∈ S | f x = y}.ncard; rw [hf y hy];exact hr)
  rw [he,hT.ncard_biUnion hV hd,finsum_mem_congr (s := T) (t := T) rfl
    (g := fun _ => r) (fun y hy => hf y hy),finsum_mem_eq_finite_toFinset_sum (fun _ => r) hT]
  simp [Set.ncard_eq_toFinset_card _ hT]

def directionOf (f : Pencil) (h : ℂ → ℂ) (o v : Plane) : Direction :=
  fun i => f i v * deriv h (f i o)

structure Profile (D : Family) where
  τ : ℂ
  root : τ^2 = τ-1
  tau_im : 0 < τ.im
  forms : D.f = pencil τ
  theta_ok : thetaDivisor τ D.h
  lattice_ok : fullPeriods D.l
  K : Set (Torus D.l)
  center_eq : ∀ z, atCentre D.h D.f z ↔ project D.l z ∈ K
  deriv_eq : ∀ u z, atCentre D.h D.f z → ∀ v,
    directionOf D.f D.h (z+D.l u) v = D.b u z * directionOf D.f D.h z v

namespace Family
variable (D : Family)

def projection : D.Space → Torus D.l := Quotient.lift (fun x : D.Raw => project D.l x.val.1.1)
  (by
    intro x y he
    obtain ⟨u,c,_,hu⟩ := (D.rel x y).mp he
    rw [← hu,project_eq]
    refine ⟨u,?_⟩
    change D.l u = -x.val.1.1 + (x.val.1.1 + D.l u)
    abel)

lemma projection_send (x : D.Raw) : D.projection (D.send x) = project D.l x.val.1.1 := rfl

lemma proj_cont : Continuous D.projection := by
  rw [D.open_map.isQuotientMap.continuous_iff]
  exact QuotientAddGroup.continuous_mk.comp (continuous_subtype_val.fst.fst)

def ramification (i : Label) : Set D.Space := D.send '' {x : D.Raw | x.val.1.2 i = 0}

lemma ramification_iff (x : D.Raw) (i : Label) :
    D.send x ∈ D.ramification i ↔ x.val.1.2 i = 0 := by
  refine ⟨?_,fun h => ⟨x,h,rfl⟩⟩
  rintro ⟨y,hy,h⟩
  obtain ⟨u,c,_,he⟩ := (D.equivalent y x).mp h
  rw [← he]
  change c * (D.b u y.val.1.1 i * y.val.1.2 i) = 0
  rw [show y.val.1.2 i = 0 from hy,mul_zero,mul_zero]

def zerosInDirection (v : Plane) : Set D.Space :=
  D.send '' {x : D.Raw | atCentre D.h D.f x.val.1.1 ∧
    ∃ c : ℂ, c ≠ 0 ∧ x.val.1.2 = c • directionOf D.f D.h x.val.1.1 v}

end Family

namespace Profile
variable {D : Family} (G : Profile D)
include G

lemma transverse' (i j : Label) (hij : i ≠ j) (z : Plane)
    (hi : D.f i z = 0) (hj : D.f j z = 0) : z = 0 :=
  transverse G.root i j hij z (G.forms ▸ hi) (G.forms ▸ hj)

lemma derivative_ne {z} (hz : atCentre D.h D.f z) (i : Label) :
    deriv D.h (D.f i z) ≠ 0 := by
  obtain ⟨w,hw⟩ := (G.theta_ok.2.1 _).mp (hz i)
  rw [← hw]
  exact G.theta_ok.2.2.1 _

lemma ray_ne {z v} (hz : atCentre D.h D.f z) (hv : v ≠ 0) :
    directionOf D.f D.h z v ≠ 0 := by
  intro he
  have h (i : Label) := (mul_eq_zero.mp (show D.f i v * deriv D.h (D.f i z) = 0
    from congrFun he i)).resolve_right (G.derivative_ne hz i)
  exact hv (G.transverse' 0 1 (by decide) v (h _) (h _))

lemma direction_closed {o v} (ho : atCentre D.h D.f o) (hv : v ≠ 0) :
    (o,directionOf D.f D.h o v) ∈ blownUp (components D.f D.h) := by
  let p (z : ℂ) : Plane := o+z • v
  let t (z : ℂ) : Direction := fun i => D.f i v * unitAt D.h D.f o (p z) i
  have hc : Continuous p := by unfold p;fun_prop
  have ht : Continuous t :=
    continuous_pi fun i => continuous_const.mul ((analytic_unit D.entire _ _ _).continuous.comp hc)
  have he : t 0 = directionOf D.f D.h o v := by
    funext i
    simp [t,p,directionOf,unitAt]
  have h0 := G.ray_ne ho hv
  have hn : t 0 ≠ 0 := he ▸ h0
  have ha : Tendsto (fun z => (p z,t z)) (𝓝[≠] (0:ℂ)) (𝓝 (o,directionOf D.f D.h o v)) := by
    have hh : p 0 = o := by simp [p]
    have hf : Tendsto (fun z => (p z,t z)) (𝓝[≠] (0:ℂ)) (𝓝 (p 0,t 0)) :=
      (hc.prodMk ht).continuousAt.continuousWithinAt
    rwa [hh,he] at hf
  refine ⟨mem_closure_of_tendsto ha ?_,h0⟩
  have hs : ∀ᶠ z in 𝓝[≠] (0:ℂ), t z ≠ 0 := ht.continuousAt.continuousWithinAt.eventually_ne hn
  filter_upwards [self_mem_nhdsWithin,hs] with z hz hn'
  change z ≠ 0 at hz
  have hf : components D.f D.h (p z) = z • t z := by
    funext i
    change D.h (D.f i (p z)) = z * (D.f i v * unitAt D.h D.f o (p z) i)
    rw [← unit_factor ho,show p z-o = z • v by unfold p;abel,map_smul,smul_eq_mul,mul_assoc]
  have hh : components D.f D.h (p z) ≠ 0 := hf ▸ smul_ne_zero hz hn'
  exact ⟨(p z,z⁻¹),⟨hh,inv_ne_zero hz⟩,Prod.ext rfl
    (show z⁻¹ • components D.f D.h (p z) = t z by rw [hf,inv_smul_smul₀ hz])⟩

lemma centre_shift {o} (ho : atCentre D.h D.f o) (u : Period) :
    atCentre D.h D.f (o+D.l u) := by
  rw [G.center_eq,← show project D.l o = project D.l (o+D.l u) from
    (project_eq _ _ _).mpr ⟨u,by abel⟩]
  exact (G.center_eq _).mp ho

lemma marked_iff (v : Plane) (x : D.Raw) : D.send x ∈ D.zerosInDirection v ↔
    atCentre D.h D.f x.val.1.1 ∧
      ∃ c : ℂ, c ≠ 0 ∧ x.val.1.2 = c • directionOf D.f D.h x.val.1.1 v := by
  refine ⟨?_,fun he => ⟨x,he,rfl⟩⟩
  rintro ⟨y,⟨hy,d,hd,ht⟩,he⟩
  obtain ⟨u,c,hc,h⟩ := (D.equivalent y x).mp he
  rw [← h]
  refine ⟨G.centre_shift hy u,c*d,mul_ne_zero hc hd,?_⟩
  change c • (D.b u y.val.1.1 * y.val.1.2) =
    (c*d) • directionOf D.f D.h (y.val.1.1+D.l u) v
  rw [G.deriv_eq u _ hy,ht,mul_smul_comm,mul_smul]

lemma projects_to_K (v : Plane) : MapsTo D.projection (D.zerosInDirection v) G.K := by
  rintro _ ⟨x,⟨hx,_⟩,rfl⟩
  exact (G.center_eq _).mp hx

lemma marked_representative {o v} (_ho : atCentre D.h D.f o) (x : D.Space)
    (hx : x ∈ D.zerosInDirection v) (he : D.projection x = project D.l o) :
    ∃ y : D.Raw, D.send y = x ∧ y.val.1 = (o,directionOf D.f D.h o v) := by
  obtain ⟨a,rfl⟩ := D.open_map.surjective x
  obtain ⟨ha,d,hd,ht⟩ := (G.marked_iff v a).mp hx
  obtain ⟨u,hu⟩ := (project_eq D.l a.val.1.1 o).mp he
  have hu' : a.val.1.1+D.l u = o := by rw [hu];abel
  let y : D.Raw := ⟨_,change_upstairs D.glue D.reg.2.1 u (inv_ne_zero hd) a.property⟩
  refine ⟨y,((D.equivalent a y).mpr ⟨u,d⁻¹,inv_ne_zero hd,rfl⟩).symm,Prod.ext hu' ?_⟩
  change d⁻¹ • (D.b u a.val.1.1 * a.val.1.2) = directionOf D.f D.h o v
  have hd' := G.deriv_eq u a.val.1.1 ha v
  rw [hu'] at hd'
  rw [hd',ht,mul_smul_comm,inv_smul_smul₀ hd]

lemma same_representative {x y : D.Raw} (he : D.send x = D.send y)
    (hb : x.val.1 = y.val.1) : x = y := by
  obtain ⟨u,c,_,hu⟩ := (D.equivalent _ _).mp he
  have hz : x.val.1.1+D.l u = y.val.1.1 := congrArg (fun p : Ambient => p.1.1) hu
  rw [hb] at hz
  have hu0 : u = 0 := G.lattice_ok.2.1 ((add_left_cancel (hz.trans (add_zero _).symm)).trans (map_zero _).symm)
  rw [hu0,D.scalar_move] at hu
  have hc : c • x.val.1.2 = y.val.1.2 := congrArg (fun p : Ambient => p.1.2) hu
  rw [← hb] at hc
  have hn : c = 1 := smul_left_injective ℂ x.property.1.2 (hc.trans (one_smul _ _).symm)
  rw [hn] at hu
  exact Subtype.ext (by simpa [rescale] using hu)

/-- Over one centre in one fixed direction the remaining coordinate is an actual root. -/
lemma marked_count {o v} (ho : atCentre D.h D.f o) (hv : v ≠ 0) :
    {x ∈ D.zerosInDirection v | D.projection x = project D.l o}.ncard =
      {w : ℂ | w^D.m = monomial D.a (directionOf D.f D.h o v)}.ncard := by
  let t := directionOf D.f D.h o v
  let M : Set ℂ := {w | w^D.m = monomial D.a t}
  let p : ∀ w ∈ M, D.Raw := fun w hw => ⟨((o,t),w),G.direction_closed ho hv,hw⟩
  symm
  apply Set.ncard_congr (s := M) (fun w hw => D.send (p w hw))
  · intro w hw
    exact ⟨(G.marked_iff v _).mpr ⟨ho,1,one_ne_zero,(one_smul ℂ t).symm⟩,rfl⟩
  · intro w r hw hr he
    have hy := G.same_representative he rfl
    exact congrArg (fun x : D.Raw => x.val.2) hy
  · rintro x ⟨hx,he⟩
    obtain ⟨y,rfl,hy⟩ := G.marked_representative ho x hx he
    have hw : y.val.2 ∈ M := by
      have he' := y.property.2
      rw [hy] at he'
      exact he'
    refine ⟨_,hw,congrArg D.send (Subtype.ext (Prod.ext hy.symm rfl))⟩

lemma centre_exists {x : Torus D.l} (hx : x ∈ G.K) :
    ∃ z, atCentre D.h D.f z ∧ project D.l z = x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨z,(G.center_eq _).mpr hx,rfl⟩

lemma count_ordinary (hK : G.K.Finite) {v} (hv : v ≠ 0) (hf : ∀ i, D.f i v ≠ 0) :
    (D.zerosInDirection v).ncard = G.K.ncard * D.m := by
  refine uniform_count _ _ _ hK (G.projects_to_K _) _ D.positive ?_
  intro x hx
  obtain ⟨o,ho,rfl⟩ := G.centre_exists hx
  rw [G.marked_count ho hv]
  apply nonzero_fibres D.positive
  unfold monomial directionOf
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero _ (mul_ne_zero (hf _) (G.derivative_ne ho _))

lemma count_special (hK : G.K.Finite) {v} (hv : v ≠ 0) (i : Label) (hf : D.f i v = 0) :
    (D.zerosInDirection v).ncard = G.K.ncard := by
  have hz : (D.zerosInDirection v).ncard = G.K.ncard * 1 := by
    refine uniform_count _ _ _ hK (G.projects_to_K _) _ zero_lt_one ?_
    intro x hx
    obtain ⟨o,ho,rfl⟩ := G.centre_exists hx
    rw [G.marked_count ho hv]
    have hm : monomial D.a (directionOf D.f D.h o v) = 0 := by
      unfold monomial
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by
        simp [directionOf,hf,zero_pow (D.reg.2.2 i).1.ne'])
    simp [hm,D.positive.ne']
  simpa using hz

def kernelVector (τ : ℂ) : Label → Plane := ![(0,1),(1,0),(1,1),(1,τ)]

lemma kernel_vec_ne (i : Label) : kernelVector G.τ i ≠ 0 := by
  fin_cases i <;> simp [kernelVector]

lemma kernel_vec_zero (i : Label) : D.f i (kernelVector G.τ i) = 0 := by
  rw [G.forms]
  fin_cases i <;> simp [kernelVector,pencil_apply]

lemma kernel_vec_span (i : Label) (w : Plane) (hw : w ≠ 0) (he : D.f i w = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ w = c • kernelVector G.τ i := by
  obtain ⟨x,y⟩ := w
  rw [G.forms] at he
  fin_cases i <;> simp [pencil_apply,sub_eq_zero] at he
  · subst x
    exact ⟨y,by intro hy;apply hw;simp [hy],by simp [kernelVector]⟩
  · subst y
    exact ⟨x,by intro hx;apply hw;simp [hx],by simp [kernelVector]⟩
  · subst y
    exact ⟨x,by intro hx;apply hw;simp [hx],by simp [kernelVector]⟩
  · subst y
    exact ⟨x,by intro hx;apply hw;simp [hx],by simp [kernelVector,mul_comm]⟩

omit G in
lemma ray_linear (v : Plane) (c : ℂ) (o : Plane) :
    directionOf D.f D.h o (c • v) = c • directionOf D.f D.h o v := by
  funext i
  simp [directionOf,mul_assoc]

lemma ray_injective {o} (ho : atCentre D.h D.f o) :
    Function.Injective (directionOf D.f D.h o) := by
  intro v w h
  have hi (i : Label) : D.f i (v-w) = 0 :=
    by rw [map_sub,sub_eq_zero];exact mul_right_cancel₀ (G.derivative_ne ho i) (congrFun h i)
  exact sub_eq_zero.mp (G.transverse' 0 1 (by decide) _ (hi _) (hi _))

lemma represent_dir {x : Cone} (ho : atCentre D.h D.f x.1)
    (hx : x ∈ blownUp (components D.f D.h)) :
    ∃ w : Plane, w ≠ 0 ∧ x.2 = directionOf D.f D.h x.1 w := by
  obtain ⟨p,hp⟩ : ∃ i, x.2 i ≠ 0 := by
    by_contra! he
    exact hx.2 (funext he)
  obtain ⟨q,hq⟩ := exists_ne p
  obtain ⟨F,h1,h2⟩ : ∃ F : Frame D.f, F.o = x.1 ∧ F.p = p := by
    rw [G.forms]
    exact ⟨frame G.root x.1 p q hq.symm,rfl,rfl⟩
  have ho' : atCentre D.h D.f F.o := h1 ▸ ho
  have hU : goodUnits D.h D.f F.o x.1 := by
    intro i
    rw [unitAt,h1,dslope_same]
    exact G.derivative_ne ho i
  have hg : goodOpen F D.h x := ⟨hU,by rw [h2];exact hp⟩
  have he := recover_cone F D.h D.entire ho' x hx hg
  have hv : baseCoord F (readBase F D.h x) = x.1 := congrArg Prod.fst he
  let w := ratio F D.h x F.p • axis F (readBase F D.h x).2
  have hw : x.2 = directionOf D.f D.h x.1 w := by
    funext i
    rw [direction_pattern F D.h D.entire ho' hx hg i,hv,unitAt,h1,dslope_same]
    simp [directionOf,w,mul_assoc]
  refine ⟨w,fun hn => hx.2 ?_,hw⟩
  rw [hw,hn]
  funext i
  simp [directionOf]

lemma special_eq (i : Label) : D.projection ⁻¹' G.K ∩ D.ramification i =
    D.zerosInDirection (kernelVector G.τ i) := by
  ext x
  obtain ⟨x,rfl⟩ := D.open_map.surjective x
  rw [mem_inter_iff,mem_preimage,D.projection_send,← G.center_eq,D.ramification_iff,G.marked_iff]
  constructor
  · rintro ⟨ho,he⟩
    obtain ⟨w,hw,ht⟩ := G.represent_dir ho x.property.1
    rw [ht] at he
    have hz : D.f i w = 0 := (mul_eq_zero.mp he).resolve_right (G.derivative_ne ho i)
    obtain ⟨c,hc,rfl⟩ := G.kernel_vec_span i _ hw hz
    exact ⟨ho,c,hc,ht.trans (ray_linear _ _ _)⟩
  · rintro ⟨ho,c,hc,he⟩
    exact ⟨ho,by rw [he];simp [directionOf,G.kernel_vec_zero]⟩

lemma count_meetings (hK : G.K.Finite) (i : Label) :
    (D.projection ⁻¹' G.K ∩ D.ramification i).ncard = G.K.ncard := by
  rw [G.special_eq]
  exact G.count_special hK (G.kernel_vec_ne _) i (G.kernel_vec_zero _)

end Profile

open Polynomial

/-- Orders of vanishing for the polynomials used on the two divisors. -/
lemma variable_order (z : ℂ) :
    Polynomial.rootMultiplicity z Polynomial.X = if z = 0 then 1 else 0 := by
  simpa using (Polynomial.rootMultiplicity_X_sub_C (x := z) (y := 0))

def slopePoly (m : ℕ) (a b : ℂ) : Polynomial ℂ := C a + C b * X ^ m

lemma eval_slope (m : ℕ) (a b y : ℂ) : (slopePoly m a b).eval y = a + b*y^m := by
  simp [slopePoly]

lemma slope_nonzero {m : ℕ} (hm : 0 < m) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    slopePoly m a b ≠ 0 := by
  intro he
  have h := eval_slope m a b 0
  rw [he,eval_zero,zero_pow hm.ne',mul_zero,add_zero] at h
  exact ha h.symm

lemma slope_root_ne {m : ℕ} (hm : 0 < m) {a b z : ℂ} (ha : a ≠ 0)
    (h : a + b*z^m = 0) : z ≠ 0 := by
  intro he
  rw [he,zero_pow hm.ne',mul_zero,add_zero] at h
  exact ha h

lemma slope_order {m : ℕ} (hm : 0 < m) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (z : ℂ) :
    Polynomial.rootMultiplicity z (slopePoly m a b) = if a+b*z^m = 0 then 1 else 0 := by
  have he : IsRoot (slopePoly m a b) z ↔ a+b*z^m = 0 := by rw [IsRoot,eval_slope]
  split_ifs with h
  · have hn := slope_nonzero hm ha b
    have hp := (rootMultiplicity_pos hn).mpr (he.mpr h)
    have hz := slope_root_ne hm ha h
    have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hd : ¬ IsRoot (derivative (slopePoly m a b)) z := by
      simp [IsRoot,slopePoly,derivative_X_pow,hb,hm',hz]
    have hs : ¬ 1 < rootMultiplicity z (slopePoly m a b) :=
      fun hh => hd (((one_lt_rootMultiplicity_iff_isRoot hn).mp hh).2)
    omega
  · exact rootMultiplicity_eq_zero (mt he.mp h)

def divisorWeight {M : Type} (m : ℕ) (W Z : Set M) : M → ℤ :=
  W.indicator (fun _ => (m:ℤ)^2-1) - Z.indicator (fun _ => (m:ℤ))

lemma order_value {M : Type} (W Z : Set M) {x : M} {s : Plane} {m : ℕ}
    (hm : 0 < m) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hW : x ∈ W ↔ s.1 = 0 ∧ s.2 = 0) (hZ : x ∈ Z ↔ s.1 = 0 ∧ a+b*s.2^m = 0) :
    divisorWeight m W Z x = restrictionOrder m (slopePoly m a b) X s := by
  classical
  simp only [divisorWeight,Pi.sub_apply,indicator,restrictionOrder,variable_order,
    slope_order hm ha hb,hW,hZ]
  by_cases hx : s.1 = 0
  · by_cases hy : s.2 = 0
    · simp [hx,hy,zero_pow hm.ne',ha]
      ring
    · by_cases hz : a+b*s.2^m = 0 <;> simp [hx,hy,hz]
  · simp [hx]

lemma sum_indicator {M : Type} {S : Set M} (h : S.Finite) (d : ℤ) :
    ∑ᶠ x, S.indicator (fun _ => d) x = (S.ncard:ℤ) * d := by
  rw [← finsum_mem_def,finsum_mem_eq_finite_toFinset_sum _ h]
  simp [Set.ncard_eq_toFinset_card _ h]

lemma total_weight {M : Type} (m : ℕ) {W Z : Set M} (hW : W.Finite) (hZ : Z.Finite) :
    (divisorWeight m W Z).HasFiniteSupport ∧
    (∑ᶠ x, divisorWeight m W Z x) = (W.ncard:ℤ)*((m:ℤ)^2-1)-(Z.ncard:ℤ)*m := by
  have h : Function.HasFiniteSupport (W.indicator (fun _ => (m:ℤ)^2-1)) :=
    hW.subset support_indicator_subset
  have h' : Function.HasFiniteSupport (Z.indicator (fun _ => (m:ℤ))) :=
    hZ.subset support_indicator_subset
  refine ⟨h.sub h',?_⟩
  simp only [divisorWeight,Pi.sub_apply,finsum_sub_distrib h h',sum_indicator hW,sum_indicator hZ]

def scalarChart (m : ℕ) (a b d : ℂ) (s : Plane) := d+s.1*(a+b*s.2^m)

/-- The two coefficients of a pulled-back constant differential. -/
lemma differential_scalar (m : ℕ) (a b d : ℂ) :
    componentsOfForm (scalarChart m a b d) = fun s =>
      (a+b*s.2^m,s.1*(b*((m:ℂ)*s.2^(m-1)))) := by
  funext s
  apply Prod.ext
  · change deriv (fun x : ℂ => d + x*(a+b*s.2^m)) s.1 = _
    simp
  · change deriv (fun y : ℂ => d + s.1*(a+b*y^m)) s.2 = _
    simp

lemma zero_scalar {m : ℕ} (hm : 0 < m) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (d : ℂ) (s : Plane) :
    (componentsOfForm (scalarChart m a b d) s = 0 ↔ s.1 = 0 ∧ a+b*s.2^m = 0) ∧
    (a+b*s.2^m = 0 → jacobian (componentsOfForm (scalarChart m a b d)) s ≠ 0) := by
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [differential_scalar]
  constructor
  · constructor
    · intro he
      have h1 : a+b*s.2^m = 0 := congrArg Prod.fst he
      have h2 : s.1*(b*((m:ℂ)*s.2^(m-1))) = 0 := congrArg Prod.snd he
      exact ⟨(mul_eq_zero.mp h2).resolve_right (mul_ne_zero hb
        (mul_ne_zero hm' (pow_ne_zero _ (slope_root_ne hm ha h1)))),h1⟩
    · rintro ⟨hx,hy⟩
      exact Prod.ext hy (by simp [hx])
  · intro h
    have hz := slope_root_ne hm ha h
    have hder : deriv (fun y => a+b*y^m) s.2 = b*((m:ℂ)*s.2^(m-1)) := by
      simp
    have hx : deriv (fun x : ℂ => x*(b*((m:ℂ)*s.2^(m-1)))) s.1 = b*((m:ℂ)*s.2^(m-1)) := by
      simp
    simp only [jacobian,componentsOfForm,hder,hx,deriv_const,zero_mul,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hb (mul_ne_zero hm' (pow_ne_zero _ hz)))
      (mul_ne_zero hb (mul_ne_zero hm' (pow_ne_zero _ hz))))

def planeChart (m : ℕ) (o a b : Plane) (s : Plane) : Plane := o+s.1 • (a+s.2^m • b)
def cross (a b : Plane) := a.1*b.2-b.1*a.2

lemma jacobian_chart (m : ℕ) (o a b s : Plane) :
    jacobian (planeChart m o a b) s = ((m:ℂ)*cross a b) * s.1 * s.2^(m-1) := by
  have h₁ : (fun z => (planeChart m o a b z).1) = scalarChart m a.1 b.1 o.1 := by
    funext z
    simp [planeChart,scalarChart,mul_comm]
    ring
  have h₂ : (fun z => (planeChart m o a b z).2) = scalarChart m a.2 b.2 o.2 := by
    funext z
    simp [planeChart,scalarChart,mul_comm]
    ring
  simp only [jacobian,h₁,h₂,differential_scalar,cross]
  ring

lemma scalar_linear (m : ℕ) (o a b : Plane) (L : Plane →ₗ[ℂ] ℂ) :
    L ∘ planeChart m o a b = scalarChart m (L a) (L b) (L o) := by
  funext x
  simp [planeChart,scalarChart,mul_comm]
  ring

lemma cross_ne {a b : Plane} (L : Plane →ₗ[ℂ] ℂ) (ha : L a = 1) (hb : L b = 0)
    (hn : b ≠ 0) : cross a b ≠ 0 := by
  intro he
  unfold cross at he
  have h₁ : b.1 • a = a.1 • b := by
    apply Prod.ext
    · exact mul_comm _ _
    · change b.1*a.2 = a.1*b.2
      exact (sub_eq_zero.mp he).symm
  have h₂ : b.2 • a = a.2 • b := by
    apply Prod.ext
    · change b.2*a.1 = a.2*b.1
      linear_combination he
    · exact mul_comm _ _
  have hx (c d : ℂ) (hc : c • a = d • b) : c = 0 := by
    have ht := congrArg L hc
    simpa [ha,hb] using ht
  exact hn (Prod.ext (hx _ _ h₁) (hx _ _ h₂))

def diagonalForm : Plane →ₗ[ℂ] ℂ where
  toFun z := z.1 + z.2
  map_add' _ _ := by simp;ring
  map_smul' _ _ := by simp;ring

def testVector : Plane := (1,-1)

lemma test_ne : testVector ≠ 0 := by simp [testVector]

lemma diagonal_span {w : Plane} (hw : w ≠ 0) :
    diagonalForm w = 0 ↔ ∃ c : ℂ, c ≠ 0 ∧ w = c • testVector := by
  constructor
  · intro h
    change w.1+w.2 = 0 at h
    have he : w = w.1 • testVector := by
      refine Prod.ext ?_ ?_
      · simp [testVector]
      · change w.2 = w.1*(-1)
        linear_combination h
    exact ⟨w.1,fun hn => hw (he.trans (by rw [hn,zero_smul])),he⟩
  · rintro ⟨c,_,rfl⟩
    simp [diagonalForm,testVector]

namespace Profile
variable {D : Family} (G : Profile D)
include G

lemma test_generic (i : Label) : D.f i testVector ≠ 0 := by
  rw [G.forms]
  fin_cases i <;> norm_num [testVector,pencil_apply]
  intro he
  have h : G.τ = -1 := by linear_combination -he
  have hu := G.root
  rw [h] at hu
  norm_num at hu

lemma diagonal_ne {z : Plane} (hz : z ≠ 0) (i : Label) (hi : D.f i z = 0) :
    diagonalForm z ≠ 0 := by
  intro he
  obtain ⟨c,hc,hz'⟩ := (diagonal_span hz).mp he
  rw [hz',map_smul,smul_eq_mul] at hi
  exact mul_ne_zero hc (G.test_generic i) hi

def meeting : Set D.Space := ⋃ i, D.projection ⁻¹' G.K ∩ D.ramification i

lemma disjoint_meetings {i j : Label} (h : i ≠ j) :
    Disjoint (D.projection ⁻¹' G.K ∩ D.ramification i)
      (D.projection ⁻¹' G.K ∩ D.ramification j) := by
  rw [G.special_eq,G.special_eq]
  apply disjoint_left.mpr
  intro x hi hj
  obtain ⟨y,rfl⟩ := D.open_map.surjective x
  obtain ⟨ho,c,hc,ht⟩ := (G.marked_iff _ y).mp hi
  obtain ⟨_,d,hd,ht'⟩ := (G.marked_iff _ y).mp hj
  have he := ht.symm.trans ht'
  rw [← ray_linear,← ray_linear] at he
  have heq := G.ray_injective ho he
  have h₁ : D.f i (c • kernelVector G.τ i) = 0 := by rw [map_smul,G.kernel_vec_zero,smul_zero]
  have h₂ : D.f j (c • kernelVector G.τ i) = 0 := by rw [heq,map_smul,G.kernel_vec_zero,smul_zero]
  exact smul_ne_zero hc (G.kernel_vec_ne _) (G.transverse' i j h _ h₁ h₂)

lemma meeting_number (hc : G.K.ncard = D.m) : G.meeting.ncard = 4*D.m := by
  have hK : G.K.Finite := finite_of_ncard_pos (hc.symm ▸ D.positive)
  have h (i : Label) : (D.projection ⁻¹' G.K ∩ D.ramification i).ncard = D.m :=
    (G.count_meetings hK i).trans hc
  have hf (i : Label) : (D.projection ⁻¹' G.K ∩ D.ramification i).Finite :=
    finite_of_ncard_pos (by rw [h];exact D.positive)
  rw [meeting,ncard_iUnion_of_finite hf (fun _ _ he => G.disjoint_meetings he),finsum_eq_sum_of_fintype]
  simp [h,Label]

lemma zeros_number (hc : G.K.ncard = D.m) : (D.zerosInDirection testVector).ncard = D.m^2 := by
  have hK : G.K.Finite := finite_of_ncard_pos (hc.symm ▸ D.positive)
  rw [G.count_ordinary hK test_ne G.test_generic,hc,pow_two]

end Profile

lemma axis_basis {f : Pencil} (F : Frame f) (y : ℂ) :
    axis F y = F.inv (1,0)+y • F.inv (0,1) := by
  rw [axis,← map_smul,← map_add]
  simp

lemma axis_ne {f : Pencil} (F : Frame f) (y : ℂ) : axis F y ≠ 0 := by
  intro he
  have h := axis_p F y
  rw [he,map_zero] at h
  exact zero_ne_one h

lemma base_eq {f : Pencil} (F : Frame f) (m : ℕ) (s : Plane) :
    baseCoord F (downCoord m s) = planeChart m F.o (F.inv (1,0)) (F.inv (0,1)) s := by
  rw [baseCoord,axis_basis]
  rfl

namespace Profile
variable {D : Family} (G : Profile D) (P : D.Window)
include G

omit G in
lemma above_centres {s : Plane} (hs : s ∈ D.region P) :
    atCentre D.h D.f (D.sheet P s).1.1 ↔ s.1 = 0 := by
  let u := downCoord D.m s
  change atCentre D.h D.f (baseCoord P.F u) ↔ _
  constructor
  · intro hz
    have he := unit_factor P.centre (baseCoord P.F u) P.F.p
    rw [hz,base_p] at he
    have hu : u ∈ strip P D.a D.m := hs
    exact (mul_eq_zero.mp he).resolve_right (hu.2.1 P.F.p)
  · intro hx
    have he : baseCoord P.F u = P.F.o := by simp [baseCoord,u,downCoord,hx]
    rw [he]
    exact P.centre

lemma on_exceptional {s : Plane} (hs : s ∈ D.region P) :
    D.plot P s ∈ D.projection ⁻¹' G.K ↔ s.1 = 0 := by
  change D.projection (D.send (D.point P s)) ∈ G.K ↔ _
  rw [D.projection_send,D.point_eq P hs,← G.center_eq,above_centres P hs]

omit G in
lemma on_branch {s : Plane} (hs : s ∈ D.region P) (i : Label) :
    D.plot P s ∈ D.ramification i ↔ i = P.F.q ∧ s.2 = 0 := by
  change D.send (D.point P s) ∈ D.ramification i ↔ _
  rw [D.ramification_iff,D.point_eq P hs]
  change dirCoord P.F D.h (downCoord D.m s) i = 0 ↔ _
  change downCoord D.m s ∈ strip P D.a D.m at hs
  by_cases he : i = P.F.q
  · subst i
    have hn := hs.2.1 P.F.q
    rw [dir_q,mul_eq_zero,or_iff_left hn]
    simp [downCoord,D.positive.ne']
  · simp [he,no_extra_zero P D.a D.m D.positive (fun j => (D.reg.2.2 j).1) hs _ he]

lemma at_meeting {s : Plane} (hs : s ∈ D.region P) :
    D.plot P s ∈ G.meeting ↔ s.1 = 0 ∧ s.2 = 0 := by
  simp only [meeting,mem_iUnion,mem_inter_iff,G.on_exceptional P hs,on_branch P hs]
  exact ⟨fun ⟨_,h₁,_,h₂⟩ => ⟨h₁,h₂⟩,fun ⟨h₁,h₂⟩ => ⟨_,h₁,rfl,h₂⟩⟩

lemma on_zero_set {s : Plane} (hs : s ∈ D.region P) :
    D.plot P s ∈ D.zerosInDirection testVector ↔
      s.1 = 0 ∧ diagonalForm (P.F.inv (1,0)) + diagonalForm (P.F.inv (0,1))*s.2^D.m = 0 := by
  change D.send (D.point P s) ∈ D.zerosInDirection testVector ↔ _
  rw [G.marked_iff,D.point_eq P hs,above_centres P hs]
  apply and_congr_right
  intro hx
  let y := s.2^D.m
  have ho' : baseCoord P.F (downCoord D.m s) = P.F.o := by
    simp [baseCoord,downCoord,hx]
  have ht : (D.sheet P s).1.2 = directionOf D.f D.h P.F.o (axis P.F y) := by
    change dirCoord P.F D.h (downCoord D.m s) = _
    funext i
    rw [dirCoord,ho',unitAt,dslope_same]
    rfl
  rw [ht]
  have h1 : (D.sheet P s).1.1 = P.F.o := ho'
  rw [h1]
  have hh : diagonalForm (axis P.F y) =
      diagonalForm (P.F.inv (1,0)) + diagonalForm (P.F.inv (0,1))*s.2^D.m := by
    rw [axis_basis,map_add,map_smul,smul_eq_mul,mul_comm y]
  rw [← hh,diagonal_span (axis_ne P.F y)]
  simp only [← ray_linear,G.ray_injective P.centre |>.eq_iff]

end Profile

namespace Profile
variable {D : Family} (G : Profile D)

/-- Identify the local holomorphic sections and their orders on the actual quotient. -/
lemma order_chart (P : D.Window) :
    localSections D.l D.projection diagonalForm D.f D.m (D.projection ⁻¹' G.K)
      D.ramification (D.zerosInDirection testVector)
      (divisorWeight D.m G.meeting (D.zerosInDirection testVector)) (D.plot P).symm := by
  let v := P.F.inv (1,0)
  let w := P.F.inv (0,1)
  have hvp : D.f P.F.p v = 1 := P.F.h1 _
  have hwq : D.f P.F.q w = 1 := P.F.h2 _
  have hvq : D.f P.F.q v = 0 := P.F.h2 _
  have hwp : D.f P.F.p w = 0 := P.F.h1 _
  have hv : v ≠ 0 := by intro he;rw [he,map_zero] at hvp;exact zero_ne_one hvp
  have hw : w ≠ 0 := by intro he;rw [he,map_zero] at hwq;exact zero_ne_one hwq
  have ha := G.diagonal_ne hv P.F.q hvq
  have hb := G.diagonal_ne hw P.F.p hwp
  have hm : (D.m:ℂ) ≠ 0 := by exact_mod_cast D.positive.ne'
  refine ⟨planeChart D.m P.F.o v w,P.F.o,P.F.q,(D.m:ℂ) * cross v w,
    slopePoly D.m (diagonalForm v) (diagonalForm w),X,
    (show ContDiff ℂ ω (planeChart D.m P.F.o v w) by unfold planeChart;fun_prop).contDiffOn,
    mul_ne_zero hm (cross_ne _ hvp hwp hw),slope_nonzero D.positive ha _,X_ne_zero,?_⟩
  intro s hs
  change s ∈ D.region P at hs
  refine ⟨?_,G.on_exceptional P hs,on_branch P hs,jacobian_chart _ _ _ _ _,?_,?_,?_,?_,
    order_value _ _ D.positive ha hb (G.at_meeting P hs) (G.on_zero_set P hs)⟩
  · change D.projection (D.send (D.point P s)) = project D.l _
    rw [D.projection_send,D.point_eq P hs]
    exact congrArg (project D.l) (base_eq P.F D.m s)
  · rw [planeChart,add_sub_cancel_left,map_smul,map_add,map_smul,eval_slope,smul_eq_mul,
      smul_eq_mul,mul_comm _ (diagonalForm w)]
  · rw [planeChart,add_sub_cancel_left,map_smul,map_add,map_smul,hvq,hwq,smul_eq_mul,smul_eq_mul,
      mul_one,zero_add,eval_X,mul_comm]
  · change D.plot P s ∈ D.zerosInDirection testVector ↔ _
    rw [G.on_zero_set P hs,scalar_linear]
    exact (zero_scalar D.positive ha hb _ _).1.symm
  · intro he
    rw [scalar_linear]
    exact (zero_scalar D.positive ha hb _ s).2 ((G.on_zero_set P hs).mp he).2

lemma numbers (hc : G.K.ncard = D.m) {n : ℕ} (hc₂ : D.m^2 = 7+6*n)
    (hc₁ : 3*(D.m:ℤ)^2-4 = 17+18*(n:ℤ)) :
    letI := D.charts
    chernBySections D.Space (7+6*n) (17+18*n) := by
  let := D.charts
  have hm := G.meeting_number hc
  have hz := G.zeros_number hc
  have hW : G.meeting.Finite := finite_of_ncard_pos (by rw [hm];have := D.positive;positivity)
  have hZ : (D.zerosInDirection testVector).Finite :=
    finite_of_ncard_pos (by rw [hz,hc₂];omega)
  obtain ⟨hs,hr⟩ := total_weight D.m hW hZ
  refine ⟨D.l,D.projection,Label,diagonalForm,D.f,D.m,D.projection ⁻¹' G.K,D.ramification,
    D.zerosInDirection testVector,divisorWeight D.m G.meeting (D.zerosInDirection testVector),
    G.lattice_ok.2.2.2.2,D.proj_cont,D.reg.1,?_,hZ,hz.trans hc₂,hs,?_⟩
  · rintro _ ⟨P,rfl⟩
    exact G.order_chart P
  · rw [hr,hm,hz]
    push_cast
    linear_combination (D.m:ℤ) * hc₁

end Profile

lemma hexagonal : ∃ τ : ℂ, 0 < τ.im ∧ τ^2 = τ-1 := by
  let r := Real.sqrt 3
  have hr : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr' : r^2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨1/2,r/2⟩,by change 0 < r/2;positivity,?_⟩
  apply Complex.ext
  · simp only [pow_two,mul_re,sub_re,one_re]
    nlinarith
  · simp only [pow_two,mul_im,sub_im,one_im]
    ring

lemma build_family {k : ℕ} (hk : 2 ≤ k) (hev : Even k) :
    ∃ (D : Family) (G : Profile D), D.m = orderOfCover k ∧ G.K.ncard = D.m ∧
      CompactSpace D.Space ∧ ConnectedSpace D.Space ∧ T2Space D.Space := by
  obtain ⟨τ,ht,hr⟩ := hexagonal
  have hh := all_theta ht
  have hw := weights_ok hk
  have ha := glue_law hr hh k
  have hd := have_descent hr hh hev
  have hu := connected_upstairs ht hr hh k
  have hl := full_periods ht k
  obtain ⟨s,hs,hc,hcn,ht₂⟩ := build_model hl (ord_pos k) ha hw.2.1 (fundamental ht k) hu hd
  let D : Family :=
    { l := lattice τ k
      f := pencil τ
      h := theta τ
      a := weights k
      m := orderOfCover k
      e := 2
      b := multipliers τ k
      g := factor τ k
      eqv := s
      entire := hh.1
      reg := hw
      glue := ha
      smooth := factors_smooth τ k
      desc := hd
      rel := hs
      cover := fun x => patch_cover hl hr hh (ord_pos k) x.property
      inhabited := hu.toNonempty }
  have he (u : Period) (z : Plane) (hz : atCentre D.h D.f z) (v : Plane) :
      directionOf D.f D.h (z+D.l u) v = D.b u z * directionOf D.f D.h z v := by
    funext i
    change pencil τ i v * deriv (theta τ) (pencil τ i (z+lattice τ k u)) =
      multipliers τ k u z i * (pencil τ i v * deriv (theta τ) (pencil τ i z))
    rw [map_add,lattice_apply,row_cycle hr,derivative_shift hh _ (show theta τ (pencil τ i z) = 0
      from hz i),mul_left_comm]
    rfl
  let G : Profile D := ⟨τ,hr,ht,rfl,hh,hl,centre τ k,centres_iff hr hh k,he⟩
  exact ⟨D,G,rfl,centre_card ht k,hc,hcn,ht₂⟩

lemma realize {k n : ℕ} (hk : 2 ≤ k) (hev : Even k) (he : (orderOfCover k)^2 = 7+6*n) :
    ∃ (M : Type) (t : TopologicalSpace M),
      letI := t
      T2Space M ∧ SecondCountableTopology M ∧ CompactSpace M ∧ ConnectedSpace M ∧
      ∃ c : ChartedSpace Plane M,
        letI := c
        IsManifold 𝓘(ℂ,Plane) ω M ∧ chernBySections M (7+6*n) (17+18*n) := by
  obtain ⟨D,G,hd,hK,hcp,hc,ht⟩ := build_family hk hev
  have he' : D.m^2 = 7+6*n := by rw [hd,he]
  have hm : (D.m:ℤ)^2 = 7+6*(n:ℤ) := by exact_mod_cast he'
  have hs := D.open_map.isQuotientMap.secondCountableTopology D.open_map.isOpenMap
  exact ⟨D.Space,inferInstance,ht,hs,hcp,hc,D.charts,D.complex_manifold,
    G.numbers hK he' (by linear_combination 3*hm)⟩

/-- Every positive even k gives an index of the required congruence class. -/
lemma valid_index {k : ℕ} (hk : 2 ≤ k) (hev : Even k) :
    ∃ n : ℕ, orderOfCover k ^ 2 = 7+6*n := by
  have hk' : 5 ≤ orderOfCover k := by unfold orderOfCover;nlinarith
  have h7 : 7 ≤ orderOfCover k ^ 2 := by nlinarith
  have h6 : orderOfCover k ^ 2 % 6 = 1 := by
    have he : k % 2 = 0 := Nat.even_iff.mp hev
    have hmod : k%6 = 0 ∨ k%6 = 2 ∨ k%6 = 4 := by omega
    unfold orderOfCover
    rw [Nat.pow_mod,Nat.add_mod,Nat.pow_mod k 2 6]
    rcases hmod with h|h|h <;> rw [h]
  exact ⟨(orderOfCover k ^ 2-7)/6,by omega⟩

end
end OMA.S_mo_376612

open OMA.S_mo_376612

theorem OMA.solution : type_of% @OMA.S_mo_376612.main := by
  exact ⟨3,realize (k := 2) (n := 3) le_rfl (by exact ⟨1,rfl⟩) (by decide)⟩
