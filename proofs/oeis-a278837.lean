import OMAStatements.S_oeis_a278837

/-!
# Chowla's conjecture for prime discriminants 4n²+1

This is the known class-number theorem of A. Biró, "Chowla's conjecture",
Acta Arith. 107 (2003), in the prime case requested by the OEIS statement.
Reference: https://users.renyi.hu/~biroand/pdfs/chowla.pdf

The guiding idea is Biró's comparison of a twisted principal-ideal
calculation with a divisor sum. Here we implement the comparison directly
with compactly supported polynomial weights, without analytically
continuing any Dirichlet series. The two limits are proved separately
before identifying their finite sums.

* On the principal side use the half-open cone between 1 and (2n+√p)².
  On the divisor side use the hyperbola and odd rectangular blocks.
* Under the class-number-one hypothesis, relate the two counts by
  reducing generators and counting roots of T²+T−n² modulo prime powers.
* An odd multiplicative table of period 107 has first moment zero modulo
  3 · 743 · 9859 · 2886593. In projective coordinates the resulting
  congruence is linear in n once its residue modulo 107 is fixed. All 107
  rows and all numerical identities in the certificate are verified
  inside Lean. Each row either fails modulo 3 or produces a forbidden
  root at a prime strictly smaller than n.
-/

open Finset Filter Topology
namespace Chowla
noncomputable section

/- Compactly supported Riesz weight. We only use polynomial estimates. -/
def F (z : ℝ) := (max (1-z) 0)^3
def G (z : ℝ) := -3*(max (1-z) 0)^2
def J (z : ℝ) := 3*max (1-z) 0

@[simp] lemma F_zero : F 0 = 1 := by norm_num [F]
lemma F_vanish {z : ℝ} (hz : 1 ≤ z) : F z = 0 := by
  simp [F, max_eq_right (sub_nonpos.mpr hz)]

lemma jet_bound (z : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    |F (z+w) - (F z + G z*w + J z*w^2)| ≤ w^3 := by
  unfold F G J
  by_cases hz : 1 ≤ z
  · rw [max_eq_right (show 1-(z+w) ≤ 0 by linarith), max_eq_right (sub_nonpos.mpr hz)]
    simp [pow_nonneg hw]
  rw [max_eq_left (show 0 ≤ 1-z by linarith)]
  by_cases h : 1 ≤ z+w
  · rw [max_eq_right (show 1-(z+w) ≤ 0 by linarith)]
    have h1 : 0 ≤ (w-(1-z))^3 := pow_nonneg (by linarith) _
    have h2 : (w-(1-z))^3 ≤ w^3 := pow_le_pow_left₀ (by linarith) (by linarith) _
    rw [abs_le]; constructor <;> linarith
  rw [max_eq_left (show 0 ≤ 1-(z+w) by linarith)]
  rw [abs_le]; constructor <;> linarith [pow_nonneg hw 3]

lemma J_bound {z : ℝ} (hz : 0 ≤ z) : |J z| ≤ 3 := by
  have h : max (1-z) 0 ≤ 1 := max_le (by linarith) (by norm_num)
  rw [J, abs_of_nonneg (by positivity)]; linarith
lemma G_bound {z : ℝ} (hz : 0 ≤ z) : |G z| ≤ 3 := by
  rw [G, abs_mul, abs_of_nonneg (sq_nonneg (max (1-z) 0))]
  norm_num [abs_of_nonneg (le_max_right (1-z) 0)]; exact hz

def B (K : ℝ) := (2*K)^3 + 9*K^2

lemma second {z h r s K : ℝ} (hz : 0 ≤ z) (hh : h ∈ Set.Icc 0 1)
    (hr : r ∈ Set.Icc 0 K) (hs : s ∈ Set.Icc 0 K) :
    |F (z + h*r+h^2*s) - (F z + G z*h*r + h^2*(G z*s + J z*r^2))| ≤ B K*h^3 := by
  obtain ⟨hr0,hr⟩ := hr
  obtain ⟨hs0,hs⟩ := hs
  obtain ⟨hh0,hh⟩ := hh
  have hk := hr0.trans hr
  have hc : 0 ≤ 2*r*s+h*s^2 := by positivity
  have hd : 2*r*s+h*s^2 ≤ 3*K^2 := by
    calc
      _ ≤ 2*K*K+1*K^2 := by gcongr
      _ = _ := by ring
  have hb : |J z*h^3*(2*r*s+h*s^2)| ≤ 9*K^2*h^3 := by
    rw [abs_mul, abs_of_nonneg hc, abs_mul, abs_of_nonneg (pow_nonneg hh0 3)]
    calc
      _ ≤ 3*h^3*(3*K^2) := by gcongr; exact J_bound hz
      _ = _ := by ring
  have ha : |F (z+(h*r+h^2*s)) - (F z + G z*(h*r+h^2*s)+J z*(h*r+h^2*s)^2)| ≤
      (2*K)^3*h^3 := by
    refine (jet_bound z (show 0 ≤ h*r+h^2*s by positivity)).trans ?_
    rw [← mul_pow]
    gcongr
    nlinarith [mul_le_mul_of_nonneg_left hr hh0, mul_le_mul_of_nonneg_left hs hh0,
      mul_le_mul_of_nonneg_right (show h^2 ≤ h by nlinarith) hs0]
  rw [add_assoc z, abs_le]
  rw [abs_le] at ha hb
  unfold B
  constructor <;> linarith only [ha, hb]

def Q (a b x y : ℝ) := a*(x^2+y^2)+b*x*y
def L (a b x y u v : ℝ) := (2*a*x+b*y)*u+(2*a*y+b*x)*v
def K (a b : ℝ) := 8*a+4*b

lemma Q_symm (a b x y : ℝ) : Q a b x y = Q a b y x := by unfold Q; ring

def jet (a b h x y u v : ℝ) :=
  F (Q a b x y) + G (Q a b x y)*h*L a b x y u v +
    h^2*(G (Q a b x y)*Q a b u v + J (Q a b x y)*L a b x y u v^2)

lemma jet_err {a b h x y u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : h ∈ Set.Icc 0 1)
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1)
    (hu : u ∈ Set.Icc 0 2) (hv : v ∈ Set.Icc 0 2) :
    |F (Q a b (x+h*u) (y+h*v)) - jet a b h x y u v| ≤ B (K a b)*h^3 := by
  have eq : Q a b (x+h*u) (y+h*v) = Q a b x y + h*L a b x y u v + h^2*Q a b u v := by
    unfold Q L; ring
  rw [eq]
  obtain ⟨hx0,hx⟩ := hx
  obtain ⟨hy0,hy⟩ := hy
  obtain ⟨hu0,hu⟩ := hu
  obtain ⟨hv0,hv⟩ := hv
  have boundL : L a b x y u v ≤ K a b :=
    calc
      _ ≤ L a b 1 1 2 2 := by unfold L; gcongr
      _ = _ := by unfold L K; ring
  have boundQ : Q a b u v ≤ K a b :=
    calc
      _ ≤ Q a b 2 2 := by unfold Q; gcongr
      _ = _ := by unfold Q K; ring
  exact second (by unfold Q; positivity) hh
    ⟨by unfold L; positivity, boundL⟩ ⟨by unfold Q; positivity, boundQ⟩

def sqsum (a b : ℝ) (N : ℕ) (u v : ℝ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, F (Q a b (((i:ℝ)+u)/N) (((j:ℝ)+v)/N))

def jetsum (a b : ℝ) (N : ℕ) (u v : ℝ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, jet a b (1/N) ((i:ℝ)/N) ((j:ℝ)/N) u v

lemma sum_bd {ι : Type*} (s : Finset ι) (f : ι → ℝ) {b : ℝ}
    (h : ∀ i ∈ s, |f i| ≤ b) : |∑ i ∈ s, f i| ≤ s.card*b :=
  (abs_sum_le_sum_abs f s).trans ((sum_le_sum h).trans (by simp))

lemma tend_zero_div {f : ℕ → ℝ} (C : ℝ) (h : ∀ N : ℕ, 0 < N → |f N| ≤ C/N) :
    Tendsto f atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    ((eventually_gt_atTop 0).mono fun N hN => h N hN)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

lemma step_small {N : ℕ} (hN : 0 < N) : (1/(N:ℝ)) ∈ Set.Icc 0 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hN)⟩

lemma mesh_small {i N : ℕ} (hi : i ∈ range N) : (i:ℝ)/N ∈ Set.Icc 0 1 := by
  have h := mem_range.mp hi
  have hN : 0 < N := by omega
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast h.le)⟩

lemma jet_lim {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : u ∈ Set.Icc 0 2) (hv : v ∈ Set.Icc 0 2) :
    Tendsto (fun N => sqsum a b N u v - jetsum a b N u v) atTop (𝓝 0) := by
  apply tend_zero_div (B (K a b))
  intro N hN
  simp only [sqsum, jetsum, ← sum_sub_distrib]
  have hc : B (K a b) / (N:ℝ) = (range N).card * ((range N).card * (B (K a b)*(1/N)^3)) := by
    rw [card_range]; field_simp
  rw [hc]
  apply sum_bd
  intro i hi
  apply sum_bd
  intro j hj
  rw [show ((i:ℝ)+u)/N=i/N+1/(N:ℝ)*u by ring,
    show ((j:ℝ)+v)/N=j/N+1/(N:ℝ)*v by ring]
  exact jet_err ha hb (step_small hN) (mesh_small hi) (mesh_small hj) hu hv

def δ (f : ℝ → ℝ → ℝ) := f 2 0 - 2*f 1 0 + f 0 0
def γ (f : ℝ → ℝ → ℝ) := f 1 1 - f 1 0 - f 0 1 + f 0 0

def rem (f : ℝ → ℝ → ℝ) (u v : ℝ) :=
  f u v - f 0 0 - u*(f 1 0 - f 0 0) - v*(f 0 1 - f 0 0) -
  (u^2-u)/2 * δ f - (v^2-v)/2 * (f 0 2 - 2*f 0 1 + f 0 0) - u*v*γ f

lemma jet_exact (a b h x y u v : ℝ) : rem (jet a b h x y) u v = 0 := by
  unfold rem δ γ jet L Q
  ring

lemma jetsum_exact (a b : ℝ) (N : ℕ) (u v : ℝ) : rem (jetsum a b N) u v = 0 := by
  unfold rem δ γ jetsum
  simp only [← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => jet_exact _ _ _ _ _ _ _

lemma sqsum_symm (a b : ℝ) (N : ℕ) (u v : ℝ) : sqsum a b N u v = sqsum a b N v u := by
  unfold sqsum
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg F (Q_symm _ _ _ _)

def corrected (f : ℝ → ℝ → ℝ) (u v : ℝ) :=
  f u v - f 0 0 - (u+v)*(f 1 0 - f 0 0)

lemma corrected_lim {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    Tendsto (fun N => corrected (sqsum a b N) u v -
      ((u^2-u+v^2-v)/2 * δ (sqsum a b N) + u*v*γ (sqsum a b N))) atTop (𝓝 0) := by
  have hz : (0:ℝ) ∈ Set.Icc 0 2 := by simp
  have ho : (1:ℝ) ∈ Set.Icc 0 2 := by norm_num
  have ht : (2:ℝ) ∈ Set.Icc 0 2 := by simp
  have hm : Tendsto (fun N => rem (fun x y => sqsum a b N x y - jetsum a b N x y) u v)
      atTop (𝓝 0) := by
    have h := jet_lim ha hb (show u ∈ Set.Icc 0 2 from ⟨hu.1, by linarith [hu.2]⟩)
      (show v ∈ Set.Icc 0 2 from ⟨hv.1, by linarith [hv.2]⟩)
    have h00 := jet_lim ha hb hz hz
    have h01 := jet_lim ha hb hz ho
    have h10 := jet_lim ha hb ho hz
    have h11 := jet_lim ha hb ho ho
    have h20 := jet_lim ha hb ht hz
    have h02 := jet_lim ha hb hz ht
    unfold rem δ γ
    simpa only [mul_zero, sub_zero, add_zero] using
      ((((((h.sub h00).sub ((h10.sub h00).const_mul u)).sub ((h01.sub h00).const_mul v)).sub
        (((h20.sub (h10.const_mul 2)).add h00).const_mul ((u^2-u)/2))).sub
        (((h02.sub (h01.const_mul 2)).add h00).const_mul ((v^2-v)/2))).sub
        ((((h11.sub h10).sub h01).add h00).const_mul (u*v)))
  refine hm.congr' (Eventually.of_forall fun N => ?_)
  have hj := jetsum_exact a b N u v
  simp only [rem, corrected, δ, γ, sqsum_symm a b N 0 1, sqsum_symm a b N 0 2] at *
  linarith only [hj]

lemma shift (a b : ℝ) (N : ℕ) (u v : ℝ) :
    sqsum a b N (u+1) v - sqsum a b N u v =
      ∑ j ∈ range N, (F (Q a b ((N+u)/N) ((j+v)/N)) -
        F (Q a b (u/N) ((j+v)/N))) := by
  unfold sqsum
  rw [sum_comm, sum_comm (f := fun (i j : ℕ) => F (Q a b (((i:ℝ)+u)/N) (((j:ℝ)+v)/N))),
    ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have h := sum_range_sub (fun i : ℕ => F (Q a b (((i:ℝ)+u)/N) (((j:ℝ)+v)/N))) N
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add, add_right_comm (↑_ : ℝ) 1,
    add_assoc, ← sum_sub_distrib] using h

lemma γ_eq (a b : ℝ) {N : ℕ} (hN : 0 < N) :
    γ (sqsum a b N) = F (2*a+b) - 2*F a + 1 := by
  have hh : (N:ℝ)/N = 1 := div_self (by positivity)
  have h0 := shift a b N 0 0
  have h1 := shift a b N 0 1
  simp only [add_zero, zero_add, hh, zero_div] at h0 h1
  change sqsum a b N 1 1 - sqsum a b N 1 0 - sqsum a b N 0 1 + sqsum a b N 0 0 = _
  rw [show ∀ t u v w : ℝ, t-u-v+w=(t-v)-(u-w) by intros; ring, h1, h0]
  have ht := sum_range_sub (fun j : ℕ => F (Q a b 1 ((j:ℝ)/N)) - F (Q a b 0 ((j:ℝ)/N))) N
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, hh, zero_div] at ht
  rw [← sum_sub_distrib, ht]
  simp [Q, show a*(1+1)+b=2*a+b by ring]
  ring

lemma δ_eq {b : ℝ} (hb : 0 ≤ b) {N : ℕ} (hN : 0 < N) :
    δ (sqsum 1 b N) = ∑ j ∈ range N, (F (((j:ℝ)/N)^2) -
      F (Q 1 b (1/N) ((j:ℝ)/N))) := by
  have hh : (N:ℝ)/N = 1 := div_self (by positivity)
  have h0 := shift 1 b N 0 0
  have h1 := shift 1 b N 1 0
  simp only [add_zero, zero_add, hh, zero_div, one_add_one_eq_two] at h0 h1
  simp only [δ, show ∀ t u v : ℝ, t-2*u+v=(t-u)-(u-v) by intros; ring, h1, h0, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hj : 0 ≤ (j:ℝ)/N := by positivity
  have zero : ∀ x : ℝ, 1 ≤ x → F (Q 1 b x ((j:ℝ)/N)) = 0 := by
    intro x hx
    have hx' : 0 ≤ x := by linarith
    apply F_vanish
    unfold Q
    nlinarith [show 0 ≤ b*x*((j:ℝ)/N) by positivity, sq_nonneg ((j:ℝ)/N)]
  rw [zero _ (by rw [add_div, hh]; simp), zero _ le_rfl]
  simp [Q]
  ring

def C (K : ℝ) := B K + 3*K + 3*K^2

lemma first {z h r K : ℝ} (hz : 0 ≤ z) (hh : h ∈ Set.Icc 0 1)
    (hr : r ∈ Set.Icc 0 K) (hk : 1 ≤ K) :
    |F (z + h*r+h^2) - (F z + G z*h*r)| ≤ C K*h^2 := by
  have ha := second hz hh hr (show (1:ℝ) ∈ Set.Icc 0 K from ⟨zero_le_one,hk⟩)
  have hK : 0 ≤ K := by linarith
  have hb : B K*h^3 ≤ B K*h^2 := by
    have h2 : h^3 ≤ h^2 := by rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hh.2
    exact mul_le_mul_of_nonneg_left h2 (by unfold B; positivity)
  have hc : |h^2*G z| ≤ h^2*3 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (G_bound hz) (sq_nonneg _)
  have hd : |h^2*J z*r^2| ≤ h^2*3*K^2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg h), abs_of_nonneg (sq_nonneg r)]
    obtain ⟨hr0,hr⟩ := hr
    gcongr
    exact J_bound hz
  simp only [mul_one] at ha
  rw [abs_le] at ha hc hd ⊢
  unfold C
  constructor <;> linarith only [ha,hb,hc,hd,mul_le_mul_of_nonneg_right hk (sq_nonneg h)]

lemma δ_bound {b h y : ℝ} (hb : 0 ≤ b) (hh : h ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    |F (y^2) - F (Q 1 b h y) - b/2*(F (y^2) - F ((y+h)^2))| ≤
    ((1+b/2)*C (b+2))*h^2 := by
  have h0 : 1 ≤ b+2 := by linarith
  have hb' : b*y ∈ Set.Icc 0 (b+2) :=
    ⟨mul_nonneg hb hy.1, by nlinarith [hy.2]⟩
  have ht : 2*y ∈ Set.Icc 0 (b+2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have ha := first (sq_nonneg y) hh hb' h0
  have hc := first (sq_nonneg y) hh ht h0
  rw [show Q 1 b h y = y^2+h*(b*y)+h^2 by unfold Q; ring,
    show (y+h)^2 = y^2+h*(2*y)+h^2 by ring]
  rw [abs_le] at ha hc ⊢
  constructor <;> linarith only [ha,mul_le_mul_of_nonneg_left hc.1 hb,
    mul_le_mul_of_nonneg_left hc.2 hb]

lemma δ_lim {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun N => δ (sqsum 1 b N)) atTop (𝓝 (b/2)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  apply tend_zero_div ((1+b/2)*C (b+2))
  intro N hN
  have ht : ∑ j ∈ range N, (F (((j:ℝ)/N)^2) - F (((j:ℝ)/N+1/(N:ℝ))^2)) = 1 := by
    have ht := sum_range_sub' (fun j : ℕ => F (((j:ℝ)/N)^2)) N
    have hh : (N:ℝ)/N = 1 := div_self (by positivity)
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_div, hh, zero_div,
      one_pow, zero_pow (by decide : (2:ℕ) ≠ 0), F_zero, F_vanish le_rfl, sub_zero] using ht
  rw [δ_eq hb hN]
  have hh : b/2 = ∑ j ∈ range N, b/2 * (F (((j:ℝ)/N)^2) - F (((j:ℝ)/N+1/(N:ℝ))^2)) := by
    rw [← mul_sum, ht, mul_one]
  rw [show (1+b/2)*C (b+2)/N=(range N).card * (((1+b/2)*C (b+2))*(1/N)^2) by
    rw [card_range]; field_simp]
  conv => lhs; arg 1; rhs; rw [hh]
  rw [← sum_sub_distrib]
  exact sum_bd _ _ fun _ hj => δ_bound hb (step_small hN) (mesh_small hj)

def bernTerm (b u v : ℝ) := u*v+b/4*(u^2-u+v^2-v)

lemma cone_cell {b u v : ℝ} (hb : 0 ≤ b)
    (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    Tendsto (fun N => corrected (sqsum 1 b N) u v) atTop (𝓝 (bernTerm b u v)) := by
  have g : Tendsto (fun N => γ (sqsum 1 b N)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun N hN => ?_)
    dsimp only
    rw [γ_eq _ _ hN, F_vanish (by linarith : 1 ≤ 2*1+b), F_vanish le_rfl]
    ring
  have t := (corrected_lim zero_le_one hb hu hv).add
    (((δ_lim hb).const_mul ((u^2-u+v^2-v)/2)).add (g.const_mul (u*v)))
  rw [show bernTerm b u v = 0+((u^2-u+v^2-v)/2 * (b/2) + u*v*1) by unfold bernTerm; ring]
  simpa only [sub_add_cancel] using t

lemma cone_lim {ι : Type*} (s : Finset ι) (w u v : ι → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hu : ∀ i ∈ s, u i ∈ Set.Icc 0 1) (hv : ∀ i ∈ s, v i ∈ Set.Icc 0 1)
    (h0 : ∑ i ∈ s, w i = 0) (h1 : ∑ i ∈ s, w i * (u i + v i) = 0) :
    Tendsto (fun N => ∑ i ∈ s, w i * sqsum 1 b N (u i) (v i)) atTop
      (𝓝 (∑ i ∈ s, w i * bernTerm b (u i) (v i))) := by
  have he := tendsto_finsetSum s fun i hi => (cone_cell hb (hu i hi) (hv i hi)).const_mul (w i)
  refine he.congr' (Eventually.of_forall fun N => ?_)
  simp only [corrected, mul_sub, sum_sub_distrib, ← mul_assoc, ← sum_mul, h0, h1,
    zero_mul, sub_zero]

lemma overlap_cell {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1) :
    Tendsto (fun N => sqsum 0 1 N u v - sqsum 0 1 N u 0 -
      sqsum 0 1 N 0 v + sqsum 0 1 N 0 0) atTop (𝓝 (-(u*v))) := by
  have hz : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have cr := @corrected_lim 0 1
  have t := ((cr le_rfl zero_le_one hu hv).sub (cr le_rfl zero_le_one hu hz)).sub (cr le_rfl zero_le_one hz hv)
  have r := t.sub_const (u*v)
  rw [show -(u*v)=0-0-0-u*v by ring]
  refine r.congr' ((eventually_gt_atTop 0).mono fun N hN => ?_)
  dsimp only
  rw [γ_eq _ _ hN, show (2:ℝ)*0+1=1 by ring, F_vanish le_rfl, F_zero]
  unfold corrected; ring

lemma overlap_lim {ι : Type*} (s : Finset ι) (w u v : ι → ℝ)
    (hu : ∀ i ∈ s, u i ∈ Set.Icc 0 1) (hv : ∀ i ∈ s, v i ∈ Set.Icc 0 1)
    (h0 : ∀ f : ℝ → ℝ, ∑ i ∈ s, w i * f (u i) = 0)
    (h1 : ∀ f : ℝ → ℝ, ∑ i ∈ s, w i * f (v i) = 0) :
    Tendsto (fun N => ∑ i ∈ s, w i * sqsum 0 1 N (u i) (v i)) atTop
      (𝓝 (-(∑ i ∈ s, w i * (u i * v i)))) := by
  have he := tendsto_finsetSum s fun i hi =>
    (overlap_cell (hu i hi) (hv i hi)).const_mul (w i)
  simp only [mul_neg, sum_neg_distrib] at he
  refine he.congr' (Eventually.of_forall fun N => ?_)
  simp only [mul_add, mul_sub, sum_sub_distrib, sum_add_distrib]
  rw [h0 (fun x => sqsum 0 1 N x 0), h1 (fun y => sqsum 0 1 N 0 y),
    h0 (fun _ => sqsum 0 1 N 0 0)]
  ring

/- Truncated strips of the divisor hyperbola. Oddness removes the second-order
coefficient even when the last grid point lies at the moving cutoff. -/
def rowErr (z v : ℝ) (j : ℕ) :=
  F (z*(j+v)) - F (z*(j+(1-v))) - (2*v-1)*(F (z*(j+1)) - F (z*j))

lemma rowErr_bound {z v : ℝ} (hz : 0 ≤ z) (hv : v ∈ Set.Icc 0 1) (j : ℕ) :
    |rowErr z v j| ≤ 3*z^3 := by
  have e : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |F (z*(j+t)) - (F (z*j)+G (z*j)*(z*t)+J (z*j)*(z*t)^2)| ≤ z^3 := by
    intro t ht ht'
    rw [mul_add]
    exact (jet_bound _ (mul_nonneg hz ht)).trans
      (pow_le_pow_left₀ (mul_nonneg hz ht) (mul_le_of_le_one_right hz ht') _)
  have e1 := e 1 zero_le_one le_rfl
  have e2 := e v hv.1 hv.2
  have e3 := e (1-v) (by linarith [hv.2]) (by linarith [hv.1])
  have e4 := mul_le_mul (show |2*v-1| ≤ 1 by
    rw [abs_le]; constructor <;> linarith [hv.1,hv.2]) e1 (abs_nonneg _) zero_le_one
  rw [← abs_mul, one_mul] at e4
  unfold rowErr
  rw [abs_le] at e2 e3 e4 ⊢
  constructor <;> linarith only [e2,e3,e4]

lemma rowErr_zero {z v : ℝ} (hz : 0 ≤ z) (hv : v ∈ Set.Icc 0 1) {j : ℕ}
    (hj : 1 ≤ z*j) : rowErr z v j = 0 := by
  have e : ∀ t : ℝ, 0 ≤ t → F (z*(j+t)) = 0 := fun t ht =>
    F_vanish (hj.trans (mul_le_mul_of_nonneg_left (by linarith) hz))
  rw [rowErr, e _ hv.1, e _ (sub_nonneg.mpr hv.2), e _ zero_le_one, F_vanish hj]
  ring

lemma row_bound {z v : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) (hv : v ∈ Set.Icc 0 1)
    {T : ℕ} (hT : 1 ≤ z*T) : |(∑ j ∈ range T, (F (z*(j+v)) - F (z*(j+(1-v))))) +
      (2*v-1)| ≤ 6*z^2 := by
  have hceil := Nat.ceil_le.mpr ((div_le_iff₀' hz).mpr hT)
  have hcut : ∑ j ∈ range ⌈1/z⌉₊, rowErr z v j = ∑ j ∈ range T, rowErr z v j := by
    refine sum_subset (range_mono hceil) fun j _ hj => rowErr_zero hz.le hv ?_
    rw [← div_le_iff₀' hz]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (not_lt.mp (mt mem_range.mpr hj)))
  have bound := sum_bd (range ⌈1/z⌉₊) (rowErr z v) fun j _ => rowErr_bound hz.le hv j
  rw [hcut,card_range] at bound
  have telescope : ∑ j ∈ range T, (F (z*(j+1)) - F (z*j)) = -1 := by
    have ht := sum_range_sub (fun j : ℕ => F (z*j)) T
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, F_zero, F_vanish hT,
      zero_sub] using ht
  simp only [rowErr, sum_sub_distrib, ← mul_sum] at bound
  rw [sum_sub_distrib] at telescope
  rw [telescope, mul_neg_one, sub_neg_eq_add] at bound
  rw [sum_sub_distrib]
  refine bound.trans ?_
  calc
    _ ≤ (1/z+1)*(3*z^3) :=
      mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/z)).le (by positivity)
    _ = (1+z)*(3*z^2) := by field_simp
    _ ≤ 2*(3*z^2) := by gcongr; linarith
    _ = _ := by ring

def strip (d N : ℕ) (u v : ℝ) :=
  ∑ i ∈ range N, ∑ j ∈ range (d*N*N), F ((((i:ℝ)+u)/N^2)*(j+v))

lemma strip_cell {d : ℕ} {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
    (hd : 1 ≤ d*u) :
    Tendsto (fun N => strip d N u v - strip d N u (1-v) + N*(2*v-1)) atTop (𝓝 0) := by
  apply tend_zero_div 6
  intro N hN
  have he : (N:ℝ)*(2*v-1) = ∑ _ ∈ range N, (2*v-1) := by simp [mul_sub]
  rw [strip, strip, he, ← sum_sub_distrib, ← sum_add_distrib,
    show 6/(N:ℝ) = (range N).card * (6 * (1/(N:ℝ))^2) by rw [card_range]; field_simp]
  refine sum_bd _ _ fun i hi => ?_
  rw [← sum_sub_distrib]
  have hu0 : 0 < u := pos_of_mul_pos_right (zero_lt_one.trans_le hd) (by positivity)
  have hz : 0 < ((i:ℝ)+u)/N^2 := by positivity
  have hsu : ((i:ℝ)+u)/N^2 ≤ 1/(N:ℝ) := by
    have hi' : (i:ℝ)+1 ≤ N := by exact_mod_cast mem_range.mp hi
    field_simp; linarith [hu.2]
  have ht : 1 ≤ ((i:ℝ)+u)/N^2 * ↑(d*N*N) := by
    push_cast
    rw [show ((i:ℝ)+u)/N^2 * (↑d*N*N) = ↑d*((i:ℝ)+u) by field_simp]
    exact hd.trans (mul_le_mul_of_nonneg_left (by simp) (by positivity))
  exact (row_bound hz (hsu.trans (step_small hN).2) hv ht).trans (by gcongr)

lemma strip_lim {ι : Type*} (s : Finset ι) (w u v : ι → ℝ) {d : ℕ}
    (hu : ∀ i ∈ s, u i ∈ Set.Icc 0 1) (hv : ∀ i ∈ s, v i ∈ Set.Icc 0 1)
    (hd : ∀ i ∈ s, w i ≠ 0 → 1 ≤ d * u i)
    (h0 : ∀ f : ℝ → ℝ, ∑ i ∈ s, w i * f (v i) = 0)
    (h1 : ∀ f : ℝ → ℝ → ℝ, ∑ i ∈ s, w i * f (u i) (1-v i) =
      -(∑ i ∈ s, w i * f (u i) (v i))) :
    Tendsto (fun N => ∑ i ∈ s, w i * strip d N (u i) (v i)) atTop (𝓝 0) := by
  have e : ∀ i ∈ s, Tendsto
      (fun N => w i*(strip d N (u i) (v i) - strip d N (u i) (1-v i) + N*(2*v i-1))) atTop
      (𝓝 (0:ℝ)) := by
    intro i hi
    by_cases hw : w i = 0
    · simp [hw]
    simpa only [mul_zero] using (strip_cell (hu i hi) (hv i hi) (hd i hi hw)).const_mul (w i)
  have t := (tendsto_finsetSum s e).div_const 2
  simp only [sum_const_zero, zero_div] at t
  refine t.congr' (Eventually.of_forall fun N => ?_)
  dsimp only
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [h1 (strip d N), h0 (fun x => ↑N * (2*x)), h0 (fun _ => (N:ℝ)*1)]
  ring

lemma blocks {R : Type*} [AddCommMonoid R] {d : ℕ} (hd : 0 < d)
    (m : ℕ) (f : ℕ → R) : ∑ i ∈ range (d*m), f i =
      ∑ i ∈ range d, ∑ k ∈ range m, f (i+d*k) := by
  symm
  rw [← sum_product' (f := fun i k => f (i+d*k))]
  refine sum_bij' (fun x _ => x.1+d*x.2) (fun i _ => (i%d,i/d)) ?_ ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨i,k⟩ h
    simp only [mem_product,mem_range] at h ⊢
    have h' := Nat.mul_le_mul_left d h.2
    rw [Nat.mul_succ] at h'
    omega
  · intro i hi
    simp only [mem_product, mem_range] at *
    exact ⟨Nat.mod_lt _ hd, Nat.div_lt_of_lt_mul hi⟩
  · rintro ⟨i,k⟩ h
    simp only [mem_product, mem_range] at h
    simp [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hd,
      Nat.mod_eq_of_lt h.1, Nat.div_eq_of_lt h.1]
  · exact fun i _ => Nat.mod_add_div i d

abbrev box (d : ℕ) := range d ×ˢ range d
abbrev px (d : ℕ) (z : ℕ × ℕ) := (z.1:ℝ)/d
abbrev py (d : ℕ) (z : ℕ × ℕ) := (z.2:ℝ)/d
abbrev weight (W : ℕ → ℕ → ℝ) (z : ℕ × ℕ) := W z.1 z.2

lemma blocks2 {d : ℕ} (hd : 0 < d) (m n : ℕ)
    (W : ℕ → ℕ → ℝ) (hw : ∀ i j, W i j = W (i%d) (j%d)) (f : ℝ → ℝ → ℝ) :
    ∑ i ∈ range (d*m), ∑ j ∈ range (d*n), W i j * f (i/d) (j/d) =
    ∑ z ∈ box d, weight W z * (∑ i ∈ range m, ∑ j ∈ range n,
      f (i+px d z) (j+py d z)) := by
  rw [blocks hd, sum_product]
  refine sum_congr rfl fun u hu => ?_
  simp only [blocks hd n, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v hv => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hw (u+d*i), Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (mem_range.mp hu), Nat.mod_eq_of_lt (mem_range.mp hv)]
  dsimp [weight, px, py]
  push_cast
  rw [show ((u:ℝ)+d*i)/d = i+u/(d:ℝ) by field_simp; ring,
    show ((v:ℝ)+d*j)/d = j+v/(d:ℝ) by field_simp; ring]

lemma odd_reflect {d : ℕ} (hd : 0 < d) (w : ℕ → ℝ) (hw : w 0 = 0)
    (ho : ∀ i ∈ range d, w (d-i) = -w i) (f : ℝ → ℝ) :
    ∑ i ∈ range d, w i * f (1-i/d) = -(∑ i ∈ range d, w i * f (i/d)) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [sum_range_succ', sum_range_succ', hw, zero_mul, zero_mul, add_zero, add_zero,
    ← sum_neg_distrib]
  conv => rhs; rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [show n-1-i+1=(n+1)-(i+1) by omega, ho _ (mem_range.mpr (by omega)),
    Nat.cast_sub (by omega : i+1 ≤ n+1), sub_div, div_self (by positivity), neg_mul, neg_neg]

structure OddBlock (d : ℕ) (W : ℕ → ℕ → ℝ) : Prop where
  pos : 0 < d
  per : ∀ i j, W i j = W (i%d) (j%d)
  ox : ∀ i ∈ range d, ∀ j ∈ range d, W (d-i) j = -W i j
  oy : ∀ j ∈ range d, ∀ i ∈ range d, W i (d-j) = -W i j

variable {d : ℕ} {W : ℕ → ℕ → ℝ}

lemma OddBlock.transpose (w : OddBlock d W) : OddBlock d (fun i j => W j i) :=
  ⟨w.pos, fun i j => w.per j i, w.oy, w.ox⟩

lemma OddBlock.zero (w : OddBlock d W) (j : ℕ) (hj : j ∈ range d) : W 0 j = 0 := by
  have h := w.ox 0 (mem_range.mpr w.pos) j hj
  rw [tsub_zero, w.per d j, Nat.mod_self, Nat.mod_eq_of_lt (mem_range.mp hj)] at h
  linarith

lemma OddBlock.cancel (w : OddBlock d W) (f : ℝ → ℝ) :
    ∑ i ∈ box d, weight W i * f (py d i) = 0 := by
  rw [sum_product, sum_comm]
  refine sum_eq_zero fun j hj => ?_
  have e := odd_reflect w.pos (fun i => W i j) (w.zero _ hj)
    (fun i hi => w.ox i hi j hj) (fun _ => f ((j:ℝ)/d))
  dsimp [weight, py] at *
  linarith only [e]

lemma OddBlock.reflection (w : OddBlock d W) (f : ℝ → ℝ → ℝ) :
    ∑ i ∈ box d, weight W i * f (px d i) (1-py d i) =
      -(∑ i ∈ box d, weight W i * f (px d i) (py d i)) := by
  rw [sum_product, sum_product, ← sum_neg_distrib]
  exact sum_congr rfl fun i hi => odd_reflect w.pos (W i) (w.transpose.zero i hi)
    (fun j hj => w.oy j hj i hi) (f ((i:ℝ)/d))

lemma OddBlock.strip (w : OddBlock d W) :
    Tendsto (fun N => ∑ i ∈ box d, weight W i * strip d N (px d i) (py d i)) atTop (𝓝 0) := by
  refine strip_lim _ _ _ _ (fun _ h => mesh_small (mem_product.mp h).1)
    (fun _ h => mesh_small (mem_product.mp h).2) ?_ w.cancel w.reflection
  intro z hz hw
  have hi : z.1 ≠ 0 := by
    intro h; apply hw
    rw [weight, h]
    exact w.zero _ (mem_product.mp hz).2
  have hd := w.pos
  rw [px, mul_div_cancel₀ _ (show (d:ℝ) ≠ 0 by positivity)]
  exact_mod_cast Nat.pos_of_ne_zero hi

lemma OddBlock.overlap (w : OddBlock d W) :
    Tendsto (fun N => ∑ i ∈ box d, weight W i * sqsum 0 1 N (px d i) (py d i)) atTop
      (𝓝 (-(∑ i ∈ box d, weight W i * (px d i * py d i)))) := by
  refine overlap_lim _ _ _ _ (fun _ h => mesh_small (mem_product.mp h).1)
    (fun _ h => mesh_small (mem_product.mp h).2) ?_ w.cancel
  intro f
  have e := w.transpose.cancel f
  rw [sum_product, sum_comm] at e
  rw [sum_product]
  exact e

def rect (W : ℕ → ℕ → ℝ) (X Y Z : ℕ) :=
  ∑ i ∈ range Y, ∑ j ∈ range Z, W i j * F ((i:ℝ)*j/(X:ℝ)^2)

lemma rect_blocks (w : OddBlock d W) (N m n : ℕ) :
    rect W (d*N) (d*m) (d*n) =
    ∑ z ∈ box d, weight W z * (∑ i ∈ range m, ∑ j ∈ range n,
      F ((((i:ℝ)+px d z)/N^2)*(j+py d z))) := by
  rw [← blocks2 w.pos m n W w.per (fun x y => F ((x/N^2)*y))]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    congrArg (W i j * ·) (congrArg F (by push_cast; rw [mul_pow]; ring))

lemma rect_strip (w : OddBlock d W) :
    Tendsto (fun N => rect W (d*N) (d*N) ((d*N)^2)) atTop (𝓝 0) := by
  refine w.strip.congr' (Eventually.of_forall fun N => ?_)
  dsimp only
  rw [show (d*N)^2=d*(d*N*N) by ring, rect_blocks w]
  rfl

lemma rect_overlap (w : OddBlock d W) :
    Tendsto (fun N => rect W (d*N) (d*N) (d*N)) atTop
      (𝓝 (-(∑ i ∈ box d, weight W i * (px d i * py d i)))) := by
  refine w.overlap.congr' (Eventually.of_forall fun N => ?_)
  dsimp only
  rw [rect_blocks w]
  refine sum_congr rfl fun z _ => congrArg (weight W z * ·) ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg F (by unfold Q; ring)

lemma rect_flip (W : ℕ → ℕ → ℝ) (X Y Z : ℕ) :
    rect W X Y Z = rect (fun i j => W j i) X Z Y := by
  unfold rect
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [mul_comm (i:ℝ)]

lemma hyperbola (W : ℕ → ℕ → ℝ) {X : ℕ} (h : 0 < X) :
    rect W X (X^2) (X^2) =
      rect W X X (X^2) + rect W X (X^2) X - rect W X X X := by
  have hX : X ≤ X^2 := by nlinarith
  rw [eq_sub_iff_add_eq, ← sub_eq_sub_iff_add_eq_add]
  simp only [rect, ← sum_sub_distrib]
  symm
  refine sum_subset (range_mono hX) fun i _ hi => ?_
  have hi' : X ≤ i := not_lt.mp (mt mem_range.mpr hi)
  apply sub_eq_zero.mpr
  symm
  refine sum_subset (range_mono hX) fun j _ hj => ?_
  have hj' : X ≤ j := not_lt.mp (mt mem_range.mpr hj)
  rw [F_vanish, mul_zero]
  rw [one_le_div (by positivity), pow_two]
  gcongr

theorem hyperbola_lim (w : OddBlock d W) :
    Tendsto (fun N => rect W (d*N) ((d*N)^2) ((d*N)^2)) atTop
      (𝓝 (∑ i ∈ box d, weight W i * (px d i * py d i))) := by
  have t := ((rect_strip w).add (rect_strip w.transpose)).sub (rect_overlap w)
  simp only [zero_add, zero_sub, neg_neg] at t
  refine t.congr' ((eventually_gt_atTop 0).mono fun N hN => ?_)
  dsimp only
  rw [hyperbola _ (Nat.mul_pos w.pos hN), rect_flip W _ ((d*N)^2) (d*N)]

/- The cone generated by 1 and ε². We use period q = 107 throughout. -/
abbrev Pair := ℕ × ℕ
abbrev Tile := Pair × ℕ

def pairSet (m : ℕ) := {z : Pair | z.1 < m ∧ z.2 < m ∧ z.1 % 2 = z.2 % 2}
lemma pairFinite (m : ℕ) : (pairSet m).Finite := by
  apply (box m).finite_toSet.subset
  intro z hz
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio, box]
  exact ⟨hz.1,hz.2.1⟩

def pairs : Finset Pair := (pairFinite 214).toFinset
def tiles (n : ℕ) := pairs ×ˢ range (4*n)

lemma in_pairs {c d : ℕ} : (c,d) ∈ pairs ↔ c < 214 ∧ d < 214 ∧ c%2=d%2 := by
  simp [pairs, pairSet]

def normCD (n c d : ℕ) : ℤ :=
  (((c:ℤ)+d)/2)*(((c:ℤ)-d)/2)+n*c*d

lemma norm4 {n c d : ℕ} (hp : c%2=d%2) :
    4*normCD n c d = (c:ℤ)^2-(d:ℤ)^2+4*n*c*d := by
  have hp1 : 2*(((c:ℤ)+d)/2)=c+d := by omega
  have hp2 : 2*(((c:ℤ)-d)/2)=c-d := by omega
  unfold normCD
  linear_combination (2*(((c:ℤ)-d)/2))*hp1 + ((c:ℤ)+d)*hp2

structure Odd107 (h : ℤ → ℤ) : Prop where
  per : ∀ {x y : ℤ}, x ≡ y [ZMOD 107] → h x = h y
  odd : ∀ x, h (-x) = -h x

def wt (n : ℕ) (h : ℤ → ℤ) (p : Pair) : ℝ := h (normCD n p.1 p.2)
def Wt (n : ℕ) (h : ℤ → ℤ) (z : Tile) := wt n h z.1

def negC (c : ℕ) := (214-c)%214
def rotate (p : Pair) := (p.2, negC p.1)
def turn (p : Pair) := (negC p.2,p.1)

def A (n c d : ℕ) := (4*n*c+213-d)/214
def carry (n c d : ℕ) := 214*A n c d + d - 4*n*c
def flipP (n : ℕ) (p : Pair) := (negC p.1, carry n p.1 p.2)

lemma neg_lt (c : ℕ) : negC c < 214 := by unfold negC; omega
lemma neg_mem {c : ℕ} (hc : c < 214) : negC c%2=c%2 := by unfold negC; omega
lemma neg_negC {c : ℕ} (hc : c < 214) : negC (negC c)=c := by unfold negC; omega
lemma neg_mod {c : ℕ} (hc : c < 214) : (negC c:ℤ) ≡ -c [ZMOD 107] := by
  unfold negC Int.ModEq; omega

lemma carry_info {n c d : ℕ} (hd : d < 214) :
    carry n c d < 214 ∧ 214*A n c d + d = 4*n*c + carry n c d := by
  unfold carry A; omega

lemma carry_mem {n c d : ℕ} (hd : d < 214) : carry n c d%2=d%2 := by
  have hx := (carry_info (n:=n) (c:=c) hd).2
  rw [mul_assoc 4] at hx
  omega

lemma carry_mod {n c d : ℕ} (hd : d < 214) :
    (carry n c d:ℤ) ≡ (d:ℤ)-4*n*c [ZMOD 214] := by
  have ht := congrArg (Nat.cast : ℕ → ℤ) (carry_info (n:=n) (c:=c) hd).2
  push_cast at ht
  unfold Int.ModEq; omega

lemma pin {p : Pair} : p ∈ pairs ↔ p.1 < 214 ∧ p.2 < 214 ∧ p.1%2=p.2%2 := by
  simp [pairs, pairSet]

lemma rotate_in {p : Pair} (hp : p ∈ pairs) : rotate p ∈ pairs := by
  obtain ⟨hc,hd,h⟩ := pin.mp hp
  exact pin.mpr ⟨hd, neg_lt p.1, h.symm.trans (neg_mem hc).symm⟩

lemma turn_in {p : Pair} (hp : p ∈ pairs) : turn p ∈ pairs := by
  obtain ⟨hc,hd,h⟩ := pin.mp hp
  exact pin.mpr ⟨neg_lt p.2, hc, (neg_mem hd).trans h.symm⟩

lemma flipP_in (n : ℕ) {p : Pair} (hp : p ∈ pairs) : flipP n p ∈ pairs := by
  obtain ⟨hc,hd,h⟩ := pin.mp hp
  exact pin.mpr ⟨neg_lt p.1, (carry_info (n:=n) (c:=p.1) hd).1, (neg_mem hc).trans
    (h.trans (carry_mem (n:=n) (c:=p.1) hd).symm)⟩

lemma carry_carry {n c d : ℕ} (hc : c < 214) (hd : d < 214) :
    carry n (negC c) (carry n c d) = d := by
  have hl := (carry_info (n:=n) (c:=c) hd).1
  have ht := (carry_info (n:=n) (c:=negC c) hl).1
  have ha : (negC c:ℤ) ≡ -c [ZMOD 214] := by unfold negC Int.ModEq; omega
  have hb := (carry_mod (n:=n) (c:=negC c) hl).trans
    ((carry_mod hd).sub (ha.mul_left (4*(n:ℤ))))
  rw [show (d:ℤ)-4*n*c-4*n*(-(c:ℤ)) = d by ring] at hb
  unfold Int.ModEq at hb
  omega

lemma rot_swap {R : Type*} [AddCommMonoid R] (f : Pair → R) :
    ∑ p ∈ pairs, f (rotate p) = ∑ p ∈ pairs, f p := by
  refine sum_bij' (fun p _ => rotate p) (fun p _ => turn p)
    (fun _ hp => rotate_in hp) (fun _ hp => turn_in hp) ?_ ?_ (by intros; rfl)
  · intro p hp
    simp [turn, rotate, neg_negC (pin.mp hp).1]
  · intro p hp
    simp [turn, rotate, neg_negC (pin.mp hp).2.1]

lemma flip_swap {R : Type*} [AddCommMonoid R] (n : ℕ) (f : Pair → R) :
    ∑ p ∈ pairs, f (flipP n p) = ∑ p ∈ pairs, f p := by
  have e : ∀ p ∈ pairs, flipP n (flipP n p) = p := by
    intro p hp
    simp [flipP, neg_negC (pin.mp hp).1, carry_carry (pin.mp hp).1 (pin.mp hp).2.1]
  exact sum_bij' (fun p _ => flipP n p) (fun p _ => flipP n p)
    (fun _ hp => flipP_in n hp) (fun _ hp => flipP_in n hp) e e (by intros; rfl)

lemma mod4cancel {a b : ℤ} (h : 4*a ≡ 4*b [ZMOD 107]) : a ≡ b [ZMOD 107] := by
  unfold Int.ModEq at *
  omega

lemma norm_mod {n c d C D : ℕ} (hp : c%2=d%2)
    (hc : (c:ℤ) ≡ C [ZMOD 107]) (hd : (d:ℤ) ≡ D [ZMOD 107]) (hq : C%2=D%2) :
    normCD n c d ≡ normCD n C D [ZMOD 107] := by
  apply mod4cancel
  rw [norm4 hp, norm4 hq]
  exact ((hc.pow 2).sub (hd.pow 2)).add ((hc.mul_left (4*n)).mul hd)

variable {n : ℕ} {h : ℤ → ℤ}
lemma wt_rot (hh : Odd107 h) (n : ℕ) {p : Pair} (hp : p ∈ pairs) :
    wt n h (rotate p) = -wt n h p := by
  have hp' := pin.mp (rotate_in hp)
  have e : normCD n (rotate p).1 (rotate p).2 ≡ -normCD n p.1 p.2 [ZMOD 107] := by
    apply mod4cancel
    rw [mul_neg, norm4 hp'.2.2, norm4 (pin.mp hp).2.2]
    dsimp [rotate]
    have hc := neg_mod (pin.mp hp).1
    refine ((Int.ModEq.refl ((p.2:ℤ)^2)).sub (hc.pow 2) |>.add
      (hc.mul_left (4*n*p.2))).trans ?_
    unfold Int.ModEq; congr 1; ring
  unfold wt
  rw [hh.per e, hh.odd, Int.cast_neg]

lemma wt_flip (hh : Odd107 h) (n : ℕ) {p : Pair} (hp : p ∈ pairs) :
    wt n h (flipP n p) = wt n h p := by
  have e : normCD n (flipP n p).1 (flipP n p).2 ≡ normCD n p.1 p.2 [ZMOD 107] := by
    apply mod4cancel
    rw [norm4 (pin.mp (flipP_in n hp)).2.2, norm4 (pin.mp hp).2.2]
    dsimp [flipP]
    have hc := neg_mod (pin.mp hp).1
    have hd := (carry_mod (n:=n) (c:=p.1) (pin.mp hp).2.1).of_dvd (by decide : (107:ℤ) ∣ 214)
    refine (((hc.pow 2).sub (hd.pow 2)).add ((hc.mul_left (4*n)).mul hd)).trans ?_
    unfold Int.ModEq; congr 1; ring
  exact congrArg (Int.cast : ℤ → ℝ) (hh.per e)

lemma sum_wt_zero (hh : Odd107 h) (n : ℕ) : ∑ p ∈ pairs, wt n h p = 0 := by
  have he := rot_swap (wt n h)
  have hz : ∑ p ∈ pairs, wt n h (rotate p) = -(∑ p ∈ pairs, wt n h p) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun _ hp => wt_rot hh _ hp
  linarith only [he,hz]

def offC (p : Pair) : ℝ := p.1/214
def offD (p : Pair) : ℝ := p.2/214
def jump (n : ℕ) (p : Pair) (l : ℕ) : ℕ := if l < A n p.1 p.2 then 0 else 1
def idx (n : ℕ) (p : Pair) (l : ℕ) : ℕ :=
  if l < A n p.1 p.2 then l+4*n-A n p.1 p.2 else l-A n p.1 p.2
def V (n : ℕ) (z : Tile) := (offD z.1+z.2)/(4*(n:ℝ))
def U (n : ℕ) (z : Tile) := offC z.1 + jump n z.1 z.2 - V n z

lemma A_le (n : ℕ) {p : Pair} (hp : p ∈ pairs) : A n p.1 p.2 ≤ 4*n := by
  have he := Nat.mul_le_mul_left (4*n) (pin.mp hp).1.le
  unfold A
  omega

lemma idx_lt (n : ℕ) {p : Pair} (hp : p ∈ pairs) {l : ℕ} (hl : l ∈ range (4*n)) :
    idx n p l < 4*n := by
  have he := A_le n hp
  rw [mem_range] at hl
  unfold idx
  split <;> omega

lemma idx_jump (n : ℕ) {p : Pair} (hp : p ∈ pairs) (l : ℕ) :
    l+4*n=A n p.1 p.2 + idx n p l + 4*n*jump n p l := by
  have he := A_le n hp
  unfold idx jump
  split <;> simp only [mul_zero,mul_one] <;> omega

lemma idx_swap {R : Type*} [AddCommMonoid R] (n : ℕ) {p : Pair} (hp : p ∈ pairs)
    (f : ℕ → R) : ∑ l ∈ range (4*n), f (idx n p l) = ∑ l ∈ range (4*n), f l := by
  have he := A_le n hp
  refine sum_bij' (fun l _ => idx n p l)
    (fun l _ => if l + A n p.1 p.2 < 4*n then l+A n p.1 p.2 else l+A n p.1 p.2-4*n)
    (fun _ hl => mem_range.mpr (idx_lt n hp hl)) ?_ ?_ ?_ (by intros; rfl)
  all_goals intro l hl; rw [mem_range] at hl
  · rw [mem_range]; split <;> omega
  all_goals unfold idx; split_ifs <;> omega

lemma U_eq (hn : 0 < n) {p : Pair} (hp : p ∈ pairs) (l : ℕ) :
    U n (p,l) = 1 - V n (flipP n p, idx n p l) := by
  have hc := (carry_info (n:=n) (c:=p.1) (pin.mp hp).2.1).2
  have h1 := congrArg (Nat.cast : ℕ → ℝ) hc
  have h2 := congrArg (Nat.cast : ℕ → ℝ) (idx_jump n hp l)
  dsimp [U,V,offC,offD,flipP]
  push_cast at h1 h2
  field_simp
  linarith

lemma V_range (hn : 0 < n) {z : Tile} (hz : z ∈ tiles n) : V n z ∈ Set.Ico 0 1 := by
  obtain ⟨hp,hl⟩ := mem_product.mp hz
  have hd : (z.1.2:ℝ) < 214 := by exact_mod_cast (pin.mp hp).2.1
  have hlt : (z.2:ℝ) + 1 ≤ 4*n := by exact_mod_cast mem_range.mp hl
  unfold V offD
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

lemma U_range (hn : 0 < n) {z : Tile} (hz : z ∈ tiles n) : U n z ∈ Set.Ioc 0 1 := by
  obtain ⟨hp,hl⟩ := mem_product.mp hz
  have hv := V_range (z:=(flipP n z.1,idx n z.1 z.2)) hn
    (mem_product.mpr ⟨flipP_in n hp,mem_range.mpr (idx_lt n hp hl)⟩)
  rw [show U n z = 1-V n (flipP n z.1,idx n z.1 z.2) from U_eq hn hp _]
  exact ⟨sub_pos.mpr hv.2, sub_le_self _ hv.1⟩

lemma sum_U (hn : 0 < n) (hh : Odd107 h) (f : ℝ → ℝ) :
    ∑ z ∈ tiles n, Wt n h z * f (U n z) =
      ∑ z ∈ tiles n, Wt n h z * f (1-V n z) := by
  rw [tiles, sum_product, sum_product]
  conv => rhs; rw [← flip_swap n]
  refine sum_congr rfl fun p hp => ?_
  conv => rhs; rw [← idx_swap n hp]
  refine sum_congr rfl fun l _ => ?_
  rw [U_eq hn hp]
  simp only [Wt, wt_flip hh n hp]

lemma sum_Wt_zero (n : ℕ) (hh : Odd107 h) : ∑ z ∈ tiles n, Wt n h z = 0 := by
  rw [tiles, sum_product, sum_comm]
  exact sum_eq_zero fun _ _ => sum_wt_zero hh n

lemma sum_Wt_one (hn : 0 < n) (hh : Odd107 h) :
    ∑ z ∈ tiles n, Wt n h z * (U n z + V n z) = 0 := by
  simp only [mul_add, sum_add_distrib]
  rw [sum_U hn hh (fun t => t)]
  simp only [mul_sub, mul_one, sum_sub_distrib, sum_Wt_zero n hh, sub_add_cancel]

def B2 (x : ℝ) := x^2-x+1/6
lemma B2_symm (x : ℝ) : B2 (1-x) = B2 x := by unfold B2; ring

def prim (m z : ℝ) := z*(z-1)*(2*z-1)/(6*m^2)-z*(z-1)/(2*m)+z/6

lemma B2_grid {m : ℕ} (hm : 0 < m) (x : ℝ) :
    ∑ l ∈ range m, B2 ((x+l)/m) = B2 x / m := by
  have hstep : ∀ l : ℕ, B2 ((x+l)/m) = prim m (x+↑(l+1)) - prim m (x+l) := by
    intro l; push_cast; unfold B2 prim; field_simp; ring
  simp_rw [hstep]
  rw [sum_range_sub (fun l : ℕ => prim m (x+l)), Nat.cast_zero, add_zero]
  unfold prim B2
  field_simp; ring

lemma B2_gridV (hn : 0 < n) (p : Pair) :
    ∑ l ∈ range (4*n), B2 (V n (p,l)) = B2 (offD p) / (4*n) := by
  have h := B2_grid (show 0 < 4*n by omega) (offD p)
  push_cast at h
  exact h

lemma sum_jump (n : ℕ) {p : Pair} (hp : p ∈ pairs) :
    ∑ l ∈ range (4*n), (jump n p l : ℝ) = 4*n - (A n p.1 p.2:ℝ) := by
  have ha := A_le n hp
  have he : ∑ l ∈ range (A n p.1 p.2), (jump n p l:ℝ) = 0 :=
    sum_eq_zero fun l hl => by simp [jump, mem_range.mp hl]
  have ht := sum_Ico_eq_sub (fun l => (jump n p l:ℝ)) ha
  rw [he, sub_zero] at ht
  rw [← ht]
  have e : ∀ l ∈ Ico (A n p.1 p.2) (4*n), (jump n p l:ℝ) = 1 := by
    intro l hl
    simp [jump, not_lt.mpr (mem_Ico.mp hl).1]
  rw [sum_congr rfl e, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Nat.cast_sub ha]
  push_cast; rfl

lemma B2_gridUV (n : ℕ) {p : Pair} (hp : p ∈ pairs) :
    ∑ l ∈ range (4*n), B2 (U n (p,l) + V n (p,l)) =
    4*n * B2 (offC p) + 2*offC p*(4*n - (A n p.1 p.2:ℝ)) := by
  have e : ∀ l : ℕ, B2 (U n (p,l) + V n (p,l)) =
      B2 (offC p) + 2*offC p*(jump n p l:ℝ) := by
    intro l
    rw [U, sub_add_cancel]
    simp only [jump]
    split <;> norm_num [B2]; ring
  simp_rw [e]
  rw [sum_add_distrib, ← mul_sum, sum_jump n hp]
  simp

lemma offC_neg {p : Pair} (hp : p ∈ pairs) :
    B2 ((negC p.1:ℝ)/214)=B2 (offC p) := by
  by_cases h : p.1 = 0
  · simp [h,negC,offC]
  have hc := (pin.mp hp).1
  rw [negC,Nat.mod_eq_of_lt (by omega : 214-p.1 < 214), Nat.cast_sub hc.le]
  push_cast
  rw [show ((214:ℝ)-p.1)/214=1-offC p by unfold offC; ring, B2_symm]

lemma rot_cancel (n : ℕ) (hh : Odd107 h) :
    ∑ p ∈ pairs, wt n h p * (B2 (offC p)+B2 (offD p)) = 0 := by
  have he := rot_swap (fun p => wt n h p * (B2 (offC p)+B2 (offD p)))
  have hz : ∑ p ∈ pairs, wt n h (rotate p) * (B2 (offC (rotate p))+B2 (offD (rotate p))) =
      -(∑ p ∈ pairs, wt n h p * (B2 (offC p)+B2 (offD p))) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun p hp => ?_
    rw [wt_rot hh n hp, show offC (rotate p)=offD p by rfl,
      show offD (rotate p)=(negC p.1:ℝ)/214 by rfl, offC_neg hp]
    ring
  linarith only [he,hz]

def coneB (n : ℕ) : ℝ := 2+16*(n:ℝ)^2
def offsetTerm (n : ℕ) (z : Tile) :=
  1/2 * B2 (U n z + V n z) + (8*(n:ℝ)^2)*B2 (V n z)
def tot (n : ℕ) (h : ℤ → ℤ) : ℤ :=
  ∑ p ∈ pairs, h (normCD n p.1 p.2) * p.1 * (4*(n:ℤ)-A n p.1 p.2)

lemma moments (hn : 0 < n) (hh : Odd107 h) :
    ∑ z ∈ tiles n, Wt n h z * bernTerm (coneB n) (U n z) (V n z) =
      ∑ z ∈ tiles n, Wt n h z * offsetTerm n z := by
  have he := sum_U hn hh B2
  simp only [B2_symm] at he
  have eq : ∀ z : Tile, Wt n h z * bernTerm (coneB n) (U n z) (V n z) =
      Wt n h z * offsetTerm n z + (4*(n:ℝ)^2)*(
        Wt n h z * B2 (U n z) - Wt n h z * B2 (V n z)) -
        ((1/2+8*(n:ℝ)^2)/6) * Wt n h z := by
    intro z; unfold bernTerm offsetTerm B2 coneB; ring
  simp_rw [eq]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib,
    he, sub_self, mul_zero, add_zero, sum_Wt_zero n hh, mul_zero, sub_zero]

lemma moments_local (hn : 0 < n) {p : Pair} (hp : p ∈ pairs) :
    ∑ l ∈ range (4*n), offsetTerm n (p,l) =
      2*n*(B2 (offC p)+B2 (offD p)) + offC p*(4*n-(A n p.1 p.2:ℝ)) := by
  unfold offsetTerm
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, B2_gridUV n hp, B2_gridV hn]
  field_simp
  ring

lemma moments_final (hn : 0 < n) (hh : Odd107 h) :
    ∑ z ∈ tiles n, Wt n h z * bernTerm (coneB n) (U n z) (V n z) =
      (tot n h:ℝ)/214 := by
  rw [moments hn hh, tiles, sum_product]
  conv => rhs; rw [← zero_add ((tot n h:ℝ)/214),
    ← mul_zero (2*(n:ℝ)), ← rot_cancel n hh, mul_sum, tot, Int.cast_sum, sum_div,
    ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  simp only [Wt]
  rw [← mul_sum, moments_local hn hp]
  unfold wt offC
  push_cast
  ring

theorem tiles_lim (hn : 0 < n) (hh : Odd107 h) :
    Tendsto (fun N => ∑ z ∈ tiles n, Wt n h z * sqsum 1 (coneB n) N (U n z) (V n z))
      atTop (𝓝 ((tot n h:ℝ)/214)) := by
  rw [← moments_final hn hh]
  exact cone_lim _ _ _ _ (by unfold coneB; positivity)
    (fun _ hz => Set.Ioc_subset_Icc_self (U_range hn hz))
    (fun _ hz => Set.Ico_subset_Icc_self (V_range hn hz))
    (sum_Wt_zero n hh) (sum_Wt_one hn hh)

/- Strict versus weak edges of the cone. A normalized integer has the
coordinates (c+d ε)/2 with d ≥ 0 and d < 4 n c. -/
def Fits (n : ℕ) (p : Pair) := p.1%2=p.2%2 ∧ p.2 < 4*n*p.1
def valN (n : ℕ) (p : Pair) := (normCD n p.1 p.2).toNat
def Reps (n m : ℕ) :=
  (range (4*m+1) ×ˢ range (4*n*(4*m+1))).filter fun p =>
    p.1%2=p.2%2 ∧ p.2 < 4*n*p.1 ∧ valN n p=m

lemma Fits.pos {p : Pair} (hp : Fits n p) : 0 < p.1 :=
  Nat.pos_of_mul_pos_left ((Nat.zero_le _).trans_lt hp.2)

lemma Fits.posN {p : Pair} (hp : Fits n p) : 0 < normCD n p.1 p.2 := by
  have hc : 0 < (p.1:ℤ) := by exact_mod_cast hp.pos
  have hd : 0 < 4*(n:ℤ)*p.1 - p.2 := sub_pos.mpr (by exact_mod_cast hp.2)
  have h : 0 < (p.1:ℤ)^2+p.2*(4*n*p.1-p.2) :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hc) (mul_nonneg (by positivity) hd.le)
  linarith only [norm4 (n:=n) hp.1,h]

lemma Fits.int {p : Pair} (hp : Fits n p) :
    (valN n p:ℤ) = normCD n p.1 p.2 := Int.toNat_of_nonneg hp.posN.le

lemma Fits.value {p : Pair} (hp : Fits n p) : 0 < valN n p := by
  have he := hp.int
  have hz := hp.posN
  omega

lemma Fits.formula {p : Pair} (hp : Fits n p) :
    4*valN n p = p.1^2+p.2*(4*n*p.1-p.2) := by
  zify [hp.2.le]
  rw [hp.int, norm4 hp.1]
  ring

lemma Fits.bound {p : Pair} (hp : Fits n p) : p.1 ^ 2 ≤ 4 * valN n p := by
  rw [hp.formula]
  omega

lemma mem_reps {m : ℕ} {p : Pair} : p ∈ Reps n m ↔ Fits n p ∧ valN n p=m := by
  simp only [Reps, mem_filter, mem_product, mem_range]
  refine ⟨fun h => ⟨⟨h.2.1,h.2.2.1⟩,h.2.2.2⟩, ?_⟩
  rintro ⟨hp,rfl⟩
  have he : p.1 < 4*valN n p+1 := by nlinarith [hp.bound]
  exact ⟨⟨he,lt_of_lt_of_le hp.2 (Nat.mul_le_mul_left _ he.le)⟩,hp.1,hp.2,rfl⟩

abbrev Cell := Tile × Pair
def cells (n M : ℕ) := tiles n ×ˢ box M

def point (n : ℕ) (z : Cell) : Pair :=
  (z.1.1.1+214*(z.2.1+z.2.2+jump n z.1.1 z.1.2),
   z.1.1.2+214*(z.1.2+4*n*z.2.2))

lemma point_par {z : Cell} (n : ℕ) (hz : z.1.1 ∈ pairs) :
    (point n z).1%2=(point n z).2%2 := by
  have he := (pin.mp hz).2.2
  unfold point
  dsimp only
  omega

lemma point_mod {z : Cell} (n : ℕ) (hz : z.1.1 ∈ pairs) :
    normCD n (point n z).1 (point n z).2 ≡
      normCD n z.1.1.1 z.1.1.2 [ZMOD 107] := by
  apply norm_mod (point_par n hz) _ _ (pin.mp hz).2.2 <;>
    dsimp [point, Int.ModEq] <;> omega

lemma point_D (hn : 0 < n) (z : Cell) :
    ((point n z).2:ℝ)=856*n*(z.2.2+V n z.1) := by
  dsimp [point,V,offD]
  push_cast
  field_simp
  ring

lemma point_C (n : ℕ) (z : Cell) :
    ((point n z).1:ℝ)=214*((z.2.1+U n z.1)+(z.2.2+V n z.1)) := by
  dsimp [point,U,offC]
  push_cast
  ring

lemma point_R (hn : 0 < n) (z : Cell) :
    4*(n:ℝ)*(point n z).1 - (point n z).2 = 856*n*(z.2.1+U n z.1) := by
  rw [point_D hn, point_C]
  ring

lemma point_fits (hn : 0 < n) {z : Cell} (hz : z.1 ∈ tiles n) : Fits n (point n z) := by
  refine ⟨point_par n (mem_product.mp hz).1, ?_⟩
  have hu := (U_range hn hz).1
  have hr : 0 < 4*(n:ℝ)*(point n z).1 - (point n z).2 := by
    rw [point_R hn]
    positivity
  exact_mod_cast sub_pos.mp hr

lemma point_norm (hn : 0 < n) {z : Cell} (hz : z.1 ∈ tiles n) (M : ℕ) :
    (valN n (point n z):ℝ)/(107*M:ℝ)^2 =
      Q 1 (coneB n) (((z.2.1:ℝ)+U n z.1)/M) (((z.2.2:ℝ)+V n z.1)/M) := by
  have hp := point_fits hn hz
  have he := congrArg (Nat.cast : ℕ → ℝ) hp.formula
  push_cast [hp.2.le] at he
  rw [point_D hn, point_C] at he
  rw [show (valN n (point n z):ℝ) =
      ((point n z).1^2+(point n z).2*(4*(n:ℝ)*(point n z).1-(point n z).2))/4 by
    rw [point_D hn,point_C]; linarith only [he]]
  rw [point_D hn, point_C]
  unfold Q coneB
  ring

lemma point_inj {x y : Cell} (hx : x.1 ∈ tiles n) (hy : y.1 ∈ tiles n)
    (he : point n x = point n y) : x=y := by
  obtain ⟨xp,xl⟩ := mem_product.mp hx
  obtain ⟨yp,yl⟩ := mem_product.mp hy
  obtain ⟨xc,xd,-⟩ := pin.mp xp
  obtain ⟨yc,yd,-⟩ := pin.mp yp
  rw [mem_range] at xl yl
  simp only [point, Prod.mk.injEq] at he
  have hp : x.1.1 = y.1.1 := Prod.ext (by omega) (by omega)
  have hq : x.1.2 + 4*n*x.2.2 = y.1.2 + 4*n*y.2.2 := by omega
  have hn : 0 < 4*n := by omega
  have hj := congrArg (· / (4*n)) hq
  rw [Nat.add_mul_div_left _ _ hn, Nat.add_mul_div_left _ _ hn,
    Nat.div_eq_of_lt xl, Nat.div_eq_of_lt yl, zero_add, zero_add] at hj
  rw [hj] at hq
  have hl : x.1.2=y.1.2 := by omega
  rw [hp, hl] at he
  exact Prod.ext (Prod.ext hp hl) (Prod.ext (by omega) hj)

lemma jump_le {p : Pair} (hp : Fits n p) :
    let t := (p.1%214,p.2%214)
    let l := p.2/214%(4*n)
    let j := p.2/214/(4*n)
    j + jump n t l ≤ p.1/214 := by
  let c := p.1%214
  let d := p.2%214
  let k := p.1/214
  let j := p.2/214/(4*n)
  let l := p.2/214%(4*n)
  have hc : c + 214*k=p.1 := Nat.mod_add_div _ _
  have hd : d + 214*(l+4*n*j)=p.2 := by
    dsimp [l,j,d]; rw [Nat.mod_add_div,Nat.mod_add_div]
  have hl : d + 214*l+214*(4*n*j) < 4*n*c+214*(4*n*k) := by
    rw [show 4*n*c+214*(4*n*k)=4*n*(c+214*k) by ring, hc]
    rw [show d + 214*l+214*(4*n*j)=p.2 by rw [← hd]; ring]
    exact hp.2
  have h1 : j ≤ k := by
    by_contra! hj
    have he := Nat.mul_le_mul_left (4*n) (show c+214*k ≤ 214*j by
      have h : c < 214 := Nat.mod_lt _ (by decide)
      omega)
    rw [show 4*n*(214*j)=214*(4*n*j) by ring, hc] at he
    have hlt := hp.2
    omega
  change j+jump n (c,d) l ≤ k
  dsimp only [jump]
  split
  · omega
  · by_contra! h
    have hk : j=k := by omega
    have ha := (carry_info (n:=n) (c:=c) (d:=d) (Nat.mod_lt _ (by decide))).2
    rw [hk] at hl
    omega

lemma point_surj (hn : 0 < n) {p : Pair} (hp : Fits n p) :
    ∃ z : Cell, z.1 ∈ tiles n ∧ point n z = p := by
  let t : Pair := (p.1%214,p.2%214)
  let l := p.2/214%(4*n)
  let j := p.2/214/(4*n)
  let i := p.1/214-(j+jump n t l)
  have ht : t ∈ pairs := by
    have h := hp.1
    rw [pin]
    dsimp [t]
    omega
  refine ⟨((t,l),i,j),mem_product.mpr ⟨ht,mem_range.mpr (Nat.mod_lt _ (by omega))⟩, ?_⟩
  have he : i+j+jump n t l = p.1/214 := by
    rw [add_assoc]; exact Nat.sub_add_cancel (jump_le hp)
  apply Prod.ext
  · change p.1%214 +214*(i+j+jump n t l)=p.1
    rw [he,Nat.mod_add_div]
  · change p.2%214 +214*(p.2/214%(4*n)+4*n*(p.2/214/(4*n)))=p.2
    rw [Nat.mod_add_div,Nat.mod_add_div]

lemma point_bounded (hn : 0 < n) {z : Cell} (hz : z.1 ∈ tiles n) {M : ℕ}
    (hv : valN n (point n z) < (107*M)^2) : z ∈ cells n M := by
  have hb := (point_fits hn hz).bound
  have he : (point n z).1 < 214*M := by nlinarith
  dsimp [point] at he
  exact mem_product.mpr ⟨hz, mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩⟩

def digest (X : ℕ) (h : ℤ → ℤ) (m : ℕ) : ℝ := h m * F ((m:ℝ)/X^2)

lemma digest_zero {X m : ℕ} (hx : 0 < X) (hm : X^2 ≤ m) (h : ℤ → ℤ) :
    digest X h m = 0 := by
  unfold digest
  rw [F_vanish, mul_zero]
  rw [one_le_div (by positivity)]
  exact_mod_cast hm

lemma cell_weight (hn : 0 < n) (hh : Odd107 h) {z : Cell} (hz : z.1 ∈ tiles n) (M : ℕ) :
    digest (107*M) h (valN n (point n z)) =
      Wt n h z.1 * F (Q 1 (coneB n) (((z.2.1:ℝ)+U n z.1)/M)
        (((z.2.2:ℝ)+V n z.1)/M)) := by
  unfold digest
  rw [(point_fits hn hz).int, hh.per (point_mod n (mem_product.mp hz).1)]
  push_cast
  rw [point_norm hn hz]
  rfl

lemma cell_sum (hn : 0 < n) (hh : Odd107 h) (M : ℕ) :
    ∑ z ∈ tiles n, Wt n h z * sqsum 1 (coneB n) M (U n z) (V n z) =
      ∑ z ∈ cells n M, digest (107*M) h (valN n (point n z)) := by
  rw [cells, sum_product]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_product]
  simp only [sqsum,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    (cell_weight (z:=(z,i,j)) hn hh hz M).symm

lemma sum_group {ι : Type*} (s : Finset ι) (f : ι → ℕ) (g : ℕ → ℝ) (T : ℕ)
    (hz : ∀ i ∈ s, T ≤ f i → g (f i) = 0) :
    ∑ i ∈ s, g (f i) =
    ∑ m ∈ range T, ((s.filter fun i => f i = m).card:ℝ) * g m := by
  have e : ∑ i ∈ s.filter (fun i => f i < T), g (f i) = ∑ i ∈ s, g (f i) := by
    exact sum_subset (filter_subset _ _) fun i hi hx =>
      hz _ hi (not_lt.mp fun h => hx (mem_filter.mpr ⟨hi,h⟩))
  rw [← e, ← sum_fiberwise_of_maps_to
    (fun i hi => mem_range.mpr (mem_filter.mp hi).2 : ∀ i ∈ s.filter (fun i => f i < T),
      f i ∈ range T)]
  refine sum_congr rfl fun m hm => ?_
  have he : (s.filter fun i => f i < T).filter (fun i => f i = m) =
      s.filter (fun i => f i = m) := by
    ext i
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.symm ▸ mem_range.mp hm⟩,h.2⟩⟩
  rw [he]
  have he' : ∀ i ∈ s.filter (fun i => f i = m), g (f i) = g m :=
    fun i hi => congrArg _ (mem_filter.mp hi).2
  rw [sum_congr rfl he', sum_const, nsmul_eq_mul]

lemma counts (hn : 0 < n) {M m : ℕ} (hm : m < (107*M)^2) :
    ((cells n M).filter fun z => valN n (point n z) = m).card = (Reps n m).card := by
  refine card_bij (fun z _ => point n z) ?_ ?_ ?_
  · intro z hz
    obtain ⟨he,hv⟩ := mem_filter.mp hz
    exact mem_reps.mpr ⟨point_fits hn (mem_product.mp he).1,hv⟩
  · intro z hz y hy
    exact point_inj (mem_product.mp (mem_filter.mp hz).1).1
      (mem_product.mp (mem_filter.mp hy).1).1
  · intro p hp
    obtain ⟨hf,hv⟩ := mem_reps.mp hp
    obtain ⟨z,hz,rfl⟩ := point_surj hn hf
    exact ⟨z,mem_filter.mpr ⟨point_bounded hn hz (hv.trans_lt hm),hv⟩,rfl⟩

def rs (n : ℕ) (h : ℤ → ℤ) (X : ℕ) :=
  ∑ m ∈ range (X^2), ((Reps n m).card:ℝ)*digest X h m

theorem reps_lim (hn : 0 < n) (hh : Odd107 h) :
    Tendsto (fun M => rs n h (107*M)) atTop (𝓝 ((tot n h:ℝ)/214)) := by
  refine (tiles_lim hn hh).congr' ((eventually_gt_atTop 0).mono fun M hM => ?_)
  dsimp only
  rw [cell_sum hn hh, sum_group _ (fun z => valN n (point n z)) (digest (107*M) h)
    ((107*M)^2) (fun z _ hz => digest_zero (by positivity) hz h)]
  exact sum_congr rfl fun m hm => by rw [counts hn (mem_range.mp hm)]

variable {p : ℕ} [Fact p.Prime]

lemma p_pos (p : ℕ) [Fact p.Prime] : 0 < p := (Fact.out : p.Prime).pos

lemma leg_per {x y : ℤ} (he : x ≡ y [ZMOD (p:ℤ)]) :
    legendreSym p x = legendreSym p y := by
  rw [legendreSym.mod p x,legendreSym.mod p y, show x%p=y%p from he]

lemma leg_even (hp : p%4=1) (x : ℤ) : legendreSym p (-x) = legendreSym p x := by
  rw [← neg_one_mul x, legendreSym.mul, legendreSym.at_neg_one (p:=p) (by omega),
    ZMod.χ₄_nat_one_mod_four hp, one_mul]

def wtDiv (p : ℕ) [Fact p.Prime] (h : ℤ → ℤ) (i j : ℕ) : ℝ :=
  h ((i:ℤ)*j) * (legendreSym p j:ℝ)

lemma div_odd (hp : p%4=1) (hh : Odd107 h) : OddBlock (107*p) (wtDiv p h) := by
  have hp0 := p_pos p
  have per : ∀ i : ℕ, (i:ℤ) ≡ (i%(107*p):ℕ) [ZMOD 107] := by
    intro i
    change (i:ℤ) ≡ (i%(107*p):ℕ) [ZMOD ((107:ℕ):ℤ)]
    rw [Int.natCast_modEq_iff]
    exact (Nat.mod_mod_of_dvd i (dvd_mul_right 107 p)).symm
  have nh : ∀ i ∈ range (107*p), ((107*p-i:ℕ):ℤ) ≡ -(i:ℤ) [ZMOD 107] := by
    intro i hi
    rw [Int.natCast_sub (mem_range.mp hi).le]
    push_cast
    unfold Int.ModEq; omega
  constructor
  · positivity
  · intro i j
    have ht : (j:ℤ) ≡ (j%(107*p):ℕ) [ZMOD (p:ℤ)] :=
      Int.natCast_modEq_iff.mpr (Nat.mod_mod_of_dvd j (dvd_mul_left p 107)).symm
    rw [wtDiv, wtDiv, hh.per ((per i).mul (per j)), leg_per ht]
  · intro i hi j _
    rw [wtDiv, wtDiv, hh.per ((nh i hi).mul_right j), neg_mul, hh.odd, Int.cast_neg, neg_mul]
  · intro j hj i _
    have hz : ((107*p-j:ℕ):ℤ) ≡ -(j:ℤ) [ZMOD (p:ℤ)] := by
      rw [Int.natCast_sub (mem_range.mp hj).le, Int.natCast_mul]
      rw [Int.modEq_iff_dvd]
      use -107
      push_cast; ring
    rw [wtDiv, wtDiv, hh.per ((nh j hj).mul_left i), mul_neg, hh.odd, Int.cast_neg,
      neg_mul, leg_per hz, leg_even hp]

def DivCounts (n p : ℕ) [Fact p.Prime] : Prop :=
  ∀ m : ℕ, ((Reps n m).card:ℤ)=∑ k ∈ m.divisors, legendreSym p k

lemma Odd107.zero (hh : Odd107 h) : h 0 = 0 := by
  have ht := hh.odd 0
  rw [neg_zero] at ht
  omega

lemma rect_count (p : ℕ) [Fact p.Prime] {X : ℕ}
    (hx : 0 < X) (hh : Odd107 h) :
    rect (wtDiv p h) X (X^2) (X^2) =
      ∑ m ∈ range (X^2), (∑ k ∈ m.divisors, (legendreSym p k:ℝ))*digest X h m := by
  let T := X^2
  let s := (range T).sigma fun m => m.divisorsAntidiagonal
  let f : Pair → ℝ := fun z => wtDiv p h z.1 z.2 * F ((z.1:ℝ)*z.2/(X:ℝ)^2)
  have he : ∑ z ∈ (box T).filter (fun z => z.1*z.2 ∈ range T ∧ z.1*z.2 ≠ 0), f z =
      ∑ z ∈ box T, f z := by
    refine sum_subset (filter_subset _ _) ?_
    intro z hz hno
    have hbad : ¬(z.1*z.2 < T ∧ z.1*z.2 ≠ 0) := fun he =>
      hno (mem_filter.mpr ⟨hz,mem_range.mpr he.1,he.2⟩)
    change wtDiv p h z.1 z.2 * F ((z.1:ℝ)*z.2/(X:ℝ)^2) = 0
    by_cases he : z.1*z.2=0
    · rw [wtDiv, ← Int.natCast_mul, he, Int.natCast_zero, hh.zero]
      simp
    have ht : T ≤ z.1*z.2 := not_lt.mp fun h => hbad ⟨h,he⟩
    rw [F_vanish, mul_zero]
    rw [one_le_div (by positivity)]
    exact_mod_cast ht
  unfold rect
  rw [← sum_product' _ _ (fun i j => wtDiv p h i j * F ((i:ℝ)*j/(X:ℝ)^2))]
  change (∑ z ∈ box T, f z) = _
  rw [← he]
  have he' : ∀ m : ℕ, (∑ k ∈ m.divisors, (legendreSym p k:ℝ))*digest X h m =
      ∑ z ∈ m.divisorsAntidiagonal, (legendreSym p z.2:ℝ)*digest X h m := by
    intro m
    rw [sum_mul, Nat.sum_divisorsAntidiagonal' (fun _ k => (legendreSym p k:ℝ)*digest X h m)]
  simp_rw [he']
  rw [sum_sigma']
  symm
  refine sum_bij (fun z _ => z.2) ?_ ?_ ?_ ?_
  · rintro ⟨m,z⟩ hz
    obtain ⟨hm,ha⟩ := mem_sigma.mp hz
    obtain ⟨hz',h0⟩ := Nat.mem_divisorsAntidiagonal.mp ha
    have hlt := mem_range.mp hm
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
      (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal ha)).1
    have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
      (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal ha)).1
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (h1.trans_lt hlt),
      mem_range.mpr (h2.trans_lt hlt)⟩, ?_⟩
    exact hz'.symm ▸ And.intro hm h0
  · rintro ⟨m,z⟩ hz ⟨k,u⟩ hu e
    change z = u at e
    subst u
    have h1 := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hz).2).1
    have h2 := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hu).2).1
    change z.1*z.2=m at h1
    change z.1*z.2=k at h2
    rw [← h1, ← h2]
  · intro z hz
    obtain ⟨-,hr,hn⟩ := mem_filter.mp hz
    exact ⟨⟨z.1*z.2,z⟩,mem_sigma.mpr ⟨hr,Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hn⟩⟩,rfl⟩
  · rintro ⟨m,z⟩ hz
    have h1 := (Nat.mem_divisorsAntidiagonal.mp (mem_sigma.mp hz).2).1
    change z.1*z.2=m at h1
    dsimp only [f,wtDiv,digest]
    rw [← h1]
    push_cast
    ring

def momentD (p : ℕ) [Fact p.Prime] (h : ℤ → ℤ) : ℤ :=
  ∑ j ∈ range (107*p), (legendreSym p j * j) *
    (∑ i ∈ range (107*p), (i:ℤ) * h ((i:ℤ)*j))

lemma moment_quot (p : ℕ) [Fact p.Prime] (h : ℤ → ℤ) :
    (momentD p h : ℝ)/(↑(107*p:ℕ))^2 =
    ∑ z ∈ box (107*p), weight (wtDiv p h) z * (px (107*p) z * py (107*p) z) := by
  rw [momentD, Int.cast_sum, sum_div, sum_product, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul, Int.cast_sum, mul_sum, sum_div]
  refine sum_congr rfl fun i _ => ?_
  unfold weight wtDiv px py
  push_cast
  ring

theorem comparison (hn : 0 < n) (hp : p%4=1) (hh : Odd107 h) (hc : DivCounts n p) :
    tot n h * (107*(p:ℤ))^2 = 214 * momentD p h := by
  have hp' := p_pos p
  have hr : Tendsto (fun N => rs n h (107*(p*N))) atTop (𝓝 ((tot n h:ℝ)/214)) :=
    (reps_lim hn hh).comp (tendsto_atTop_mono
      (f:=fun N : ℕ => N) (g:=fun N : ℕ => p*N)
      (fun N => Nat.le_mul_of_pos_left N hp') tendsto_id)
  have ht := hyperbola_lim (div_odd hp hh)
  rw [← moment_quot] at ht
  have hs : (fun N => rs n h (107*(p*N))) =ᶠ[atTop]
      (fun N => rect (wtDiv p h) (107*p*N) ((107*p*N)^2) ((107*p*N)^2)) := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [rect_count _ (by positivity) hh, ← mul_assoc, rs]
    refine sum_congr rfl fun m _ => congrArg (· * digest (107*p*N) h m) ?_
    exact_mod_cast hc m
  have he := tendsto_nhds_unique (hr.congr' hs) ht
  rw [div_eq_div_iff (by norm_num) (by positivity), mul_comm _ 214] at he
  push_cast at he
  exact_mod_cast he

lemma odd_total (hh : Odd107 h) :
    ∑ i ∈ range 107, h i = 0 := by
  have he : ∑ i ∈ range 106, h ((i:ℤ)+1) = -(∑ i ∈ range 106, h ((i:ℤ)+1)) := by
    rw [← sum_neg_distrib]
    conv => rhs; rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    rw [← hh.odd]
    apply hh.per
    rw [mem_range] at hi
    unfold Int.ModEq
    omega
  rw [show (107:ℕ)=106+1 by rfl, sum_range_succ']
  simp only [Int.natCast_add, Int.natCast_one, Int.natCast_zero, hh.zero]
  linarith only [he]

lemma period_moment (hh : Odd107 h) (p : ℕ) :
    ∑ i ∈ range (107*p), (i:ℤ)*h i = (p:ℤ)*(∑ i ∈ range 107, (i:ℤ)*h i) := by
  rw [blocks (by decide : 0 < (107:ℕ)), sum_comm]
  conv => rhs; rw [← nsmul_eq_mul, ← card_range p, ← sum_const]
  refine sum_congr rfl fun j _ => ?_
  have he : ∀ i : ℕ, h ↑(i+107*j)=h i := by
    intro i
    apply hh.per
    push_cast; unfold Int.ModEq; omega
  simp_rw [he]
  simp only [Int.natCast_add, Int.natCast_mul, add_mul, sum_add_distrib,
    ← mul_sum, odd_total hh, mul_zero, add_zero]

structure Certificate (h : ℤ → ℤ) (P : ℤ) : Prop extends Odd107 h where
  mult : ∀ i j : ℤ, h (i*j) ≡ h i * h j [ZMOD P]
  moment : P ∣ ∑ i ∈ range 107, (i:ℤ)*h i

theorem moment_dvd (p : ℕ) [Fact p.Prime] {P : ℤ} (hh : Certificate h P) :
    P ∣ momentD p h := by
  refine dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
  rw [← Int.modEq_zero_iff_dvd]
  refine (Int.ModEq.sum (fun (i:ℕ) _ => (hh.mult i j).mul_left i)).trans ?_
  simp_rw [← mul_assoc]
  rw [← sum_mul,period_moment hh.toOdd107,Int.modEq_zero_iff_dvd]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh.moment _) _

open NumberField
open scoped NumberField

abbrev ZQ (n : ℕ) := QuadraticAlgebra ℤ ((n:ℤ)^2) 1
abbrev QQ (n : ℕ) := QuadraticAlgebra ℚ ((n:ℚ)^2) 1

def castQ (n : ℕ) : ZQ n →+* QQ n where
  toFun z := ⟨z.re,z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by change (⟨↑(1:ℤ),↑(0:ℤ)⟩ : QQ n)=⟨1,0⟩; norm_num
  map_add' := by intros; ext <;> simp
  map_mul' := by intros; ext <;> simp

lemma castQ_inj (n : ℕ) : Function.Injective (castQ n) := by
  intro x y he
  simp [castQ] at he
  exact QuadraticAlgebra.ext he.1 he.2

lemma prime_den {x : ℚ} {a : ℤ} (he : (p:ℚ)*x^2 = a) : ∃ i : ℤ, (i:ℚ) = x := by
  have hq : (p:ℚ)*(x.num:ℚ)^2=a*(x.den:ℚ)^2 := by
    rw [← Rat.mul_den_eq_num, mul_pow, ← mul_assoc, he]
  have hi : (p:ℤ)*x.num^2=a*(x.den:ℤ)^2 := by exact_mod_cast hq
  have he' : (x.den:ℤ)^2 ∣ (p:ℤ)*x.num^2 := ⟨a,hi.trans (mul_comm _ _)⟩
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
    Int.natAbs_natCast, Int.natAbs_natCast] at he'
  have hd : x.den^2 ∣ p := ((x.reduced.symm).pow 2 2).dvd_of_dvd_mul_right he'
  have hp := (Fact.out : p.Prime)
  rcases (Nat.dvd_prime hp).mp hd with h|h
  · exact ⟨x.num, (Rat.den_eq_one_iff _).mp (by nlinarith [x.den_pos])⟩
  · exact False.elim (hp.prime.not_isSquare ⟨x.den,h.symm.trans (pow_two _)⟩)

lemma QQ_int {x : ℚ} (hx : IsIntegral ℤ (algebraMap ℚ (QQ n) x)) : ∃ i : ℤ, (i:ℚ)=x := by
  have h1 := (isIntegral_algebraMap_iff (FaithfulSMul.algebraMap_injective ℚ (QQ n))).mp hx
  simpa using (IsIntegrallyClosed.algebraMap_eq_of_integral h1)

lemma maximal (hp : p=4*n^2+1) {z : QQ n} (hz : IsIntegral ℤ z) :
    ∃ a : ZQ n, castQ n a = z := by
  have hs : IsIntegral ℤ (star z) := hz.map (starRingEnd (QQ n)).toIntAlgHom
  have ht := hz.add hs
  have hN := hz.mul hs
  rw [← QuadraticAlgebra.algebraMap_trace_eq_add_star] at ht
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at hN
  obtain ⟨t,ht⟩ := QQ_int ht
  obtain ⟨m,hm⟩ := QQ_int hN
  have he : (p:ℚ)*z.im^2=↑(t^2-4*m:ℤ) := by
    rw [hp]
    push_cast
    rw [ht,hm,QuadraticAlgebra.trace_def,QuadraticAlgebra.norm_def]
    ring
  obtain ⟨b,hb⟩ := prime_den he
  let u : ZQ n := ⟨0,b⟩
  have hu : IsIntegral ℤ (castQ n u) :=
    (Algebra.IsIntegral.isIntegral u).map (castQ n).toIntAlgHom
  have hr : z - castQ n u=algebraMap ℚ (QQ n) z.re := by
    rw [← QuadraticAlgebra.C_eq_algebraMap]
    ext <;> simp [castQ,u,hb]
  have ha := hz.sub hu
  rw [hr] at ha
  obtain ⟨a,ha⟩ := QQ_int ha
  exact ⟨⟨a,b⟩,QuadraticAlgebra.ext ha hb⟩

lemma nonzero_norm (hp : p=4*n^2+1) {z : QQ n} (hz : z.norm=0) : z=0 := by
  rw [QuadraticAlgebra.norm_def] at hz
  by_cases hi : z.im=0
  · rw [hi] at hz
    ext
    · change z.re=0; nlinarith
    · exact hi
  exfalso
  have he : IsSquare (p:ℚ) := by
    refine ⟨(2*z.re+z.im)/z.im,?_⟩
    rw [hp]
    push_cast
    field_simp
    linarith
  exact (Fact.out : p.Prime).prime.not_isSquare (Rat.isSquare_natCast_iff.mp he)

variable {K' : Type} [Field K'] [NumberField K']

lemma coord_iso (hp : p=4*n^2+1) (hfin : Module.finrank ℚ K'=2)
    {x : K'} (hx : x^2=(p:K')) :
    ∃ f : QQ n →ₐ[ℚ] K', Function.Bijective f := by
  let u : K' := (1+x)/2
  have hu : u*u=(n:ℚ)^2 • (1:K') + (1:ℚ) • u := by
    rw [hp] at hx
    push_cast at hx
    rw [Rat.smul_def, one_smul]
    push_cast
    unfold u; field_simp; linear_combination hx
  let f : QQ n →ₐ[ℚ] K' := QuadraticAlgebra.lift ⟨u,hu⟩
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    apply nonzero_norm hp
    apply (algebraMap ℚ K').injective
    rw [← f.commutes, QuadraticAlgebra.algebraMap_norm_eq_mul_star,
      map_mul, hz, zero_mul, map_zero]
  refine ⟨f,hi,?_⟩
  have hf : Module.finrank ℚ (QQ n) = Module.finrank ℚ K' := by
    rw [hfin,QuadraticAlgebra.finrank_eq_two]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=f.toLinearMap) hf).mp hi

lemma transfer_pid (hp : p=4*n^2+1) (hfin : Module.finrank ℚ K'=2)
    {x : K'} (hx : x^2=(p:K')) (hc : classNumber K'=1) : IsPrincipalIdealRing (ZQ n) := by
  let _ := classNumber_eq_one_iff.mp hc
  obtain ⟨f,hf⟩ := coord_iso hp hfin hx
  let F : ZQ n →+* K' := f.toRingHom.comp (castQ n)
  have hF : ∀ a : ZQ n, F a ∈ integralClosure ℤ K' :=
    fun a => (Algebra.IsIntegral.isIntegral a).map F.toIntAlgHom
  let g : ZQ n →+* 𝓞 K' := F.codRestrict (integralClosure ℤ K') hF
  have hg : Function.Bijective g := by
    constructor
    · intro a b he
      exact castQ_inj n (hf.1 (congrArg (fun z : 𝓞 K' => (z:K')) he))
    · intro z
      obtain ⟨y,hy⟩ := hf.2 (z:K')
      have he : IsIntegral ℤ (f y) := by rw [hy]; exact z.isIntegral_coe
      have hi : IsIntegral ℤ y := (isIntegral_algHom_iff (f.restrictScalars ℤ) hf.1).mp he
      obtain ⟨a,ha⟩ := maximal hp hi
      refine ⟨a,RingOfIntegers.ext ?_⟩
      change f (castQ n a)=(z:K')
      rw [ha,hy]
  let E := RingEquiv.ofBijective g hg
  exact IsPrincipalIdealRing.of_surjective E.symm E.symm.surjective

/- Multiplication by the unit ε = 2n + √p changes the norm's sign.
Multiplication by ε² selects the half-open sector; integer descent suffices. -/
def ccoord (z : ZQ n) := 2*z.re - (2*(n:ℤ)-1)*z.im
def sec (z : ZQ n) := 0 ≤ z.im ∧ z.im < 4*(n:ℤ)*ccoord z
def eps (n : ℕ) : ZQ n := ⟨2*(n:ℤ)-1,2⟩
def primePair (n : ℕ) (p : Pair) : ZQ n :=
  ⟨((p.1:ℤ) + (2*n-1:ℤ)*p.2)/2,p.2⟩

lemma norm_identity (z : ZQ n) :
    4*z.norm = ccoord z ^ 2 + z.im * (4*(n:ℤ)*ccoord z-z.im) := by
  rw [QuadraticAlgebra.norm_def]
  unfold ccoord
  ring

lemma ccoord_par (z : ZQ n) : ccoord z % 2 = z.im % 2 := by
  rw [ccoord,sub_mul,one_mul,mul_assoc]
  omega

lemma ccoord_pos {z : ZQ n} (hz : sec z) : 0 < ccoord z :=
  pos_of_mul_pos_right (hz.1.trans_lt hz.2) (by positivity)

lemma sec_norm {z : ZQ n} (hz : sec z) : 0 < z.norm := by
  have he := mul_nonneg hz.1 (sub_nonneg.mpr hz.2.le)
  linarith only [norm_identity z,he,sq_pos_of_pos (ccoord_pos hz)]

lemma eps_norm (n : ℕ) : (eps n).norm = -1 := by
  rw [QuadraticAlgebra.norm_def]
  dsimp [eps]; ring

lemma eps_unit (n : ℕ) : IsUnit (eps n) := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit,eps_norm]
  exact Int.isUnit_iff.mpr (Or.inr rfl)

lemma forw (z : ZQ n) : ccoord (z*(eps n)^2)=ccoord z+4*n*z.im := by
  rw [pow_two (eps n)]; unfold ccoord
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,eps]
  ring

lemma back (z : ZQ n) :
    ccoord (z*star ((eps n)^2)) = ccoord z-4*n*(z.im-4*n*ccoord z) ∧
      (z*star ((eps n)^2)).im = z.im-4*n*ccoord z := by
  rw [pow_two (eps n)]; unfold ccoord
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_star,QuadraticAlgebra.im_star,eps]
  constructor <;> ring

lemma eps2_norm (n : ℕ) : ((eps n)^2).norm = 1 := by rw [map_pow, eps_norm]; norm_num

lemma sec_start (I : Ideal (ZQ n)) {z : ZQ n} (hz : Ideal.span {z} = I) (he : z.norm ≠ 0) :
    ∃ a : ZQ n, Ideal.span {a} = I ∧ 0 < a.norm ∧ 0 < ccoord a := by
  obtain ⟨u,hu,hN⟩ : ∃ u : ZQ n, Ideal.span {u} = I ∧ 0 < u.norm := by
    rcases lt_or_gt_of_ne he with e|e
    · refine ⟨z*eps n, (Ideal.span_singleton_mul_right_unit (eps_unit _) _).trans hz,?_⟩
      rw [map_mul,eps_norm]; linarith
    exact ⟨z,hz,e⟩
  rcases lt_trichotomy (ccoord u) 0 with eu|eu|eu
  · refine ⟨-u,(Ideal.span_singleton_neg u).trans hu, ?_, ?_⟩
    · rwa [QuadraticAlgebra.norm_neg]
    · simp only [ccoord,QuadraticAlgebra.re_neg,QuadraticAlgebra.im_neg] at *
      linarith only [eu]
  · have h := norm_identity u
    rw [eu] at h
    nlinarith [sq_nonneg u.im]
  exact ⟨u,hu,hN,eu⟩

theorem normalize_gen (hn : 0 < n) (I : Ideal (ZQ n)) {z : ZQ n}
    (hz : Ideal.span {z}=I) (he : z.norm≠0) :
    ∃ a : ZQ n, Ideal.span {a}=I ∧ sec a := by
  classical
  have start : ∃ k : ℕ, ∃ a : ZQ n, Ideal.span {a}=I ∧ 0<a.norm ∧
      0<ccoord a ∧ (ccoord a).toNat=k := by
    obtain ⟨a,ha,hN,hC⟩ := sec_start I hz he
    exact ⟨_,a,ha,hN,hC,rfl⟩
  obtain ⟨a,ha,hN,hC,hk⟩ := Nat.find_spec start
  have minimal : ∀ b : ZQ n, Ideal.span {b}=I → 0<b.norm → 0<ccoord b → ccoord a ≤ ccoord b := by
    intro b hb hbN hbC
    have hle := Nat.find_min' start (m:=(ccoord b).toNat) ⟨b,hb,hbN,hbC,rfl⟩
    omega
  have h4 : (0:ℤ) < 4*n := by positivity
  have hX : 0 ≤ a.im := by
    by_contra! hx
    have h1 : 0 < ccoord a*(ccoord a+4*n*a.im) := by
      linarith only [norm_identity a,hN,sq_nonneg a.im]
    have hd := minimal (a*(eps n)^2)
      ((Ideal.span_singleton_mul_right_unit ((eps_unit n).pow 2) _).trans ha)
      (by rw [map_mul,eps2_norm,mul_one]; exact hN)
      (by rw [forw]; exact pos_of_mul_pos_right h1 hC.le)
    rw [forw] at hd
    linarith only [hd,mul_neg_of_pos_of_neg h4 hx]
  by_cases hy : a.im < 4*n*ccoord a
  · exact ⟨a,ha,hX,hy⟩
  let b := a*star ((eps n)^2)
  have hb : Ideal.span {b} = I :=
    (Ideal.span_singleton_mul_right_unit
      (show IsUnit (star ((eps n)^2)) by
        rw [QuadraticAlgebra.isUnit_iff_norm_isUnit,QuadraticAlgebra.norm_star,eps2_norm]
        exact isUnit_one) _).trans ha
  have hbN : 0 < b.norm := by
    rw [show b = a*star ((eps n)^2) by rfl, map_mul,QuadraticAlgebra.norm_star,
      eps2_norm,mul_one]
    exact hN
  obtain ⟨hbC,hbD⟩ := back a
  have hbC0 : 0 < ccoord b := by
    have ht : 0 < ccoord a*ccoord b := by
      change 0 < ccoord a*ccoord (a*star ((eps n)^2))
      rw [hbC]
      linarith only [norm_identity a,hN,sq_nonneg (a.im-4*n*ccoord a)]
    exact pos_of_mul_pos_right ht hC.le
  have hle := minimal b hb hbN hbC0
  have hzD : a.im = 4*n*ccoord a := by
    by_contra h
    have hlt : 4*n*ccoord a < a.im := lt_of_le_of_ne (not_lt.mp hy) (Ne.symm h)
    change ccoord a ≤ ccoord (a*star ((eps n)^2)) at hle
    linarith only [hbC, hle, mul_pos h4 (sub_pos.mpr hlt)]
  have h0 : b.im=0 := hbD.trans (sub_eq_zero.mpr hzD)
  exact ⟨b,hb,h0.ge,h0.trans_lt (mul_pos h4 hbC0)⟩

lemma small_sec {z : ZQ n} (hz : sec z) (he : z.norm<n) : z.im=0 := by
  have hc := ccoord_pos hz
  have hd := hz.1
  have hr := hz.2
  by_contra hh
  have hp : 0 ≤ (z.im-1)*(4*(n:ℤ)*ccoord z-z.im-1) := mul_nonneg (by omega) (by omega)
  have hb : 4*(n:ℤ) ≤ 4*n*ccoord z :=
    le_mul_of_one_le_right (by positivity) (by omega)
  nlinarith only [hc,hp,hb,he,norm_identity z]

lemma sec_one (hn : 1 < n) {z : ZQ n} (hz : sec z) (he : z.norm=1) : z=1 := by
  have hi := small_sec hz (by omega)
  have hc := ccoord_pos hz
  rw [ccoord, hi, mul_zero, sub_zero] at hc
  rw [QuadraticAlgebra.norm_def, hi] at he
  apply QuadraticAlgebra.ext _ hi
  change z.re=1
  nlinarith

lemma times_star (a b : ZQ n) :
    2*ccoord (a*star b) = ccoord a*ccoord b+(4*n*ccoord a-a.im)*b.im ∧
      2*(a*star b).im = a.im*ccoord b-ccoord a*b.im := by
  simp only [ccoord,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]
  constructor <;> ring

lemma sec_ratio {a b u : ZQ n} (ha : sec a) (hb : sec b) (he : a=b*u)
    (hu : 0≤u.im) : sec u := by
  have ht : a*star b = ↑(b.norm)*u := by
    rw [he, mul_right_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    simp
  obtain ⟨h1,h2⟩ := times_star a b
  rw [ht] at h1 h2
  have e1 : ccoord ((↑(b.norm):ZQ n)*u)=b.norm*ccoord u := by
    simp [ccoord]; ring
  have e2 : ((↑(b.norm):ZQ n)*u).im=b.norm*u.im := by simp
  rw [e1] at h1
  rw [e2] at h2
  have hC := ccoord_pos ha
  have hD := ccoord_pos hb
  have hR := sub_pos.mpr ha.2
  have hp : 0 < 2*b.norm*(4*n*ccoord u-u.im) := by
    have hx := mul_pos hR hD
    have hy := mul_nonneg (add_nonneg (mul_nonneg (by positivity : (0:ℤ) ≤ 4*n) hR.le) hC.le) hb.1
    linarith only [hx,hy,h2,congrArg (fun z : ℤ => 4*n*z) h1]
  exact ⟨hu,sub_pos.mp (pos_of_mul_pos_right hp (mul_nonneg (by decide) (sec_norm hb).le))⟩

lemma sec_unique (hn : 1<n) {a b : ZQ n} (ha : sec a) (hb : sec b)
    (he : a.norm=b.norm) (hd : b ∣ a) : a=b := by
  obtain ⟨u,hu⟩ := hd
  have hN : u.norm = 1 := by
    rw [hu,map_mul] at he
    exact mul_left_cancel₀ (sec_norm hb).ne' (he.trans (mul_one _).symm)
  rcases le_total 0 u.im with e|e
  · rw [sec_one hn (sec_ratio ha hb hu e) hN, mul_one] at hu
    exact hu
  have hs : 0 ≤ (star u).im := by rwa [QuadraticAlgebra.im_star,neg_nonneg]
  have hi : b=a*star u := by
    rw [hu, mul_assoc, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hN, map_one, mul_one]
  rw [sec_one hn (sec_ratio hb ha hi hs) (by rwa [QuadraticAlgebra.norm_star]),mul_one] at hi
  exact hi.symm

lemma pair_c {t : Pair} (hf : Fits n t) : ccoord (primePair n t) = t.1 := by
  have hp := hf.1
  dsimp [ccoord,primePair]
  rw [sub_mul,one_mul,mul_assoc]
  omega

lemma pair_norm {t : Pair} (hf : Fits n t) : (primePair n t).norm = ↑(valN n t) := by
  have he := norm_identity (primePair n t)
  rw [pair_c hf] at he
  rw [show (primePair n t).im=(t.2:ℤ) by rfl] at he
  rw [hf.int]
  linarith only [he,norm4 (n:=n) hf.1]

lemma pair_sec {t : Pair} (hf : Fits n t) : sec (primePair n t) := by
  rw [sec,pair_c hf]
  exact ⟨Int.natCast_nonneg _,by change (t.2:ℤ) < 4*n*t.1; exact_mod_cast hf.2⟩

lemma sec_pair {z : ZQ n} (hz : sec z) :
    ∃ t : Pair, Fits n t ∧ z=primePair n t := by
  have hc := ccoord_pos hz
  have hd := hz.1
  let t : Pair := ((ccoord z).toNat,z.im.toNat)
  have hf : Fits n t := by
    have hpar := ccoord_par z
    refine ⟨by dsimp [t];omega,?_⟩
    dsimp [t]
    zify
    rw [Int.toNat_of_nonneg hd,Int.toNat_of_nonneg hc.le]
    exact hz.2
  refine ⟨t,hf,?_⟩
  have he := pair_c hf
  have ht : z.im=(primePair n t).im := (Int.toNat_of_nonneg hd).symm
  have hu : (t.1:ℤ)=ccoord z := Int.toNat_of_nonneg hc.le
  rw [hu] at he
  unfold ccoord at he
  rw [ht] at he
  exact QuadraticAlgebra.ext (by omega) ht

/- Primitive generators and roots of T²+T−n². No determinant or choice of
prime-ideal factorization is needed for this part of the argument. -/
variable {m : ℕ}

def Equation (n : ℕ) (t : ZMod m) := t^2 + t = (n:ZMod m)^2
def relates (a : ZQ n) (t : ZMod m) := (a.re : ZMod m) = t * a.im
def primitive (a : ZQ n) := IsCoprime a.re a.im

lemma root_of_primitive {a : ZQ n} (ha : a.norm = ↑m) (hc : primitive a) :
    ∃! t : ZMod m, Equation n t ∧ relates a t := by
  have he := congrArg (Int.cast : ℤ → ZMod m) ha
  rw [QuadraticAlgebra.norm_def] at he
  push_cast at he
  rw [ZMod.natCast_self] at he
  have hu : IsUnit (a.im:ZMod m) := by
    have hp : IsCoprime (a.im:ZMod m) (a.re:ZMod m) :=
      hc.symm.map (Int.castRingHom (ZMod m))
    apply (hp.pow_right (n:=2)).isUnit_of_dvd
    refine ⟨(n:ZMod m)^2*a.im-a.re, ?_⟩
    linear_combination he
  obtain ⟨t,ht⟩ : ∃ t : ZMod m, relates a t := by
    obtain ⟨u,hu⟩ := hu
    refine ⟨(a.re:ZMod m)*(↑u⁻¹), ?_⟩
    rw [relates,← hu,mul_assoc,Units.inv_mul,mul_one]
  refine ⟨t, ⟨?_,ht⟩,fun s hs => hu.mul_right_cancel (hs.2.symm.trans ht)⟩
  unfold Equation
  apply (hu.pow 2).mul_right_cancel
  rw [show (a.re:ZMod m)=t*a.im from ht] at he
  linear_combination he

def rootMap {t : ZMod m} (ht : Equation n t) : ZQ n →+* ZMod m :=
  (QuadraticAlgebra.lift (R:=ℤ) (a:=(n:ℤ)^2) (b:=1) (A:=ZMod m)
    ⟨-t,by simp only [zsmul_eq_mul, one_smul, mul_one, Int.cast_pow, Int.cast_natCast]
           unfold Equation at ht; linear_combination ht⟩).toRingHom

lemma rootMap_zero {t : ZMod m} (ht : Equation n t) (a : ZQ n) :
    rootMap ht a = 0 ↔ relates a t := by
  simp only [rootMap,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    QuadraticAlgebra.lift_apply_apply,zsmul_eq_mul, mul_one, relates]
  rw [mul_neg,←sub_eq_add_neg,sub_eq_zero,mul_comm]

lemma gen_dvd_norm {a b : ZQ n} (hb : b.im=1) (hd : a ∣ (m:ZQ n)) (he : a ∣ b) :
    a.norm ∣ (m:ℤ) := by
  have hg : star a ∣ star b := map_dvd (starRingEnd (ZQ n)) he
  have hh := mul_dvd_mul hd hg
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at hh
  obtain ⟨y,hy⟩ := hh
  have hi := congrArg QuadraticAlgebra.im hy
  simp [hb] at hi
  exact ⟨-y.im, by linarith only [hi]⟩

lemma gen_primitive {a b : ZQ n} (hb : b.im=1) (he : a ∣ b) : primitive a := by
  obtain ⟨y,rfl⟩ := he
  rw [QuadraticAlgebra.im_mul] at hb
  exact ⟨y.im,y.re+y.im,by linarith only [hb]⟩

lemma gen_norm_dvd {a : ZQ n} {t : ZMod m} (ht : Equation n t) (he : a ∈ RingHom.ker (rootMap ht)) :
    (m:ℤ) ∣ a.norm := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hh : rootMap ht (a*star a) = 0 := by rw [map_mul,RingHom.mem_ker.mp he,zero_mul]
  rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star] at hh
  simpa using hh

lemma generator_of_root [NeZero m] (hn : 0<n) [IsPrincipalIdealRing (ZQ n)]
    {t : ZMod m} (ht : Equation n t) :
    ∃ a : ZQ n, a.norm=↑m ∧ sec a ∧ primitive a ∧ relates a t ∧
      ∀ b : ZQ n, relates b t → a ∣ b := by
  let I := RingHom.ker (rootMap ht)
  let g := Submodule.IsPrincipal.generator I
  have hg : Ideal.span {g}=I := Ideal.span_singleton_generator I
  have hm : (m:ZQ n) ∈ I := by
    change rootMap ht (m:ZQ n)=0
    rw [map_natCast,ZMod.natCast_self]
  have hd : g ∣ (m:ZQ n) := Ideal.mem_span_singleton.mp (by rwa [hg])
  have he : g.norm≠0 := by
    have e := map_dvd QuadraticAlgebra.norm hd
    rw [QuadraticAlgebra.norm_natCast] at e
    exact ne_zero_of_dvd_ne_zero (pow_ne_zero _ (by exact_mod_cast NeZero.ne m)) e
  obtain ⟨a,ha,hsec⟩ := normalize_gen hn I hg he
  have hall : ∀ b : ZQ n, relates b t → a ∣ b := by
    intro b hb
    rw [← Ideal.mem_span_singleton,ha]
    exact (rootMap_zero ht _).mpr hb
  let c : ZQ n := ⟨t.val,1⟩
  have hac : a ∣ c := hall c (by simp [relates,c])
  have ham : a ∣ (m:ZQ n) := Ideal.mem_span_singleton.mp (by rwa [ha])
  have hmem : a ∈ I := by rw [← ha,Ideal.mem_span_singleton]
  exact ⟨a,Int.dvd_antisymm (sec_norm hsec).le (by positivity)
    (gen_dvd_norm (show c.im=1 from rfl) ham hac) (gen_norm_dvd ht hmem),
    hsec,gen_primitive (show c.im=1 from rfl) hac,(rootMap_zero ht a).mp hmem,hall⟩

def roots (n m : ℕ) [NeZero m] := (univ : Finset (ZMod m)).filter fun t => t^2 + t = (n:ZMod m)^2
def primReps (n m : ℕ) : Finset Pair := by
  classical
  exact (Reps n m).filter fun z => primitive (primePair n z)

lemma mem_roots [NeZero m] {t : ZMod m} : t ∈ roots n m ↔ Equation n t := by
  simp [roots,Equation]

lemma mem_primReps {z : Pair} :
    z ∈ primReps n m ↔ Fits n z ∧ valN n z = m ∧ primitive (primePair n z) := by
  classical
  simp [primReps,mem_reps,and_assoc]

lemma pair_inj {z w : Pair} (hz : Fits n z) (hw : Fits n w)
    (he : primePair n z = primePair n w) : z=w := by
  have hc := pair_c hz
  rw [he,pair_c hw] at hc
  have hd : (z.2:ℤ)=w.2 := congrArg QuadraticAlgebra.im he
  exact Prod.ext (by exact_mod_cast hc.symm) (by exact_mod_cast hd)

lemma root_fibre [NeZero m] (hn : 1<n) [IsPrincipalIdealRing (ZQ n)] {t : ZMod m}
    (ht : t ∈ roots n m) : ∃! z : Pair, z ∈ primReps n m ∧ relates (primePair n z) t := by
  obtain ⟨a,ha,hs,hp,hr,hd⟩ := generator_of_root (by omega : 0<n) (mem_roots.mp ht)
  obtain ⟨z,hz,rfl⟩ := sec_pair hs
  have hv := pair_norm hz
  have hm : valN n z=m := by exact_mod_cast hv.symm.trans ha
  refine ⟨z,⟨mem_primReps.mpr ⟨hz,hm,hp⟩,hr⟩,?_⟩
  intro w hw
  obtain ⟨hf,hv',-⟩ := mem_primReps.mp hw.1
  refine pair_inj hf hz (sec_unique hn (pair_sec hf) hs ?_ (hd _ hw.2))
  rw [pair_norm hf,hv',ha]

lemma prim_fibre [NeZero m] {z : Pair} (hz : z ∈ primReps n m) :
    ∃! t : ZMod m, t ∈ roots n m ∧ relates (primePair n z) t := by
  obtain ⟨hf,hv,hp⟩ := mem_primReps.mp hz
  simp_rw [mem_roots]
  exact root_of_primitive (by rw [pair_norm hf,hv]) hp

lemma primitive_count [NeZero m] (hn : 1<n) [IsPrincipalIdealRing (ZQ n)] :
    (primReps n m).card = (roots n m).card := by
  classical
  have f : ∀ z ∈ primReps n m, ∃ t ∈ roots n m, relates (primePair n z) t :=
    fun _ hz => (prim_fibre hz).exists
  choose g hg hg' using f
  refine card_bij g hg ?_ ?_
  · intro z hz w hw he
    have hy := hg' z hz
    rw [he] at hy
    exact (root_fibre hn (hg _ hw)).unique ⟨hz,hy⟩ ⟨hw,hg' _ hw⟩
  · intro t ht
    obtain ⟨z,hz,hy⟩ := (root_fibre hn ht).exists
    exact ⟨z,hz,(prim_fibre hz).unique ⟨hg _ hz,hg' _ hz⟩ ⟨ht,hy⟩⟩

lemma small_no_root [IsPrincipalIdealRing (ZQ n)] (hr : m.Prime) (hm : m<n)
    {t : ZMod m} (ht : Equation n t) : False := by
  let _ : NeZero m := ⟨hr.ne_zero⟩
  obtain ⟨z,hz,hs,-⟩ := generator_of_root (hr.pos.trans hm) ht
  have he := small_sec hs (by omega)
  rw [QuadraticAlgebra.norm_def,he] at hz
  simp only [mul_zero,add_zero,sub_zero] at hz
  have sq := congrArg Int.natAbs hz
  rw [Int.natAbs_mul, Int.natAbs_natCast] at sq
  exact hr.prime.not_isSquare ⟨_,sq.symm⟩

lemma n_odd [IsPrincipalIdealRing (ZQ n)] (hn : 2<n) : n%2=1 := by
  by_contra he
  have hd : 2 ∣ n := by omega
  apply small_no_root Nat.prime_two hn (t:=0)
  have hz : (n:ZMod 2)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  rw [Equation,hz]; ring

def content (z : ZQ n) := Nat.gcd z.re.natAbs z.im.natAbs

lemma content_prim (z : ZQ n) : primitive z ↔ content z = 1 :=
  Int.isCoprime_iff_nat_coprime

lemma content_mul (k : ℕ) (z : ZQ n) : content ((k:ZQ n)*z)=k*content z := by
  simp [content,Int.natAbs_mul,Nat.gcd_mul_left]

lemma scale_eq {k : ℕ} (hk : 0 < k) {a b : ZQ n} (he : (k:ZQ n)*a=k*b) : a=b := by
  have ha := congrArg QuadraticAlgebra.re he
  have hb := congrArg QuadraticAlgebra.im he
  simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_natCast,
    QuadraticAlgebra.im_natCast, mul_zero, zero_mul, add_zero] at ha hb
  exact QuadraticAlgebra.ext (mul_left_cancel₀ (by positivity : (k:ℤ)≠0) ha)
    (mul_left_cancel₀ (by positivity : (k:ℤ)≠0) hb)

lemma sec_scale {k : ℕ} (hk : 0 < k) (z : ZQ n) : sec ((k:ZQ n)*z) ↔ sec z := by
  have hh : 0 < (k:ℤ) := by positivity
  have he : ccoord ((k:ZQ n)*z)=k*ccoord z := by simp [ccoord]; ring
  unfold sec
  rw [he, mul_left_comm (4*(n:ℤ)) (k:ℤ)]
  simp [mul_lt_mul_iff_right₀ hh, mul_nonneg_iff_of_pos_left hh]

lemma sec_content {z : ZQ n} (hz : sec z) : 0 < content z := by
  by_contra! he
  have h0 : content z=0 := by omega
  unfold content at h0
  obtain ⟨ha,hb⟩ := Nat.gcd_eq_zero_iff.mp h0
  have hc := ccoord_pos hz
  rw [ccoord,Int.natAbs_eq_zero.mp ha,Int.natAbs_eq_zero.mp hb] at hc
  norm_num at hc

lemma split_sec {z : ZQ n} (hz : sec z) :
    ∃ a : ZQ n, sec a ∧ primitive a ∧ z=(content z:ZQ n)*a := by
  have hk := sec_content hz
  have h1 : (content z:ℤ) ∣ z.re :=
    Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast]; exact Nat.gcd_dvd_left _ _)
  have h2 : (content z:ℤ) ∣ z.im :=
    Int.natAbs_dvd_natAbs.mp (by rw [Int.natAbs_natCast]; exact Nat.gcd_dvd_right _ _)
  obtain ⟨x,hx⟩ := h1
  obtain ⟨y,hy⟩ := h2
  let a : ZQ n := ⟨x,y⟩
  have he : z=(content z:ZQ n)*a := by
    ext <;> simp [a] <;> assumption
  have hp : content a=1 := by
    have e := congrArg content he
    rw [content_mul] at e
    exact Nat.eq_of_mul_eq_mul_left hk (e.symm.trans (mul_one _).symm)
  exact ⟨a,(sec_scale hk _).mp (he ▸ hz), (content_prim _).mpr hp,he⟩

def scaleP (k : ℕ) (z : Pair) : Pair := (k*z.1,k*z.2)

lemma pair_scale {z : Pair} (hf : Fits n z) {k : ℕ} (hk : 0<k) :
    Fits n (scaleP k z) ∧ primePair n (scaleP k z) = (k:ZQ n)*primePair n z ∧
      valN n (scaleP k z) = k^2 * valN n z := by
  obtain ⟨w,hw,he⟩ := sec_pair ((sec_scale hk _).mpr (pair_sec hf))
  have hc : ccoord ((k:ZQ n)*primePair n z)=(k:ℤ)*ccoord (primePair n z) := by
    simp [ccoord]; ring
  rw [he,pair_c hw,pair_c hf] at hc
  have hi := congrArg QuadraticAlgebra.im he
  simp [primePair] at hi
  have hwz : w=scaleP k z := Prod.ext (by exact_mod_cast hc) (by exact_mod_cast hi.symm)
  rw [← hwz]
  refine ⟨hw,he.symm,?_⟩
  have en := congrArg QuadraticAlgebra.norm he
  rw [map_mul,QuadraticAlgebra.norm_natCast,pair_norm hf,pair_norm hw] at en
  exact_mod_cast en.symm

def sqDivs (m : ℕ) := m.divisors.filter fun k => IsSquare k

lemma sq_rt {u : ℕ} (hu : IsSquare u) : u.sqrt ^ 2 = u := by
  obtain ⟨x,rfl⟩ := hu
  rw [Nat.sqrt_eq,pow_two]

lemma good_root {u : ℕ} (hu : u ∈ sqDivs m) :
    0 < u.sqrt ∧ u.sqrt^2 = u ∧ u ∣ m ∧ 0 < m := by
  obtain ⟨hm,hs⟩ := mem_filter.mp hu
  obtain ⟨hd,h0⟩ := Nat.mem_divisors.mp hm
  have he := sq_rt hs
  have hne : u ≠ 0 := ne_zero_of_dvd_ne_zero h0 hd
  exact ⟨Nat.pos_of_ne_zero (by intro h; rw [h] at he; simp [hne.symm] at he),
    he,hd,Nat.pos_of_ne_zero h0⟩

lemma sigma_image {u : ℕ} {z : Pair} (hu : u ∈ sqDivs m)
    (hz : z ∈ primReps n (m/u)) :
    scaleP u.sqrt z ∈ Reps n m ∧ content (primePair n (scaleP u.sqrt z))=u.sqrt := by
  obtain ⟨hk,he,hd,-⟩ := good_root hu
  obtain ⟨hf,hv,hp⟩ := mem_primReps.mp hz
  obtain ⟨hs,hs',hv'⟩ := pair_scale hf hk
  rw [mem_reps]
  refine ⟨⟨hs,?_⟩,?_⟩
  · rw [hv',he,hv,Nat.mul_div_cancel' hd]
  · rw [hs',content_mul,(content_prim _).mp hp,mul_one]

lemma sigma_count (n m : ℕ) :
    (Reps n m).card = ∑ u ∈ sqDivs m, (primReps n (m/u)).card := by
  rw [← card_sigma]
  symm
  refine card_bij (fun x _ => scaleP x.1.sqrt x.2) ?_ ?_ ?_
  · intro z hz
    exact (sigma_image (mem_sigma.mp hz).1 (mem_sigma.mp hz).2).1
  · rintro ⟨u,z⟩ hz ⟨v,w⟩ hw h
    obtain ⟨hu,hz⟩ := mem_sigma.mp hz
    obtain ⟨hv,hw⟩ := mem_sigma.mp hw
    change u ∈ sqDivs m at hu
    change v ∈ sqDivs m at hv
    change z ∈ primReps n (m/u) at hz
    change w ∈ primReps n (m/v) at hw
    change scaleP u.sqrt z=scaleP v.sqrt w at h
    have he := (sigma_image hu hz).2
    rw [h,(sigma_image hv hw).2] at he
    have h0 := congrArg (·^2) he
    rw [(good_root hu).2.1,(good_root hv).2.1] at h0
    subst v
    have hk := (good_root hu).1
    have hzw : z=w := Prod.ext
      (Nat.eq_of_mul_eq_mul_left hk (congrArg Prod.fst h))
      (Nat.eq_of_mul_eq_mul_left hk (congrArg Prod.snd h))
    subst w; rfl
  · intro z hz
    obtain ⟨hf,hz⟩ := mem_reps.mp hz
    let k := content (primePair n z)
    have hk : 0 < k := sec_content (pair_sec hf)
    obtain ⟨a,ha,hp,he⟩ := split_sec (pair_sec hf)
    obtain ⟨w,hw,rfl⟩ := sec_pair ha
    obtain ⟨hg,hg',ht⟩ := pair_scale hw hk
    have hzw : scaleP k w=z := pair_inj hg hf (hg'.trans he.symm)
    rw [hzw,hz] at ht
    have hm := (hf.value.trans_eq hz).ne'
    have hd : k*k ∈ sqDivs m := by
      rw [sqDivs,mem_filter,Nat.mem_divisors]
      exact ⟨⟨⟨_,ht.trans (by rw [pow_two])⟩,hm⟩,⟨k,rfl⟩⟩
    have hq : m/(k*k)=valN n w := by
      rw [ht,pow_two,Nat.mul_div_cancel_left _ (by positivity)]
    refine ⟨⟨k*k,w⟩,mem_sigma.mpr ⟨hd,mem_primReps.mpr ⟨hw,hq.symm,hp⟩⟩,?_⟩
    simpa only [Nat.sqrt_eq] using (show scaleP (k*k).sqrt w=z by rw [Nat.sqrt_eq,hzw])

/- Lifting the roots one prime power at a time. The kernel of reduction
modulo r^k from r^(k+1) has square zero as soon as k ≥ 1. -/
variable {r k : ℕ}

lemma Equation.map {u v : ℕ} {x : ZMod u} (hx : Equation n x)
    (f : ZMod u →+* ZMod v) : Equation n (f x) := by
  have e := congrArg f hx
  simpa [Equation,map_add,map_pow] using e

omit [Fact p.Prime] in
lemma Equation.sq {m : ℕ} {x : ZMod m} (hx : Equation n x) (hp : p=4*n^2+1) :
    (x+x+1)^2=(p:ZMod m) := by
  rw [hp]; push_cast
  unfold Equation at hx
  linear_combination 4*hx

lemma sqzero (hr : r.Prime) (hk : 0<k) (x : ZMod (r^(k+1)))
    (hx : ZMod.castHom (pow_dvd_pow r (Nat.le_succ k)) (ZMod (r^k)) x=0) :
    x^2=0 := by
  let _ : NeZero (r^(k+1)) := ⟨pow_ne_zero _ hr.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x,map_natCast,ZMod.natCast_eq_zero_iff] at hx
  rw [← ZMod.natCast_zmod_val x,← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
  exact dvd_trans (by rw [← pow_mul]; exact pow_dvd_pow _ (by omega)) (pow_dvd_pow_of_dvd hx 2)

lemma unit_from_prime (hr : r.Prime) (hk : 0<k)
    (x : ZMod (r^k)) (hx : ZMod.castHom (dvd_pow_self r hk.ne') (ZMod r) x≠0) :
    IsUnit x := by
  let _ : NeZero (r^k) := ⟨pow_ne_zero _ hr.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x,map_natCast,Ne,ZMod.natCast_eq_zero_iff] at hx
  rw [← ZMod.natCast_zmod_val x]
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow hr hk).mpr hx

lemma distinct_prime (hr : r.Prime) (he : p≠r) : (p:ZMod r)≠0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff,(Fact.out : p.Prime).dvd_iff_eq hr.ne_one]
  exact he

lemma derivative (hr : r.Prime) (he : p≠r) (hp : p=4*n^2+1) (hk : 0<k)
    {x y : ZMod (r^(k+1))}
    (hx : Equation n (ZMod.castHom (pow_dvd_pow r (Nat.le_succ k)) (ZMod (r^k)) x))
    (hy : ZMod.castHom (pow_dvd_pow r (Nat.le_succ k)) (ZMod (r^k)) x =
      ZMod.castHom (pow_dvd_pow r (Nat.le_succ k)) (ZMod (r^k)) y) :
    IsUnit (x+y+1) := by
  apply unit_from_prime hr (Nat.succ_pos k)
  let f := ZMod.castHom (pow_dvd_pow r (Nat.le_succ k)) (ZMod (r^k))
  let g := ZMod.castHom (dvd_pow_self r hk.ne') (ZMod r)
  have H : ZMod.castHom (dvd_pow_self r (Nat.succ_pos k).ne') (ZMod r) = g.comp f :=
    (ZMod.castHom_comp _ _).symm
  have hh : Equation n (g (f x)) := hx.map g
  simp only [H,RingHom.comp_apply,map_add,map_one]
  rw [← show f x=f y from hy]
  intro hz
  apply distinct_prime hr he
  rw [← hh.sq hp,hz,zero_pow (by decide : 2≠0)]

lemma root_lift (hr : r.Prime) (he : p≠r) (hp : p=4*n^2+1) (hk : 0<k)
    {t : ZMod (r^k)} (ht : Equation n t) :
    ∃ y : ZMod (r^(k+1)), Equation n y ∧
      ZMod.castHom (pow_dvd_pow r (Nat.le_succ k)) (ZMod (r^k)) y=t := by
  let f := ZMod.castHom (pow_dvd_pow r (Nat.le_succ k)) (ZMod (r^k))
  obtain ⟨x,hx⟩ := ZMod.castHom_surjective (pow_dvd_pow r (Nat.le_succ k)) t
  have hi : Equation n (f x) := hx.symm ▸ ht
  let e := x^2+x-(n:ZMod (r^(k+1)))^2
  have hf : f e=0 := by
    rw [show e=x^2+x-(n:ZMod (r^(k+1)))^2 by rfl,map_sub,map_add,map_pow,map_pow,map_natCast,
      show f x^2 + f x = (n:ZMod (r^k))^2 from hi,sub_self]
  have hs := sqzero hr hk e hf
  obtain ⟨u,hu⟩ := derivative hr he hp hk (x:=x) (y:=x) hi rfl
  let v : ZMod (r^(k+1)) := ↑u⁻¹
  have hv : (x+x+1)*v=1 := by unfold v;rw [← hu,Units.mul_inv]
  refine ⟨x-v*e,?_,?_⟩
  · unfold Equation
    dsimp [e] at hs ⊢
    linear_combination v^2*hs-(x^2+x-(n:ZMod (r^(k+1)))^2)*hv
  · change f (x-v*e)=t
    rw [map_sub,map_mul,hf,mul_zero,sub_zero]
    exact hx

lemma prime_step [Fact r.Prime] (he : p≠r) (hp : p=4*n^2+1) (hk : 0<k) :
    (roots n (r^(k+1))).card=(roots n (r^k)).card := by
  have hr := (Fact.out : r.Prime)
  let f := ZMod.castHom (pow_dvd_pow r (Nat.le_succ k)) (ZMod (r^k))
  refine card_bij (fun x _ => f x) (fun _ hx => mem_roots.mpr ((mem_roots.mp hx).map f)) ?_ ?_
  · intro x hx y hy heq
    have hu := derivative hr he hp hk ((mem_roots.mp hx).map f) heq
    apply sub_eq_zero.mp
    apply hu.mul_right_cancel
    rw [zero_mul]
    have e1 := mem_roots.mp hx
    have e2 := mem_roots.mp hy
    unfold Equation at e1 e2
    linear_combination e1-e2
  · intro t ht
    obtain ⟨x,hx,hx'⟩ := root_lift hr he hp hk (mem_roots.mp ht)
    exact ⟨x,mem_roots.mpr hx,hx'⟩

lemma ramified_sq (hp : p=4*n^2+1) {x : ZMod (p^2)} (hx : Equation n x) :
    False := by
  let f := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  let y := x+x+1
  have hy : y^2=(p:ZMod (p^2)) := hx.sq hp
  have hg : f y=0 := by
    have h : (f y)^2=0 := by rw [← map_pow,hy,map_natCast]; simp
    exact eq_zero_of_pow_eq_zero h
  have hh : y^2=0 := by
    rw [← ZMod.natCast_zmod_val y,map_natCast,ZMod.natCast_eq_zero_iff] at hg
    rw [← ZMod.natCast_zmod_val y, ← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow_of_dvd hg 2
  rw [hy,ZMod.natCast_eq_zero_iff] at hh
  have h := Nat.le_of_dvd (p_pos p) hh
  nlinarith [(Fact.out : p.Prime).one_lt]

lemma ramified_pow (hp : p=4*n^2+1) (hk : 2≤k) :
    (roots n (p^k)).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  exact fun _ hx => ramified_sq hp ((mem_roots.mp hx).map
    (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p^2))))

omit [Fact p.Prime] in
lemma prime_eq_sq (hp : p=4*n^2+1) [Fact r.Prime] (hr : r≠2) (x : ZMod r) :
    Equation n x ↔ (x+x+1)^2=(p:ZMod r) := by
  refine ⟨fun hx => hx.sq hp, ?_⟩
  intro he
  have h2 : (2:ZMod r)≠0 := by
    have hh := distinct_prime (Fact.out : r.Prime) (Ne.symm hr)
    norm_num at hh; exact hh
  rw [hp] at he
  push_cast at he
  unfold Equation
  apply mul_left_cancel₀ (pow_ne_zero 2 h2)
  linear_combination he

omit [Fact p.Prime] in
lemma root_count_odd (hp : p=4*n^2+1) [Fact r.Prime] (hr : r≠2) :
    ((roots n r).card:ℤ)=1+legendreSym r p := by
  have h2 : (2:ZMod r)≠0 := by
    have hh := distinct_prime (Fact.out : r.Prime) (Ne.symm hr)
    norm_num at hh; exact hh
  by_cases h0 : (p:ZMod r)=0
  · have hleg : legendreSym r p=0 := (legendreSym.eq_zero_iff r _).mpr (by simpa using h0)
    have hs : roots n r = {(-1)/2} := by
      ext x
      rw [mem_roots, prime_eq_sq hp hr,h0,mem_singleton,eq_div_iff h2,sq_eq_zero_iff]
      constructor <;> intro hh <;> linear_combination (norm:=ring) hh
    rw [hleg,hs];simp
  have hne : ((p:ℤ):ZMod r)≠0 := by simpa using h0
  have he := legendreSym.eq_one_iff (p:=r) hne
  rw [Int.cast_natCast] at he
  by_cases hs : IsSquare (p:ZMod r)
  · rw [he.mpr hs]
    obtain ⟨a,ha⟩ := hs
    have hne' : a ≠ 0 := by intro h; rw [h,mul_zero] at ha; contradiction
    have hdiff : (a-1)/2 ≠ (-a-1)/2 := by
      intro h
      have ht := (div_left_inj' h2).mp h
      apply hne'
      apply mul_left_cancel₀ h2
      linear_combination ht
    have hs' : roots n r={(a-1)/2,(-a-1)/2} := by
      ext x
      rw [mem_roots,prime_eq_sq hp hr,ha, ← pow_two, sq_eq_sq_iff_eq_or_eq_neg,
        mem_insert,mem_singleton,eq_div_iff h2,eq_div_iff h2]
      apply or_congr <;> constructor <;> intro hh <;> linear_combination hh
    rw [hs',card_pair hdiff];norm_num
  · have hleg : legendreSym r p = -1 :=
      (legendreSym.eq_one_or_neg_one r hne).resolve_left (mt he.mp hs)
    have hz : roots n r=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx; apply hs
      exact ⟨_,((mem_roots.mp hx).sq hp).symm.trans (pow_two _)⟩
    rw [hz,hleg];simp

omit [Fact p.Prime] in
lemma p_mod4 (hp : p=4*n^2+1) : p%4=1 := by omega

lemma root_count (hp : p=4*n^2+1) (hn : 2<n) [IsPrincipalIdealRing (ZQ n)]
    [Fact r.Prime] : ((roots n r).card:ℤ)=1+legendreSym p r := by
  by_cases hr : r=2
  · subst r
    have he : roots n 2=∅ := eq_empty_iff_forall_notMem.mpr fun _ hx =>
      small_no_root Nat.prime_two hn (mem_roots.mp hx)
    have hodd := n_odd hn
    have he8 : p%8=5 := by
      have hx : n^2%2=1 := by rw [Nat.pow_mod,hodd]
      omega
    rw [he,card_empty,Int.natCast_zero,show ((2:ℕ):ℤ)=2 by norm_num,
      legendreSym.at_two (by omega : p≠2), ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  rw [root_count_odd hp hr, legendreSym.quadratic_reciprocity_one_mod_four (p_mod4 hp) hr]

lemma root_count_stable (hp : p=4*n^2+1) [Fact r.Prime] (he : p≠r) (k : ℕ) :
    (roots n (r^(k+1))).card = (roots n r).card := by
  induction k with
  | zero =>
    have heq : ∀ (u v : ℕ) [NeZero u] [NeZero v], u=v → (roots n u).card=(roots n v).card := by
      intro u v _ _ h;subst v;rfl
    exact heq _ _ (pow_one r)
  | succ k ih => exact (prime_step he hp (Nat.succ_pos k)).trans ih

lemma count_rule (hp : p=4*n^2+1) (hn : 2<n) [IsPrincipalIdealRing (ZQ n)]
    [Fact r.Prime] (k : ℕ) :
    ((roots n (r^(k+2))).card:ℤ) =
    (legendreSym p r)^(k+1) + (legendreSym p r)^(k+2) := by
  by_cases he : p=r
  · subst r
    rw [ramified_pow hp (by omega : 2 ≤ k+2), (legendreSym.eq_zero_iff p p).mpr
      (by simp), zero_pow (by omega : k+1 ≠ 0), zero_pow (by omega : k+2 ≠ 0)]
    simp
  rw [root_count_stable hp he (k+1),root_count hp hn]
  have hne : ((r:ℤ):ZMod p)≠0 := by
    rw [Int.cast_natCast]
    exact distinct_prime (Fact.out : p.Prime) (Ne.symm he)
  rcases legendreSym.eq_one_or_neg_one p hne with h|h
  · simp [h]
  rw [h,pow_succ _ (k+1)]
  ring

lemma eqn_crt {a b : ℕ} (hab : Nat.Coprime a b) (t : ZMod (a*b)) :
    Equation n t ↔ Equation n ((ZMod.chineseRemainder hab) t).1 ∧
      Equation n ((ZMod.chineseRemainder hab) t).2 := by
  rw [Equation,← (ZMod.chineseRemainder hab).injective.eq_iff]
  simp only [map_add,map_natCast,Prod.ext_iff,Prod.fst_add,Prod.snd_add,pow_two,map_mul,Prod.fst_mul,
    Prod.snd_mul,Prod.fst_natCast,Prod.snd_natCast,Equation]

lemma root_crt {a b : ℕ} [NeZero a] [NeZero b] (hab : Nat.Coprime a b) (n : ℕ) :
    (roots n (a*b)).card=(roots n a).card*(roots n b).card := by
  rw [← card_product]
  refine card_bij (fun t _ => ZMod.chineseRemainder hab t) ?_
    (fun _ _ _ _ he => (ZMod.chineseRemainder hab).injective he) ?_
  · intro t ht
    rw [mem_product,mem_roots,mem_roots]
    exact (eqn_crt hab t).mp (mem_roots.mp ht)
  · intro z hz
    obtain ⟨t,rfl⟩ := (ZMod.chineseRemainder hab).surjective z
    rw [mem_product,mem_roots,mem_roots] at hz
    exact ⟨t,mem_roots.mpr ((eqn_crt hab t).mpr hz),rfl⟩

open ArithmeticFunction

def rho (n : ℕ) : ArithmeticFunction ℤ where
  toFun m := if h : m=0 then 0 else
    let _ : NeZero m := ⟨h⟩
    ((roots n m).card:ℤ)
  map_zero' := by simp

lemma rho_apply (n m : ℕ) [NeZero m] : rho n m = ((roots n m).card:ℤ) := by
  simp [rho,NeZero.ne m]

lemma rho_mult (n : ℕ) : (rho n).IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  constructor
  · rw [rho_apply]
    have ht : roots n 1=univ := by
      ext x; simp only [mem_roots,mem_univ,iff_true];exact Subsingleton.elim _ _
    simp [ht]
  · intro a b ha hb he
    let _ : NeZero a := ⟨ha⟩
    let _ : NeZero b := ⟨hb⟩
    rw [rho_apply, rho_apply, rho_apply, root_crt he, Int.natCast_mul]

def character (p : ℕ) [Fact p.Prime] : ArithmeticFunction ℤ where
  toFun m := legendreSym p m
  map_zero' := (legendreSym.eq_zero_iff p 0).mpr (by simp)

lemma char_apply (p : ℕ) [Fact p.Prime] (m : ℕ) : character p m=legendreSym p m := rfl

lemma char_mult (p : ℕ) [Fact p.Prime] : (character p).IsMultiplicative := by
  refine ⟨by rw [char_apply, Int.natCast_one,legendreSym.at_one],?_⟩
  intro a b _
  rw [char_apply,char_apply,char_apply,Int.natCast_mul,legendreSym.mul]

def squares : ArithmeticFunction ℤ where
  toFun m := if m=0 then 0 else if IsSquare m then 1 else 0
  map_zero' := by simp

lemma squares_apply {m : ℕ} (hm : m ≠ 0) : squares m=if IsSquare m then 1 else 0 := by
  simp [squares,hm]

lemma sq_of_prod {a b : ℕ} (h : a.Coprime b) (hs : IsSquare (a*b)) : IsSquare a := by
  obtain ⟨c,hc⟩ := hs
  have hg : IsUnit (GCDMonoid.gcd a b) := by
    change IsUnit (Nat.gcd a b)
    rw [h.gcd_eq_one]; exact isUnit_one
  obtain ⟨d,hd⟩ := exists_eq_pow_of_mul_eq_pow hg (hc.trans (pow_two c).symm)
  exact ⟨d,hd.trans (pow_two d)⟩

lemma sq_mult : squares.IsMultiplicative := by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨by simp [squares_apply],?_⟩
  intro a b ha hb h
  have he : IsSquare (a*b) ↔ IsSquare a ∧ IsSquare b :=
    ⟨fun hs => ⟨sq_of_prod h hs,sq_of_prod h.symm (by rwa [mul_comm])⟩,
      fun hs => hs.1.mul hs.2⟩
  rw [squares_apply (mul_ne_zero ha hb),squares_apply ha,squares_apply hb]
  simp only [he]
  split_ifs <;> simp_all

lemma sq_step (hr : r.Prime) (i : ℕ) : squares (r^(i+2))=squares (r^i) := by
  have he : IsSquare (r^(i+2)) ↔ IsSquare (r^i) := by
    rw [pow_add]
    refine ⟨?_, fun h => h.mul ⟨r,pow_two _⟩⟩
    rintro ⟨a,ha⟩
    have hd : r ∣ a^2 := by rw [pow_two,← ha];exact dvd_mul_of_dvd_right (dvd_pow_self r (by decide : 2≠0)) _
    obtain ⟨b,rfl⟩ := hr.dvd_of_dvd_pow hd
    refine ⟨b, mul_right_cancel₀ (pow_ne_zero 2 hr.ne_zero) ?_⟩
    rw [ha];ring
  simp only [squares_apply (pow_ne_zero _ hr.ne_zero),he]

lemma sq_at_prime (hr : r.Prime) : squares r=0 := by
  simp [squares_apply hr.ne_zero,hr.prime.not_isSquare]

lemma sq_rho (n : ℕ) (hr : r.Prime) (k : ℕ) :
    (squares*rho n) (r^k) =
      ∑ i ∈ range (k+1), squares (r^i)*rho n (r^(k-i)) := by
  rw [ArithmeticFunction.mul_apply,Nat.sum_divisorsAntidiagonal
    (fun i j => squares i * rho n j), Nat.sum_divisors_prime_pow hr]
  exact sum_congr rfl fun i hi => by rw [Nat.pow_div (Nat.le_of_lt_succ (mem_range.mp hi)) hr.pos]

lemma conv_step (n : ℕ) (hr : r.Prime) (k : ℕ) :
    (squares*rho n) (r^(k+2))=(squares*rho n) (r^k) + rho n (r^(k+2)) := by
  rw [sq_rho _ hr, sq_rho _ hr, sum_range_succ',sum_range_succ']
  simp only [zero_add, pow_one, sq_at_prime hr, zero_mul,add_zero,pow_zero,sq_mult.map_one,
    one_mul,Nat.sub_zero]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show i+1+1=i+2 by omega, sq_step hr, show k+2-(i+2)=k-i by omega]

lemma leg_pow (p : ℕ) [Fact p.Prime] (r k : ℕ) :
    character p (r^k) = (legendreSym p r)^k := by
  induction k with
  | zero => rw [pow_zero,pow_zero,(char_mult _).map_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, char_apply, Int.natCast_mul,legendreSym.mul]
    rw [char_apply] at ih
    rw [ih]

lemma conv_eq (hp : p=4*n^2+1) (hn : 2<n) [IsPrincipalIdealRing (ZQ n)] :
    squares*rho n=(zeta : ArithmeticFunction ℤ)*character p := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (sq_mult.mul (rho_mult _)) _
    (isMultiplicative_zeta.natCast.mul (char_mult _))]
  intro r k hr
  let _ : Fact r.Prime := ⟨hr⟩
  rw [coe_zeta_mul_apply,Nat.sum_divisors_prime_pow hr]
  induction k using Nat.twoStepInduction with
  | zero => simp [(sq_mult.mul (rho_mult n)).map_one,(char_mult p).map_one]
  | one =>
    rw [sq_rho _ hr]
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, Nat.sub_zero,
      sq_at_prime hr,zero_mul,add_zero,sq_mult.map_one,(char_mult p).map_one,one_mul]
    rw [rho_apply,root_count hp hn,char_apply]
  | more k ih _ =>
    rw [conv_step n hr,ih,sum_range_succ _ (k+2),sum_range_succ _ (k+1),
      rho_apply, count_rule hp hn, leg_pow, leg_pow, add_assoc]

theorem divisor_counts (hp : p=4*n^2+1) (hn : 2<n) [IsPrincipalIdealRing (ZQ n)] :
    DivCounts n p := by
  intro m
  have he : ((Reps n m).card:ℤ)=(squares*rho n) m := by
    rw [sigma_count, Nat.cast_sum, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun i j => squares i * rho n j)]
    rw [sqDivs,sum_filter]
    refine sum_congr rfl fun u hu => ?_
    obtain ⟨hd,hm⟩ := Nat.mem_divisors.mp hu
    have hu0 : u ≠ 0 := ne_zero_of_dvd_ne_zero hm hd
    have hv : m/u ≠ 0 := by
      intro hz
      exact hm (by rw [← Nat.mul_div_cancel' hd, hz,mul_zero])
    let _ : NeZero (m/u) := ⟨hv⟩
    rw [squares_apply hu0]
    split
    · rw [one_mul, primitive_count (by omega : 1<n),rho_apply]
    · rw [zero_mul]
  rw [he,conv_eq hp hn, coe_zeta_mul_apply]
  rfl

/- A finite certificate. Each lookup table is base-2^k packed in a natural.
All table identities and all 107 cases are checked by kernel reduction. -/

def P : ℕ := 63434933542623
def M : ℕ := 21144977847541

def scan (g : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => scan g n && g n

def agg (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => agg g n + g n

def tab (i : ℕ) := (0x39b198ae1ede1a02e78f1d75a3d8342960f5e90589719dc40503caf960defd31f04551089a6b9a23d228af1cbeea45f1c0d83b278f1e1567a0720a2362f4a74cb765ac6d552d66a59fed1d64e8e0291ca08d24cce9b7511b2dc96cb2356f31516610cd442218f0fec28144c0d164bb7dce5b2c78b1f5232b272bf10daaa76f570d372e8c9c1a7e3646c96245fccfb8546fcdf97dc7c103c69d0cde38f603f2207d8fe6dabf4b081ae51621e44e3b0b79224fdd2dfd6be4228f1afa71c546de25d21de0cf6b6454a9367d31152582c4f39a58dd0b77a9a2045e124c3020d4b0abee6098b5a4d60a7b49f8c7e43becebbbd7549dcb03b94e84fa548cdff2491723f993a22fb793e57f60f42eeb3e438cd97523917b72f1dd46803ca9c1eebf6436de3b4626e88d34664da87322a25e05a1dd5c3ceaa1f4084dfff777d132f37912ec15cf411cfe45d21afeed9e7a8c64bc41fd8f2a9baa7e8ea9edc3b3b4bf07c269d2d22cf65c8467a9f16bf53a1ca27deab65dbf290abcd93ad55bec02f35d78b87dabe2d8c5084f4917969a4c185cff444da04ed441813cc0bed4d8e2de02282426a6acaa5a78f166644f9a2fe8e555803846fe78b2f85325a5cca72af7bb4f5d5d988e59ce9a5d4bb7543f1dbe1a4eacef5dae6f799a2c9479fd503ba110314ecd85aeb55543750403fe8e2bcee26c3a174b22e3626118847246609027e2a011099d72e33f544e1886c17c37d2f7e0daa07760a3d7b7312bcc38c7086d401fc698b643d89fb51ad5ea135436c3ceff5f578ee310edc3b2336a49fc7d1f2881f24c320d8bd6b2538c95fe20d828858687dd055ae2343330deca578200000000000400000000000 >>> (46*i)) % 70368744177664
def ytab (i : ℕ) := (0x389684942da63d4f62421ddd2dace106a4e166eef503f51ac62cc271b695ada4661a46079d8a66da7552a43c6e35620b50ef165d040cd279cbe0247c7328ce0ce3d89dce43a401c718ed1475920abff34caed1293a169722b3d8287f5047af61ac82b35adf66dba51694053a351c1d0e71a1fb324b5460c30876c2412471a5929cc20bf65b5b6f78938d6979a38fc5f0e2bb3ee41d52e55c5d4ead415f680743ed119290f0be00645cb6d58579f5636fbba5bd024cb34586f50b2387c88aac5e043fcb4391d439a62f52569453fc492f0e18e7313dbbfa51c69a186a6592310c83304d45fde50d004dadeba249de571b21958959263bdb3a02e4b59667d9ac505a136f363181eecda082f155f4d44a6c17401afa714fad5ac707b7c889398c0dfe5e1f7b45c32c240b179913a2855267a900000000000260f135bb736b404220701ed9cbb6b66a832efdd97eef70861eb5357d84004eeb6cbdb182834ed19bb094e0c9adde00548540b704698175f150211c064a612c9ce80b9d59eacb14b00333db3c18e589d2f30b3f8b0e172acc10f1e164aa37fc6eda2c15d1d78b6ec0945513bbea3a685e78b03c4a67526565516a197842311a5b61b264848269abe2f60681f07bd60dfd0cfe2443cacb5bd2d9340b040b23d45e2d037f51e58ef310f6b2f42aa087cc8d5f7a7004219409d8766444d5bd724f57b9e5bce848585a7b8e336b83519fda969e94c725d749b2535f38aec4861a7d76713457f888315afd19531cb1888d8db9747769d17b91ffe2b9903eaf9d7a647bf0882919c1ef19829937c007b1385118be526139eeb6bebad29d05773683c2e6d6ca9db491a97700765da011b1419f139 >>> (46*i)) % 70368744177664
def invA (i : ℕ) := (0x3db4e32dfc2074200c23fa6d95ee8350fb000000000004183d3ce28b0000000000003a100611fd30000000000048c8ae71fbdc00000000000000000000000000000000008ce0f08c128000000000011a21cdef472000000000003d28ffda5ba4000000000000000000000091915ce3f7bbc830bef6528000000000000431114b0f629d2116742080000000000000000000000490c76890660000000000000000000000000000000000b16af1f83ab000000000000000000000000000000000113ec8283cac000000000003d28ffda5ba4000000000000000000000000000000000000000000001eda7196fe113315cf41fb20977daabe8700000000000000000000000f62cedfa4a33054ea5fb918bde3d08e295dd58cc9b09d194674e237c90ec9b2cf4bad66ff8e57256b37fc72b9321d93659e978ca33a711be3bab199361385ef1e84714a60a9d4bf7237b1676fd2518000000000000000000000012efb557d0e998ae7a0fd93db4e32dfc20000000000000000000000000000000000000000000001e947fed2dd20000000000089f64141e56000000000000000000000000000000000058b578fc1d5800000000000000000000000000000000024863b448330000000000000000000000053a422ce841021888a587b000000000001e4185f7b2952322b9c7ef700000000000000000000001e947fed2dd2000000000008d10e6f7a390000000000004670784609400000000000000000000000000000000024645738fdee000000000001d080308fe98000000000020c1e9e71458000000000006caf741a87d8e8401847f4deda7196fe1094746299082 >>> (45*i)) % 35184372088832
def res (i : ℕ) := (0x4ceccb92d3d267665c969e733b32e4b4f2000000000004ceccb92d3c00000000000133b32e4b4ee000000000003d13fcf68fe00000000000000000000000000000000004ceccb92d3a00000000000031733c4a60b00000000000455e5e43d4dc00000000000000000000000451264f6eb4394bda1ac8400000000000ad25d16db907f45fd22eff80000000000000000000000bd27a4e57c8000000000000000000000000000000000102d6b3579d4000000000000000000000000000000000013d42c85b79000000000002c0a5bf850a800000000000000000000000000000000000000000000264e6f11843c1295acd23c630424596fcf00000000000000000000000ddb64b6c6c227f9f6248bb164f8d2b1ea549996ad1f56acb4d9140dc05c7c16cd07267665c969ed33b32e4b4f52823ab71ae7437f2a9ba0ca3b99e389529b4e9f33da98e3bf420237f2afe716f71980000000000000000000000d32ea31d557908ec0bc897804fed6fcb5c00000000000000000000000000000000000000000000107137cd4196000000000008fef80e2cbe0000000000000000000000000000000000186e3d79d9080000000000000000000000000000000003b45c4b2e9680000000000000000000000352734056f64346ae6ecb28000000000004ac06f893a92b10e1ac71f000000000000000000000003c736a77f7c00000000000811ff9007750000000000000000000001a00000000000000000000000000000000007ec674e21fa00000000000000000000038000000000000000000000a00000000000000000000018000000000080000000000200000000000 >>> (45*i)) % 35184372088832
def md (i : ℕ) := (0x2683009a0c0006b0000000006b0000000006b0000000006b000000000000000000006b000000002e70000000006b00000000000000b9c0006b000000002e7009a0c00000000000002e7000000000000000000006b000000000000000000006b000002c0bc100000000000000000000000001ac0006b0001ac00000000002c0bc1000b9c002e7000b9c002e70001ac002e7000b9c0006b000b9c002e7000b9c002e7b02f04000000000000006b0001ac0006b0000000000000000000000b02f04000000001ac00000000000000000001ac0000000000000000000b9c0000000000002683000b9c000000001ac002e7000000000000001ac00000000b9c000000001ac00000000000000000001ac000000001ac000000001ac000000001ac02683009a0c0006b >>> (22*i)) % 4194304
def wtn (i : ℕ) := (0x307006f280003b0000000000b0000000000c000000000360000000000000000000043000000001fd0000000000d0000000000000000c000480000000009b006c6000000000000001a1000000000000000000003a0000000000000000000046000000a2eb5000000000000000000000000012400005000104000000000005419f0002a8001be00026c0020700012c001a60006980004b00081c0009b0006f8000aa15067c000000000000004100001400049000000000000000000000028bad40000000011800000000000000000000e800000000000000000006840000000000001b1800026c000000001200000300000000000000034000000007f40000000010c00000000000000000000d8000000000300000000002c000000000ec01bca000c1c00000 >>> (22*i)) % 4194304

def slope (t : ℕ) := 2*t+1
def dist (c t : ℕ) := c*slope t%214
def dy (d : ℕ) := d+214*P-negC d
def mx (c : ℕ) := tab (c*c%107)*c
def mInf (t : ℕ) := tab ((27*(45796-slope t*slope t))%107)*107
def alpha (n t : ℕ) := tab ((27*(45797-slope t*slope t)+n*slope t)%107)

def Xall := agg (fun c => mx c*(4*(214-c))) 214
def Xinf := agg (fun t => mInf t*(4*107)) 107
def Yinf := agg (fun t => mInf t*dy (slope t)) 107
def Yall (t : ℕ) := agg (fun c => mx c * dy (dist c t)) 214
def rowA (i : ℕ) := (42289955695082 + 39858329716600 * agg (alpha i) 107)%P
def rowB (i : ℕ) := (agg (fun t => alpha i t * ytab t) 107)%P

def ok (i : ℕ) :=
  let a := rowA i
  let b := rowB i
  let v := invA i
  let u := res i
  let m := md i
  let t := wtn i
  let z := if m == 107 then i else u
  (a%3 == 0 && b%3 != 0) ||
  (a*v%M == 1 && (b*v+u)%M == 0 && decide (u<M) &&
    (decide (u ≤ 13) || decide (2886593 < u)) &&
    (m == 107 || m == 743 || m == 9859 || m == 2886593) &&
    ((t*t+t)%m == z*z%m))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma tabCheck : (scan (fun i => scan (fun j =>
    tab (i*j%107) == tab i * tab j % P) 107) 107) = true := by decide +kernel

set_option maxRecDepth 4096 in
lemma scalarCheck : Xall%P=39858329716600 ∧ Xinf%P=42289955695082 ∧
    Yinf%P=0 ∧ agg (fun i => i*tab i) 107%P=0 ∧ tab 0=0 ∧
    scan (fun i => tab (i+1)+tab (106-i) == P) 106 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma yCheck : scan (fun t => Yall t%P == ytab t) 107 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
lemma okCheck : scan ok 107 = true := by decide +kernel

lemma scan_prop {N : ℕ} {g : ℕ → Bool} (h : scan g N=true) {i : ℕ} (hi : i<N) :
    g i=true := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [scan,Bool.and_eq_true] at h
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
    · exact ih h.1 h'
    exact h.2

lemma agg_sum (g : ℕ → ℕ) (N : ℕ) : agg g N = ∑ i ∈ range N, g i := by
  induction N with
  | zero => simp [agg]
  | succ N ih => rw [agg, sum_range_succ,ih]

lemma residue_cast (a b : ℕ) : ((a%b:ℕ):ZMod b)=(a:ZMod b) :=
  (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_mod _ _)

abbrev Fq := ZMod 107
abbrev R := ZMod P
def H (t : Fq) : R := tab t.val
def sg (x : ℤ) : ℤ := tab (x%107).toNat -
  (if (x%107).toNat < 54 then 0 else (P:ℤ))

lemma H_mul (x y : Fq) : H (x*y)=H x*H y := by
  have e := beq_iff_eq.mp (scan_prop (scan_prop tabCheck x.val_lt) y.val_lt)
  have h : (x*y).val=x.val*y.val%107 := ZMod.val_mul _ _
  rw [H,H,H,h,e,residue_cast,Nat.cast_mul]

lemma H_zero : H 0=0 := by
  rw [H,ZMod.val_zero,scalarCheck.2.2.2.2.1,Nat.cast_zero]

lemma sg_cast (x : ℤ) : (sg x:R) = H (x:Fq) := by
  have hv : ((x:Fq).val:ℤ)=x%107 := by
    have h : ((x:Fq).val:ℤ) ≡ x [ZMOD 107] :=
      (ZMod.intCast_eq_intCast_iff _ _ 107).mp (by simp)
    have ht := (x:Fq).val_lt
    unfold Int.ModEq at h; omega
  have he : (x%107).toNat=(x:Fq).val := by omega
  rw [sg,H,he]
  split <;> simp [R]

lemma sg_odd : Odd107 sg := by
  constructor
  · intro x y he
    unfold Int.ModEq at he
    rw [sg,sg,he]
  · intro x
    by_cases h0 : x%107=0
    · rw [sg,sg, show -x%107=0 by omega,h0]
      norm_num [scalarCheck.2.2.2.2.1]
    let a := (x%107).toNat
    let b := ((-x)%107).toNat
    have ha : a>0 := by dsimp [a];omega
    have hb : a+b=107 := by dsimp [a,b];omega
    have hlt : a-1 < 106 := by dsimp [a];omega
    have he := beq_iff_eq.mp (scan_prop scalarCheck.2.2.2.2.2 hlt)
    rw [show a-1+1=a by omega,show 106-(a-1)=b by omega] at he
    change (tab b:ℤ)-(if b<54 then 0 else (P:ℤ)) =
      -((tab a:ℤ)-(if a<54 then 0 else (P:ℤ)))
    split_ifs <;> omega

lemma signed_certificate : Certificate sg P := by
  refine ⟨sg_odd,?_,?_⟩
  · intro x y
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,sg_cast,sg_cast,sg_cast,
      Int.cast_mul,H_mul]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum]
    have he := congrArg (Nat.cast : ℕ → R) scalarCheck.2.2.2.1
    rw [residue_cast,agg_sum,Nat.cast_sum,Nat.cast_zero] at he
    refine Eq.trans (sum_congr rfl ?_) he
    intro i hi
    rw [Int.cast_mul,sg_cast,Int.cast_natCast,Int.cast_natCast,H,ZMod.val_natCast,
      Nat.mod_eq_of_lt (mem_range.mp hi),Nat.cast_mul]

def reflectP (n : ℕ) (p : Pair) := rotate (rotate (flipP n p))

lemma reflect_swap (n : ℕ) (f : Pair → R) :
    ∑ p ∈ pairs, f (reflectP n p) = ∑ p ∈ pairs, f p := by
  exact (flip_swap n (fun p => f (rotate (rotate p)))).trans
    ((rot_swap (fun p => f (rotate p))).trans (rot_swap f))

lemma reflect_sig (n : ℕ) {p : Pair} (hp : p ∈ pairs) :
    sg (normCD n (reflectP n p).1 (reflectP n p).2) = sg (normCD n p.1 p.2) := by
  have he : wt n sg (reflectP n p) = wt n sg p := by
    rw [reflectP,wt_rot sg_odd n (rotate_in (flipP_in n hp)),
      wt_rot sg_odd n (flipP_in n hp),neg_neg,wt_flip sg_odd n hp]
  exact Int.cast_injective (α:=ℝ) he

def valW (n : ℕ) (p : Pair) : R := H (normCD n p.1 p.2) * p.1

lemma carry_balance (n : ℕ) :
    ∑ p ∈ pairs, valW n p * (carry n p.1 p.2:R) =
      ∑ p ∈ pairs, valW n p * (negC p.2:R) := by
  conv => rhs; rw [← reflect_swap n]
  refine sum_congr rfl fun p hp => ?_
  unfold valW
  rw [← sg_cast,← sg_cast, reflect_sig n hp]
  have ht := (carry_info (n:=n) (c:=p.1) (pin.mp hp).2.1).1
  simp only [reflectP,rotate,flipP,neg_negC (pin.mp hp).1,neg_negC ht]

def coeffA (c _d : ℕ) := 4*(214-c)
def coeffB (_c d : ℕ) := dy d

def columns (n : ℕ) (f : ℕ → ℕ → ℕ) : R :=
  ∑ p ∈ pairs, valW n p * f p.1 p.2

lemma dy_cast {d : ℕ} (hd : d<214) :
    (dy d : R)=(d:R)-negC d := by
  have he : negC d ≤ d+214*P := by have ht := neg_lt d;unfold P;omega
  rw [dy,Nat.cast_sub he,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero]

lemma tot_columns (n : ℕ) :
    214*(tot n sg:R) = (n:R)*columns n coeffA + columns n coeffB := by
  have e : 214*(tot n sg:R)=∑ p ∈ pairs,
      ((n:R)*(valW n p*(coeffA p.1 p.2:R)) + valW n p*p.2 - valW n p*carry n p.1 p.2) := by
    rw [tot,Int.cast_sum,mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have he := congrArg (Nat.cast : ℕ → R) (carry_info (n:=n) (c:=p.1) (pin.mp hp).2.1).2
    rw [valW,coeffA,Nat.cast_mul,Nat.cast_sub (pin.mp hp).1.le]
    push_cast at he ⊢
    rw [sg_cast]
    linear_combination -(H (normCD n p.1 p.2) * (p.1:R)) * he
  rw [e, sum_sub_distrib, sum_add_distrib, carry_balance, add_sub_assoc,
    ← mul_sum, ← sum_sub_distrib]
  congr 1
  unfold columns
  refine sum_congr rfl fun p hp => ?_
  rw [coeffB, dy_cast (pin.mp hp).2.1,mul_sub]

/- Projective coordinates on the period-107 norm form. At a fixed value of c
the 107 admissible d's are permuted by t ↦ c(2t+1) except at c = 0,107.
Those two rows are dealt with separately. -/
def colD (c t : ℕ) := if c=0 then 2*t else if c=107 then slope t else dist c t

lemma dist_par (c t : ℕ) : c%2=dist c t%2 := by
  unfold dist slope
  rw [mul_add,mul_one,← mul_assoc,mul_comm c 2,mul_assoc]
  omega

lemma colD_in (c : ℕ) {t : ℕ} (ht : t < 107) :
    colD c t < 214 ∧ c%2=colD c t%2 := by
  unfold colD
  split
  · omega
  split
  · unfold slope; omega
  exact ⟨Nat.mod_lt _ (by decide),dist_par _ _⟩

lemma colD_inj {c : ℕ} (hc : c < 214) : Set.InjOn (colD c) (range 107 : Finset ℕ) := by
  intro x hx y hy he
  have hx' := mem_range.mp hx
  have hy' := mem_range.mp hy
  unfold colD at he
  split_ifs at he
  · omega
  · unfold slope at he;omega
  have hcop : (107:ℕ).Coprime c :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 107)).mpr (by omega)
  have hm : c*slope x ≡ c*slope y [MOD 214] := he
  have hh := Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one
    (hm.of_dvd (by decide : 107 ∣ (214:ℕ)))
  unfold Nat.ModEq slope at hh
  omega

lemma colD_image {c : ℕ} (hc : c<214) :
    (range 107).image (colD c) = (range 214).filter fun d => c%2=d%2 := by
  refine eq_of_subset_of_card_le ?_ ?_
  · intro d hd
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
    obtain ⟨hl,hp⟩ := colD_in c (mem_range.mp ht)
    exact mem_filter.mpr ⟨mem_range.mpr hl,hp⟩
  · rw [card_image_of_injOn (colD_inj hc)]
    apply card_le_card_of_injOn (fun d => d/2)
    · intro d hd
      have h := mem_range.mp (mem_filter.mp hd).1
      exact mem_range.mpr (show d/2 < 107 by omega)
    · intro x hx y hy he
      have h1 := (mem_filter.mp hx).2
      have h2 := (mem_filter.mp hy).2
      dsimp only at he
      omega

lemma pair_sum (f : Pair → R) :
    ∑ p ∈ pairs, f p = ∑ t ∈ range 107, ∑ c ∈ range 214, f (c,colD c t) := by
  have hp : pairs=(box 214).filter (fun p => p.1%2=p.2%2) := by
    ext p;rw [pin,mem_filter,box,mem_product,mem_range,mem_range];tauto
  rw [hp,sum_filter,sum_product]
  conv => rhs;rw [sum_comm]
  refine sum_congr rfl fun c hc => ?_
  have h := mem_range.mp hc
  change (∑ d ∈ range 214, if c%2=d%2 then f (c,d) else 0)=_
  rw [← sum_filter, ← colD_image h, sum_image (colD_inj h)]

lemma cast_form {c d : ℕ} (par : c%2=d%2) (n : ℕ) :
    (normCD n c d : Fq) =
      27*((c:Fq)^2-(d:Fq)^2)+n*c*d := by
  have he := congrArg (Int.cast : ℤ → Fq) (norm4 (n:=n) par)
  push_cast at he
  have inv : (27: Fq)*4=1 := by decide
  linear_combination 27*he - ((normCD n c d:Fq)-n*c*d)*inv

lemma slope_lt {t : ℕ} (ht : t<107) : slope t*slope t ≤ 45796 := by
  unfold slope
  nlinarith

lemma alpha_eq {t : ℕ} (ht : t<107) (n : ℕ) :
    (alpha (n%107) t:R)=H (27*(1-(slope t:Fq)^2)+n*slope t) := by
  have he : (45797: Fq)=1 := by decide
  have hx : (((27*(45797-slope t*slope t)+n%107*slope t:ℕ):Fq))=
      27*(1-(slope t:Fq)^2)+n*slope t := by
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (by linarith [slope_lt ht]),
      Nat.cast_mul,Nat.cast_mul,residue_cast]
    norm_num only [Nat.cast_ofNat,pow_two]
    rw [he]
  rw [← hx,H,ZMod.val_natCast]
  rfl

lemma valW_regular {t : ℕ} (ht : t<107) (n c : ℕ) :
    valW n (c,dist c t) = (alpha (n%107) t:R)*mx c := by
  have hd : (dist c t:Fq)=(c:Fq)*slope t := by
    rw [dist,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
    exact Nat.mod_mod_of_dvd _ (by decide : (107:ℕ) ∣ 214)
  have hm : (tab (c*c%107):R)=H ((c:Fq)^2) := by
    rw [H,pow_two,← Nat.cast_mul,ZMod.val_natCast]
  have hq : (normCD n c (dist c t):Fq) =
      (27*(1-(slope t:Fq)^2)+n*slope t)*(c:Fq)^2 := by
    rw [cast_form (dist_par c t),hd];ring
  change H (normCD n c (dist c t))*(c:R)=_
  rw [hq,H_mul,alpha_eq ht,mx,Nat.cast_mul,hm,mul_assoc]

lemma valW_inf {t : ℕ} (ht : t<107) (n : ℕ) :
    valW n (107,slope t) = (mInf t:R) := by
  have h0 : (107:Fq)=0 := by decide
  have he : (45796: Fq)=0 := by decide
  have hp : (107:ℕ)%2 = slope t%2 := by unfold slope; omega
  have hx : (normCD n 107 (slope t):Fq)=((27*(45796-slope t*slope t):ℕ):Fq) := by
    rw [cast_form hp,Nat.cast_mul,Nat.cast_sub (slope_lt ht),Nat.cast_mul]
    simp only [Nat.cast_ofNat,pow_two,he,h0]
    ring
  change H (normCD n 107 (slope t))*(107:ℕ)=_
  rw [hx,H,ZMod.val_natCast,mInf,Nat.cast_mul]

def reg (f : ℕ → ℕ → ℕ) (t : ℕ) :=
  agg (fun c => mx c * f c (dist c t)) 214
def infrow (f : ℕ → ℕ → ℕ) :=
  agg (fun t => mInf t * f 107 (slope t)) 107

lemma column_cell (n : ℕ) (f : ℕ → ℕ → ℕ) {t : ℕ} (ht : t<107) (c : ℕ) :
    valW n (c,colD c t)*(f c (colD c t):R) =
    (if c=107 then (mInf t:R)*f 107 (slope t) else 0) +
      (alpha (n%107) t:R)*(mx c * (f c (dist c t):R)) := by
  by_cases hz : c=0
  · subst c
    simp [valW,mx]
  by_cases he : c=107
  · subst c
    rw [colD, if_neg hz,if_pos rfl,if_pos rfl,valW_inf ht,
      show mx 107=0 by decide +kernel]
    simp
  rw [colD,if_neg hz,if_neg he,if_neg he,valW_regular ht,zero_add,mul_assoc]

lemma column_eval (n : ℕ) (f : ℕ → ℕ → ℕ) :
    columns n f = (infrow f:R) +
    ∑ t ∈ range 107, (alpha (n%107) t:R)*reg f t := by
  rw [columns,pair_sum,infrow,agg_sum,Nat.cast_sum,← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  have he := column_cell n f (mem_range.mp ht)
  simp only [he,sum_add_distrib]
  rw [sum_ite_eq', if_pos (mem_range.mpr (by decide : 107 < (214:ℕ))),
    ← mul_sum,reg,agg_sum,Nat.cast_sum]
  simp only [Nat.cast_mul]

lemma col_A (n : ℕ) : columns n coeffA=(rowA (n%107):R) := by
  have h1 : infrow coeffA=Xinf := by rfl
  have h2 : ∀ t, reg coeffA t=Xall := fun _ => rfl
  rw [column_eval,h1,rowA,residue_cast,Nat.cast_add,Nat.cast_mul,
    ← scalarCheck.1,← scalarCheck.2.1,residue_cast,residue_cast,
    agg_sum,Nat.cast_sum]
  simp only [h2,← sum_mul]
  ring

lemma col_B (n : ℕ) : columns n coeffB=(rowB (n%107):R) := by
  have h1 : infrow coeffB=Yinf := by rfl
  have h2 : (Yinf:R)=0 := by
    rw [← residue_cast Yinf P,scalarCheck.2.2.1,Nat.cast_zero]
  rw [column_eval,h1,h2,zero_add,rowB,residue_cast,agg_sum,Nat.cast_sum]
  refine sum_congr rfl fun t ht => ?_
  have he := beq_iff_eq.mp (scan_prop yCheck (mem_range.mp ht))
  rw [Nat.cast_mul,← he,residue_cast]
  rfl

lemma scan_prime {N b : ℕ} (h : 2 ≤ N) (hb : N<(b+2)*(b+2))
    (hs : scan (fun j => N%(j+2) != 0) b=true) : Nat.Prime N := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h,fun m hm hm' hm'' => ?_⟩
  have hi := Nat.sqrt_lt.mpr hb
  have hh := scan_prop hs (show m-2<b by omega)
  simp only [Nat.sub_add_cancel hm,Nat.mod_eq_zero_of_dvd hm''] at hh
  contradiction

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma large_primes : Nat.Prime 743 ∧ Nat.Prime 9859 ∧ Nat.Prime 2886593 :=
  ⟨scan_prime (b:=26) (by decide) (by decide) (by decide +kernel),
   scan_prime (b:=98) (by decide) (by decide) (by decide +kernel),
   scan_prime (b:=1697) (by decide) (by decide) (by decide +kernel)⟩

lemma cop (hn : 13<n) (hp : p=4*n^2+1) : Nat.Coprime p P := by
  have hp' := (Fact.out : p.Prime)
  have hl : 743<p := by nlinarith
  have h4 := p_mod4 hp
  have hh : p ≠ 2886593 := by
    rcases le_or_gt n 849 with h|h <;> nlinarith
  rw [show P=3*743*9859*2886593 by decide, Nat.coprime_mul_iff_right,
    Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right]
  obtain ⟨h1,h2,h3⟩ := large_primes
  exact ⟨⟨⟨(Nat.coprime_primes hp' (by decide)).mpr (by omega),
    (Nat.coprime_primes hp' h1).mpr (by omega)⟩,(Nat.coprime_primes hp' h2).mpr (by omega)⟩,
    (Nat.coprime_primes hp' h3).mpr hh⟩

lemma row_condition (hn : 13<n) (hp : p=4*n^2+1) [IsPrincipalIdealRing (ZQ n)] :
    P ∣ rowA (n%107)*n+rowB (n%107) := by
  have hN := divisor_counts hp (by omega : 2<n)
  have he := comparison (by omega : 0<n) (p_mod4 hp) sg_odd hN
  have hmod : (momentD p sg:R)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (moment_dvd p signed_certificate)
  have hc : Nat.Coprime (107*p) P :=
    Nat.Coprime.mul_left (by decide) (cop hn hp)
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr hc
  have hv : (tot n sg:R)=0 := by
    apply (hu.pow 2).mul_right_cancel
    rw [zero_mul]
    have he' := congrArg (Int.cast : ℤ → R) he
    push_cast at he' ⊢
    rwa [hmod,mul_zero] at he'
  have h0 := tot_columns n
  rw [hv,mul_zero,col_A,col_B] at h0
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_mul,mul_comm]
  exact h0.symm

lemma solve_row {a b v u : ℕ} (he : P ∣ a*n+b)
    (ha : a*v%M=1) (hb : (b*v+u)%M=0) : n ≡ u [MOD M] := by
  have he' : (((a*n+b:ℕ):ZMod M))=0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans (by decide : M ∣ P) he)
  have ha' : (((a*v:ℕ):ZMod M))=1 := by rw [← residue_cast (a*v) M,ha,Nat.cast_one]
  have hb' : (((b*v+u:ℕ):ZMod M))=0 := by rw [← residue_cast (b*v+u) M,hb,Nat.cast_zero]
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast at he' ha' hb'
  linear_combination (v:ZMod M)*he'-(n:ZMod M)*ha'-hb'

lemma exclude_root [IsPrincipalIdealRing (ZQ n)] {i u m t : ℕ}
    (hn : 13<n) (hi : i=n%107) (hu : u<M) (hlarge : u ≤ 13 ∨ 2886593<u)
    (hmod : n ≡ u [MOD M])
    (hm : ((m=107 ∨ m=743) ∨ m=9859) ∨ m=2886593)
    (hrt : (t*t+t)%m =
      ((if m=107 then i else u)*(if m=107 then i else u))%m) : False := by
  have hn' : 2886593<n := by
    by_contra! hle
    have hh := hmod.eq_of_lt_of_lt (by unfold M;omega) hu
    omega
  have hr : m.Prime := by
    rcases hm with ((rfl|rfl)|rfl)|rfl
    · decide
    · exact large_primes.1
    · exact large_primes.2.1
    · exact large_primes.2.2
  have he : (if m=107 then i else u) ≡ n [MOD m] := by
    split
    · subst m; rw [hi];exact Nat.mod_mod _ _
    · rename_i hne
      apply hmod.symm.of_dvd
      rcases hm with ((h|rfl)|rfl)|rfl
      · exact (hne h).elim
      · exact (by decide : 743 ∣ M)
      · exact (by decide : 9859 ∣ M)
      · exact (by decide : 2886593 ∣ M)
  have ht : t*t+t ≡ n*n [MOD m] := Nat.ModEq.trans hrt (he.mul he)
  apply small_no_root (n:=n) (m:=m) hr (by omega) (t:=(t:ZMod m))
  rw [← ZMod.natCast_eq_natCast_iff] at ht
  push_cast at ht
  rw [Equation,pow_two,pow_two]
  exact ht

lemma exclude [IsPrincipalIdealRing (ZQ n)] (hn : 13<n)
    (he : P ∣ rowA (n%107)*n+rowB (n%107)) : False := by
  have hz := scan_prop okCheck (Nat.mod_lt n (by decide : 0<107))
  simp only [ok,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq] at hz
  rcases hz with ⟨ha,hb⟩|⟨⟨⟨⟨⟨ha,hb⟩,hu⟩,hl⟩,hm⟩,ht⟩
  · have h3 : 3 ∣ rowA (n%107)*n+rowB (n%107) := dvd_trans (by decide : 3 ∣ P) he
    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,ha,zero_mul,Nat.zero_mod,
      zero_add,Nat.mod_mod] at h3
    exact hb h3
  exact exclude_root (m:=md (n%107)) (t:=wtn (n%107)) hn rfl hu hl (solve_row he ha hb) hm ht

theorem chowla (n p : ℕ) (hn : 13<n) (hp : p=4*n^2+1) (hprime : p.Prime)
    (K : Type) [Field K] [NumberField K] (hfin : Module.finrank ℚ K=2)
    (hsqrt : ∃ x : K, x ^ 2 = (p : K)) : 1 < classNumber K := by
  obtain ⟨x,hx⟩ := hsqrt
  let _ : Fact p.Prime := ⟨hprime⟩
  by_contra! he
  have hc : classNumber K=1 := by have h := classNumber_pos K;omega
  let _ := transfer_pid hp hfin hx hc
  exact exclude hn (row_condition hn hp)
end
end Chowla

theorem OMA.solution : type_of% @OMA.S_oeis_a278837.main := by
  exact Chowla.chowla
