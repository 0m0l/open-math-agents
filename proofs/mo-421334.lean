import OMAStatements.S_mo_421334
import Mathlib

-- Problem: Eigenvalues of two positive-definite Toeplitz matrices
-- Credit: @Halldon
/-!
# Strict comparison for every eigenvalue

For each subleading positive eigenvalue we prove the stronger strict
comparison from n to n+1. Use midpoints on two symmetric grids of sizes
N = 2^j and M = 2^(n-j). Doubling M gives a pair of modulated copies of
the original transform. Min-max reduces the proof to 'refine_strict'.

For a unit vector v in one parity write d for its preimage under the
cosine or sine transform. The spectral assumption controls the norm of d.
Write T for multiplication by tan(πx/(4M)). If the comparison fails, the
transform of Tv has small norm. It controls the adjacent differences of
the transform of (1-T²)v. A sharp discrete Wirtinger estimate now gives
a contradiction in the odd case and leaves just a mean to bound in the
even case. We handle that mean by moment estimates and interpolation on
a short arc, using different arguments for the two grid shapes.

The limit follows by an entrywise perturbation estimate. For the leading
eigenvalue and positivity of the limiting kernel we reuse work by
mwbimh from the first reduction, with source indicated below.
-/

/-! ## A discrete Wirtinger inequality and its symmetric case -/

namespace Prolate
open Finset Real

private theorem w_sq {x y u v C D : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : u = 0 → x = 0) (hy : v = 0 → y = 0)
    (hC : u ≠ 0 → C * u = v) (hD : v ≠ 0 → D * v = u) :
    2 * x * y ≤ C * x^2 + D * y^2 := by
  by_cases hu' : u = 0
  · by_cases hv' : v = 0
    · simp [hx hu', hy hv']
    simp [hx hu', (mul_eq_zero.mp ((hD hv').trans hu')).resolve_right hv']
  by_cases hv' : v = 0
  · simp [hy hv', (mul_eq_zero.mp ((hC hu').trans hv')).resolve_right hu']
  rw [(eq_div_iff hu').mpr (hC hu'), (eq_div_iff hv').mpr (hD hv')]
  have := hu.lt_of_ne (Ne.symm hu')
  have := hv.lt_of_ne (Ne.symm hv')
  field_simp
  nlinarith [sq_nonneg (v*x-u*y)]

private theorem w_step {θ r x y : ℝ}
    (hc : 0 < cos (θ/2))
    (hu : 0 ≤ sin r) (hv : 0 ≤ sin (r + θ))
    (hx : sin r = 0 → x = 0) (hy : sin (r + θ) = 0 → y = 0) :
    tan (θ/2)^2 * (x+y)^2 ≤ (y-x)^2 +
      sin θ * cos r / sin r / cos (θ/2)^2 * x^2 -
      sin θ * cos (r+θ) / sin (r+θ) / cos (θ/2)^2 * y^2 := by
  let f (s : ℝ) := sin θ * cos s / sin s
  have hs : 2 * x * y ≤ (cos θ + f r) * x^2 + (cos θ - f (r+θ)) * y^2 := by
    refine w_sq hu hv hx hy ?_ ?_
    · intro h
      unfold f
      rw [add_mul, div_mul_cancel₀ _ h, sin_add]
      ring
    · intro h
      unfold f
      rw [sub_mul, div_mul_cancel₀ _ h]
      simpa only [add_sub_cancel_right, mul_comm] using (sin_sub (r+θ) θ).symm
  have hc' : cos θ = cos (θ/2)^2 - sin (θ/2)^2 := by
    simpa only [mul_div_cancel₀ θ two_ne_zero] using cos_two_mul' (θ/2)
  change _ ≤ _ + f r / _ * _ - f (r+θ) / _ * _
  rw [tan_eq_sin_div_cos, div_pow]
  field_simp
  rw [hc'] at hs
  linear_combination hs + 2*x*y*(sin_sq_add_cos_sq (θ/2))

private theorem w_local {x y t u v a q : ℝ} (ht : 0 ≤ t)
    (hy : y = x + q) (hs : t * (x+y)^2 ≤ (y-x)^2 + u * x^2 - v * y^2) :
    t * q^2 ≤ 4 * a^2 + ((2*t*(q+2*a)*y - t*v*y^2) -
      (2*t*(q-2*a)*x - t*u*x^2)) := by
  subst y
  linear_combination t * hs + sq_nonneg (2*a + t*(x + (x+q)))

private theorem w_range {m : ℕ} (hm : 2 ≤ m) (q a : ℕ → ℝ)
    (h : ∀ i : ℕ, i+1 < m → q (i+1) - q i = 2*(a i + a (i+1)))
    (hz : (∑ i ∈ range m, q i) = 0) :
    tan (π/(2*m))^2 * (∑ i ∈ range m, (q i)^2) ≤ 4 * ∑ i ∈ range m, (a i)^2 := by
  let θ := π / m
  let t := tan (θ/2)^2
  let r (i : ℕ) := i * θ
  let p (i : ℕ) := ∑ j ∈ range i, q j
  let K (i : ℕ) := sin θ * cos (r i) / sin (r i) / cos (θ/2)^2
  let G (i : ℕ) := 2*t*(q i-2*a i)*p i - t*K i*(p i)^2
  have hm' : 1 < (m : ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hm₀ : (m : ℝ) ≠ 0 := by linarith
  have hp : 0 < θ := div_pos pi_pos (by linarith)
  have hu : θ < π := (div_lt_iff₀ (by linarith : 0 < (m:ℝ))).mpr (by
    nlinarith [pi_pos])
  have hc : 0 < cos (θ/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hend : r m = π := mul_div_cancel₀ _ hm₀
  have hpos (i : ℕ) (hi : i ≤ m) :
      0 ≤ sin (r i) ∧ (sin (r i) = 0 → p i = 0) := by
    by_cases h0 : i = 0
    · simp [h0, r, p]
    by_cases h1 : i = m
    · simp [h1, hend, show p m = 0 from hz]
    have hh : 0 < sin (r i) := sin_pos_of_pos_of_lt_pi
      (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) hp)
      ((mul_lt_mul_of_pos_right (by exact_mod_cast lt_of_le_of_ne hi h1 : (i:ℝ) < m) hp).trans_eq hend)
    exact ⟨hh.le, fun he => (hh.ne' he).elim⟩
  have hstep (i : ℕ) (hi : i ∈ range m) :
      t * (q i)^2 ≤ 4 * (a i)^2 + (G (i+1) - G i) := by
    have hi' := mem_range.mp hi
    have hr : r (i+1) = r i + θ := by simp [r, add_mul]
    have hs := hpos (i+1) hi'
    rw [hr] at hs
    have hg : G (i+1) = 2*t*(q i+2*a i)*p (i+1) - t*K (i+1)*(p (i+1))^2 := by
      rcases eq_or_lt_of_le (show i+1 ≤ m from hi') with hi''|hi''
      · simp [G, hi'', show p m = 0 from hz]
      · unfold G
        rw [show q (i+1) - 2*a (i+1) = q i + 2*a i by linarith [h i hi'']]
    rw [hg]
    apply w_local (sq_nonneg _) (show p (i+1) = p i + q i from sum_range_succ _ i)
    unfold K
    rw [hr]
    exact w_step hc (hpos i hi'.le).1 hs.1 (hpos i hi'.le).2 hs.2
  have z := sum_le_sum hstep
  rw [sum_add_distrib, sum_range_sub, ← mul_sum, ← mul_sum] at z
  simpa [G, show p m = 0 from hz, show p 0 = 0 by simp [p], t, θ, div_div, mul_comm (m:ℝ) 2] using z

private theorem w_half {n : ℕ} (hn : 2 ≤ n) (q a : ℕ → ℝ)
    (h : ∀ i : ℕ, i+1 < n+n → q (i+1) - q i = 2*(a i + a (i+1)))
    (hz : (∑ i ∈ range (n+n), q i) = 0)
    (hs : ∀ i : ℕ, i < n → q i = q (n+n-1-i)) :
    tan (π/(2*n))^2 * (∑ i ∈ range (n+n), (q i)^2) ≤
      4 * ∑ i ∈ range (n+n), (a i)^2 := by
  have he : (∑ i ∈ range n, q i) = ∑ i ∈ range n, q (n+i) := by
    rw [← sum_range_reflect q n]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    convert hs (n-1-i) (by omega) using 2
    omega
  rw [sum_range_add] at hz
  have hz' : (∑ i ∈ range n, q i) = 0 := by linarith
  have h₁ := w_range hn q a (fun i hi => h i (by omega)) hz'
  have h₂ := w_range hn (fun i => q (n+i)) (fun i => a (n+i))
    (fun i hi => h (n+i) (by omega)) (he.symm.trans hz')
  rw [sum_range_add, sum_range_add, mul_add, mul_add]
  exact add_le_add h₁ h₂

private def w_ext {n : ℕ} (q : Fin n → ℝ) (i : ℕ) : ℝ :=
  if hi : i < n then q ⟨i,hi⟩ else 0

private theorem w_sum {n : ℕ} (q : Fin n → ℝ) (f : ℝ → ℝ) :
    (∑ i ∈ range n, f (w_ext q i)) = ∑ i, f (q i) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (w_ext q i))]
  simp [w_ext]

private theorem w_center {m : ℕ} (hm : 2 ≤ m) (q : Fin m → ℝ) :
    (∑ i ∈ range m, (w_ext q i - (∑ j, q j)/m)) = 0 := by
  rw [sum_sub_distrib, w_sum q (fun x => x), sum_const, card_range, nsmul_eq_mul,
    mul_div_cancel₀ _ (by exact_mod_cast (show m ≠ 0 by omega) : (m:ℝ) ≠ 0)]
  simp

private theorem w_diff {m : ℕ} {q a : Fin m → ℝ}
    (h : ∀ i j : Fin m, j.val = i.val+1 → q j - q i = 2*(a i + a j))
    (c : ℝ) (i : ℕ) (hi : i+1 < m) :
    (w_ext q (i+1)-c) - (w_ext q i-c) = 2*(w_ext a i + w_ext a (i+1)) := by
  have hi' : i < m := by omega
  simpa [w_ext, hi', hi] using h ⟨i,hi'⟩ ⟨i+1,hi⟩ rfl

theorem wirtinger {m : ℕ} (hm : 2 ≤ m) (q a : Fin m → ℝ)
    (h : ∀ i j : Fin m, j.val = i.val+1 → q j - q i = 2*(a i + a j)) :
    tan (π/(2*m))^2 * (∑ i, (q i - (∑ j, q j)/m)^2) ≤ 4 * ∑ i, (a i)^2 := by
  rw [← w_sum q (fun x => (x-(∑ j, q j)/m)^2), ← w_sum a (fun x => x^2)]
  exact w_range hm _ (w_ext a) (w_diff h _) (w_center hm q)

theorem wirtinger_even {m : ℕ} (hm : 4 ≤ m) (he : Even m) (q a : Fin m → ℝ)
    (h : ∀ i j : Fin m, j.val = i.val+1 → q j - q i = 2*(a i + a j))
    (hs : ∀ i, q (Fin.rev i) = q i) :
    tan (π/m)^2 * (∑ i, (q i - (∑ j, q j)/m)^2) ≤ 4 * ∑ i, (a i)^2 := by
  obtain ⟨n,rfl⟩ := he
  rw [← w_sum q (fun x => (x-(∑ j, q j)/(n+n:ℕ))^2), ← w_sum a (fun x => x^2)]
  have ht : (π/((n+n : ℕ):ℝ)) = π/(2*n) := by rw [Nat.cast_add, two_mul]
  rw [ht]
  refine w_half (by omega) _ (w_ext a) (w_diff h _) (w_center (by omega) q) ?_
  intro i hi
  have h₁ : i < n+n := by omega
  have h₂ : n+n-1-i < n+n := by omega
  simp only [w_ext, dif_pos h₁, dif_pos h₂]
  exact congrArg (fun x => x - (∑ j, q j)/(n+n:ℕ))
    ((hs ⟨i,h₁⟩).symm.trans (congrArg q (Fin.ext (by simp [Fin.val_rev]; omega))))

end Prolate

/-! ## Normalized transforms and moment estimates -/

namespace Prolate
open Finset Real
noncomputable section

def node {N : ℕ} (i : Fin N) : ℝ := (2 * (i.val : ℝ) + 1 - N) / N
def phase {N M : ℕ} (i : Fin N) (j : Fin M) : ℝ := Real.pi / 2 * node i * node j
def av {N : ℕ} (x : Fin N → ℝ) : ℝ := (∑ i, x i) / N
def energy {N : ℕ} (x : Fin N → ℝ) : ℝ := av fun i => (x i)^2
def co (M : ℕ) {N : ℕ} (x : Fin N → ℝ) : Fin M → ℝ :=
  fun j => av fun i => Real.cos (phase i j) * x i
def si (M : ℕ) {N : ℕ} (x : Fin N → ℝ) : Fin M → ℝ :=
  fun j => av fun i => Real.sin (phase i j) * x i

def ip {N : ℕ} (x y : Fin N → ℝ) := av fun i => x i * y i
def amp (M : ℕ) {N : ℕ} (x : Fin N → ℝ) := energy (co M x) + energy (si M x)
def kern (M : ℕ) {N : ℕ} (x : Fin N → ℝ) := co N (co M x) + si N (si M x)
def ang (M : ℕ) : ℝ := π / (4 * M)
def twist (M : ℕ) {N : ℕ} (x : Fin N → ℝ) := fun i => Real.tan (ang M * node i) * x i
open OMA.S_mo_421334

variable {M N : ℕ}

lemma av_ext {x y : Fin N → ℝ} (h : ∀ i, x i = y i) : av x = av y := congrArg av (funext h)

lemma av_mono {x y : Fin N → ℝ} (h : ∀ i, x i ≤ y i) : av x ≤ av y :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity : 0 ≤ (N : ℝ))

lemma av_nonneg {x : Fin N → ℝ} (h : ∀ i, 0 ≤ x i) : 0 ≤ av x :=
  div_nonneg (sum_nonneg fun i _ => h i) (by positivity : 0 ≤ (N : ℝ))

lemma energy_nn (x : Fin N → ℝ) : 0 ≤ energy x := av_nonneg fun _ => sq_nonneg _

lemma av_const (hn : 0 < N) (a : ℝ) : av (fun _ : Fin N => a) = a := by
  have : (N : ℝ) ≠ 0 := by positivity
  simp [av, mul_div_cancel_left₀ _ this]

lemma av_mul (a : ℝ) (x : Fin N → ℝ) : av (fun i => a * x i) = a * av x := by
  rw [av, av, ← mul_sum, mul_div_assoc]

lemma av_add (x y : Fin N → ℝ) : av (fun i => x i + y i) = av x + av y := by
  rw [av, av, av, sum_add_distrib, add_div]

lemma av_sub (x y : Fin N → ℝ) : av (fun i => x i - y i) = av x - av y := by
  rw [av, av, av, sum_sub_distrib, sub_div]

lemma av_neg (x : Fin N → ℝ) : av (fun i => -x i) = -av x := by
  rw [av, av, sum_neg_distrib, neg_div]

lemma av_swap (f : Fin N → Fin M → ℝ) :
    av (fun i => av (f i)) = av (fun j => av fun i => f i j) := by
  unfold av
  rw [← sum_div, ← sum_div, sum_comm]
  ring

lemma ip_comm (x y : Fin N → ℝ) : ip x y = ip y x := av_ext fun _ => mul_comm _ _

lemma ip_cs (x y : Fin N → ℝ) : ip x y ^ 2 ≤ energy x * energy y := by
  unfold energy ip av
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

lemma av_cs (hn : 0 < N) (x : Fin N → ℝ) : av x ^ 2 ≤ energy x := by
  have e : energy (fun _ : Fin N => (1 : ℝ)) = 1 := by simp only [energy, one_pow, av_const hn]
  simpa only [e, ip, mul_one] using ip_cs x (fun _ => 1)

lemma ip_add (x y z : Fin N → ℝ) : ip x (y + z) = ip x y + ip x z := by
  simp only [ip, Pi.add_apply, mul_add, av_add]

lemma ip_sub (x y z : Fin N → ℝ) : ip x (y - z) = ip x y - ip x z := by
  simp only [ip, Pi.sub_apply, mul_sub, av_sub]

lemma ip_self (x : Fin N → ℝ) : ip x x = energy x := by
  simp only [ip, energy, sq]

lemma ip_fubini (x : Fin N → ℝ) (y : Fin M → ℝ) (f : ℝ → ℝ) :
    ip x (fun i => av fun j => f (phase j i) * y j) =
    ip y (fun j => av fun i => f (phase i j) * x i) := by
  unfold ip
  simp only [← av_mul]
  rw [av_swap]
  apply av_ext
  intro j
  apply av_ext
  intro i
  rw [show phase j i = phase i j from by unfold phase; ring]
  ring

lemma ip_co (x : Fin N → ℝ) (y : Fin M → ℝ) :
    ip x (co N y) = ip y (co M x) := ip_fubini x y cos

lemma ip_si (x : Fin N → ℝ) (y : Fin M → ℝ) :
    ip x (si N y) = ip y (si M x) := ip_fubini x y sin

theorem ip_kern (x : Fin N → ℝ) : ip x (kern M x) = amp M x := by
  rw [kern, ip_add, ip_co x, ip_si x, ip_self, ip_self, amp]

lemma quad_moment (hn : 0 < N) :
    av (fun i : Fin N => (node i)^2) ≤ 1/3 ∧
    av (fun i : Fin N => (node i)^4) ≤ 1/5 := by
  have np : (0 : ℝ) < N := by positivity
  let a (i : ℕ) := (2 * (i : ℝ) - N) / N
  have main (r : ℝ) (p : ℕ) (ho : Odd p)
      (hx : ∀ x : ℝ, x^(p-1) ≤ (N:ℝ)/2*r*((x+1/N)^p - (x-1/N)^p)) :
      av (fun i : Fin N => (node i)^(p-1)) ≤ r := by
    let b (i : ℕ) := (N:ℝ)/2*r*(a i)^p
    have eq : (∑ i : Fin N, (b (i.val+1) - b i.val)) = b N - b 0 :=
      (Fin.sum_univ_eq_sum_range (fun i => b (i+1) - b i) N).trans (sum_range_sub b N)
    refine le_trans (av_mono (y := fun i => b (i.val+1) - b i.val) ?_) ?_
    · intro i
      dsimp [b]
      rw [← mul_sub, show a (i.val+1) = node i + 1/N by simp [node,a]; ring,
        show a i.val = node i - 1/N by unfold node a; ring]
      exact hx _
    · rw [av, eq]
      dsimp [b]
      rw [show a N = 1 from by unfold a; field_simp; ring,
          show a 0 = -1 from by simp [a, np.ne'], ho.neg_one_pow, one_pow]
      apply le_of_eq
      field_simp
      ring
  constructor
  · apply main (1/3) 3 (by decide)
    intro x
    norm_num
    field_simp
    nlinarith
  · apply main (1/5) 5 (by decide)
    intro x
    norm_num
    field_simp
    nlinarith [sq_nonneg (x*(N:ℝ))]

lemma node_small (i : Fin N) : |node i| < 1 := by
  have h : (i.val:ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  have hn : (0:ℝ) < N := by exact_mod_cast i.pos
  rw [node, abs_lt]
  constructor
  · rw [lt_div_iff₀ hn]
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  · rw [div_lt_iff₀ hn]
    linarith

lemma energy_zero : energy (0 : Fin N → ℝ) = 0 := by simp [energy, av]

lemma amp_nn (M : ℕ) (x : Fin N → ℝ) : 0 ≤ amp M x :=
  add_nonneg (energy_nn _) (energy_nn _)

lemma energy_pos {x : Fin N → ℝ} (hx : x ≠ 0) : 0 < energy x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact div_pos (sum_pos' (fun j _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero hi⟩)
    (by exact_mod_cast i.pos)

lemma energy_shift (hn : 0 < N) (x : Fin N → ℝ) (a : ℝ) :
    energy (fun i => x i - a) = energy x - 2*a*av x + a^2 := by
  unfold energy
  simp_rw [show ∀ i, (x i - a)^2 = (x i)^2 - (2*a)*x i + a^2 by intro; ring]
  rw [av_add, av_sub, av_mul, av_const hn]

lemma energy_diff (x y : Fin N → ℝ) (a : ℝ) :
    energy (fun i => x i - a*y i) = energy x - 2*a*ip x y + a^2*energy y := by
  unfold energy ip
  simp_rw [show ∀ i, (x i - a*y i)^2 = (x i)^2 - (2*a)*(x i * y i) + a^2*(y i)^2 by intro; ring]
  rw [av_add, av_sub, av_mul, av_mul]

lemma phase_bound (i : Fin N) (j : Fin M) :
    (phase i j)^2 ≤ 5/2 * (node j)^2 * (node i)^2 := by
  have hp : (π/2)^2 ≤ 5/2 := by nlinarith [pi_pos, pi_lt_d2]
  unfold phase
  rw [mul_pow, mul_pow, mul_right_comm _ ((node i)^2)]
  gcongr

lemma mean_phase (hn : 0 < N) (j : Fin M) :
    av (fun i : Fin N => (phase i j)^2) ≤ 5/6 * (node j)^2 := by
  refine le_trans (av_mono (fun i => phase_bound i j)) ?_
  rw [av_mul]
  nlinarith only [mul_le_mul_of_nonneg_left (quad_moment hn).1 (sq_nonneg (node j))]

lemma small_mean_zero (hn : 4 ≤ N) (hm : 2 ≤ M) (x : Fin N → ℝ) (h : av x = 0) :
    amp M x ≤ (53/100)^2 * energy x := by
  have hp := energy_nn x
  have each (j : Fin M) :
      (co M x j)^2 + (si M x j)^2 ≤ ((5/6) * energy x) * (node j)^2 := by
    let f := fun i : Fin N => cos (phase i j) - 1
    let g := fun i : Fin N => sin (phase i j)
    have he : energy f + energy g ≤ 5/6 * (node j)^2 := by
      unfold energy
      rw [← av_add]
      refine le_trans (av_mono ?_) (mean_phase (by omega : 0 < N) j)
      intro i
      dsimp [f, g]
      nlinarith [sin_sq_add_cos_sq (phase i j), one_sub_sq_div_two_le_cos (x := phase i j)]
    have eq : co M x j = ip f x := by
      simp only [f, ip, sub_mul, one_mul, av_sub, h, sub_zero, co]
    rw [eq]
    change _ + (ip g x)^2 ≤ _
    nlinarith only [ip_cs f x, ip_cs g x, mul_le_mul_of_nonneg_right he hp]
  unfold amp energy
  rw [← av_add]
  refine le_trans (av_mono each) ?_
  rw [av_mul]
  change _ * energy x * _ ≤ _ * energy x
  nlinarith only [hp, mul_le_mul_of_nonneg_right (quad_moment (by omega : 0 < M)).1 hp]

lemma co_shift (hn : 0 < N) (hm : 0 < M) (x : Fin N → ℝ) :
    energy (fun j => co M x j - av x) ≤ (1/4)^2 * energy x := by
  have hp := energy_nn x
  have each (j : Fin M) :
      (co M x j - av x)^2 ≤ ((5/16) * energy x) * (node j)^4 := by
    let f := fun i : Fin N => cos (phase i j) - 1
    have he : energy f ≤ 5/16 * (node j)^4 := by
      have hh (i : Fin N) : (f i)^2 ≤ (25/16 * (node j)^4) * (node i)^4 := by
        have h1 : |f i| ≤ 5/4 * (node j)^2 * (node i)^2 := by
          rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
          nlinarith only [phase_bound i j, one_sub_sq_div_two_le_cos (x := phase i j)]
        calc
          _ = |f i|^2 := (sq_abs _).symm
          _ ≤ (5/4 * (node j)^2 * (node i)^2)^2 :=
            (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 h1
          _ = _ := by ring
      refine le_trans (av_mono hh) ?_
      rw [av_mul]
      nlinarith only [mul_le_mul_of_nonneg_left (quad_moment hn).2 (by positivity : 0 ≤ (node j)^4)]
    have eq : co M x j - av x = ip f x := by
      simp only [f, ip, sub_mul, one_mul, av_sub, co]
    rw [eq]
    nlinarith only [ip_cs f x, mul_le_mul_of_nonneg_right he hp]
  refine le_trans (av_mono each) ?_
  rw [av_mul]
  nlinarith only [mul_le_mul_of_nonneg_right (quad_moment hm).2 hp]

lemma co_unit (hn : 0 < N) (hm : 0 < M) :
    energy (fun j => co M (fun _ : Fin N => 1) j - 1) ≤ (1/5)^2 := by
  have each (j : Fin M) :
      (co M (fun _ : Fin N => 1) j - 1)^2 ≤ (25/144) * (node j)^4 := by
    have hu : av (fun i : Fin N => cos (phase i j)) ≤ 1 :=
      (av_mono fun i => cos_le_one (phase i j)).trans_eq (av_const hn _)
    have hl := av_mono fun i : Fin N => one_sub_sq_div_two_le_cos (x := phase i j)
    simp_rw [div_eq_inv_mul _ (2:ℝ)] at hl
    rw [av_sub, av_const hn, av_mul] at hl
    simp only [co, mul_one]
    have h : 0 ≤ (node j)^2 := sq_nonneg _
    refine le_trans (sq_le_sq' (b := 5/12 * (node j)^2) (by linarith [mean_phase hn j])
      (by linarith)) (le_of_eq (by ring))
  refine le_trans (av_mono each) ?_
  rw [av_mul]
  linarith [(quad_moment hm).2]

lemma co_av (hn : 0 < N) (hm : 0 < M) (x : Fin N → ℝ) :
    (av (co M x) - av x)^2 ≤ (1/5)^2 * energy x := by
  let y : Fin N → ℝ := fun i => co N (fun _ : Fin M => 1) i - 1
  have rev : av (co M x) = ip x (co N (fun _ : Fin M => 1)) := by
    rw [ip_co]
    simp only [ip, one_mul]
  have eq : av (co M x) - av x = ip y x := by
    rw [rev, ip_comm x]
    simp only [ip, y, sub_mul, av_sub, one_mul]
  rw [eq]
  exact (ip_cs y x).trans (mul_le_mul_of_nonneg_right (co_unit hm hn) (energy_nn x))

lemma co_le (hn : 0 < N) (hm : 0 < M) (x : Fin N → ℝ) : energy (co M x) ≤ energy x := by
  have h (j : Fin M) : (co M x j)^2 ≤ energy x := by
    let y := fun i : Fin N => cos (phase i j)
    have he : energy y ≤ 1 := by
      refine le_trans (av_mono ?_) (av_const hn 1).le
      intro i
      simpa only [one_pow] using (sq_le_sq'.{0} (neg_one_le_cos (phase i j)) (cos_le_one _))
    refine (ip_cs y x).trans ?_
    exact mul_le_of_le_one_left (energy_nn x) he
  exact (av_mono h).trans_eq (av_const hm _)

lemma co_two (hn : 0 < N) (d : Fin 2 → ℝ) :
    (av d)^2 * (2/5) ≤ energy (co N d) ∧
    ∀ j k : Fin 2, (co 2 (co N d)) j = (co 2 (co N d)) k := by
  have ne : node (0 : Fin 2) = -(1/2) := by norm_num [node]
  have po : node (1 : Fin 2) = 1/2 := by norm_num [node]
  have refl (i : Fin N) : cos (phase (0 : Fin 2) i) = cos (phase (1 : Fin 2) i) := by
    rw [show phase (0 : Fin 2) i = -phase (1 : Fin 2) i by unfold phase; rw [ne,po]; ring, cos_neg]
  constructor
  · have each (i : Fin N) : (av d)^2 * (2/5) ≤ (co N d i)^2 := by
      have he : co N d i = cos (phase (1 : Fin 2) i) * av d := by
        simp only [co, av, Fin.sum_univ_two, refl]
        ring
      have hp : |phase (1 : Fin 2) i| ≤ 4/5 := by
        rw [phase, po, abs_mul, abs_of_pos (by positivity : 0 < π / 2 * (1 / 2))]
        nlinarith [pi_lt_d2, pi_pos, node_small i, abs_nonneg (node i)]
      rw [he, mul_pow, mul_comm _ ((av d)^2)]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hb := sq_le_sq'.{0} (abs_le.mp hp).1 (abs_le.mp hp).2
      nlinarith [one_sub_sq_div_two_le_cos (x := phase (1 : Fin 2) i)]
    exact (av_const hn _).symm.le.trans (av_mono each)
  · intro j k
    apply av_ext
    intro i
    have h : cos (phase i (0 : Fin 2)) = cos (phase i (1 : Fin 2)) := by
      rw [show phase i (0 : Fin 2) = -phase i (1 : Fin 2) by unfold phase; rw [ne,po]; ring, cos_neg]
    fin_cases j <;> fin_cases k <;> simp [h]

/-! ## The transform on the midpoint grid -/

open OMA.S_mo_421334

private theorem grid_dirichlet (M : ℕ) (x : ℝ) :
    sin x * (∑ t : Fin M, cos (x * (2 * (t.val:ℝ) + 1 - M))) = sin (x*M) := by
  let f (i : ℕ) := sin (x*(2*(i:ℝ)-M))
  have h (i : ℕ) :
      f (i+1) - f i = 2 * sin x * cos (x*(2*(i:ℝ)+1-M)) := by
    unfold f
    rw [sin_sub_sin, Nat.cast_add, Nat.cast_one]
    congr 3 <;> ring
  rw [Fin.sum_univ_eq_sum_range (fun i => cos (x * (2 * (i:ℝ)+1-M)))]
  have hs := sum_range_sub f M
  simp_rw [h, ← mul_sum] at hs
  have h0 : f 0 = -sin (x*M) := by simp [f]
  have h1 : f M = sin (x*M) := by simp [f, two_mul]
  rw [h0, h1] at hs
  linarith

private theorem grid_pow {j n M : ℕ} (hn : j < n) (hM : M = 2^(n-j)) :
    (2:ℝ)^n = 2^j * M := by
  rw [hM, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, Nat.add_sub_of_le hn.le]

private theorem grid_sin_ne {j n : ℕ} (hn : j < n)
    {i l : Fin (2^j)} (hil : i ≠ l) :
    sin (π * ((i.val:ℝ) - l.val) / 2^n) ≠ 0 := by
  have hp {x y : Fin (2^j)} (h : x.val < y.val) :
      0 < sin (π * ((y.val:ℝ) - x.val) / 2^n) := by
    have hy : (y.val:ℝ) < 2^n := by
      exact_mod_cast y.isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn.le)
    have hx : (0:ℝ) ≤ x.val := Nat.cast_nonneg _
    have hd : 0 < (y.val:ℝ) - x.val := sub_pos.mpr (by exact_mod_cast h)
    refine sin_pos_of_pos_of_lt_pi (by positivity) ?_
    exact (div_lt_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr
      (mul_lt_mul_of_pos_left (by linarith) pi_pos)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hil) with h|h
  · rw [← neg_sub, mul_neg, neg_div, sin_neg]
    exact neg_ne_zero.mpr (hp h).ne'
  exact (hp h).ne'

private theorem grid_entry {j n M : ℕ} (hn : j < n) (hM : M = 2^(n-j))
    (i l : Fin (2^j)) :
    M₂ j n i l = (∑ t : Fin M, cos (phase i t - phase l t)) / (2:ℝ)^n := by
  have hm : (M:ℝ) ≠ 0 := by rw [hM]; positivity
  have hp := grid_pow hn hM
  rw [M₂, Matrix.of_apply]
  split_ifs with hi
  · simp [hi, hp]
    field_simp
  let z := π * ((i.val:ℝ) - l.val) / 2^n
  have ha (t : Fin M) : phase i t - phase l t = z * (2 * (t.val:ℝ)+1-M) := by
    unfold phase node z
    rw [hp, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    ring
  have hb : π * ((i.val:ℝ) - l.val) / 2^j = z * M := by
    unfold z
    rw [hp]
    field_simp
  simp_rw [ha]
  rw [hb, ← grid_dirichlet]
  change _ * (sin z * _ / sin z) = _
  rw [mul_div_cancel_left₀ _ (grid_sin_ne hn hi)]
  ring

private theorem kern_repr {M N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    kern M x i =
    ∑ l, ((∑ t : Fin M, cos (phase i t - phase l t)) / ((N:ℝ)*M)) * x l := by
  simp only [kern, co, si, av, Pi.add_apply, div_eq_mul_inv, mul_sum, sum_mul,
    ← sum_add_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro t _
  rw [cos_sub, show phase t i = phase i t by unfold phase; ring, mul_inv_rev]
  ring

theorem grid_kern {j n M : ℕ} (_hj : 1 < j) (hn : j < n) (hM : M = 2^(n-j))
    (x : Fin (2^j) → ℝ) : (M₂ j n).mulVec x = kern M x := by
  funext i
  change (∑ l, M₂ j n i l * x l) = kern M x i
  rw [kern_repr]
  apply sum_congr rfl
  intro l _
  rw [grid_entry hn hM, grid_pow hn hM, Nat.cast_pow, Nat.cast_ofNat]

private theorem grid_split {j n M : ℕ} (hn : j < n) (hM : M = 2^(n-j))
    (i l : Fin (2^j)) :
    M₂ j (n+1) i l = M₂ j n i l * cos (ang M * node i - ang M * node l) := by
  by_cases hi : i = l
  · simp [hi, M₂]
  let z := π * ((i.val:ℝ) - l.val) / 2^(n+1)
  have ha : ang M * node i - ang M * node l = z := by
    have hm : (M:ℝ) ≠ 0 := by rw [hM]; positivity
    unfold ang node z
    rw [pow_succ, grid_pow hn hM, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    ring
  have hb : sin (π * ((i.val:ℝ) - l.val) / 2^n) = 2 * sin z * cos z := by
    rw [← sin_two_mul]
    congr 1
    unfold z
    rw [pow_succ]
    ring
  have hz : cos z ≠ 0 := by
    intro h
    have hnz := grid_sin_ne hn hi
    rw [hb, h, mul_zero] at hnz
    contradiction
  simp only [M₂, Matrix.of_apply, if_neg hi]
  rw [hb, ha]
  change 1/(2:ℝ)^(n+1) * (_ / sin z) = 1/(2:ℝ)^n * (_ / (2 * sin z * cos z)) * cos z
  have hz' : sin z ≠ 0 := grid_sin_ne (by omega : j < n+1) hi
  rw [pow_succ]
  field_simp

theorem grid_refine {j n M : ℕ} (hj : 1 < j) (hn : j < n) (hM : M = 2^(n-j))
    (x : Fin (2^j) → ℝ) :
    ip x ((M₂ j (n+1)).mulVec x) =
    amp M (fun i => Real.cos (ang M * node i) * x i) +
    amp M (fun i => Real.sin (ang M * node i) * x i) := by
  rw [← ip_kern, ← ip_kern, ← grid_kern hj hn hM, ← grid_kern hj hn hM]
  unfold ip av
  rw [← add_div, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  rw [grid_split hn hM, cos_sub]
  ring

theorem grid_herm {j n : ℕ} : (M₂ j n).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i l
  by_cases hi : i = l
  · simp [hi]
  simp only [star_trivial, M₂, Matrix.of_apply, if_neg hi, if_neg (Ne.symm hi)]
  rw [← neg_sub (i.val:ℝ) l.val, mul_neg, neg_div, neg_div, sin_neg, sin_neg, neg_div_neg_eq]

theorem grid_limit {j : ℕ} (i l : Fin (2^j)) :
    Filter.Tendsto (fun n => M₂ j n i l) Filter.atTop (nhds (M₁ j i l)) := by
  by_cases hi : i = l
  · simp only [M₁, M₂, Matrix.of_apply, hi, if_true]
    exact tendsto_const_nhds
  let d := π * ((i.val:ℝ) - l.val)
  have hd : d ≠ 0 :=
    mul_ne_zero pi_pos.ne' (sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hi))
  have hz : Filter.Tendsto (fun n : ℕ => d / 2^n) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop _
  have hs : Filter.Tendsto (fun n : ℕ => sinc (d / 2^n)) Filter.atTop (nhds 1) := by
    simpa only [sinc_zero, Function.comp_def] using continuous_sinc.continuousAt.tendsto.comp hz
  have h := (tendsto_const_nhds (x := M₁ j i l)).div hs one_ne_zero
  rw [div_one] at h
  refine h.congr' (Filter.Eventually.of_forall fun n => ?_)
  simp only [M₁, M₂, Matrix.of_apply, if_neg hi]
  change (sin (d / 2^j) / d) / sinc (d / 2^n) = 1/(2:ℝ)^n * (sin (d / 2^j) / sin (d / 2^n))
  rw [sinc_of_ne_zero (div_ne_zero hd (by positivity)), div_div_eq_mul_div,
    ← mul_div_assoc, div_mul_cancel₀ _ hd]
  ring

def reflect (x : Fin N → ℝ) : Fin N → ℝ := fun i => x (Fin.rev i)
namespace Refl

lemma avRev (x : Fin N → ℝ) : av (reflect x) = av x :=
  congrArg (· / (N:ℝ)) (Equiv.sum_comp Fin.revPerm x)

lemma nodeRev (i : Fin N) : node i.rev = -node i := by
  unfold node
  rw [Fin.val_rev, Nat.cast_sub i.isLt, Nat.cast_succ]
  ring

lemma left (i : Fin N) (j : Fin M) : phase i.rev j = -phase i j := by
  unfold phase
  rw [nodeRev]
  ring

lemma right (i : Fin N) (j : Fin M) : phase i j.rev = -phase i j := by
  unfold phase
  rw [nodeRev]
  ring

lemma coR (x : Fin N → ℝ) : co M (reflect x) = co M x := by
  ext j
  unfold co
  rw [← avRev]
  unfold reflect
  simp only [left, cos_neg, Fin.rev_rev]

lemma siR (x : Fin N → ℝ) : si M (reflect x) = -si M x := by
  ext j
  unfold si
  rw [← avRev]
  unfold reflect
  simp only [left, sin_neg, Fin.rev_rev, neg_mul, Pi.neg_apply, av_neg]

lemma rCo (x : Fin N → ℝ) : reflect (co M x) = co M x := by
  ext j
  simp only [reflect, co, right, cos_neg]

lemma rSi (x : Fin N → ℝ) : reflect (si M x) = -si M x := by
  ext j
  simp only [reflect, si, right, sin_neg, neg_mul, Pi.neg_apply, av_neg]

lemma coAdd (x y : Fin N → ℝ) : co M (x+y) = co M x + co M y := by
  ext j
  simp only [co, Pi.add_apply, mul_add, av_add]

lemma siAdd (x y : Fin N → ℝ) : si M (x+y) = si M x + si M y := by
  ext j
  simp only [si, Pi.add_apply, mul_add, av_add]

lemma coSub (x y : Fin N → ℝ) : co M (x-y) = co M x - co M y := by
  ext j
  simp only [co, Pi.sub_apply, mul_sub, av_sub]

lemma siSub (x y : Fin N → ℝ) : si M (x-y) = si M x - si M y := by
  ext j
  simp only [si, Pi.sub_apply, mul_sub, av_sub]

lemma siEven {x : Fin N → ℝ} (h : reflect x = x) : si M x = 0 := by
  have hx := siR (M := M) x
  rw [h] at hx
  ext j
  have hj := congrFun hx j
  rw [Pi.zero_apply]
  simp only [Pi.neg_apply] at hj
  linarith

lemma coOdd {x : Fin N → ℝ} (h : reflect x = -x) : co M x = 0 := by
  have hx := coR (M := M) x
  rw [h] at hx
  ext j
  have hj := congrFun hx j
  rw [Pi.zero_apply]
  simp only [co, Pi.neg_apply, mul_neg, av_neg] at hj
  unfold co
  linarith

lemma enZero : energy (0 : Fin N → ℝ) = 0 := by simp [energy, av]

lemma enDouble (x : Fin N → ℝ) : energy (x+x) = 4 * energy x := by
  rw [energy, energy, ← av_mul]
  exact av_ext fun j => by rw [Pi.add_apply]; ring

lemma coZero : co M (0 : Fin N → ℝ) = 0 := by ext j; simp [co, av]
lemma siZero : si M (0 : Fin N → ℝ) = 0 := by ext j; simp [si, av]

end Refl

open Refl in
lemma kern_add_reflect (x : Fin N → ℝ) :
  kern M (x + reflect x) = kern M x + reflect (kern M x) := by
  have add (x y : Fin N → ℝ) : reflect (x+y) = reflect x + reflect y := rfl
  simp only [kern, coAdd, siAdd, coR, siR, add_neg_cancel, siZero, add, rCo, rSi]
  abel

open Refl in
lemma even_energy (x : Fin N → ℝ) :
    amp M (x + reflect x) = 4 * energy (co M x) ∧
    energy (kern M (x + reflect x)) = 4 * energy (co N (co M x)) := by
  simp only [kern, amp, coAdd, siAdd, coR, siR, add_neg_cancel, siZero, enZero, add_zero, enDouble, and_self]

open Refl in
lemma odd_energy (x : Fin N → ℝ) :
    amp M (x - reflect x) = 4 * energy (si M x) ∧
    energy (kern M (x - reflect x)) = 4 * energy (si N (si M x)) := by
  simp only [kern, amp, coSub, siSub, siAdd, coR, siR, sub_self, sub_neg_eq_add, coZero, enZero, zero_add, enDouble, and_self]

namespace Refl

lemma twAdd (x y : Fin N → ℝ) : twist M (x+y) = twist M x + twist M y := by
  ext i
  simp only [twist, Pi.add_apply, mul_add]

lemma twEven {x : Fin N → ℝ} (h : reflect x = x) :
    reflect (twist M x) = -twist M x := by
  ext i
  have hx : x i.rev = x i := congrFun h i
  simp only [reflect, twist, nodeRev, mul_neg, tan_neg, neg_mul, Pi.neg_apply, hx]

lemma twOdd {x : Fin N → ℝ} (h : reflect x = -x) :
    reflect (twist M x) = twist M x := by
  ext i
  have hx : x i.rev = -x i := congrFun h i
  simp only [reflect, twist, nodeRev, mul_neg, tan_neg, neg_mul, hx, neg_neg]

lemma split {x y : Fin N → ℝ} (hx : reflect x = x) (hy : reflect y = -y) :
    energy (x+y) = energy x + energy y := by
  have h : energy (x+y) = energy (x-y) := by
    unfold energy
    rw [← avRev]
    apply av_ext
    intro i
    change (x i.rev + y i.rev)^2 = (x i - y i)^2
    rw [show x i.rev = x i from congrFun hx i, show y i.rev = - y i from congrFun hy i,
      sub_eq_add_neg]
  have h' : energy (x+y) + energy (x-y) = 2 * (energy x + energy y) := by
    simp only [energy, ← av_add, ← av_mul]
    apply av_ext
    intro i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  linarith

end Refl

open Refl in
lemma component_energy (d e : Fin M → ℝ) :
    energy (co N d + si N e) + energy (twist M (co N d + si N e)) =
    (energy (co N d) + energy (twist M (co N d))) +
    (energy (si N e) + energy (twist M (si N e))) := by
  rw [split (rCo d) (rSi e), twAdd, add_comm (twist M (co N d)),
    split (twOdd (rSi e)) (twEven (rCo d))]
  ring

open Refl in
lemma component_amp (d e : Fin M → ℝ) :
    amp M (co N d + si N e) + amp M (twist M (co N d + si N e)) =
    (energy (co M (co N d)) + energy (si M (twist M (co N d)))) +
    (energy (si M (si N e)) + energy (co M (twist M (si N e)))) := by
  rw [amp, amp, coAdd, siAdd, twAdd, coAdd (twist M (co N d)), siAdd (twist M (co N d)),
      coOdd (rSi e), siEven (rCo d), coOdd (twEven (rCo d)), siEven (twOdd (rSi e)),
      add_zero, zero_add, zero_add, add_zero]
  ring

/-! ## Refinement and differences between neighbors -/

private lemma tr_ang (hm : 2 ≤ M) : 0 < ang M ∧ ang M ≤ π / 8 := by
  have h : (2:ℝ) ≤ M := by exact_mod_cast hm
  unfold ang
  exact ⟨by positivity, div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)⟩

private lemma tr_small (hm : 2 ≤ M) (i : Fin N) :
    -(ang M) < ang M * node i ∧ ang M * node i < ang M := by
  have hp := (tr_ang hm).1
  rw [← abs_lt, abs_mul, abs_of_pos hp]
  exact mul_lt_of_lt_one_right hp (node_small i)

private lemma tr_cos (hm : 2 ≤ M) (i : Fin N) : 0 < cos (ang M * node i) := by
  obtain ⟨h1,h2⟩ := tr_small hm i
  have h := (tr_ang hm).2
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

lemma ang_hi (hm : 2 ≤ M) : 0 < tan (ang M) ∧ tan (ang M) ≤ 1/2 := by
  obtain ⟨h,h'⟩ := tr_ang hm
  have ha : ang M ≤ 2/5 := by linarith [Real.pi_lt_d2]
  have hc : 9/10 ≤ cos (ang M) := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := ang M)]
  refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two h (by linarith [Real.pi_pos]), ?_⟩
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith : 0 < cos (ang M))]
  linarith [Real.sin_le h.le]

/- Apply the elementary cosine estimate at the half-angle, where it is sharp enough. -/
lemma ang_sharp (hm : 4 ≤ M) : tan (ang M) * M ≤ 4/5 := by
  have h : (4:ℝ) ≤ M := by exact_mod_cast hm
  have hp : (0:ℝ) < M := by linarith
  let z := ang M / 2
  have hz : 0 < z := half_pos (tr_ang (by omega : 2 ≤ M)).1
  have hπ : z * M = π / 8 := by unfold z ang; field_simp; norm_num
  have hz' : z ≤ 1/10 := by nlinarith [Real.pi_lt_d2]
  have hc : 199/200 ≤ cos z := by nlinarith [Real.one_sub_sq_div_two_le_cos (x := z)]
  have ht : 0 < tan z :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hz (by linarith [Real.pi_gt_three])
  have hu : tan z * M ≤ 79/200 := by
    rw [Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < cos z)]
    nlinarith [Real.pi_lt_d4, Real.sin_le hz.le]
  have hv : tan z ≤ 1/10 := by nlinarith
  have hw : 99/100 ≤ 1 - tan z^2 := by nlinarith
  have he : ang M = 2*z := by unfold z; ring
  rw [he, Real.tan_two_mul, div_mul_eq_mul_div,
    div_le_iff₀ (by linarith : 0 < 1 - tan z ^ 2)]
  linarith

private lemma tr_tan (hm : 2 ≤ M) (i : Fin N) :
    |tan (ang M * node i)| < tan (ang M) := by
  obtain ⟨h1,h2⟩ := tr_small hm i
  obtain ⟨ha,hu⟩ := tr_ang hm
  have hp := Real.pi_pos
  have hm' : ang M ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have hm'' : -ang M ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  have ht : ang M * node i ∈ Set.Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith⟩
  rw [abs_lt, ← Real.tan_neg]
  exact ⟨Real.strictMonoOn_tan hm'' ht h1, Real.strictMonoOn_tan ht hm' h2⟩

lemma twist_strict (hm : 2 ≤ M) (v : Fin N → ℝ) (hv : energy v = 1) :
    energy (twist M v) < tan (ang M) ^ 2 := by
  obtain ⟨j,hj⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hn
    simp [energy, av, hn] at hv
  have hn : (0:ℝ) < N := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hs : ∀ i : Fin N, (tan (ang M * node i))^2 < (tan (ang M))^2 := fun i => by
    simpa only [sq_abs] using pow_lt_pow_left₀ (tr_tan hm i) (abs_nonneg _) (by decide : 2 ≠ 0)
  calc
    energy (twist M v) < av (fun i => tan (ang M) ^ 2 * v i ^ 2) := by
      unfold energy av twist
      apply div_lt_div_of_pos_right _ hn
      apply sum_lt_sum
      · intro i _
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (hs i).le (sq_nonneg _)
      · refine ⟨j, mem_univ _, ?_⟩
        rw [mul_pow]
        exact mul_lt_mul_of_pos_right (hs j) (sq_pos_of_ne_zero hj)
    _ = tan (ang M)^2 := by rw [av_mul, ← energy, hv, mul_one]

def uncos (M : ℕ) (x : Fin N → ℝ) := fun i => x i / cos (ang M * node i)

lemma uncos_cos (hm : 2 ≤ M) (x : Fin N → ℝ) :
    (fun i => cos (ang M * node i) * uncos M x i) = x := by
  funext i
  exact mul_div_cancel₀ _ (tr_cos hm i).ne'

lemma uncos_sin (M : ℕ) (x : Fin N → ℝ) :
    (fun i => sin (ang M * node i) * uncos M x i) = twist M x := by
  funext i
  rw [uncos, twist, Real.tan_eq_sin_div_cos]
  ring

lemma uncos_energy (hm : 2 ≤ M) (x : Fin N → ℝ) :
    energy (uncos M x) = energy x + energy (twist M x) := by
  unfold energy
  rw [← av_add]
  apply av_ext
  intro i
  have hc : cos (ang M * node i) * uncos M x i = x i := congrFun (uncos_cos hm x) i
  have hs : sin (ang M * node i) * uncos M x i = twist M x i := congrFun (uncos_sin M x) i
  rw [← hc, ← hs, mul_pow, mul_pow, ← add_mul, Real.cos_sq_add_sin_sq, one_mul]

/- Neighboring grid phases differ by exactly four twist angles. -/
private lemma tr_identity (x : ℝ) :
    (1 - tan x ^ 2) * sin (2*x) = 2 * tan x * cos (2*x) := by
  rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul, Real.cos_two_mul']
  by_cases h : cos x = 0
  · simp [h]
  field_simp

private lemma tr_diff {a b z : ℝ} (h : (b-a)/2 = 2*z) :
    (sin b - sin a) * (1 - tan z^2) = 2 * (cos a + cos b) * tan z ∧
    (cos b - cos a) * (1 - tan z^2) = -(2 * (sin a + sin b) * tan z) := by
  rw [Real.sin_sub_sin, Real.cos_sub_cos, add_comm (cos a), Real.cos_add_cos,
    add_comm (sin a), Real.sin_add_sin, h]
  constructor
  · linear_combination 2 * cos ((b+a)/2) * tr_identity z
  · linear_combination -2 * sin ((b+a)/2) * tr_identity z

private lemma tr_phase (r : Fin N) {i j : Fin M} (h : j.val = i.val+1) :
    (phase r j - phase r i) / 2 = 2 * (ang M * node r) := by
  have he : node j - node i = 2 / (M:ℝ) := by
    unfold node
    rw [h, Nat.cast_add, Nat.cast_one]
    ring
  unfold phase ang
  rw [← mul_sub, he]
  ring

private lemma tr_si (v : Fin N → ℝ) (i j : Fin M) (h : j.val = i.val+1) :
    si M (v - twist M (twist M v)) j - si M (v - twist M (twist M v)) i =
      2 * (co M (twist M v) i + co M (twist M v) j) := by
  unfold si co
  rw [← av_sub, ← av_add, ← av_mul]
  apply av_ext
  intro r
  rw [Pi.sub_apply]
  unfold twist
  linear_combination v r * (tr_diff (tr_phase r h)).1

private lemma tr_co (v : Fin N → ℝ) (i j : Fin M) (h : j.val = i.val+1) :
    co M (v - twist M (twist M v)) j - co M (v - twist M (twist M v)) i =
      2 * (-si M (twist M v) i + -si M (twist M v) j) := by
  unfold si co
  rw [← av_sub, ← av_neg, ← av_neg, ← av_add, ← av_mul]
  apply av_ext
  intro r
  rw [Pi.sub_apply]
  unfold twist
  linear_combination v r * (tr_diff (tr_phase r h)).2

private lemma tr_rev (r : Fin N) (i : Fin M) : phase r i.rev = -phase r i := by
  have h : node i.rev = -node i := by
    unfold node
    rw [Fin.val_rev, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  unfold phase
  rw [h, mul_neg]

private lemma tr_even (v : Fin N → ℝ) (i : Fin M) : co M v i.rev = co M v i := by
  unfold co
  apply av_ext
  intro r
  rw [tr_rev, Real.cos_neg]

private lemma tr_zero (M : ℕ) (v : Fin N → ℝ) : av (si M v) = 0 := by
  have hr : ∀ i : Fin M, si M v i.rev = -si M v i := by
    intro i
    unfold si
    rw [← av_neg]
    apply av_ext
    intro r
    rw [tr_rev, Real.sin_neg, neg_mul]
  have hs : ∑ i, si M v i = ∑ i, -si M v i := by
    rw [← (Equiv.sum_comp Fin.revPerm (si M v))]
    exact sum_congr rfl fun i _ => hr i
  rw [sum_neg_distrib] at hs
  rw [av, show ∑ i, si M v i = 0 by linarith, zero_div]

private lemma tr_scale (hm : 2 ≤ M) {s e : ℝ} (hs : 0 < s)
    (h : tan (2*ang M)^2 * e ≤ 4 * (s * tan (ang M))^2) :
    e ≤ ((1-tan (ang M)^2) * s)^2 := by
  obtain ⟨ht, ht'⟩ := ang_hi hm
  have hd : 0 < 1 - tan (ang M)^2 := by nlinarith
  by_cases hp : e ≤ 0
  · exact hp.trans (pow_nonneg (mul_nonneg hd.le hs.le) _)
  rw [Real.tan_two_mul] at h
  apply (mul_le_mul_iff_right₀
    (sq_pos_of_pos (show 0 < 2 * tan (ang M) / (1 - tan (ang M)^2) by positivity))).mp
  apply h.trans_eq
  field_simp
  ring

private lemma tr_half (M : ℕ) : π / (2 * M) = 2 * ang M := by
  unfold ang
  ring

private lemma tr_double (hm : 4 ≤ M) : 2 * tan (2 * ang M) ≤ tan (π / M) := by
  let y := 2 * ang M
  have hp : (4:ℝ) ≤ M := by exact_mod_cast hm
  have hx : 0 < y := mul_pos (by norm_num) (tr_ang (by omega : 2 ≤ M)).1
  have hy : y < π / 4 := by
    unfold y
    rw [← tr_half, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have ht : 0 < tan y := Real.tan_pos_of_pos_of_lt_pi_div_two hx (by linarith [Real.pi_pos])
  have hu : tan y < 1 := Real.tan_pi_div_four ▸ Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two
    hx.le (by linarith [Real.pi_pos]) hy
  have hd : 0 < 1 - tan y^2 := by nlinarith
  have he : π / (M:ℝ) = 2*y := by unfold y ang; ring
  rw [he, Real.tan_two_mul (x := y), le_div_iff₀ hd]
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (sq_nonneg _))

lemma odd_center (hm : 2 ≤ M) (v : Fin N → ℝ) {s : ℝ} (hs : 0 < s)
    (h : energy (co M (twist M v)) ≤ (s * tan (ang M))^2) :
    energy (si M (v - twist M (twist M v))) ≤ ((1 - tan (ang M)^2) * s)^2 := by
  let q := si M (v - twist M (twist M v))
  have hz : (∑ j, q j)/(M:ℝ) = 0 := tr_zero M _
  have hw := wirtinger hm q (co M (twist M v)) (tr_si v)
  simp only [hz, sub_zero, tr_half] at hw
  apply tr_scale hm hs
  apply le_trans _ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 4))
  unfold energy av
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hw (by positivity)

lemma even_center (hm : 4 ≤ M) (he : Even M) (v : Fin N → ℝ) {s : ℝ} (hs : 0 < s)
    (h : energy (si M (twist M v)) ≤ (s * tan (ang M))^2) :
    let q := co M (v - twist M (twist M v))
    energy (fun i => q i - av q) ≤ ((1 - tan (ang M)^2) * s / 2)^2 := by
  intro q
  let e := energy (fun i => q i - av q)
  have hw := wirtinger_even hm he q (fun i => -si M (twist M v) i) (tr_co v) (tr_even _)
  simp only [neg_sq] at hw
  have h₁ : tan (π/M)^2 * e ≤ 4 * energy (si M (twist M v)) := by
    unfold e energy av
    rw [← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hw (by positivity)
  have h₂ : 0 ≤ tan (2 * ang M) := by
    rw [← tr_half]
    have hp : (4:ℝ) ≤ M := by exact_mod_cast hm
    exact (Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity)
      ((div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith [Real.pi_pos]))).le
  have h₃ : 4 * e ≤ ((1-tan (ang M)^2)*s)^2 := by
    apply tr_scale (by omega) hs
    rw [show tan (2*ang M)^2 * (4*e) = (2*tan (2*ang M))^2 * e by ring]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (tr_double hm) 2)
      (energy_nn _)).trans (h₁.trans (mul_le_mul_of_nonneg_left h (by norm_num)))
  rw [div_pow]
  change e ≤ _
  linarith

lemma twist_le (hm : 2 ≤ M) (v : Fin N → ℝ) :
    energy (twist M v) ≤ tan (ang M) ^ 2 * energy v := by
  unfold energy
  rw [← av_mul]
  apply av_mono
  intro i
  rw [twist, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (tr_tan hm i).le 2

/-! ## Interpolation when M is smaller than N -/

namespace Tall

/- Each residue class of the fine grid gives M points on a short circular arc,
   with the target 1 between the two middle points. We show the norm of every
   Lagrange weight at 1 is at most 1. The denominator is smallest at the two
   middle indices. In the numerator, paired chord factors are bounded by their
   centered values using sin(x+t) sin(x−t) = sin² x − sin² t. -/

private def chord (a x : ℝ) := 2 * sin (a * x)

variable {a : ℝ} {M : ℕ}

private lemma chord_mono (ha : 0 < a) (hh : a * M ≤ π / 2)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ M) : chord a x ≤ chord a y := by
  exact mul_le_mul_of_nonneg_left (Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [mul_nonneg ha.le hx, Real.pi_pos]) ((mul_le_mul_of_nonneg_left hy ha.le).trans hh)
    (mul_le_mul_of_nonneg_left hxy ha.le)) (by norm_num)

private lemma chord_nonneg (ha : 0 < a) (hh : a * M ≤ π / 2)
    {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ M) : 0 ≤ chord a x := by
  simpa [chord] using chord_mono ha hh le_rfl hx hu

private lemma chord_pos (ha : 0 < a) (hh : a * M ≤ π / 2)
    {x : ℝ} (hx : 0 < x) (hu : x ≤ M) : 0 < chord a x := by
  exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hx)
    (((mul_le_mul_of_nonneg_left hu ha.le).trans hh).trans_lt (by linarith [Real.pi_pos])))

private lemma chord_pair (a x t : ℝ) :
    chord a (x + t) * chord a (x - t) ≤ chord a x * chord a x := by
  have eq : chord a (x + t) * chord a (x - t) =
      chord a x * chord a x - (chord a t)^2 := by
    simp only [chord, mul_add, mul_sub, sin_add, sin_sub]
    linear_combination
      4 * sin (a * x) ^ 2 * Real.sin_sq_add_cos_sq (a * t) -
      4 * sin (a * t) ^ 2 * Real.sin_sq_add_cos_sq (a * x)
  rw [eq]
  exact sub_le_self _ (sq_nonneg _)

private def seqProd (a : ℝ) (n : ℕ) := ∏ i ∈ range n, chord a (i + 1 : ℝ)

private lemma seqProd_nonneg (ha : 0 < a) (hh : a * M ≤ π / 2)
    {n : ℕ} (hn : n ≤ M) : 0 ≤ seqProd a n := by
  refine prod_nonneg fun i hi => chord_nonneg ha hh (by positivity) ?_
  exact_mod_cast Nat.le_trans (mem_range.mp hi) hn

private lemma seqProd_succ (a : ℝ) (n : ℕ) :
    seqProd a (n+1) = seqProd a n * chord a (n + 1 : ℝ) :=
  prod_range_succ _ _

private lemma seqProd_center (ha : 0 < a) (hh : a * M ≤ π / 2)
    {m : ℕ} (hm : M = m + 1 + (m + 1)) {j k : ℕ} (hj : j + k + 1 = M) :
    seqProd a m * seqProd a (m+1) ≤ seqProd a j * seqProd a k := by
  have down : ∀ t : ℕ, t ≤ m →
      seqProd a m * seqProd a (m+1) ≤ seqProd a (m-t) * seqProd a (m+1+t) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      apply (ih (by omega)).trans
      rw [show m - t = (m - (t+1)) + 1 by omega, seqProd_succ,
        show m+1+t.succ = (m+1+t)+1 by omega, seqProd_succ,
        mul_right_comm, mul_assoc]
      have hu : (↑(m+1+t) : ℝ) + 1 ≤ M := by exact_mod_cast (show m+1+t+1 ≤ M by omega)
      have hl : (↑(m-(t+1)) : ℝ) + 1 ≤ (↑(m+1+t) : ℝ) + 1 := by
        exact_mod_cast (show m-(t+1)+1 ≤ m+1+t+1 by omega)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (chord_mono ha hh (by positivity) hl hu) (seqProd_nonneg ha hh (by omega)))
        (seqProd_nonneg ha hh (by omega))
  by_cases h : j ≤ m
  · convert down (m-j) (by omega) using 2 <;> congr 1 <;> omega
  · rw [mul_comm (seqProd a j)]
    convert down (m-k) (by omega) using 2 <;> congr 1 <;> omega

private lemma prod_denominator (a : ℝ) {j : ℕ} (hj : j < M) :
    (∏ i ∈ (range M).erase j, chord a |(i:ℝ)-j|) =
      seqProd a j * seqProd a (M-(j+1)) := by
  let f := fun i : ℕ => chord a |(i:ℝ)-j|
  have hsplit : (range M).erase j = range j ∪ image (fun i => j+1+i) (range (M-(j+1))) := by
    ext i
    simp only [mem_erase, mem_range, mem_union, mem_image]
    constructor
    · intro h
      by_cases h' : i < j
      · exact Or.inl h'
      · exact Or.inr ⟨i-(j+1), by omega⟩
    · rintro (h | ⟨k,hk,h⟩) <;> omega
  have dis : Disjoint (range j) (image (fun i => j+1+i) (range (M-(j+1)))) := by
    rw [disjoint_left]
    intro i hi h
    obtain ⟨k, _, hk⟩ := mem_image.mp h
    have := mem_range.mp hi
    omega
  rw [hsplit, prod_union dis, prod_image (by intro x _ y _ h; exact Nat.add_left_cancel h),
    ← prod_range_reflect f j]
  congr 1
  · apply prod_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have he : (↑(j-1-i) : ℝ) = j-1-(i:ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    dsimp [f]
    rw [he, abs_of_nonpos (by linarith [(Nat.cast_nonneg (α := ℝ) i)])]
    congr 1
    ring
  · apply prod_congr rfl
    intro i _
    push_cast
    rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i])]
    congr 1
    ring

private def offset (a : ℝ) (m : ℕ) (t : ℝ) :=
  ∏ i ∈ range (m+1), chord a ((i:ℝ)+t)

private lemma prod_offset (a : ℝ) {m : ℕ} (hm : M = m+1+(m+1))
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    (∏ i ∈ range M, chord a |(i:ℝ)-(m+t)|) = offset a m t * offset a m (1-t) := by
  rw [hm, prod_range_add, ← prod_range_reflect (fun i : ℕ => chord a |(i:ℝ)-(m+t)|) (m+1)]
  congr 1
  · apply prod_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [Nat.add_sub_cancel, Nat.cast_sub (by omega)]
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) i])]
    congr 1
    ring
  · apply prod_congr rfl
    intro i _
    push_cast
    rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) i])]
    congr 1
    ring

private lemma offset_le (ha : 0 < a) (hh : a * M ≤ π / 2)
    {m : ℕ} (hm : M = m+1+(m+1)) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    offset a m t * offset a m (1-t) ≤ chord a t * (seqProd a m * seqProd a (m+1)) := by
  have hu : (↑m : ℝ) + 1 ≤ M := by exact_mod_cast (show m+1 ≤ M by omega)
  have hb :
      (∏ i ∈ range m, chord a (↑(i+1 : ℕ)+t)) *
        (∏ i ∈ range m, chord a ((i:ℝ)+(1-t))) ≤ seqProd a m * seqProd a m := by
    unfold seqProd
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod
    · intro i hi
      have hi' : (↑i : ℝ) + 1 ≤ m := by exact_mod_cast mem_range.mp hi
      push_cast
      exact mul_nonneg (chord_nonneg ha hh (by positivity) (by linarith))
        (chord_nonneg ha hh (by linarith [Nat.cast_nonneg (α := ℝ) i]) (by linarith))
    · intro i _
      push_cast
      rw [show (i:ℝ)+(1-t) = i+1-t by ring]
      exact chord_pair _ _ _
  have hc : chord a ((m:ℝ)+(1-t)) ≤ chord a ((m:ℝ)+1) :=
    chord_mono ha hh (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith) hu
  unfold offset
  rw [prod_range_succ', prod_range_succ (fun i : ℕ => chord a ((i:ℝ)+(1-t))),
    Nat.cast_zero, zero_add, seqProd_succ]
  have hn : 0 ≤ chord a ((m:ℝ)+(1-t)) :=
    chord_nonneg ha hh (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith)
  have hp := mul_le_mul hb hc hn (mul_self_nonneg _)
  have h0 := chord_nonneg ha hh ht.le (show t ≤ M by linarith [Nat.cast_nonneg (α := ℝ) m])
  convert mul_le_mul_of_nonneg_left hp h0 using 1 <;> first | rfl | ring

private lemma prod_numerator (ha : 0 < a) (hh : a * M ≤ π / 2)
    {m : ℕ} (hm : M = m+1+(m+1)) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {j : ℕ} (hj : j < M) :
    (∏ i ∈ (range M).erase j, chord a |(i:ℝ)-(m+t)|) ≤ seqProd a m * seqProd a (m+1) := by
  have hu : |(j:ℝ)-(m+t)| ≤ M := by
    have h1 : (j:ℝ) < M := by exact_mod_cast hj
    have h2 : (m:ℝ)+1 ≤ M := by exact_mod_cast (show m+1 ≤ M by omega)
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) m, Nat.cast_nonneg (α := ℝ) j]
  have hstep : ∀ u : ℝ, 0 < u → u < 1 → u ≤ |(j:ℝ)-(m+t)| →
      offset a m u * offset a m (1-u) = offset a m t * offset a m (1-t) →
      (∏ i ∈ (range M).erase j, chord a |(i:ℝ)-(m+t)|) ≤ seqProd a m * seqProd a (m+1) := by
    intro u hu0 hu1 hle he
    have hp := chord_pos ha hh (hu0.trans_le hle) hu
    rw [← mul_le_mul_iff_right₀ hp, mul_prod_erase _ (fun i : ℕ => chord a |(i:ℝ)-(m+t)|) (mem_range.mpr hj),
      prod_offset _ hm ht ht', ← he]
    apply (offset_le ha hh hm hu0 hu1).trans
    exact mul_le_mul_of_nonneg_right (chord_mono ha hh hu0.le hle hu)
      (mul_nonneg (seqProd_nonneg ha hh (by omega)) (seqProd_nonneg ha hh (by omega)))
  by_cases hj' : j ≤ m
  · have hj'' : (j:ℝ) ≤ m := by exact_mod_cast hj'
    exact hstep t ht ht' (by rw [abs_of_nonpos (by linarith)]; linarith) rfl
  · have hj'' : (m:ℝ)+1 ≤ j := by exact_mod_cast (show m+1 ≤ j by omega)
    exact hstep (1-t) (by linarith) (by linarith)
      (by rw [abs_of_nonneg (by linarith)]; linarith) (by rw [sub_sub_cancel, mul_comm])

private def wave (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

private lemma wave_norm (x : ℝ) : ‖wave x‖ = 1 := by
  simp [wave, Complex.norm_exp]

private lemma wave_dist (ha : 0 < a) (hh : a * M ≤ π / 2)
    (x y : ℝ) (h : |x-y| ≤ M) :
    ‖wave (2*a*x) - wave (2*a*y)‖ = chord a |x-y| := by
  have hsub : wave (2*a*x) - wave (2*a*y) = (wave (2*a*(x-y)) - 1) * wave (2*a*y) := by
    rw [sub_mul, one_mul]
    congr 1
    unfold wave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsub, norm_mul, wave_norm, mul_one]
  rw [wave, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2*a*(x-y)/2 = a*(x-y) by ring]
  have he := chord_nonneg ha hh (abs_nonneg (x-y)) h
  unfold chord at he ⊢
  rcases le_total 0 (x-y) with h' | h'
  · rw [abs_of_nonneg h'] at he ⊢
    exact abs_of_nonneg he
  · rw [abs_of_nonpos h', mul_neg, sin_neg, mul_neg] at he ⊢
    exact abs_of_nonpos (by linarith)

private def freq (a u : ℝ) (i : ℕ) := wave (2*a*((i:ℝ)-u))

private lemma freq_dist (ha : 0 < a) (hh : a * M ≤ π / 2) (u : ℝ)
    {i j : ℕ} (hi : i < M) (hj : j < M) :
    ‖freq a u i - freq a u j‖ = chord a |(j:ℝ)-i| := by
  have hi' : (i:ℝ) < M := by exact_mod_cast hi
  have hj' : (j:ℝ) < M := by exact_mod_cast hj
  have hdist : |(j:ℝ)-u-((i:ℝ)-u)| ≤ M := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  rw [norm_sub_rev, freq, freq, wave_dist ha hh _ _ hdist, sub_sub_sub_cancel_right]

private lemma freq_inj (ha : 0 < a) (hh : a * M ≤ π / 2) (u : ℝ) :
    Set.InjOn (freq a u) (↑(range M)) := by
  intro i hi j hj he
  by_contra hn
  have hi' : (i:ℝ) < M := by exact_mod_cast mem_range.mp hi
  have hj' : (j:ℝ) < M := by exact_mod_cast mem_range.mp hj
  have hdist : |(j:ℝ)-i| ≤ M := by
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  have hp := chord_pos ha hh (abs_pos.mpr (sub_ne_zero.mpr
    (show (j:ℝ) ≠ i by exact_mod_cast Ne.symm hn))) hdist
  rw [← freq_dist ha hh u (mem_range.mp hi) (mem_range.mp hj), he, sub_self, norm_zero] at hp
  exact lt_irrefl _ hp

open Polynomial

private lemma basis_bound (ha : 0 < a) (hh : a * M ≤ π / 2)
    {m : ℕ} (hm : M = m+1+(m+1)) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {j : ℕ} (hj : j < M) :
    ‖(Lagrange.basis (range M) (freq a (m+t)) j).eval (1:ℂ)‖ ≤ 1 := by
  have h1 : (m:ℝ)+1 ≤ M := by exact_mod_cast (show m+1 ≤ M by omega)
  have hnum : ∀ i ∈ (range M).erase j,
      ‖1 - freq a (m+t) i‖ = chord a |(i:ℝ)-(m+t)| := by
    intro i hi
    have h2 : (i:ℝ) < M := by exact_mod_cast mem_range.mp (mem_erase.mp hi).2
    have hdist : |(i:ℝ)-(m+t)-0| ≤ M := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) m]
    rw [norm_sub_rev]
    simpa only [mul_zero, sub_zero, show wave 0 = 1 by simp [wave], freq]
      using wave_dist ha hh ((i:ℝ)-(m+t)) 0 hdist
  have hden : ∀ i ∈ (range M).erase j,
      ‖freq a (m+t) j - freq a (m+t) i‖ = chord a |(i:ℝ)-j| := by
    intro i hi
    exact freq_dist ha hh (m+t) hj (mem_range.mp (mem_erase.mp hi).2)
  have hd : 0 < ∏ i ∈ (range M).erase j, ‖freq a (m+t) j - freq a (m+t) i‖ := by
    refine prod_pos fun i hi => norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
    exact fun h => (mem_erase.mp hi).1 ((freq_inj ha hh (m+t) (mem_range.mpr hj)
      (mem_erase.mp hi).2 h).symm)
  simp only [Lagrange.basis, Lagrange.basisDivisor, eval_prod, eval_mul, eval_C, eval_sub,
    eval_X, norm_prod, norm_mul, norm_inv, prod_mul_distrib, prod_inv_distrib]
  rw [inv_mul_le_iff₀ hd, mul_one, prod_congr rfl hnum, prod_congr rfl hden,
    prod_denominator a hj]
  exact (prod_numerator ha hh hm ht ht' hj).trans (seqProd_center ha hh hm (by omega))

private lemma bound_eval (ha : 0 < a) (hh : a * M ≤ π / 2)
    {m : ℕ} (hm : M = m+1+(m+1)) {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {P : ℂ[X]} (hP : P.degree < M) :
    ‖P.eval (1:ℂ)‖ ^ 2 ≤ M * ∑ i ∈ range M, ‖P.eval (freq a (m+t) i)‖ ^ 2 := by
  have he := Lagrange.eq_interpolate (freq_inj ha hh (m+t))
    (show P.degree < (range M).card by rwa [card_range])
  have hn : ‖P.eval (1:ℂ)‖ ≤ ∑ i ∈ range M, ‖P.eval (freq a (m+t) i)‖ := by
    conv => lhs; rw [he, Lagrange.interpolate_apply, eval_finsetSum]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro i hi
    rw [eval_mul, eval_C, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (basis_bound ha hh hm ht ht' (mem_range.mp hi))
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (by simpa only [card_range] using
      (sq_sum_le_card_mul_sum_sq (s := range M) (f := fun i => ‖P.eval (freq a (m+t) i)‖)))

/- The polynomial symmetrizes each pair of opposite frequencies. At a grid
   argument its value is the cosine transform times a unit complex scalar. -/
private def poly (d : Fin M → ℝ) : ℂ[X] :=
  ∑ i, C ((d i : ℂ) / M / 2) * (X ^ i.val + X ^ i.rev.val)

private lemma poly_deg (d : Fin M → ℝ) : (poly d).degree < M := by
  apply lt_of_le_of_lt (degree_sum_le _ _)
  rw [Nat.cast_withBot, Finset.sup_lt_iff (WithBot.bot_lt_coe M)]
  intro i _
  apply lt_of_le_of_lt (degree_mul_le _ _)
  apply lt_of_le_of_lt (add_le_add degree_C_le (degree_add_le _ _))
  rw [zero_add, degree_X_pow, degree_X_pow, max_lt_iff]
  exact ⟨WithBot.coe_lt_coe.mpr i.isLt, WithBot.coe_lt_coe.mpr i.rev.isLt⟩

private lemma wave_trig (i : Fin M) (y : ℝ) :
    wave (2*y) ^ i.val + wave (2*y) ^ i.rev.val =
      2 * wave ((M-1)*y) * ↑(cos ((2 * (i.val:ℝ) + 1 - M) * y)) := by
  have hi : (i.rev.val : ℂ) = M - ((i.val : ℂ)+1) := by
    rw [Fin.val_rev, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  rw [Complex.ofReal_cos, Complex.cos]
  unfold wave
  push_cast
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, hi]
  ring_nf
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 2 <;> ring

private lemma poly_eval (d : Fin M → ℝ) (y : ℝ) :
    (poly d).eval (wave (2*y)) = wave (((M:ℝ)-1)*y) *
      ↑(av fun i : Fin M => cos ((2 * (i.val:ℝ) + 1 - M) * y) * d i) := by
  rw [poly, eval_finsetSum, av, Complex.ofReal_div, Complex.ofReal_sum, sum_div, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, eval_add, eval_pow, eval_pow, eval_X, wave_trig, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  ring

private lemma poly_one (d : Fin M → ℝ) : (poly d).eval (1:ℂ) = ↑(av d) := by
  simpa [wave] using poly_eval d 0

private lemma grid_poly {K m : ℕ} (hM : 4 ≤ M) (hm : M = m+1+(m+1))
    (hK : 0 < K) (d : Fin M → ℝ) (u : Fin K) (i : Fin M) :
    ‖(poly d).eval (freq (π / (M * M : ℝ)) (m + (1 - (u.val + 1/2 : ℝ) / K)) i.val)‖ ^ 2 =
      (co (M*K) d (finProdFinEquiv (i,u)))^2 := by
  let j := finProdFinEquiv (i,u)
  have h1 : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have h2 : (0:ℝ) < K := by exact_mod_cast hK
  have hm' : (M:ℝ) = m + 1 + (m+1 : ℝ) := by exact_mod_cast hm
  have hv : j.val = u.val + K*i.val := rfl
  have hfreq : freq (π / (M * M : ℝ)) (m + (1 - (u.val + 1/2 : ℝ) / K)) i.val =
      wave (2 * (π / 2 * node j / M)) := by
    unfold freq node
    rw [hv]
    push_cast
    congr 1
    field_simp
    linear_combination K * hm'
  have he : (av fun l : Fin M =>
      cos ((2 * (l.val:ℝ) + 1 - M) * (π / 2 * node j / M)) * d l) = co (M*K) d j := by
    unfold co
    congr 1
    ext l
    unfold phase
    unfold node
    congr 2
    ring
  rw [hfreq, poly_eval, he, norm_mul, wave_norm, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private lemma bound_grid {K m : ℕ} (hM : 4 ≤ M) (hm : M = m+1+(m+1))
    (hK : 0 < K) (d : Fin M → ℝ) (u : Fin K) :
    (av d)^2 ≤ M * ∑ i : Fin M, (co (M*K) d (finProdFinEquiv (i,u)))^2 := by
  have h1 : (4:ℝ) ≤ M := by exact_mod_cast hM
  have h2 : (0:ℝ) < K := by exact_mod_cast hK
  have h3 : (u.val:ℝ) + 1 ≤ K := by exact_mod_cast u.isLt
  have ha : 0 < π / (M * M : ℝ) := by
    have : (0:ℝ) < M := by linarith
    positivity
  have hh : π / (M * M : ℝ) * M ≤ π / 2 := by
    have : (0:ℝ) < M := by linarith
    field_simp
    nlinarith [Real.pi_pos]
  have ht : (0:ℝ) < 1 - (u.val + 1/2 : ℝ) / K := by
    rw [sub_pos, div_lt_iff₀ h2]
    linarith
  have ht' : (1 - (u.val + 1/2 : ℝ) / K) < 1 := sub_lt_self _ (by positivity)
  have hb := bound_eval ha hh hm ht ht' (poly_deg d)
  rw [poly_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Fin.sum_univ_eq_sum_range] at hb
  simpa only [grid_poly hM hm hK] using hb

/- Sum the inequalities over all residue classes. This gives the stronger
   constant M² before relaxation to the common estimate. -/
private lemma leverage {K : ℕ} (hM : 4 ≤ M) (he : Even M) (hK : 0 < K)
    (d : Fin M → ℝ) : (av d)^2 ≤ (M : ℝ)^2 * energy (co (M*K) d) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, M = m+1+(m+1) := by
    obtain ⟨x,hx⟩ := he
    exact ⟨x-1, by omega⟩
  have hp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hq : (0:ℝ) < K := by exact_mod_cast hK
  have hb := sum_le_sum (s := univ) (fun u _ => bound_grid hM hm hK d u)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, sum_comm,
    ← Fintype.sum_prod_type (fun p : Fin M × Fin K => (co (M*K) d (finProdFinEquiv p))^2),
    Fintype.sum_equiv finProdFinEquiv _ (fun i => (co (M*K) d i)^2) (fun _ => rfl)] at hb
  unfold energy av
  rw [Nat.cast_mul]
  apply (le_div_iff₀ hq).mpr (by simpa [av, mul_comm] using hb) |>.trans_eq
  field_simp

end Tall

theorem leverage_tall {N M : ℕ} (hm : 4 ≤ M) (he : Even M)
    (hlt : M < N) (hd : 2*M ∣ N) (d : Fin M → ℝ) :
    (av d)^2 ≤ (3/2 * (M : ℝ))^2 * energy (co N d) := by
  obtain ⟨K, rfl⟩ : M ∣ N := dvd_trans (dvd_mul_left M 2) hd
  have hK : 0 < K := by
    by_contra! h
    rw [show K = 0 by omega, mul_zero] at hlt
    omega
  apply (Tall.leverage hm he hK d).trans
  have hu : 0 ≤ energy (co (M*K) d) := by
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  apply mul_le_mul_of_nonneg_right _ hu
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) M]) 2

/-! ## A bound on the transform range when M is at least N -/

/- For a grid angle t, put z = sin² t. The sampled odd cosine series
d = co M v is cos t times a polynomial in z of degree < n = N/2.
We estimate av d by expanding 1/cos t in powers of z. To bound
the series, repeatedly multiply d by a factor z-r. Each step uses
one real root when the signs are mixed, or the upper endpoint r = δ
when d ≥ 0. After at most n steps all entries are nonpositive.
The odd cosine moments of d control the terms created by this
recursion, because multiplication by z-r has coefficient norm
at most one for 0 ≤ r ≤ 1/2. -/
namespace Wide

def c : ℕ → ℝ
  | 0 => 1
  | n+1 => (2*(n:ℝ)+1)/(2*(n+1)) * c n

lemma cp (n : ℕ) : 0 < c n := by
  induction n with
  | zero => norm_num [c]
  | succ n ih => rw [c]; positivity

lemma rec_c (n : ℕ) : 2*((n+1:ℕ):ℝ) * c (n+1) = (2*n+1) * c n := by
  rw [c, Nat.cast_add, Nat.cast_one]
  field_simp

lemma ca : Antitone c := by
  apply antitone_nat_of_succ_le
  intro n
  rw [c]
  exact mul_le_of_le_one_left (cp n).le (by rw [div_le_one (by positivity)]; linarith)

lemma csq (n : ℕ) : (2*(n:ℝ) + 1) * (c n)^2 ≤ 1 := by
  induction n with
  | zero => norm_num [c]
  | succ n ih =>
    calc
      _ ≤ (2*(n:ℝ)+1) * (c n)^2 := by
        rw [c, Nat.cast_add, Nat.cast_one]
        field_simp
        nlinarith [sq_nonneg (c n)]
      _ ≤ _ := ih

/-- The central binomial coefficients divided by powers of four
have constant self-convolution. This identifies the power series. -/
lemma conv (m : ℕ) : (∑ i ∈ range (m+1), c i * c (m-i)) = 1 := by
  induction m with
  | zero => norm_num [c]
  | succ m ih =>
    let H (k : ℕ) := ∑ i ∈ range (k+1), (2*(i:ℝ)) * c i * c (k-i)
    have hh (k : ℕ) : H k = k * (∑ i ∈ range (k+1), c i * c (k-i)) := by
      have hsymm : H k = ∑ i ∈ range (k+1), 2*((k-i:ℕ):ℝ) * c (k-i) * c i := by
        unfold H
        conv_lhs => rw [← sum_range_reflect]
        apply sum_congr rfl
        intro i hi
        rw [Nat.add_sub_cancel, Nat.sub_sub_self (by simpa using hi : i ≤ k)]
      have hp : H k + H k = k * (∑ i ∈ range (k+1), c i * c (k-i)) +
          k * (∑ i ∈ range (k+1), c i * c (k-i)) := by
        nth_rw 2 [hsymm]
        unfold H
        simp only [mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro i hi
        rw [Nat.cast_sub (by simpa using hi : i ≤ k)]
        ring
      linarith
    have ht : H (m+1) = H m + ∑ i ∈ range (m+1), c i * c (m-i) := by
      unfold H
      rw [sum_range_succ', ← sum_add_distrib]
      simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
      apply sum_congr rfl
      intro i _
      rw [Nat.succ_sub_succ_eq_sub, rec_c]
      ring
    rw [hh, hh, ih] at ht
    push_cast at ht
    apply mul_left_cancel₀ (by positivity : (m:ℝ) + 1 ≠ 0)
    linarith

/-- Majorant for the contribution of up to n further interpolating terms at stage i. -/
def B (δ : ℝ) (i n : ℕ) :=
  (2 * ((i+n:ℕ):ℝ) * c (i+n) - 2*i*c i) / (1-δ)^n

lemma stepB {δ : ℝ} (h₀ : 0 ≤ δ) (hδ : δ < 1) (i n : ℕ) :
    c i + B δ (i+1) n + δ * B δ i (n+1) ≤ B δ i (n+1) := by
  have h : (1-δ)*B δ i (n+1) = B δ (i+1) n + c i/(1-δ)^n := by
    unfold B
    rw [show i + 1 + n = i + (n+1) by omega, rec_c, pow_succ]
    have hp : 0 < 1-δ := by linarith
    field_simp
    ring
  have h1 : c i ≤ c i/(1-δ)^n := by
    rw [le_div_iff₀ (pow_pos (by linarith : 0 < 1-δ) _)]
    exact mul_le_of_le_one_right (cp i).le (pow_le_one₀ (by linarith) (by linarith))
  linarith

lemma posB {δ : ℝ} (h₀ : 0 ≤ δ) (hδ : δ < 1) (i n : ℕ) : 0 ≤ B δ i n := by
  induction n generalizing i with
  | zero => simp [B]
  | succ n ih =>
    have h := stepB h₀ hδ i n
    by_contra! hc
    have : 0 < (δ - 1) * B δ i (n+1) :=
      mul_pos_of_neg_of_neg (by linarith) hc
    linarith [cp i, ih (i+1)]

lemma cosHasSum (x : ℝ) (hx : 0 < cos x) (hz : sin x ^ 2 < 1) :
    HasSum (fun j : ℕ => c j * (sin x ^ 2)^j) ((cos x)⁻¹) := by
  let z := sin x ^ 2
  have hz₀ : 0 ≤ z := sq_nonneg _
  have hs : Summable (fun j => c j * z ^ j) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (cp j).le (pow_nonneg hz₀ j))
      (fun j => ?_) (summable_geometric_of_lt_one hz₀ hz)
    exact mul_le_of_le_one_left (pow_nonneg hz₀ _) (by simpa [c] using ca (Nat.zero_le j))
  have hs' : Summable (fun j => ‖c j * z ^ j‖) := by
    apply hs.congr
    intro j
    rw [Real.norm_of_nonneg (mul_nonneg (cp j).le (pow_nonneg hz₀ j))]
  have hsq : (∑' j, c j * z ^ j)^2 = ((cos x)⁻¹)^2 := by
    rw [sq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hs' hs', inv_pow]
    have hz1 : cos x ^ 2 = 1 - z := by unfold z; linarith [sin_sq_add_cos_sq x]
    rw [hz1, ← tsum_geometric_of_lt_one hz₀ hz]
    apply tsum_congr
    intro m
    calc
      _ = (∑ i ∈ range (m+1), c i * c (m-i)) * z^m := by
        rw [sum_mul]
        apply sum_congr rfl
        intro i hi
        have hp : z ^ i * z ^ (m-i) = z ^ m := by
          rw [← pow_add, Nat.add_sub_of_le (by simpa using hi : i ≤ m)]
        rw [← hp]
        ring
      _ = _ := by rw [conv, one_mul]
  have hnn : 0 ≤ ∑' j, c j * z ^ j :=
    tsum_nonneg (fun j => mul_nonneg (cp j).le (pow_nonneg hz₀ j))
  have heq := (sq_eq_sq₀ hnn (inv_nonneg.mpr hx.le)).mp hsq
  exact heq ▸ hs.hasSum

open Polynomial

/-- A polynomial of degree < n witnesses the signs at all nonzero entries.
The all-nonpositive case ends the recurrence even for n = 0. -/
def Good {M : ℕ} (t d : Fin M → ℝ) (n : ℕ) : Prop :=
  (∀ j, d j ≤ 0) ∨ ∃ P : ℝ[X], P.natDegree < n ∧
    ∀ j, d j ≠ 0 → 0 < d j * P.eval (sin (t j)^2)

def cut {M : ℕ} (t d : Fin M → ℝ) (r : ℝ) : Fin M → ℝ :=
  fun j => d j * (sin (t j)^2 - r)

lemma cutGood {M n : ℕ} {δ : ℝ} {t d : Fin M → ℝ} (hδ : 0 ≤ δ)
    (hz : ∀ j, sin (t j)^2 ≤ δ) (h : Good t d (n+1)) (hd : ¬∀ j, d j ≤ 0) :
    ∃ r ∈ Set.Icc 0 δ, Good t (cut t d r) n := by
  by_cases hd₀ : ∀ j, 0 ≤ d j
  · exact ⟨δ, ⟨hδ, le_rfl⟩, Or.inl (fun j => mul_nonpos_of_nonneg_of_nonpos (hd₀ j) (sub_nonpos.mpr (hz j)))⟩
  obtain ⟨P, hP, hp⟩ := h.resolve_left hd
  push Not at hd hd₀
  obtain ⟨i, hi⟩ := hd₀
  obtain ⟨j, hj⟩ := hd
  have hi' : P.eval (sin (t i)^2) < 0 := neg_of_mul_pos_right (hp _ hi.ne) hi.le
  have hj' : 0 < P.eval (sin (t j)^2) := pos_of_mul_pos_right (hp _ hj.ne') hj.le
  obtain ⟨r, hr, hr'⟩ : (0:ℝ) ∈ (fun y => P.eval y) '' Set.Icc 0 δ := by
    rcases le_total (sin (t i)^2) (sin (t j)^2) with h | h
    · exact Set.image_mono (Set.Icc_subset_Icc (sq_nonneg _) (hz j))
        (intermediate_value_Icc h P.continuous.continuousOn ⟨hi'.le, hj'.le⟩)
    · exact Set.image_mono (Set.Icc_subset_Icc (sq_nonneg _) (hz i))
        (intermediate_value_Icc' h P.continuous.continuousOn ⟨hi'.le, hj'.le⟩)
  obtain ⟨Q, hQ⟩ := (dvd_iff_isRoot (p := P) (a := r)).mpr hr'
  have hQ0 : Q ≠ 0 := by
    intro he
    simp [hQ, he] at hj'
  refine ⟨r, hr, Or.inr ⟨Q, ?_, ?_⟩⟩
  · rw [hQ, natDegree_mul (X_sub_C_ne_zero r) hQ0, natDegree_X_sub_C] at hP
    omega
  · intro k hk
    have hk' : d k ≠ 0 := fun he => hk (by simp [cut, he])
    simpa [cut, hQ, mul_assoc] using hp k hk'

def wave (i : ℕ) (x : ℝ) := cos ((2*(i:ℝ)+1)*x)

lemma wave0 (x : ℝ) : wave 0 x = cos x := by simp [wave]

lemma waveNext (k : ℕ) (x : ℝ) :
    wave (k+1) x = (2-4*sin x^2) * wave k x - wave (k-1) x := by
  unfold wave
  have h : cos ((2*((k-1:ℕ):ℝ)+1)*x) = cos ((2*(k:ℝ)+1)*x - 2*x) := by
    cases k with
    | zero => norm_num; rw [show x - 2*x = -x by ring, cos_neg]
    | succ k =>
      congr 1
      simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
      ring
  rw [h]
  rw [show (2*((k+1:ℕ):ℝ)+1)*x = (2*(k:ℝ)+1)*x + 2*x by push_cast; ring]
  rw [cos_add, cos_sub, cos_two_mul', show cos x ^ 2 = 1 - sin x^2 by linarith [sin_sq_add_cos_sq x]]
  ring

lemma wavePoly (k : ℕ) : ∃ P : ℝ[X], P.natDegree ≤ k ∧
    ∀ x : ℝ, wave k x = cos x * P.eval (sin x^2) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => exact ⟨1, by simp, by simp [wave0]⟩
    | succ k =>
      obtain ⟨P, hp, hp'⟩ := ih k (by omega)
      obtain ⟨Q, hq, hq'⟩ := ih (k-1) (by omega)
      refine ⟨(C 2 - C 4 * X) * P - Q, ?_, ?_⟩
      · have h0 : (C (2:ℝ) - C 4 * X).natDegree ≤ 1 := by
          apply (natDegree_sub_le _ _).trans
          exact max_le (by simp) ((natDegree_mul_le).trans (by simp))
        exact (natDegree_sub_le _ _).trans (max_le
          ((natDegree_mul_le).trans (by omega)) (by omega))
      · intro x
        rw [waveNext, hp', hq']
        simp only [eval_sub, eval_C, eval_mul, eval_X]
        ring

def moment {M : ℕ} (t d : Fin M → ℝ) (k : ℕ) := av fun j => wave k (t j) * d j
def Small {M : ℕ} (t d : Fin M → ℝ) (n : ℕ) (R : ℝ) : Prop :=
  ∀ k < n, |moment t d k| ≤ R

lemma cutMoment {M : ℕ} (t d : Fin M → ℝ) (k : ℕ) (r : ℝ) :
    moment t (cut t d r) k =
      (1/2-r)*moment t d k - 1/4*moment t d (k+1) - 1/4*moment t d (k-1) := by
  unfold moment av cut
  simp only [← mul_div_assoc, ← sub_div, mul_sum, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [waveNext]
  ring

lemma cutSmall {M n : ℕ} {t d : Fin M → ℝ} {R r : ℝ} (h : Small t d (n+1) R)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) : Small t (cut t d r) n R := by
  intro k hk
  rw [cutMoment]
  have ha := abs_le.mp (h k (by omega))
  have hb := abs_le.mp (h (k+1) (by omega))
  have hc := abs_le.mp (h (k-1) (by omega))
  have hx : 0 ≤ R := (abs_nonneg _).trans (h k (by omega))
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left ha.1 (sub_nonneg.mpr hr')]
  · nlinarith [mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr hr')]

def coeff {M : ℕ} (t d : Fin M → ℝ) (k : ℕ) : ℝ :=
  av fun j => cos (t j) * d j * (sin (t j)^2)^k

def partialSum {M : ℕ} (t d : Fin M → ℝ) (s K : ℕ) : ℝ :=
  ∑ k ∈ range K, c (s+k) * coeff t d k

lemma coeffNext {M : ℕ} (t d : Fin M → ℝ) (r : ℝ) (k : ℕ) :
    coeff t d (k+1) = coeff t (cut t d r) k + r*coeff t d k := by
  unfold coeff av cut
  rw [← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

lemma partialNext {M : ℕ} (t d : Fin M → ℝ) (r : ℝ) (s K : ℕ) :
    partialSum t d s (K+1) = partialSum t (cut t d r) (s+1) K +
      r*partialSum t d (s+1) K + c s * moment t d 0 := by
  unfold partialSum
  rw [sum_range_succ', mul_sum, ← sum_add_distrib]
  congr 1
  · apply sum_congr rfl
    intro k _
    rw [coeffNext t d r k, show s + (k+1) = s+1+k by omega]
    ring
  · simp [coeff, moment, wave0]

/-- Uniform bound for truncated sums. The shifted coefficient c (s+k)
permits an induction on truncation alone. The auxiliary index i counts
the number of factors z-r, and never exceeds s. -/
lemma partialBound {M : ℕ} {t : Fin M → ℝ} {δ R : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hR : 0 ≤ R)
    (hz : ∀ j, sin (t j)^2 ≤ δ) (hc : ∀ j, 0 < cos (t j))
    (K n i s : ℕ) (d : Fin M → ℝ) (hs : i ≤ s) (hg : Good t d n) (h : Small t d n R) :
    partialSum t d s K ≤ B δ i n * R := by
  have h₁ : δ < 1 := by linarith
  induction K generalizing n i s d with
  | zero =>
    simpa [partialSum] using mul_nonneg (posB hδ h₁ i n) hR
  | succ K ih =>
    by_cases hd : ∀ j, d j ≤ 0
    · apply le_trans _ (mul_nonneg (posB hδ h₁ i n) hR)
      unfold partialSum
      apply sum_nonpos
      intro k _
      apply mul_nonpos_of_nonneg_of_nonpos (cp _).le
      unfold coeff av
      apply div_nonpos_of_nonpos_of_nonneg _ (Nat.cast_nonneg _)
      apply sum_nonpos
      intro j _
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hc j).le (hd j)) (by positivity)
    cases n with
    | zero =>
      obtain ⟨_, hp, _⟩ := hg.resolve_left hd
      omega
    | succ n =>
      obtain ⟨r, ⟨hr,hr'⟩, hg'⟩ := cutGood hδ hz hg hd
      have hCut := cutSmall h hr (hr'.trans hδ')
      rw [partialNext t d r]
      calc
        _ ≤ B δ (i+1) n * R + δ * (B δ i (n+1) * R) + c i * R := by
          apply add_le_add
          · apply add_le_add (ih n (i+1) (s+1) _ (by omega) hg' hCut)
            exact (mul_le_mul_of_nonneg_left (ih (n+1) i (s+1) _ (by omega) hg h) hr).trans
              (mul_le_mul_of_nonneg_right hr' (mul_nonneg (posB hδ h₁ _ _) hR))
          · exact (mul_le_mul_of_nonneg_left ((abs_le.mp (h 0 (by omega))).2) (cp s).le).trans
              (mul_le_mul_of_nonneg_right (ca hs) hR)
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right (stepB hδ h₁ i n) hR]

lemma coeffHasSum {M : ℕ} {t : Fin M → ℝ} (d : Fin M → ℝ)
    (hc : ∀ j, 0 < cos (t j)) (hz : ∀ j, sin (t j)^2 < 1) :
    HasSum (fun k => c k * coeff t d k) (av d) := by
  have h (j : Fin M) (_ : j ∈ (univ : Finset (Fin M))) :
      HasSum (fun k => c k * (cos (t j) * d j * (sin (t j)^2)^k)) (d j) := by
    have hj := (cosHasSum (t j) (hc j) (hz j)).mul_left (cos (t j) * d j)
    rw [show cos (t j) * d j * (cos (t j))⁻¹ = d j by
      have hp := hc j
      field_simp] at hj
    apply hj.congr_fun
    intro k
    ring
  simpa only [coeff, av, ← mul_div_assoc, mul_sum] using (hasSum_sum h).div_const (M:ℝ)

lemma avBound {M n : ℕ} {t d : Fin M → ℝ} {δ R : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hR : 0 ≤ R)
    (hz : ∀ j, sin (t j)^2 ≤ δ) (hc : ∀ j, 0 < cos (t j))
    (hg : Good t d n) (h : Small t d n R) :
    av d ≤ B δ 0 n * R := by
  have lim := (coeffHasSum d hc (fun j => lt_of_le_of_lt (hz j) (by linarith : δ < 1))).tendsto_sum_nat
  apply le_of_tendsto lim
  apply Filter.Eventually.of_forall
  intro K
  simpa [partialSum] using partialBound hδ hδ' hR hz hc K n 0 0 d le_rfl hg h

lemma absAvBound {M n : ℕ} {t d : Fin M → ℝ} {δ R : ℝ}
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (hR : 0 ≤ R)
    (hz : ∀ j, sin (t j)^2 ≤ δ) (hc : ∀ j, 0 < cos (t j))
    (P : ℝ[X]) (hP : P.natDegree < n)
    (hd : ∀ j, d j = cos (t j) * P.eval (sin (t j)^2)) (h : Small t d n R) :
    |av d| ≤ B δ 0 n * R := by
  have h₁ (j : Fin M) (h' : d j ≠ 0) : 0 < d j * P.eval (sin (t j)^2) := by
    rw [hd j] at h' ⊢
    rw [mul_assoc, ← sq]
    exact mul_pos (hc j) (sq_pos_of_ne_zero (right_ne_zero_of_mul h'))
  apply abs_le.mpr
  refine ⟨?_, avBound hδ hδ' hR hz hc (Or.inr ⟨P, hP, h₁⟩) h⟩
  have h₂ : Good t (-d) n := by
    refine Or.inr ⟨-P, by simpa, ?_⟩
    intro j hj
    simpa using h₁ j (by simpa using hj)
  have h₃ : Small t (-d) n R := by
    intro k hk
    simpa [moment, av, sum_neg_distrib, neg_div] using h k hk
  have h₄ := avBound hδ hδ' hR hz hc h₂ h₃
  rw [show av (-d) = -av d by simp [av, sum_neg_distrib, neg_div]] at h₄
  linarith

def angle (N : ℕ) {M : ℕ} (j : Fin M) : ℝ := π / (2 * N) * node j

lemma wavePhase {N M n : ℕ} (hN : N = n+n) (k : ℕ) (hk : k < n) (j : Fin M) :
    wave k (angle N j) = cos (phase (⟨n+k, by omega⟩ : Fin N) j) := by
  have hr : (N : ℝ) = n+n := by exact_mod_cast hN
  simp only [wave, phase, angle, node, Nat.cast_add]
  rw [hr]
  congr 1
  ring

lemma phaseWave {N M n : ℕ} (hN : N = n+n) (i : Fin N) :
    ∃ k : ℕ, k < n ∧ ∀ j : Fin M, cos (phase i j) = wave k (angle N j) := by
  by_cases hi : n ≤ i.val
  · refine ⟨i.val - n, by omega, fun j => ?_⟩
    rw [wavePhase hN (i.val - n) (by omega)]
    congr 2
    exact Fin.ext (by simp [Nat.add_sub_of_le hi])
  · refine ⟨n - (i.val+1), by omega, fun j => ?_⟩
    rw [wavePhase hN (n - (i.val+1)) (by omega), ← cos_neg]
    congr 1
    have hr : (N : ℝ) = n+n := by exact_mod_cast hN
    unfold phase node
    rw [hr]
    simp only [Nat.cast_add, Nat.cast_sub (by omega : i.val + 1 ≤ n), Nat.cast_one]
    ring

lemma represent {N M n : ℕ} (hN : N = n+n) (hn : 0 < n) (v : Fin N → ℝ) :
    ∃ P : ℝ[X], P.natDegree < n ∧
      ∀ j : Fin M, co M v j = cos (angle N j) * P.eval (sin (angle N j)^2) := by
  choose k hk hcos using phaseWave (M := M) hN
  choose P hp hpoly using wavePoly
  let Q (i : Fin N) := C (v i / N) * P (k i)
  refine ⟨∑ i, Q i, ?_, ?_⟩
  · have hq : (∑ i, Q i).natDegree ≤ n-1 := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_le _ _).trans ((hp _).trans (Nat.le_pred_of_lt (hk i)))
    omega
  · intro j
    unfold co av
    rw [div_eq_mul_inv, sum_mul, eval_finsetSum, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [hcos i j, hpoly]
    unfold Q
    rw [eval_mul, eval_C]
    ring

lemma smallFromEnergy {N M n : ℕ} (hN : N = n+n) (hn : 0 < n) (d : Fin M → ℝ) :
    Small (angle N) d n √((N:ℝ) * energy (co N d)) := by
  intro k hk
  let i : Fin N := ⟨n+k, by omega⟩
  have eq : moment (angle N) d k = co N d i := by
    unfold moment co
    congr 1
    ext j
    rw [wavePhase hN k hk]
    have eq : phase i j = phase j i := by unfold phase; ring
    rw [eq]
  have hNp : (N:ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [eq, energy, av, mul_div_cancel₀ _ hNp]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact single_le_sum (f := fun j => (co N d j)^2) (fun j _ => sq_nonneg _) (mem_univ i)

lemma angleBound {N M n : ℕ} (hN : N = n+n) (hn : 2 ≤ n) (j : Fin M) :
    sin (angle N j)^2 ≤ 1/(3*(n:ℝ)) ∧ 0 < cos (angle N j) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt j.isLt
  have hi : (j.val : ℝ) + 1 ≤ M := by exact_mod_cast j.isLt
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hr : (N : ℝ) = n+n := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have hs : |node j| ≤ 1 := by
    unfold node
    rw [abs_div, abs_of_pos hm, div_le_iff₀ hm, abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j.val]
  have ht : |angle N j| ≤ π / (2*N) := by
    unfold angle
    rw [abs_mul, abs_of_pos (by positivity : 0 < π / (2*N))]
    exact mul_le_of_le_one_right (by positivity) hs
  constructor
  · calc
      _ = |sin (angle N j)|^2 := (sq_abs _).symm
      _ ≤ (π / (2*N))^2 := by gcongr; exact abs_sin_le_abs.trans ht
      _ ≤ _ := by
        have hpi : π^2 < 32/3 := by nlinarith [pi_lt_d2, pi_pos]
        rw [hr]
        have hnp : 0 < (n:ℝ) := by linarith
        field_simp
        nlinarith
  · apply cos_pos_of_mem_Ioo
    apply abs_lt.mp
    exact ht.trans_lt (div_lt_div_of_pos_left pi_pos (by norm_num) (by linarith))

lemma totalB {n : ℕ} (hn : 2 ≤ n) :
    B (1/(3*(n:ℝ))) 0 n ≤ 3/2 * Real.sqrt (2*n) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hδ : 1/(3*(n:ℝ)) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hd : 2/3 ≤ (1-1/(3*(n:ℝ)))^n := by
    rw [sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow (by linarith) n)
    field_simp
    linarith
  have hnum : 2*(n:ℝ)*c n ≤ Real.sqrt (2*n) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_le_mul_of_nonneg_left (csq n) hp.le, mul_nonneg hp.le (sq_nonneg (c n))]
  simp only [B, Nat.zero_add, Nat.cast_zero, mul_zero, zero_mul, sub_zero]
  rw [div_le_iff₀ (by linarith)]
  apply hnum.trans
  nlinarith [mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg (2*(n:ℝ)))]

lemma finish {N M n : ℕ} (hN : N = n+n) (hn : 2 ≤ n) (v : Fin N → ℝ) :
    (av (co M v))^2 ≤ (3/2 * (N : ℝ))^2 * energy (co N (co M v)) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hr : (N:ℝ) = 2*n := by rw [hN, Nat.cast_add, two_mul]
  have hδ : 1/(3*(n:ℝ)) ≤ 1/2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hz := angleBound (M := M) hN hn
  obtain ⟨P,hP,hd⟩ := represent (M := M) hN (by omega) v
  have ha := absAvBound (by positivity) hδ (Real.sqrt_nonneg _) (fun j => (hz j).1)
    (fun j => (hz j).2) P hP hd (smallFromEnergy hN (by omega) (co M v))
  have hb := ha.trans (mul_le_mul_of_nonneg_right (totalB hn) (Real.sqrt_nonneg _))
  have he : 0 ≤ energy (co N (co M v)) := by unfold energy av; positivity
  calc
    _ = |av (co M v)|^2 := (sq_abs _).symm
    _ ≤ (3/2 * Real.sqrt (2*n) * Real.sqrt (N * energy (co N (co M v))))^2 := by
      gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← hr]
      ring

end Wide

theorem leverage_wide {N M : ℕ} (hn : 4 ≤ N) (he : Even N) (hle : N ≤ M) (v : Fin N → ℝ) :
    (av (co M v))^2 ≤ (3/2 * (M : ℝ))^2 * energy (co N (co M v)) := by
  obtain ⟨n, hN⟩ := he
  apply (Wide.finish (M := M) hN (by omega) v).trans
  apply mul_le_mul_of_nonneg_right
  · gcongr
  · unfold energy av
    positivity

/-! ## The strict quadratic form comparison on each parity -/

lemma scalar_small {s e : ℝ} (hs : 0 < s) (hu : s ≤ 53/100) (he : 0 ≤ e)
    (hd : s^2 * e ≤ 1) (hl : 1 ≤ (1/4)^2 * e + (1/5 + 103/100*s)^2) :
    s < 1/3 := by
  by_contra! h
  by_cases h4 : s ≤ 2/5
  · have he' : e ≤ 9 := by
      have ht := mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1/3) hs.le).2 h) he
      linarith
    have hx : (1/5 + 103/100*s)^2 ≤ (1/5 + 103/100*(2/5:ℝ))^2 := by gcongr
    linarith
  · have he' : e ≤ 25/4 := by
      have ht := mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 2/5) hs.le).2 (le_of_not_ge h4)) he
      linarith
    have hx : (1/5 + 103/100*s)^2 ≤ (1/5 + 103/100*(53/100:ℝ))^2 := by gcongr
    linarith

lemma co_dom (hn : 0 < N) (hm : 0 < M) {v : Fin N → ℝ} {d g : Fin M → ℝ}
    (hv : v = co N d) (hg : g = co M v) (hv1 : energy v = 1) {s : ℝ}
    (hs : 0 < s) (hu : s ≤ 53/100) (hd : s^2 * energy d ≤ 1)
    (hg' : energy g ≤ s^2 * (1+(1/5)^2)) :
    s*|av d| ≤ 191/500 ∧ |av g| ≤ (291/500) * s := by
  have he : ip g d = 1 := by
    rw [ip_comm, hg, ip_co, ← hv, ip_self, hv1]
  have hss : |av g| ≤ 103/100*s := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith only [sq_nonneg s, av_cs hm g, hg']
  have hv' : |av v| ≤ 1/5 + 103/100 * s := by
    have hc : |av g - av v| ≤ 1/5 := by
      apply abs_le_of_sq_le_sq _ (by norm_num)
      rw [hg]
      exact (co_av hn hm v).trans (by rw [hv1, mul_one])
    rw [abs_le] at hc hss ⊢
    constructor <;> linarith
  have hs' : s < 1/3 := by
    apply scalar_small hs hu (energy_nn _) hd
    have hc := co_shift hm hn d
    rw [← hv, energy_shift hn, hv1] at hc
    nlinarith only [hc, sq_nonneg (av v - av d), sq_le_sq' (abs_le.mp hv').1 (abs_le.mp hv').2]

  have hd' : s*|av d| ≤ 191/500 := by
    have hc : |s*(av v - av d)| ≤ 1/5 := by
      apply abs_le_of_sq_le_sq _ (by norm_num)
      rw [mul_pow, hv]
      nlinarith only [mul_le_mul_of_nonneg_left (co_av hm hn d) (sq_nonneg s), hd]
    rw [abs_mul, abs_of_pos hs] at hc
    have hh := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub (av d) (av v)) hs.le
    rw [abs_sub_comm (av d)] at hh
    have hh' : s * |av v| ≤ (1/3 : ℝ) * (1/5 + 103/100*(1/3)) :=
      mul_le_mul hs'.le (by linarith) (abs_nonneg _) (by norm_num)
    linarith
  refine ⟨hd', ?_⟩
  have hc := av_cs hm (fun i => g i - s^2 * d i)
  rw [av_sub, av_mul, energy_diff, he] at hc
  have hb : |av g - s^2 * av d| ≤ 1/5 * s := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    nlinarith only [hc, hg', mul_le_mul_of_nonneg_left hd (sq_nonneg s)]
  have hh := abs_sub_abs_le_abs_sub (av g) (s^2*av d)
  rw [abs_mul, abs_of_nonneg (sq_nonneg s)] at hh
  nlinarith only [hh,hb,mul_le_mul_of_nonneg_left hd' hs.le]

lemma ip_control {u d : Fin M → ℝ} {s k : ℝ} (hk : 0 ≤ k) (hd : s^2 * energy d ≤ 1)
    (hu : energy u ≤ (k*s)^2) : ip u d ≤ k := by
  apply le_of_sq_le_sq _ hk
  refine (ip_cs u d).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right hu (energy_nn d),
    mul_le_mul_of_nonneg_left hd (sq_nonneg k)]

lemma ip_tw (M : ℕ) (v : Fin N → ℝ) :
    ip (v - twist M (twist M v)) v = energy v - energy (twist M v) := by
  rw [ip_comm, ip_sub, ip_self]
  congr 1
  exact av_ext fun i => by unfold twist; ring

lemma gap_aux {g d h : Fin M → ℝ} {s a t : ℝ} (hes : s^2 * energy d ≤ 1) (hg : ip g d = 1)
    (hat : a < t^2) (hf : energy g + energy h ≤ s^2 * (1 + a)) :
    energy h ≤ (s*t)^2 ∧ energy g ≤ s^2 * (1+t^2) := by
  have h1 := ip_cs g d
  rw [hg, one_pow] at h1
  have h2 : s^2 ≤ energy g := by
    nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg s),
      mul_le_mul_of_nonneg_left hes (energy_nn g)]
  constructor <;> nlinarith only [h2, hf, mul_le_mul_of_nonneg_left hat.le (sq_nonneg s),
    energy_nn h]

lemma odd_normal (hm : 2 ≤ M) {s : ℝ} (hs : 0 < s)
    (d : Fin M → ℝ) (v : Fin N → ℝ)
    (hv : v = si N d) (hv1 : energy v = 1) (hd : s^2 * energy d ≤ 1) :
    s^2 * (1 + energy (twist M v)) < energy (si M v) + energy (co M (twist M v)) := by
  by_contra! hf
  have hat := twist_strict hm v hv1
  have he : ip (si M v) d = 1 := by
    rw [ip_comm, ip_si, ← hv, ip_self, hv1]
  have hx := odd_center hm v hs (gap_aux hd he hat hf).1
  have ht := ang_hi hm
  have hb := ip_control (k := 1 - tan (ang M)^2) (by nlinarith [ht.1, ht.2]) hd hx
  rw [ip_comm, ip_si, ← hv, ip_tw, hv1] at hb
  linarith

lemma mean_small_grid (hn : 0 < N) (d : Fin 2 → ℝ) (v : Fin N → ℝ)
    (hv : v = co N d) (hv1 : energy v = 1) (he : ip (co 2 v) d = 1) :
    2/5 ≤ energy (co 2 v) := by
  obtain ⟨ha,hb⟩ := co_two hn d
  rw [← hv, hv1] at ha
  rw [← hv] at hb
  have hc : av (co 2 v) * av d = 1 := by
    let a := co 2 v 0
    have hg : co 2 v = fun _ => a := funext fun i => hb i 0
    rw [hg, av_const (by decide)]
    rw [hg, ip, av_mul] at he
    exact he
  have h := av_cs (by decide) (co 2 v)
  nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (av (co 2 v))),
    congrArg (fun x : ℝ => x^2) hc, h]

lemma co_remainder (hn : 0 < N) (hm : 2 ≤ M) (v : Fin N → ℝ) (hv1 : energy v = 1) :
    |av (co M (v - twist M (twist M v))) - av (co M v)| ≤ tan (ang M)^2 := by
  have hm0 : 0 < M := by omega
  have hh : co M (v - twist M (twist M v)) = co M v - co M (twist M (twist M v)) := by
    ext i
    simp only [co, Pi.sub_apply, mul_sub, av_sub]
  rw [hh]
  simp only [Pi.sub_def, av_sub, sub_right_comm, sub_self, zero_sub, abs_neg]
  apply abs_le_of_sq_le_sq _ (sq_nonneg _)
  refine (av_cs hm0 _).trans ((co_le hn hm0 _).trans ((twist_le hm _).trans ?_))
  have h := twist_le hm v
  rw [hv1, mul_one] at h
  nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (tan (ang M)))]

lemma bound_constant {s t d q g : ℝ} (ht : 0 < t) (h1 : t ≤ 1/5) (h2 : t * M ≤ 4/5)
    (h3 : |d| ≤ 3/2 * M) (h4 : |q-g| ≤ t^2)
    (h5 : s*|d| ≤ 191/500) (h6 : |g| ≤ 291/500 * s) :
    q * d ≤ (1-t^2)/2 := by
  have ha : |g| * |d| ≤ 291/500 * (191/500) := by
    nlinarith only [mul_le_mul_of_nonneg_right h6 (abs_nonneg d), h5]
  have hb : t * |d| ≤ 6/5 := by
    nlinarith only [mul_le_mul_of_nonneg_left h3 ht.le, h2]
  have hc : t^2 * |d| ≤ 6/25 := by
    nlinarith only [mul_le_mul_of_nonneg_left hb ht.le, h1]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  nlinarith only [ha, hc, mul_le_mul_of_nonneg_right
    ((abs_sub_abs_le_abs_sub q g).trans h4) (abs_nonneg d),
    (sq_le_sq₀ ht.le (by norm_num : (0:ℝ) ≤ 1/5)).2 h1]

lemma even_normal (hn : 0 < N) (hm : 2 ≤ M) (em : Even M) {s : ℝ} (hs : 0 < s)
    (hu : s ≤ 53/100) (d : Fin M → ℝ) (v : Fin N → ℝ)
    (hv : v = co N d) (hv1 : energy v = 1) (hd : s^2 * energy d ≤ 1)
    (hl : 4 ≤ M → |av d| ≤ 3/2 * M) :
    s^2 * (1 + energy (twist M v)) < energy (co M v) + energy (si M (twist M v)) := by
  by_contra! hf
  have hat := twist_strict hm v hv1
  have he : ip (co M v) d = 1 := by
    rw [ip_comm, ip_co, ← hv, ip_self, hv1]
  obtain ⟨hx,hy⟩ := gap_aux hd he hat hf
  obtain ⟨ht,ht'⟩ := ang_hi hm
  by_cases hm4 : 4 ≤ M
  case neg =>
    have hM : M = 2 := by obtain ⟨k,hk⟩ := em; omega
    subst M
    have he' := mean_small_grid hn d v hv hv1 he
    have hh : s^2 * (1+tan (ang 2)^2) ≤ (53/100:ℝ)^2 * (1+(1/2)^2) := by gcongr
    linarith
  have hm0 : 0 < M := by omega
  have ha := ang_sharp hm4
  have ht1 : tan (ang M) ≤ 1/5 := by
    nlinarith only [ha, mul_le_mul_of_nonneg_left (by exact_mod_cast hm4 : (4:ℝ) ≤ M) ht.le]
  have hco := co_dom hn hm0 hv rfl hv1 hs hu hd (hy.trans (by gcongr))
  have hb := bound_constant ht ht1 ha (hl hm4) (co_remainder hn hm v hv1) hco.1 hco.2
  have hc := even_center hm4 em v hs hx
  dsimp only at hc
  rw [show (1-tan (ang M)^2) * s / 2 = (1-tan (ang M)^2)/2*s by ring] at hc
  have hz := ip_control (k := (1-tan (ang M)^2)/2) (by nlinarith) hd hc
  have eq (q : Fin M → ℝ) : ip (fun i => q i - av q) d = ip q d - av q * av d := by
    simp only [ip, sub_mul, av_sub, av_mul]
  rw [eq, ip_comm, ip_co, ← hv, ip_tw, hv1] at hz
  linarith

lemma co_scale (M : ℕ) (c : ℝ) (x : Fin N → ℝ) : co M (c • x) = c • co M x := by
  ext i
  simp only [co, Pi.smul_apply, smul_eq_mul, ← av_mul]
  exact av_ext fun _ => by ring

lemma si_scale (M : ℕ) (c : ℝ) (x : Fin N → ℝ) : si M (c • x) = c • si M x := by
  ext i
  simp only [si, Pi.smul_apply, smul_eq_mul, ← av_mul]
  exact av_ext fun _ => by ring

lemma twist_scale (M : ℕ) (c : ℝ) (x : Fin N → ℝ) : twist M (c • x) = c • twist M x := by
  ext i
  simp only [twist, Pi.smul_apply, smul_eq_mul]
  ring

lemma energy_scale (c : ℝ) (x : Fin N → ℝ) : energy (c • x) = c^2 * energy x := by
  simp only [energy, Pi.smul_apply, smul_eq_mul, mul_pow, av_mul]

lemma normalizer {v : Fin N → ℝ} (hv : v ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ energy (c • v) = 1 := by
  have hp := energy_pos hv
  refine ⟨(√(energy v))⁻¹, by positivity, ?_⟩
  rw [energy_scale, inv_pow, sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

lemma odd_strict (hm : 2 ≤ M) {s : ℝ} (hs : 0 < s) (d : Fin M → ℝ) (v : Fin N → ℝ)
    (hv : v = si N d) (hne : v ≠ 0) (hd : s^2 * energy d ≤ energy v) :
    s^2 * (energy v + energy (twist M v)) < energy (si M v) + energy (co M (twist M v)) := by
  obtain ⟨c,hc,h⟩ := normalizer hne
  have hc' : 0 < c^2 := by positivity
  have hd' : s^2 * energy (c • d) ≤ 1 := by
    rw [← h, energy_scale, energy_scale]
    nlinarith only [mul_le_mul_of_nonneg_left hd hc'.le]
  have hl := odd_normal hm hs _ (c • v) (by rw [si_scale,hv]) h hd'
  rw [← h, twist_scale, si_scale, co_scale, energy_scale, energy_scale,
      energy_scale, energy_scale] at hl
  apply lt_of_mul_lt_mul_left _ hc'.le
  nlinarith only [hl]

lemma even_strict (hn : 4 ≤ N) (hm : 2 ≤ M) (en : Even N) (em : Even M)
    (hdv : M < N → 2*M ∣ N) {s : ℝ} (hs : 0 < s) (hu : s ≤ 53/100)
    (w v : Fin N → ℝ) (hv : v = co N (co M w)) (hne : v ≠ 0)
    (hd : s^2 * energy (co M w) ≤ energy v) :
    s^2 * (energy v + energy (twist M v)) < energy (co M v) + energy (si M (twist M v)) := by
  obtain ⟨c,hc,h⟩ := normalizer hne
  have hc' : 0 < c^2 := by positivity
  have hd' : s^2 * energy (c • co M w) ≤ 1 := by
    rw [← h, energy_scale, energy_scale]
    nlinarith only [mul_le_mul_of_nonneg_left hd hc'.le]
  have hb (hm4 : 4 ≤ M) : |av (c • co M w)| ≤ 3/2 * M := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    have h' : energy (co N (c • co M w)) = 1 := by rwa [co_scale, ← hv]
    rcases lt_or_ge M N with hlt | hle
    · simpa only [h', mul_one] using leverage_tall hm4 em hlt (hdv hlt) (c • co M w)
    · simpa only [co_scale M, h', mul_one] using leverage_wide hn en hle (c • w)
  have hl := even_normal (by omega) hm em hs hu _ (c • v) (by rw [co_scale, hv]) h hd' hb
  rw [← h, twist_scale, co_scale, si_scale, energy_scale, energy_scale,
      energy_scale, energy_scale] at hl
  apply lt_of_mul_lt_mul_left _ hc'.le
  nlinarith only [hl]

lemma zero_component {x : Fin N → ℝ} (hx : x = 0) (y z : Fin M → ℝ) (s : ℝ) :
    s^2 * (energy x + energy (twist M x)) ≤ energy y + energy z := by
  rw [hx, show twist M (0 : Fin N → ℝ) = 0 by ext; simp [twist], energy_zero,
    zero_add, mul_zero]
  exact add_nonneg (energy_nn _) (energy_nn _)

lemma refine_strict (hn : 4 ≤ N) (hm : 2 ≤ M) (en : Even N) (em : Even M)
    (hd : M < N → 2*M ∣ N) {s : ℝ} (hs : 0 < s) (hu : s ≤ 53/100)
    (w : Fin N → ℝ) (hne : kern M w ≠ 0)
    (hc : s^2 * energy (co M w) ≤ energy (co N (co M w)))
    (hi : s^2 * energy (si M w) ≤ energy (si N (si M w))) :
    s^2 * (energy (kern M w) + energy (twist M (kern M w))) <
      amp M (kern M w) + amp M (twist M (kern M w)) := by
  unfold kern at *
  rw [component_energy, component_amp, mul_add]
  by_cases hc0 : co N (co M w) = 0
  · have hi0 : si N (si M w) ≠ 0 := by simpa only [hc0,zero_add] using hne
    exact add_lt_add_of_le_of_lt (zero_component hc0 _ _ _) (odd_strict hm hs _ _ rfl hi0 hi)
  · have he := even_strict hn hm en em hd hs hu w _ rfl hc0 hc
    by_cases hi0 : si N (si M w) = 0
    · exact add_lt_add_of_lt_of_le he (zero_component hi0 _ _ _)
    · exact add_lt_add he (odd_strict hm hs _ _ rfl hi0 hi)

/-! ## Min-max and convergence -/

namespace Spectral
open Matrix

variable {A B : Matrix (Fin N) (Fin N) ℝ}

private abbrev Idx (N : ℕ) := Fin (Fintype.card (Fin N))

private def idx (N : ℕ) : Idx N ≃ Fin N :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

private def vec (h : A.IsHermitian) (i : Idx N) : Fin N → ℝ :=
  (h.eigenvectorBasis (idx N i)).ofLp

private def cf (h : A.IsHermitian) (i : Idx N) (x : Fin N → ℝ) : ℝ := vec h i ⬝ᵥ x

private lemma eigen (h : A.IsHermitian) (i : Idx N) :
    A *ᵥ vec h i = h.eigenvalues₀ i • vec h i := by
  unfold vec
  rw [h.mulVec_eigenvectorBasis]
  change h.eigenvalues₀ ((idx N).symm (idx N i)) • _ = _
  rw [Equiv.symm_apply_apply]

private lemma cf_mul (h : A.IsHermitian) (i : Idx N) (x : Fin N → ℝ) :
    cf h i (A *ᵥ x) = h.eigenvalues₀ i * cf h i x := by
  have ht : Aᵀ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using h.eq
  unfold cf
  rw [dotProduct_mulVec, ← mulVec_transpose, ht, eigen h, smul_dotProduct, smul_eq_mul]

private lemma decomp (h : A.IsHermitian) (x y : Fin N → ℝ) :
    x ⬝ᵥ y = ∑ i, cf h i x * cf h i y := by
  have hp := h.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 y) (WithLp.toLp 2 x)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hp
  change (∑ i : Fin N, ((h.eigenvectorBasis i).ofLp ⬝ᵥ y) *
    (x ⬝ᵥ (h.eigenvectorBasis i).ofLp)) = x ⬝ᵥ y at hp
  rw [← hp]
  symm
  refine Fintype.sum_equiv (idx N) _ _ fun i => ?_
  unfold cf vec
  rw [dotProduct_comm x, mul_comm]

private lemma sqpos {x : Fin N → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  refine lt_of_le_of_ne ?_ (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  exact sum_nonneg fun _ _ => mul_self_nonneg _

private lemma epos {x : Fin N → ℝ} (hn : 0 < N) (hx : x ≠ 0) : 0 < energy x := by
  rw [← ip_self]
  exact div_pos (sqpos hx) (by positivity)

private lemma ip_def (x y : Fin N → ℝ) : ip x y = (x ⬝ᵥ y) / N := rfl

private def Above (h : A.IsHermitian) (a : ℝ) (x : Fin N → ℝ) :=
  ∀ i, h.eigenvalues₀ i < a → cf h i x = 0

private lemma above_of (h : A.IsHermitian) {k : Idx N} {x : Fin N → ℝ}
    (hh : ∀ i, k < i → cf h i x = 0) : Above h (h.eigenvalues₀ k) x := by
  intro i hi
  exact hh i (lt_of_not_ge fun he => hi.not_ge (h.eigenvalues₀_antitone he))

private lemma above_ip (h : A.IsHermitian) {a : ℝ} {x : Fin N → ℝ} (hx : Above h a x) :
    a * energy x ≤ ip x (A *ᵥ x) := by
  rw [← ip_self, ip_def, ip_def, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [decomp h x x, decomp h x (A *ᵥ x), mul_sum]
  apply sum_le_sum
  intro i _
  rw [cf_mul]
  rcases lt_or_ge (h.eigenvalues₀ i) a with hi|hi
  · simp [hx i hi]
  · nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg (cf h i x))]

private lemma below_ip (h : A.IsHermitian) {k : Idx N} {x : Fin N → ℝ}
    (hx : ∀ i, i < k → cf h i x = 0) :
    ip x (A *ᵥ x) ≤ h.eigenvalues₀ k * energy x := by
  rw [← ip_self, ip_def, ip_def, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [decomp h x x, decomp h x (A *ᵥ x), mul_sum]
  apply sum_le_sum
  intro i _
  rw [cf_mul]
  rcases lt_or_ge i k with hi|hi
  · simp [hx i hi]
  · nlinarith [mul_le_mul_of_nonneg_right (h.eigenvalues₀_antitone hi) (sq_nonneg (cf h i x))]

private lemma above_mul (h : A.IsHermitian) {a : ℝ} {x : Fin N → ℝ}
    (ha : 0 < a) (hx : Above h a x) :
    a * ip x (A *ᵥ x) ≤ energy (A *ᵥ x) := by
  rw [← ip_self, ip_def, ip_def, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [decomp h (A *ᵥ x) (A *ᵥ x), decomp h x (A *ᵥ x), mul_sum]
  apply sum_le_sum
  intro i _
  rw [cf_mul]
  rcases lt_or_ge (h.eigenvalues₀ i) a with hi|hi
  · simp [hx i hi]
  · have hm := mul_le_mul_of_nonneg_right hi (ha.le.trans hi)
    nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg (cf h i x))]

/-- Impose k further linear conditions on the subspace of the first k+1 modes. -/
private theorem simultaneous (h : A.IsHermitian) (k : Idx N)
    (f : Idx N → (Fin N → ℝ) → ℝ)
    (ha : ∀ i x y, f i (x+y) = f i x + f i y)
    (hs : ∀ i (t : ℝ) x, f i (t • x) = t * f i x) :
    ∃ x : Fin N → ℝ, x ≠ 0 ∧ Above h (h.eigenvalues₀ k) x ∧ ∀ i, i < k → f i x = 0 := by
  let T : (Fin N → ℝ) →ₗ[ℝ] ({i : Idx N // i ≠ k} → ℝ) := {
    toFun := fun x i => if i.val < k then f i.val x else cf h i.val x
    map_add' := by
      intro x y
      funext i
      simp only [Pi.add_apply]
      split
      · exact ha i.val x y
      · exact dotProduct_add _ _ _
    map_smul' := by
      intro t x
      funext i
      simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
      split
      · exact hs i.val t x
      · exact dotProduct_smul _ _ _
  }
  have hn : LinearMap.ker T ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    rw [Module.finrank_pi, Module.finrank_pi]
    simpa only [Idx, Fintype.card_fin] using
      Fintype.card_subtype_lt (p := fun i : Idx N => i ≠ k) (x := k) (not_not.mpr rfl)
  obtain ⟨x,hx,hne⟩ := (Submodule.ne_bot_iff _).mp hn
  have hz : T x = 0 := hx
  refine ⟨x,hne,above_of h ?_,?_⟩
  · intro i hi
    simpa only [T, LinearMap.coe_mk, AddHom.coe_mk, if_neg hi.not_gt, Pi.zero_apply]
      using congrFun hz ⟨i,hi.ne'⟩
  · intro i hi
    simpa only [T, LinearMap.coe_mk, AddHom.coe_mk, if_pos hi, Pi.zero_apply]
      using congrFun hz ⟨i,hi.ne⟩

private lemma reflect_above (h : A.IsHermitian) {a : ℝ} {x : Fin N → ℝ}
    (hc : ∀ y, A *ᵥ reflect y = reflect (A *ᵥ y)) (hx : Above h a x) :
    Above h a (reflect x) := by
  intro i hi
  have hr : A *ᵥ reflect (vec h i) = h.eigenvalues₀ i • reflect (vec h i) := by
    rw [hc, eigen h]
    rfl
  have eq : cf h i (reflect x) = reflect (vec h i) ⬝ᵥ x := by
    refine Fintype.sum_equiv Fin.revPerm _ _ (fun j => ?_)
    change vec h i j * x (Fin.rev j) = vec h i (Fin.rev (Fin.rev j)) * x (Fin.rev j)
    rw [Fin.rev_involutive]
  rw [eq, decomp h]
  apply sum_eq_zero
  intro j _
  rcases lt_or_ge (h.eigenvalues₀ j) a with hj|hj
  · rw [hx j hj, mul_zero]
  have hz := cf_mul h j (reflect (vec h i))
  rw [hr, cf, dotProduct_smul, smul_eq_mul] at hz
  have he : cf h j (reflect (vec h i)) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr (hi.trans_le hj).ne)
    rw [sub_mul, sub_eq_zero]
    exact hz
  rw [he, zero_mul]

private lemma nonleading (h : A.IsHermitian) {k : Idx N} (hk : 0 < k.val)
    (hn : 4 ≤ N) (hm : 2 ≤ M) (hA : ∀ x, A *ᵥ x = kern M x) :
    h.eigenvalues₀ k ≤ (53/100)^2 := by
  obtain ⟨x,hx,hh,hz⟩ := simultaneous h k (fun _ x => av x)
    (fun _ x y => av_add x y) (fun _ t x => av_mul t x)
  have he : av x = 0 := hz ⟨0, hk.trans k.isLt⟩ (Fin.lt_def.mpr hk)
  have hp := above_ip h hh
  rw [hA, ip_kern] at hp
  exact le_of_mul_le_mul_right (hp.trans (small_mean_zero hn hm x he)) (epos (by omega) hx)

private theorem positive_step (hA : A.IsHermitian) (hB : B.IsHermitian)
    {k : Idx N} (hk : 0 < k.val) (hp : 0 < hA.eigenvalues₀ k)
    (hn : 4 ≤ N) (hm : 2 ≤ M) (en : Even N) (em : Even M)
    (hd : M < N → 2*M ∣ N) (hker : ∀ x, A *ᵥ x = kern M x)
    (hb : ∀ x, ip x (B *ᵥ x) =
      amp M (fun i => Real.cos (ang M * node i) * x i) +
      amp M (fun i => Real.sin (ang M * node i) * x i)) :
    hA.eigenvalues₀ k < hB.eigenvalues₀ k := by
  let f (i : Idx N) (w : Fin N → ℝ) := cf hB i (uncos M (A *ᵥ w))
  have fa (i : Idx N) (x y : Fin N → ℝ) : f i (x+y) = f i x + f i y := by
    have ua (v w : Fin N → ℝ) : uncos M (v+w) = uncos M v + uncos M w := by
      funext j
      exact add_div _ _ _
    unfold f cf
    rw [mulVec_add, ua, dotProduct_add]
  have fs (i : Idx N) (t : ℝ) (x : Fin N → ℝ) : f i (t • x) = t * f i x := by
    have us (v : Fin N → ℝ) : uncos M (t • v) = t • uncos M v := by
      funext j
      exact mul_div_assoc _ _ _
    unfold f cf
    rw [mulVec_smul, us, dotProduct_smul, smul_eq_mul]
  obtain ⟨w,hw,hh,hf⟩ := simultaneous hA k f fa fs
  have hne : kern M w ≠ 0 := by
    intro he
    have hp' := above_ip hA hh
    rw [hker, he, ip_def, dotProduct_zero, zero_div] at hp'
    exact (mul_pos hp (epos (by omega) hw)).not_ge hp'
  have href := reflect_above hA (x := w) (a := hA.eigenvalues₀ k) (by
    intro x
    have he : A *ᵥ (x + reflect x) = kern M x + reflect (kern M x) := by
      rw [hker, kern_add_reflect]
    rw [mulVec_add, hker x] at he
    rw [hker x]
    exact add_left_cancel he) hh
  have hpar (u : Fin N → ℝ) (hu : Above hA (hA.eigenvalues₀ k) u) :
      hA.eigenvalues₀ k * amp M u ≤ energy (kern M u) := by
    simpa only [hker, ip_kern] using above_mul hA hp hu
  have heven := hpar (w + reflect w) (by
    intro i hi
    change vec hA i ⬝ᵥ (w + reflect w) = 0
    rw [dotProduct_add, show vec hA i ⬝ᵥ w = 0 from hh i hi,
      show vec hA i ⬝ᵥ reflect w = 0 from href i hi, add_zero])
  have hodd := hpar (w - reflect w) (by
    intro i hi
    change vec hA i ⬝ᵥ (w - reflect w) = 0
    rw [dotProduct_sub, show vec hA i ⬝ᵥ w = 0 from hh i hi,
      show vec hA i ⬝ᵥ reflect w = 0 from href i hi, sub_zero])
  rw [(even_energy w).1, (even_energy w).2] at heven
  rw [(odd_energy w).1, (odd_energy w).2] at hodd
  have hs := sqrt_pos_of_pos hp
  have hu : √(hA.eigenvalues₀ k) ≤ 53/100 := by
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, nonleading hA hk hn hm hker⟩
  have hstrict := refine_strict hn hm en em hd hs hu w hne
    (by rw [sq_sqrt hp.le]; linarith only [heven])
    (by rw [sq_sqrt hp.le]; linarith only [hodd])
  rw [sq_sqrt hp.le, ← uncos_energy hm] at hstrict
  have hlow := below_ip hB (k := k) (x := uncos M (A *ᵥ w)) hf
  rw [hker, hb, uncos_cos hm, uncos_sin] at hlow
  exact lt_of_mul_lt_mul_right (hstrict.trans_le hlow) (energy_nn _)

private theorem increase {j n : ℕ} (hj : 1 < j) (hn : j < n)
    {k : Idx (2^j)} (hk : 0 < k.val)
    (hp : 0 < (grid_herm (j := j) (n := n)).eigenvalues₀ k) :
    (grid_herm (j := j) (n := n)).eigenvalues₀ k <
    (grid_herm (j := j) (n := n+1)).eigenvalues₀ k := by
  have h₂ : Even 2 := by decide
  apply positive_step (M := 2^(n-j)) grid_herm grid_herm hk hp
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ j from hj))
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ n-j by omega))
    (h₂.pow_of_ne_zero (by omega)) (h₂.pow_of_ne_zero (by omega)) _
    (grid_kern hj hn rfl) (grid_refine hj hn rfl)
  intro h
  have hlt : n-j < j := lt_of_not_ge fun hge =>
    h.not_ge (Nat.pow_le_pow_right (by decide : 0 < 2) hge)
  rw [mul_comm, ← pow_succ]
  exact Nat.pow_dvd_pow _ hlt

private theorem uniform_ip {d : ℝ} (hd : 0 < d)
    (h : ∀ i j, |A i j - B i j| < d) (x : Fin N → ℝ) :
    ip x (A *ᵥ x) - ip x (B *ᵥ x) ≤ (2 * (N:ℝ) * d) * energy x := by
  rw [← ip_self, ip_def, ip_def, ip_def, ← sub_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ i, ∑ j, (d * (x i * x i) + d * (x j * x j)) := by
      simp only [dotProduct, mulVec_apply, row, mul_sum, ← sum_sub_distrib]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have hab : x i * x j * (A i j - B i j) ≤ |x i| * |x j| * d := by
        apply (le_abs_self _).trans
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (h i j).le (by positivity)
      have hc : |x i| * |x j| ≤ x i * x i + x j * x j := by
        nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      nlinarith only [hab, mul_le_mul_of_nonneg_right hc hd.le]
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_sum, dotProduct]
      ring

private theorem perturb (hA : A.IsHermitian) (hB : B.IsHermitian)
    {d : ℝ} (hd : 0 < d) (h : ∀ i j, |A i j - B i j| < d) (k : Idx N) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k + 2 * N * d := by
  obtain ⟨x,hx,hh,hz⟩ := simultaneous hA k (cf hB)
    (fun _ _ _ => dotProduct_add _ _ _) (fun _ _ _ => dotProduct_smul _ _ _)
  have hn : 0 < N := by simpa using Nat.zero_lt_of_lt k.isLt
  apply le_of_mul_le_mul_right _ (epos hn hx)
  linarith only [above_ip hA hh, below_ip hB hz, uniform_ip hd h x]

open Filter in
private theorem final_limit {j : ℕ} (h₁ : (M₁ j).IsHermitian)
    (k : Idx (2^j)) {a : ℝ}
    (ha : ∀ᶠ n : ℕ in atTop, a ≤ (grid_herm (j := j) (n := n)).eigenvalues₀ k) :
    a ≤ h₁.eigenvalues₀ k := by
  by_contra! hg
  let d := (a - h₁.eigenvalues₀ k) / (4 * ((2^j : ℕ) : ℝ))
  have hd : 0 < d := div_pos (sub_pos.mpr hg) (by positivity)
  have hlim : ∀ᶠ n : ℕ in atTop, ∀ i l : Fin (2^j), |M₂ j n i l - M₁ j i l| < d := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun l => ?_
    have h := ((grid_limit i l).sub (tendsto_const_nhds (x := M₁ j i l))).abs
    rw [sub_self, abs_zero] at h
    exact h.eventually_lt_const hd
  obtain ⟨n,hn,hs⟩ := (ha.and hlim).exists
  have bad := hn.trans (perturb grid_herm h₁ hd hs k)
  have eq : 4 * ((2^j : ℕ) : ℝ) * d = a - h₁.eigenvalues₀ k :=
    mul_div_cancel₀ _ (by positivity)
  linarith

end Spectral

open Filter Spectral in
theorem compare {j n : ℕ} (hj : 1 < j) (hn : j < n)
    (h₁ : (M₁ j).IsHermitian) (h₂ : (M₂ j n).IsHermitian) (hp : (M₁ j).PosDef)
    (k : Fin (Fintype.card (Fin (2^j)))) (hk : 0 < k.val) :
    h₂.eigenvalues₀ k < h₁.eigenvalues₀ k := by
  have hpos : 0 < h₁.eigenvalues₀ k := by
    have he := hp.eigenvalues_pos (idx (2^j) k)
    change 0 < h₁.eigenvalues₀ ((idx (2^j)).symm (idx (2^j) k)) at he
    rwa [Equiv.symm_apply_apply] at he
  rcases le_or_gt (h₂.eigenvalues₀ k) 0 with h|h
  · exact h.trans_lt hpos
  have hs := increase hj hn hk h
  apply hs.trans_le
  apply final_limit h₁ k
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (increase hj (by omega : j < m) hk ((h.trans hs).trans_le ih)).le

end
end Prolate

/-! ## The leading eigenvalue and the positive definite sinc matrix

The next four lemmas, through integral_posDef, are due to mwbimh.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-421334.R1.lean
namespace Endpoint

open Matrix Finset OMA.S_mo_421334
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem strict_top [Nontrivial ι] {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hpos : ∀ i j, 0 < A i j) (hle : ∀ i j, A i j ≤ B i j)
    (hlt : ∀ i j, i ≠ j → A i j < B i j) (k : Fin (Fintype.card ι)) (hk : k.val = 0) :
    hA.eigenvalues₀ k < hB.eigenvalues₀ k := by
  let q (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :=
    ⟪A.toEuclideanLin x,x⟫

  have ev {A : Matrix ι ι ℝ} (h : A.IsHermitian) (i : ι) :
      A.toEuclideanLin (h.eigenvectorBasis i) = h.eigenvalues i • h.eigenvectorBasis i := by
    apply PiLp.ext; intro j; exact congrFun (h.mulVec_eigenvectorBasis i) j

  have qcoords (A : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
      q A v = ∑ i, ∑ j, v i * A i j * v j := by
    dsimp only [q]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Matrix.mulVec, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Pi.star_apply,
      star_trivial, Finset.mul_sum]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _; ring

  have qmax {A : Matrix ι ι ℝ} (h : A.IsHermitian) (k : Fin (Fintype.card ι))
      (hk : k.val = 0) (v : EuclideanSpace ℝ ι) :
      q A v ≤ h.eigenvalues₀ k * ‖v‖^2 := by
    have hsum : q A v = ∑ i, h.eigenvalues i * ⟪h.eigenvectorBasis i,v⟫^2 := by
      unfold q
      nth_rw 1 [← h.eigenvectorBasis.sum_repr' v]
      simp only [map_sum, map_smul, ev h, sum_inner, real_inner_smul_left]
      apply sum_congr rfl; intro i _; ring
    rw [hsum, ← h.eigenvectorBasis.sum_sq_inner_right, mul_sum]
    apply sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact h.eigenvalues₀_antitone (show k ≤ _ from Fin.le_def.mpr (by rw [hk]; exact Nat.zero_le _))

  let e : Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)
  let v := hA.eigenvectorBasis (e k)
  let w : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => |v i|)
  have hw (i : ι) : w i = |v i| := rfl
  have hvnorm : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 _
  have hwnorm : ‖w‖^2 = 1 := by
    have he : ‖w‖^2 = ‖v‖^2 := by
      simp only [EuclideanSpace.norm_sq_eq, hw, Real.norm_eq_abs, abs_abs]
    rw [he,hvnorm]; norm_num
  have hq : q A v = hA.eigenvalues₀ k := by
    change ⟪A.toEuclideanLin (hA.eigenvectorBasis (e k)),v⟫ = _
    rw [ev, real_inner_smul_left]
    change hA.eigenvalues (e k) * ⟪v,v⟫ = _
    rw [real_inner_self_eq_norm_sq,hvnorm]
    simp [IsHermitian.eigenvalues,e]
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hn
    have : v = 0 := by ext i; exact hn _
    simp [this] at hvnorm
  obtain ⟨j,hij,hj⟩ : ∃ j, i ≠ j ∧ v j ≠ 0 := by
    by_contra! hn
    obtain ⟨j,hji⟩ := exists_ne i
    have hvj := hn j hji.symm
    have eqv : (v : ι → ℝ) = Pi.single i (v i) := by
      ext x; by_cases h : x=i
      · subst x; simp
      · simp [Pi.single_eq_of_ne h,hn x (Ne.symm h)]
    have hm := congrFun (hA.mulVec_eigenvectorBasis (e k)) j
    change (A *ᵥ (v : ι → ℝ)) j = hA.eigenvalues (e k) * v j at hm
    rw [hvj,mul_zero,eqv,Matrix.mulVec_single] at hm
    exact (mul_ne_zero (hpos j i).ne' hi) hm
  have hentry (i j : ι) : v i * A i j * v j ≤ w i * B i j * w j := by
    calc v i * A i j * v j ≤ |v i * A i j * v j| := le_abs_self _
         _ = |v i| * A i j * |v j| := by rw [abs_mul,abs_mul,abs_of_pos (hpos i j)]
         _ ≤ _ := by simp only [hw]; gcongr; exact hle i j
  have hstrict : v i * A i j * v j < w i * B i j * w j := by
    calc v i * A i j * v j ≤ |v i * A i j * v j| := le_abs_self _
         _ = |v i| * A i j * |v j| := by rw [abs_mul,abs_mul,abs_of_pos (hpos i j)]
         _ < _ := by simp only [hw]; gcongr; exact hlt i j hij
  have hltq : q A v < q B w := by
    rw [qcoords,qcoords]
    apply sum_lt_sum (fun x _ => sum_le_sum (fun y _ => hentry x y))
    exact ⟨i,mem_univ _,sum_lt_sum (fun y _ => hentry i y) ⟨j,mem_univ _,hstrict⟩⟩
  rw [hq] at hltq
  simpa [hwnorm] using hltq.trans_le (qmax hB k hk w)

lemma ordered_entries {j n : ℕ} (hjn : j < n) {x y : Fin (2^j)} (hyx : y < x) :
    0 < M₁ j x y ∧ M₁ j x y < M₂ j n x y := by
  let d : ℝ := (x.val:ℝ) - (y.val:ℝ)
  have hd : 0 < d := sub_pos.mpr (by exact_mod_cast hyx)
  have hdm : d < (2:ℝ)^j := by
    have h : (x.val:ℝ) < (2:ℝ)^j := by exact_mod_cast x.isLt
    dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) y.val]
  have hdN : d < (2:ℝ)^n := hdm.trans (pow_lt_pow_right₀ (by norm_num) hjn)
  have ha : 0 < Real.pi*d / (2:ℝ)^j := by positivity
  have hb : 0 < Real.pi*d / (2:ℝ)^n := by positivity
  have ha' : Real.pi*d / (2:ℝ)^j < Real.pi := (div_lt_iff₀ (by positivity)).mpr (mul_lt_mul_of_pos_left hdm Real.pi_pos)
  have hb' : Real.pi*d / (2:ℝ)^n < Real.pi := (div_lt_iff₀ (by positivity)).mpr (mul_lt_mul_of_pos_left hdN Real.pi_pos)
  have hs := Real.sin_pos_of_pos_of_lt_pi ha ha'
  have ht := Real.sin_pos_of_pos_of_lt_pi hb hb'
  have hden := (lt_div_iff₀ (by positivity)).mp (Real.sin_lt hb)
  simp only [M₁,M₂,Matrix.of_apply,if_neg (ne_of_gt hyx)]
  change 0 < Real.sin (Real.pi*d/2^j)/(Real.pi*d) ∧ _ < _
  constructor
  · exact div_pos hs (mul_pos Real.pi_pos hd)
  · change Real.sin (Real.pi*d/2^j)/(Real.pi*d) < 1/2^n * (Real.sin (Real.pi*d/2^j)/Real.sin (Real.pi*d/2^n))
    rw [show 1/(2:ℝ)^n * (Real.sin (Real.pi*d/2^j)/Real.sin (Real.pi*d/2^n)) =
      Real.sin (Real.pi*d/2^j)/(Real.sin (Real.pi*d/2^n)*2^n) by ring]
    exact div_lt_div_of_pos_left hs (mul_pos ht (by positivity)) hden

open Unitary Polynomial Set MeasureTheory
open scoped Interval Matrix

theorem nonzero_mode {m : ℕ} {v : Fin m → ℝ} (hv : v ≠ 0) {u : ℝ}
    (hu : 0 < u) (hπ : u ≤ Real.pi) :
    ∃ t ∈ Set.Icc 0 u, 0 < (∑ i, v i * Real.cos ((i.val : ℝ)*t))^2
                        + (∑ i, v i * Real.sin ((i.val : ℝ)*t))^2 := by
  let P : ℂ[X] := ∑ i, Polynomial.monomial i.val (v i : ℂ)
  have hp : P ≠ 0 := by
    intro hz
    apply hv
    funext j
    have h := congrArg (fun Q : ℂ[X] => Q.coeff j.val) hz
    simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using h
  let z := fun t : ℝ => Complex.exp (t * Complex.I)
  have hz (t : ℝ) (k : ℕ) : (z t)^k = (Real.cos ((k:ℝ)*t) : ℂ) +
      (Real.sin ((k:ℝ)*t) : ℂ)*Complex.I := by
    dsimp [z]
    rw [← Complex.exp_nat_mul, ← mul_assoc, Complex.exp_mul_I]
    norm_cast
  have inj : Set.InjOn z (Set.Icc 0 u) := by
    intro x hx y hy h
    apply Real.strictAntiOn_cos.injOn (⟨hx.1,hx.2.trans hπ⟩ : x ∈ Set.Icc 0 Real.pi)
      (⟨hy.1,hy.2.trans hπ⟩ : y ∈ Set.Icc 0 Real.pi)
    simpa [z,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin] using congrArg Complex.re h
  have hinf := (Set.Icc_infinite hu).image inj
  by_contra! hn
  apply hp
  apply P.eq_zero_of_infinite_isRoot (hinf.mono ?_)
  rintro _ ⟨t,ht,rfl⟩
  have ht0 := hn t ht
  have hc : (∑ i, v i * Real.cos ((i.val:ℝ)*t)) = 0 := by
    nlinarith [sq_nonneg (∑ i, v i * Real.sin ((i.val:ℝ)*t))]
  have hs : (∑ i, v i * Real.sin ((i.val:ℝ)*t)) = 0 := by
    nlinarith [sq_nonneg (∑ i, v i * Real.cos ((i.val:ℝ)*t))]
  change P.eval (z t) = 0
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, hz, mul_add, sum_add_distrib]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero, sum_const_zero, hc, hs]

theorem integral_posDef (m : ℕ) {u : ℝ} (hu : 0 < u) (hπ : u ≤ Real.pi) :
    (Matrix.of fun i j : Fin m => ∫ t in (0:ℝ)..u, Real.cos (((i.val:ℝ)-j.val)*t)).PosDef := by
  let K := Matrix.of fun i j : Fin m => ∫ t in (0:ℝ)..u, Real.cos (((i.val:ℝ)-j.val)*t)
  change K.PosDef
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    change star (∫ t in (0:ℝ)..u, Real.cos (((j.val:ℝ)-i.val)*t)) = _
    simp only [star_trivial]
    change _ = ∫ t in (0:ℝ)..u, Real.cos (((i.val:ℝ)-j.val)*t)
    apply intervalIntegral.integral_congr
    intro t _; dsimp only
    rw [show ((j.val:ℝ)-i.val)*t = -(((i.val:ℝ)-j.val)*t) by ring,Real.cos_neg]
  · intro v hv
    let f := fun t : ℝ => (∑ i, v i * Real.cos ((i.val:ℝ)*t))^2 +
                           (∑ i, v i * Real.sin ((i.val:ℝ)*t))^2
    have cont : Continuous f := by dsimp [f]; fun_prop
    have hpos : 0 < ∫ t in (0:ℝ)..u, f t := by
      simpa using (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hu
        (continuous_const (y := (0:ℝ))).continuousOn cont.continuousOn
        (fun t _ => by dsimp [f]; positivity) (nonzero_mode hv hu hπ))
    let term := fun (i j : Fin m) (t : ℝ) => v i * (Real.cos (((i.val:ℝ)-j.val)*t) * v j)
    have hsum (t : ℝ) : ∑ i, ∑ j, term i j t = f t := by
      simp only [term, f, sub_mul, Real.cos_sub, sq, Finset.sum_mul, Finset.mul_sum, ← sum_add_distrib]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _; ring
    have hint : ∫ t in (0:ℝ)..u, f t = ∑ i, ∑ j, ∫ t in (0:ℝ)..u, term i j t := by
      simp_rw [← hsum]
      rw [intervalIntegral.integral_finsetSum (fun i _ => by dsimp [term]; apply Continuous.intervalIntegrable; fun_prop)]
      apply sum_congr rfl; intro i _
      exact intervalIntegral.integral_finsetSum (fun j _ => by dsimp [term]; apply Continuous.intervalIntegrable; fun_prop)
    rw [hint] at hpos
    simpa [K,term,dotProduct,Matrix.mulVec,Finset.mul_sum,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_mul_const] using hpos

theorem sinc_pos (j : ℕ) : (M₁ j).PosDef := by
  let u := Real.pi / (2:ℝ)^j
  have hu : 0 < u := by unfold u; positivity
  have hp : u ≤ Real.pi := div_le_self Real.pi_pos.le (one_le_pow₀ (by norm_num))
  have heq : M₁ j = Real.pi⁻¹ •
      Matrix.of (fun i l : Fin (2^j) => ∫ t in (0:ℝ)..u, Real.cos (((i.val:ℝ)-l.val)*t)) := by
    ext i l
    simp only [M₁, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases h : i = l
    · subst l
      simp [u]
      field_simp [Real.pi_ne_zero]
    rw [if_neg h]
    let r := (i.val:ℝ)-l.val
    have hr : r ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (fun e => h (Fin.ext e) : i.val ≠ l.val))
    have hcos : (∫ t in (0:ℝ)..u, Real.cos (r*t)) = r⁻¹ * Real.sin (u*r) := by
      simp_rw [mul_comm r]
      rw [intervalIntegral.integral_comp_mul_right Real.cos hr]
      simp [integral_cos]
    change Real.sin (Real.pi*r/2^j) / (Real.pi*r) =
      Real.pi⁻¹ * ∫ t in (0:ℝ)..u, Real.cos (r*t)
    rw [hcos, show u*r=Real.pi*r/2^j by unfold u; ring]
    simp [div_eq_mul_inv, mul_assoc, mul_comm]
  rw [heq]
  exact (integral_posDef (2^j) hu hp).smul (inv_pos.mpr Real.pi_pos)

end Endpoint

open Endpoint OMA.S_mo_421334 in
theorem OMA.solution : type_of% @OMA.S_mo_421334.main := by
  intro j n hj hjn hA hB k
  have hdim : 2 ≤ 2^j := Nat.le_self_pow (by omega) 2
  let : Nontrivial (Fin (2^j)) := Fin.nontrivial_iff_two_le.mpr hdim
  have hentry (x y : Fin (2^j)) (hne : x ≠ y) : 0 < M₁ j x y ∧ M₁ j x y < M₂ j n x y := by
    rcases lt_or_gt_of_ne hne with h | h
    · have hx : M₁ j y x = M₁ j x y := by simpa using hA.apply x y
      have hy : M₂ j n y x = M₂ j n x y := by simpa using hB.apply x y
      rw [←hx,←hy]; exact ordered_entries hjn h
    · exact ordered_entries hjn h
  constructor
  · intro hk
    apply strict_top hA hB _ _ (fun x y h => (hentry x y h).2) k hk
    · intro x y; by_cases h : x=y
      · subst y; simp [M₁]
      · exact (hentry x y h).1
    · intro x y; by_cases h : x=y
      · subst y; simp [M₁,M₂]
      · exact (hentry x y h).2.le
  · intro hk
    exact Prolate.compare hj hjn hA hB (sinc_pos j) k hk
