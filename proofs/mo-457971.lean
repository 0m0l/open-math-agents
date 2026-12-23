import OMAStatements.S_mo_457971
import Mathlib

/-!
# Power series for an asymmetric hyperbolic minimal disk

Source: https://mathoverflow.net/questions/457971/asymmetric-minimal-surfaces-in-h3
Credit: @Cameron-Lyons

The rule table below gives a direct quadrature chart. Terms of the
polynomials are kept separately to avoid any dependence on cancellation.
For x = z, y = conjugate z, set W = f P. Here P is the limit in chart.
In particular absolute values of tails of W are at most 2⁻ᴺ/32 on the
disk. The same majorants give normal convergence on complex subdisks,
including for derivatives there. Integration uses the density
4 exp(−2W)/(1−|z|²)² in the real and imaginary parts of z.

Details of the fundamental forms convention in the statement.
Vary the parameter t from zero to 1/2. Termwise differentiation in t
and the two convolution rules give
  A' = P' (1 + 2 f A),    B' = P' (1 − 2 f B).
The zero initial values give the exponentials in the statement.
The verified identity for the mixed derivative gives at t = 1/2
  (2 − Δh) W = exp(−2W) − 1 + 2W + f² |q|² exp(2W)/16.
This is precisely K = −1 − k² with k = exp(2W) f |q|/4.
Holomorphy gives Codazzi. To use the chart for position-dependent
integrands take the standard frame in Minkowski space at zero and
integrate on the straight segment to z. For the metric g in the
statement and b = Re(q dz²) transport the columns F, F₁, F₂, N by
  ∂ᵢ F = Fᵢ,   ∂ᵢ Fⱼ = gᵢⱼ F + Γᵏᵢⱼ Fₖ + bᵢⱼ N,   ∂ᵢ N = −bᵢʲ Fⱼ.
Initially Fᵢ have length 2 exp(−W(0)). These linear equations have
the convergent iterated integral solution. Flatness is Gauss and
Codazzi. Thus the fundamental theorem of surfaces identifies these
power series data with a minimal immersion.

For clarity, here is how to read the geometric certificates in main.
The metric is uniformly equivalent to h, hence complete. On each
unit speed geodesic the ambient acceleration is F plus a normal of
norm at most 1/8. For a fixed point O the time coordinate H = −⟨O,F⟩
satisfies H'' ≥ 7 H/8 since the length of the projection of O to the
tangent space of the hyperboloid is √(H²−1). Starting a geodesic at
O therefore gives H ≥ 1 + 7s²/16. Taking O at either endpoint
separates points and gives properness by Hopf–Rinow. The tilted
comparison proved below uses O + 2N(0), of squared norm 3, giving
the asserted acceleration estimate by the same projection. It puts
the entire embedded chart inside the cylinder. An ambient symmetry
induces a conformal or anticonformal disk automorphism preserving
the three umbilic orders. The fixed point computation forces it to
fix the disk pointwise. Reflection in a plane is excluded by q ≠ 0
as a polynomial.
-/

namespace OMA.S_mo_457971

open Set Function Filter
open scoped Classical BigOperators Topology

noncomputable section

/-! ## Dependence only on earlier rows -/

lemma conv_dep {s r : ℕ → Row} {n : ℕ} (h : ∀ i < n, s i = r i) (v : Row → Pol) :
    conv s v n = conv r v n := by
  apply List.flatMap_congr
  intro i hi
  have hi' := List.mem_range.mp hi
  rw [h i hi', h (n-1-i) (by omega)]

lemma row_dep {s r : ℕ → Row} {n : ℕ} (h : ∀ i < n, s i = r i) : row s n = row r n := by
  have he : input s n = input r n := by
    cases n with
    | zero => rfl
    | succ k => simp only [input, h k (by omega)]
  simp only [row, rhs, he, conv_dep h]

def table : ℕ → Row := Nat.strongRec fun n rec =>
  row (fun i => if hi : i < n then rec i hi else ⟨[], [], []⟩) n

lemma table_eq (n : ℕ) : table n = row table n := by
  unfold table
  rw [Nat.strongRec_eq]
  apply row_dep
  intro i hi
  simp only [dif_pos hi]

/-! ## Polynomial arithmetic -/

def tmul (a b : Term) : Term := ⟨a.i + b.i, a.j + b.j, a.c * b.c⟩

lemma val_append (p r : Pol) (x y : ℂ) : val (p ++ r) x y = val p x y + val r x y := by
  simp only [val, List.map_append, List.sum_append]

lemma val_scale (k : ℂ) (p : Pol) (x y : ℂ) : val (scale k p) x y = k * val p x y := by
  induction p with
  | nil => simp [val, scale]
  | cons m p ih =>
    simp only [scale, val, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

lemma val_left (m : Term) (p : Pol) (x y : ℂ) :
    val (p.map (tmul m)) x y = m.c * (x^m.i * y^m.j) * val p x y := by
  induction p with
  | nil => simp [val]
  | cons a p ih =>
    simp only [val, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [tmul, pow_add]
    ring

lemma val_mul (p r : Pol) (x y : ℂ) : val (mul p r) x y = val p x y * val r x y := by
  induction p with
  | nil => simp [mul, val]
  | cons m p ih =>
    change val (r.map (tmul m) ++ mul p r) x y = _
    rw [val_append, val_left, ih, ← add_mul]
    rfl

lemma val_mon (i j : ℕ) (c x y : ℂ) : val (mon i j c) x y = c * (x^i*y^j) := by
  simp [val, mon]

lemma fixed_data (x y : ℂ) : val f x y = (1 - x*y)^2 ∧ val source x y = q x * qStar y / 8 := by
  constructor
  · simp [f, val]
    ring
  · simp only [source, q, qStar, hopf, cubic, val_scale, val_mul, val_append, val_mon,
      pow_zero, pow_one, mul_one, one_mul]
    ring

/-! ## Triangular inverse for the shifted Laplacian -/

lemma shift_ne (i : ℕ) : (i : ℂ) + 3 ≠ 0 := by
  exact_mod_cast (show i + 3 ≠ 0 by omega)

lemma lin_inv_term (i j : ℕ) (c x y : ℂ) :
    lin (inverseTerm i j c) x y = c * (x^i * y^j) := by
  induction i generalizing j c with
  | zero =>
    have h : (j : ℂ) + 2 ≠ 0 := by exact_mod_cast (show j + 2 ≠ 0 by omega)
    simp [inverseTerm, mon, lin]
    field_simp
  | succ i ih =>
    have hi := shift_ne i
    cases j with
    | zero =>
      simp [inverseTerm, mon, lin, show (i:ℂ)+1+2 = i+3 by ring]
      field_simp
    | succ j =>
      have hj := shift_ne j
      rw [inverseTerm]
      simp only [lin, List.map_cons, List.sum_cons, Nat.cast_succ, Nat.add_sub_cancel,
        show (i:ℂ)+1+2 = i+3 by ring, show (j:ℂ)+1+2 = j+3 by ring] at ih ⊢
      rw [ih]
      field_simp
      ring

lemma lin_inv (p : Pol) (x y : ℂ) : lin (invert p) x y = val p x y := by
  induction p with
  | nil => simp [invert, lin, val]
  | cons m p ih =>
    have add (a b : Pol) : lin (a ++ b) x y = lin a x y + lin b x y := by
      simp only [lin, List.map_append, List.sum_append]
    change lin (inverseTerm m.i m.j m.c ++ invert p) x y = _
    rw [add, lin_inv_term, ih]
    rfl

/-! ## Bounds without cancellation -/

lemma mass_pos (p : Pol) : 0 ≤ mass p := by
  exact List.sum_nonneg fun a ha => by
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha
    exact norm_nonneg _

lemma mass_append (p r : Pol) : mass (p ++ r) = mass p + mass r := by
  simp only [mass, List.map_append, List.sum_append]

lemma mass_scale (k : ℂ) (p : Pol) : mass (scale k p) = ‖k‖ * mass p := by
  induction p with
  | nil => simp [mass, scale]
  | cons a p ih =>
    simp only [scale, mass, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, norm_mul, mul_add]

lemma mass_left (m : Term) (p : Pol) : mass (p.map (tmul m)) = ‖m.c‖ * mass p := by
  induction p with
  | nil => simp [mass]
  | cons a p ih =>
    simp only [mass, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add]
    simp only [tmul, norm_mul]

lemma mass_mul (p r : Pol) : mass (mul p r) = mass p * mass r := by
  induction p with
  | nil => simp [mass, mul]
  | cons m p ih =>
    change mass (r.map (tmul m) ++ mul p r) = _
    rw [mass_append, mass_left, ih, ← add_mul]
    rfl

lemma mass_mon (i j : ℕ) (c : ℂ) : mass (mon i j c) = ‖c‖ := by
  simp [mass, mon]

lemma mass_f : mass f = 4 := by norm_num [mass, f]

lemma mass_source : mass source ≤ 1/1024 := by
  simp only [source, hopf, cubic, mass_scale, mass_mul, mass_append, mass_mon]
  norm_num [norm_div]

lemma val_norm (p : Pol) (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖val p x y‖ ≤ mass p := by
  induction p with
  | nil => simp [val, mass]
  | cons a p ih =>
    simp only [val, mass, List.map_cons, List.sum_cons] at ih ⊢
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hx) (by positivity)
      (pow_le_one₀ (norm_nonneg _) hy)

/-! ## The inverse has norm at most one quarter -/

lemma div_size (i j : ℕ) (c : ℂ) :
    ‖c / (((i : ℂ)+2) * (j+2))‖ * ((i:ℝ)+2) * (j+2) = ‖c‖ := by
  rw [norm_div, norm_mul, show (i:ℂ)+2 = ((i+2:ℝ):ℂ) by push_cast; rfl,
    show (j:ℂ)+2 = ((j+2:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity), Complex.norm_of_nonneg (by positivity)]
  field_simp

lemma mass_inv_term (i j : ℕ) (c : ℂ) :
    mass (inverseTerm i j c) ≤ ‖c‖ / 4 := by
  have h := div_size i j c
  induction i generalizing j c with
  | zero =>
    rw [inverseTerm, mass_mon]
    simp only [Nat.cast_zero, zero_add] at h
    nlinarith [mul_nonneg (norm_nonneg (c / (2 * (j + 2)))) (Nat.cast_nonneg (α := ℝ) j)]
  | succ i ih =>
    cases j with
    | zero =>
      rw [inverseTerm, mass_mon]
      simp only [Nat.cast_zero, zero_add, Nat.cast_succ, show (i:ℂ)+1+2 = i+3 by ring] at h
      nlinarith [mul_nonneg (norm_nonneg (c / (((i : ℂ) + 3) * 2))) (Nat.cast_nonneg (α := ℝ) i),
        norm_nonneg (c / (((i : ℂ) + 3) * 2))]
    | succ j =>
      rw [inverseTerm]
      let d := c / (((i:ℂ) + 3) * (j+3))
      let r := d * ((i:ℂ)+1) * (j+1)
      change mass (mon (i+1) (j+1) d ++ inverseTerm i j r) ≤ _
      rw [mass_append, mass_mon]
      have hs : ‖d‖ * (((i:ℝ)+1)+2) * (((j:ℝ)+1)+2) = ‖c‖ := by
        simpa only [Nat.cast_succ, show (i:ℂ)+1+2 = i+3 by ring,
          show (j:ℂ)+1+2 = j+3 by ring] using h
      have hr : ‖r‖ = ‖d‖ * ((i:ℝ)+1) * (j+1) := by
        unfold r
        rw [norm_mul, norm_mul, show (i:ℂ)+1 = ((i+1:ℝ):ℂ) by push_cast; rfl,
          show (j:ℂ)+1 = ((j+1:ℝ):ℂ) by push_cast; rfl,
          Complex.norm_of_nonneg (by positivity), Complex.norm_of_nonneg (by positivity)]
      have hh := ih j r (div_size _ _ _)
      rw [hr] at hh
      nlinarith [mul_nonneg (norm_nonneg d) (Nat.cast_nonneg (α := ℝ) j),
        mul_nonneg (norm_nonneg d) (Nat.cast_nonneg (α := ℝ) i), norm_nonneg d]

lemma mass_inv (p : Pol) : mass (invert p) ≤ mass p / 4 := by
  induction p with
  | nil => simp [invert, mass]
  | cons m p ih =>
    change mass (inverseTerm m.i m.j m.c ++ invert p) ≤ (‖m.c‖ + mass p) / 4
    rw [mass_append, add_div]
    exact add_le_add (mass_inv_term ..) ih

/-! ## Triangular convolution sums -/

section

open Finset

lemma mass_flat (l : List ℕ) (a : ℕ → Pol) :
    mass (l.flatMap a) = (l.map fun i => mass (a i)).sum := by
  induction l with
  | nil => simp [mass]
  | cons i l ih => simp only [List.flatMap_cons, mass_append, ih, List.map_cons, List.sum_cons]

lemma mass_conv (s : ℕ → Row) (v : Row → Pol) (n : ℕ) :
    mass (conv s v n) ≤ ∑ i ∈ range n, mass (s i).p * mass (v (s (n-1-i))) := by
  rw [conv, mass_flat, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine sum_le_sum fun i hi => ?_
  rw [mass_scale, mass_mul]
  refine mul_le_of_le_one_left (mul_nonneg (mass_pos _) (mass_pos _)) ?_
  rw [norm_div, show (i:ℂ)+1 = ((i+1:ℝ):ℂ) by push_cast; rfl,
    show (n:ℂ)+1 = ((n+1:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity), Complex.norm_of_nonneg (by positivity),
    div_le_one (by positivity)]
  exact add_le_add_left (by exact_mod_cast (Finset.mem_range.mp hi).le) _

lemma triangle (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (n : ℕ) :
    ∑ k ∈ range (n+1), ∑ i ∈ range k, a i * b (k-1-i) ≤
    (∑ i ∈ range n, a i) * (∑ i ∈ range n, b i) := by
  let S := (range (n+1)).sigma range
  let D : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1-1-x.2)
  have hinj : Set.InjOn D S := by
    rintro ⟨i,j⟩ hx ⟨k,l⟩ hy he
    simp only [D, Prod.mk.injEq] at he
    simp only [S, mem_coe, mem_sigma, Finset.mem_range] at hx hy
    obtain ⟨rfl, hh⟩ := he
    have : i = k := by omega
    subst k
    rfl
  have hsub : S.image D ⊆ range n ×ˢ range n := by
    intro v hv
    obtain ⟨⟨i,j⟩, hx, rfl⟩ := mem_image.mp hv
    simp only [S, mem_sigma, Finset.mem_range] at hx
    simp only [D, mem_product, Finset.mem_range]
    omega
  let F : ℕ × ℕ → ℝ := fun v => a v.1 * b v.2
  have h := sum_le_sum_of_subset_of_nonneg (f := F) hsub
    (fun v _ _ => mul_nonneg (ha v.1) (hb v.2))
  rw [sum_image hinj, sum_product] at h
  rw [sum_sigma', sum_mul_sum]
  exact h

def size (s : ℕ → Row) (v : Row → Pol) (n : ℕ) := ∑ i ∈ range n, mass (v (s i))

lemma total_conv (s : ℕ → Row) (v : Row → Pol) (n : ℕ) :
    ∑ k ∈ range (n+1), mass (conv s v k) ≤ size s Row.p n * size s v n :=
  (sum_le_sum fun i _ => mass_conv s v i).trans <|
    triangle (fun i => mass (s i).p) (fun i => mass (v (s i)))
      (fun _ => mass_pos _) (fun _ => mass_pos _) n

end

/-! ## Controlling the nonlinear terms -/

section

open Finset

lemma total_input (n : ℕ) :
    ∑ k ∈ range (n+1), mass (input table k) =
      2 * (mass source * (4 * size table Row.a n)) + mass source := by
  rw [sum_range_succ']
  simp only [input, mass_scale, mass_mul, mass_f, size, mul_sum]
  norm_num

lemma total_p (n : ℕ) :
    2 * size table Row.p (n+1) ≤
      4 * (size table Row.p n * size table Row.b n) +
      (2 * (mass source * (4 * size table Row.a n)) + mass source) := by
  have h :
      2 * size table Row.p (n+1) ≤
      ∑ k ∈ range (n+1), (4 * mass (conv table Row.b k) + mass (input table k)) := by
    rw [size, mul_sum]
    refine sum_le_sum fun k _ => ?_
    rw [table_eq k]
    change 2 * mass (invert (mul (rhs table k) disk)) ≤ _
    have hi := mass_inv (mul (rhs table k) disk)
    have d : mass disk = 2 := by norm_num [mass, disk]
    rw [mass_mul, d, rhs, mass_append, mass_scale, show ‖(4:ℂ)‖ = 4 by norm_num] at hi
    unfold rhs
    linarith
  rw [sum_add_distrib, ← mul_sum, total_input] at h
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (total_conv table Row.b n)
    (by norm_num : (0:ℝ) ≤ 4)) _)

lemma total_aux (v : Row → Pol)
    (hv : ∀ k, mass (v (table k)) = mass (table k).p + 8 * mass (conv table v k)) (n : ℕ) :
    size table v (n+1) ≤ size table Row.p (n+1) + 8 * (size table Row.p n * size table v n) := by
  rw [size]
  simp only [hv, sum_add_distrib, ← mul_sum]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (total_conv table v n)
    (by norm_num : (0:ℝ) ≤ 8)) _

lemma total_a (n : ℕ) :
    size table Row.a (n+1) ≤ size table Row.p (n+1) +
      8 * (size table Row.p n * size table Row.a n) := by
  apply total_aux
  intro k
  rw [table_eq k]
  simp only [row, mass_append, mass_scale, mass_mul, mass_f]
  norm_num
  ring

lemma total_b (n : ℕ) :
    size table Row.b (n+1) ≤ size table Row.p (n+1) +
      8 * (size table Row.p n * size table Row.b n) := by
  apply total_aux
  intro k
  rw [table_eq k]
  simp only [row, mass_append, mass_scale, mass_mul, mass_f]
  norm_num
  ring

end

/-! ## Invariant bounds on all finite sums -/

lemma size_nonneg (v : Row → Pol) (n : ℕ) : 0 ≤ size table v n :=
  Finset.sum_nonneg fun _ _ => mass_pos _

lemma invariant_size (n : ℕ) :
    size table Row.p n ≤ 1/32 ∧ size table Row.a n ≤ 1/32 ∧ size table Row.b n ≤ 1/32 := by
  induction n with
  | zero => norm_num [size]
  | succ n ih =>
    obtain ⟨hp, ha, hb⟩ := ih
    have hpb := mul_le_mul hp hb (size_nonneg _ _) (by norm_num)
    have hpa := mul_le_mul hp ha (size_nonneg _ _) (by norm_num)
    have hsa := mul_le_mul mass_source ha (size_nonneg _ _) (by norm_num)
    have upper : size table Row.p (n+1) ≤ 1/128 := by
      linarith only [total_p n, hpb, hsa, mass_source]
    exact ⟨by linarith only [upper], by linarith only [total_a n, upper, hpa],
      by linarith only [total_b n, upper, hpb]⟩

lemma coeff_bound (n : ℕ) :
    mass (table n).p ≤ 1/32 ∧ mass (table n).a ≤ 1/32 ∧ mass (table n).b ≤ 1/32 := by
  have h (v : Row → Pol) : mass (v (table n)) ≤ size table v (n+1) :=
    Finset.single_le_sum (f := fun k => mass (v (table k))) (fun _ _ => mass_pos _)
      (Finset.mem_range.mpr (by omega))
  obtain ⟨hp, ha, hb⟩ := invariant_size (n+1)
  exact ⟨(h _).trans hp, (h _).trans ha, (h _).trans hb⟩

/-! ## A uniform error bound -/

lemma error_bound (x y : ℂ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ∃ P : ℂ, Tendsto (fun N => approxP table N x y) atTop (𝓝 P) ∧
      ∀ N, ‖P - approxP table N x y‖ ≤ (1/2 : ℝ)^N / 32 := by
  let g := fun n : ℕ => (1/2 : ℂ)^(n+1) * val (table n).p x y
  have h (n : ℕ) : ‖g n‖ ≤ (1/2 : ℝ)^n * (1/64) := by
    dsimp only [g]
    rw [norm_mul, norm_pow, norm_div, norm_one, show ‖(2:ℂ)‖ = 2 by norm_num]
    have hm := (val_norm _ x y hx hy).trans (coeff_bound n).1
    refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (1/2:ℝ)^(n+1))).trans ?_
    rw [pow_succ]
    exact le_of_eq (by ring)
  have geom := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hs := Summable.of_norm_bounded (geom.mul_right (1/64)).summable h
  refine ⟨∑' n, g n, hs.hasSum.tendsto_sum_nat, fun N => ?_⟩
  change ‖(∑' n, g n) - (∑ n ∈ Finset.range N, g n)‖ ≤ _
  rw [← hs.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have hN : HasSum (fun n : ℕ => (1/2:ℝ)^(n+N) * (1/64)) ((1/2:ℝ)^N / 32) := by
    have hd := (geom.mul_right ((1/2:ℝ)^N)).mul_right (1/64)
    rw [show ((1:ℝ) - 1/2)⁻¹ * (1/2)^N * (1/64) = (1/2)^N / 32 by ring] at hd
    simpa only [pow_add] using hd
  have h' : Summable (fun i => ‖g (i+N)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => h (i+N)) hN.summable
  exact (norm_tsum_le_tsum_norm h').trans <| hN.tsum_eq ▸
    h'.tsum_le_tsum (fun i => h (i+N)) hN.summable

/-! ## Interchanging the variables and conjugating -/

def turn (m : Term) : Term := ⟨m.j, m.i, star m.c⟩
def flipP (p : Pol) := p.map turn
def realP (p : Pol) := (flipP p).Perm p

lemma flip_twice (p : Pol) : flipP (flipP p) = p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change turn (turn a) :: flipP (flipP p) = _
    rw [ih]
    simp [turn]

lemma flip_append (p r : Pol) : flipP (p ++ r) = flipP p ++ flipP r := List.map_append

lemma flip_scale (k : ℂ) (p : Pol) : flipP (scale k p) = scale (star k) (flipP p) := by
  simp only [flipP, scale, List.map_map]
  apply List.map_congr_left
  intro a _
  simp [turn, mul_comm]

lemma flip_mul (p r : Pol) : flipP (mul p r) = mul (flipP p) (flipP r) := by
  simp only [mul, flipP, List.map_flatMap, List.flatMap_map, List.map_map]
  apply List.flatMap_congr
  intro a _
  apply List.map_congr_left
  intro b _
  simp [turn, mul_comm]

lemma perm_mul (p r : Pol) : (mul p r).Perm (mul r p) := by
  induction p with
  | nil => simp [mul]
  | cons m p ih =>
    change (r.map (tmul m) ++ mul p r).Perm _
    refine (ih.append_left _).trans ?_
    have he : tmul m = fun a => tmul a m := by
      funext a
      simp [tmul, add_comm, mul_comm]
    rw [he]
    exact List.map_append_flatMap_perm r (fun a => tmul a m) (fun a => p.map (tmul a))

lemma flip_val (p : Pol) (z : ℂ) :
    star (val p z (star z)) = val (flipP p) z (star z) := by
  induction p with
  | nil => simp [val, flipP]
  | cons a p ih =>
    simp only [flipP, val, List.map_cons, List.sum_cons, star_add] at ih ⊢
    rw [ih]
    simp only [turn, star_mul, star_pow, star_star]
    ring

lemma realP.value {p : Pol} (hp : realP p) (z : ℂ) :
    star (val p z (star z)) = val p z (star z) := by
  rw [flip_val]
  exact (List.Perm.map (fun a : Term => a.c * (z^a.i * (star z)^a.j)) hp).sum_eq

/-! ## The inverse commutes with conjugation -/

lemma flip_inv_term (i j : ℕ) (c : ℂ) :
    flipP (inverseTerm i j c) = inverseTerm j i (star c) := by
  induction i generalizing j c with
  | zero =>
    cases j with
    | zero => simp [inverseTerm, mon, flipP, turn, star_div₀]
    | succ j =>
      simp [inverseTerm, mon, flipP, turn, star_div₀]
      ring
  | succ i ih =>
    cases j with
    | zero =>
      simp [inverseTerm, mon, flipP, turn, star_div₀]
      ring
    | succ j =>
      rw [inverseTerm, inverseTerm]
      have cons (a : Term) (p : Pol) : flipP (a :: p) = turn a :: flipP p := rfl
      rw [cons, ih]
      simp [turn, star_div₀, mul_comm, mul_left_comm]

lemma realP.add {p r : Pol} (hp : realP p) (hr : realP r) : realP (p ++ r) := by
  rw [realP, flip_append]
  exact List.Perm.append hp hr

lemma realP.times {p r : Pol} (hp : realP p) (hr : realP r) : realP (mul p r) := by
  rw [realP, flip_mul]
  exact List.Perm.flatMap hp fun a _ => List.Perm.map (tmul a) hr

lemma realP.scalar {p : Pol} (hp : realP p) {c : ℂ} (hc : star c = c) :
    realP (scale c p) := by
  rw [realP, flip_scale, hc]
  exact List.Perm.map (fun a => (⟨a.i, a.j, c * a.c⟩ : Term)) hp

lemma realP.inv {p : Pol} (hp : realP p) : realP (invert p) := by
  have hd : flipP (invert p) = invert (flipP p) := by
    simp only [invert, flipP, List.map_flatMap, List.flatMap_map]
    exact List.flatMap_congr fun a _ => flip_inv_term a.i a.j a.c
  rw [realP, hd]
  exact List.Perm.flatMap_right _ hp

lemma real_f : realP f := by
  simp [realP, f, flipP, turn]

lemma real_source : realP source := by
  have hh : flipP (hopf 1 0 (-Complex.I)) = hopf 0 1 Complex.I := by
    simp only [hopf, cubic, flip_scale, flip_mul, flip_append]
    simp [mon, flipP, turn]
  unfold source
  apply realP.scalar _ (by norm_num [star_div₀])
  rw [realP, flip_mul, ← hh, flip_twice]
  exact perm_mul _ _

/-! ## Reality on the disk -/

lemma real_conv (n : ℕ) (v : Row → Pol)
    (hp : ∀ i < n, realP (table i).p) (hv : ∀ i < n, realP (v (table i))) :
    realP (conv table v n) := by
  rw [realP, conv, flipP, List.map_flatMap]
  apply List.Perm.flatMap_left
  intro i hi
  have h := List.mem_range.mp hi
  exact ((hp i h).times (hv (n-1-i) (by omega))).scalar (by simp [star_div₀])

lemma reality (n : ℕ) : realP (table n).p ∧ realP (table n).a ∧ realP (table n).b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hA := real_conv n Row.a (fun i h => (ih i h).1) (fun i h => (ih i h).2.1)
    have hB := real_conv n Row.b (fun i h => (ih i h).1) (fun i h => (ih i h).2.2)
    have hi : realP (input table n) := by
      cases n with
      | zero => exact real_source
      | succ k =>
        exact (real_source.times (real_f.times (ih k (by omega)).2.1)).scalar (by norm_num)
    have ht : realP disk := by simp [realP, disk, flipP, turn]
    have hP : realP (invert (mul (rhs table n) disk)) :=
      (((hB.scalar (by norm_num)).add hi).times ht).inv
    rw [table_eq]
    exact ⟨hP, hP.add ((real_f.times hA).scalar (by norm_num)),
      hP.add ((real_f.times hB).scalar (by norm_num))⟩

/-! ## The mixed derivative and every coefficient of the Gauss equation -/

lemma mon_shift (i j : ℕ) (c x y : ℂ) :
    2 * val (mul (mon i j c) f) x y - val f x y * mixed (mul (mon i j c) f) x y =
      (1-x*y)^3 * lin (mon i j c) x y := by
  have h : (i:ℂ)*j*(x^i*y^j) = x*y*((i:ℂ)*j*(x^(i-1)*y^(j-1))) := by
    cases i <;> cases j <;> simp [pow_succ]
    ring
  rw [val_mul, val_mon, (fixed_data x y).1]
  simp only [mul, mon, f, mixed, lin, List.flatMap_cons, List.flatMap_nil, List.map_cons,
    List.map_nil, List.append_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, show i+2-1 = i+1 by omega, show j+2-1 = j+1 by omega, pow_succ]
  linear_combination c * (1-x*y)^2 * h

lemma shift_eq (p : Pol) (x y : ℂ) :
    2 * val (mul p f) x y - val f x y * mixed (mul p f) x y = (1-x*y)^3 * lin p x y := by
  induction p with
  | nil => simp [mul, val, lin, mixed]
  | cons a p ih =>
    have split : mul (a :: p) f = mul (mon a.i a.j a.c) f ++ mul p f := by
      simp only [mul, mon, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have m (r s : Pol) : mixed (r ++ s) x y = mixed r x y + mixed s x y := by
      simp only [mixed, List.map_append, List.sum_append]
    have l : lin (a :: p) x y = lin (mon a.i a.j a.c) x y + lin p x y := by
      simp [lin, mon]
    rw [split, val_append, m, l]
    linear_combination ih + mon_shift a.i a.j a.c x y

lemma gauss_coeff (n : ℕ) (x y : ℂ) :
    let W := mul (table n).p f
    2 * val W x y - val f x y * mixed W x y = (val f x y)^2 * val (rhs table n) x y := by
  dsimp only
  rw [shift_eq, table_eq n]
  change (1-x*y)^3 * lin (invert (mul (rhs table n) disk)) x y = _
  rw [lin_inv, val_mul, (fixed_data x y).1, show val disk x y = 1-x*y by simp [disk, val, sub_eq_add_neg]]
  ring

/-! ## Convergence and principal curvatures -/

lemma actual_chart : chart table := by
  exact ⟨table_eq, fixed_data, gauss_coeff, fun n z => (reality n).1.value z,
    coeff_bound, error_bound⟩

lemma q_norm (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖q z‖ ≤ 1/16 := by
  have hn (w : ℂ) (hw : ‖w‖ = 1) : ‖2*z-w‖ ≤ 3 := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul, hw, show ‖(2:ℂ)‖ = 2 by norm_num]
    linarith
  have h1 := hn 1 norm_one
  have h2 := hn Complex.I Complex.norm_I
  simp only [q, norm_div, norm_mul, norm_pow]
  calc
    _ ≤ 1 * (3:ℝ)^2 * 3^3 / ‖(4096:ℂ)‖ := by gcongr
    _ ≤ _ := by norm_num

lemma curved : curvBound := by
  intro z u hz hu
  have hu' : |2*u| ≤ 1/16 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith
  have he : Real.exp (2*u) ≤ 2 := by
    have hh := Real.abs_exp_sub_one_le (show |2*u| ≤ 1 by linarith)
    linarith [le_abs_self (Real.exp (2*u) - 1)]
  have hf : (1 - ‖z‖^2)^2 ≤ 1 := by
    exact pow_le_one₀ (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hz))
      (sub_le_self _ (sq_nonneg _))
  have hq := q_norm z hz
  calc
    _ ≤ (2:ℝ) * 1 * (1/16) / 4 := by gcongr
    _ ≤ _ := by norm_num

/-! ## Umbilic orders and rigidity -/

lemma marked : marks := by
  have hI := Complex.I_ne_zero
  have h1 : (1 : ℂ) ≠ Complex.I := by simp [Complex.ext_iff]
  have h2 : (2:ℂ) ≠ 0 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    have h (x : ℂ) : 2*z-x = 0 ↔ z = x/2 := by
      rw [sub_eq_zero, eq_div_iff h2, mul_comm]
    simp [q, h, or_assoc]
  · refine ⟨fun w => (2*w - 1)^2 * (2*w - Complex.I)^3 / 4096, by fun_prop, ?_,
      fun x => by unfold q; ring⟩
    norm_num
  · refine ⟨fun w => 4*w * (2*w - Complex.I)^3 / 4096, by fun_prop, ?_,
      fun x => by unfold q; ring⟩
    dsimp only
    rw [show (2:ℂ)*(1/2) = 1 by ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (by norm_num))
      (pow_ne_zero _ (sub_ne_zero.mpr h1))) (by norm_num)
  · refine ⟨fun w => 8*w * (2*w - 1)^2 / 4096, by fun_prop, ?_,
      fun x => by unfold q; ring⟩
    dsimp only
    rw [show (2:ℂ)*(Complex.I/2) = Complex.I by ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (div_ne_zero hI h2))
      (pow_ne_zero _ (sub_ne_zero.mpr h1.symm))) (by norm_num)

lemma fixed_marks : rigid := by
  intro a b rev T h0 h1 hI z
  have ha : a ≠ 0 := by
    intro he
    simp [T, he] at h1
  have hb : b = 0 := by
    simpa [T, ha] using h0
  have ha1 : a = 1 := by
    have eq : a * (1/2) = 1 * (1/2) := by
      simpa [T, hb, star_div₀, map_ofNat] using h1
    exact mul_right_cancel₀ (by norm_num : (1/2:ℂ) ≠ 0) eq
  cases rev with
  | false => simp [T, hb, ha1]
  | true =>
    have he : -Complex.I / 2 = Complex.I / 2 := by
      simpa [T, hb, ha1, star_div₀, map_ofNat] using hI
    have hi := congrArg Complex.im he
    norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply] at hi

/-! ## Tilted barrier in upper half-space -/

lemma acceleration {x y : ℝ} (hy : 64*y^2 ≤ x^2 + 3) (hneg : x + y < 0) : x ≤ 1/2 := by
  by_contra! h
  have h2 : x^2 ≤ y^2 := by
    nlinarith [mul_nonneg (show 0 ≤ -y-x by linarith) (show 0 ≤ -y+x by linarith)]
  nlinarith

lemma tilt (d v e : ℝ → ℝ) (h0 : d 0 = 1) (hv : v 0 = 0)
    (hd : ∀ t, HasDerivAt d (v t) t) (hdv : ∀ t, HasDerivAt v (d t + e t) t)
    (he : ∀ t, 0 ≤ t → 64 * e t ^ 2 ≤ d t ^ 2 + 3) (t : ℝ) (ht : 0 ≤ t) :
    1 ≤ d t := by
  have cd : Continuous d := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun x => (hdv x).continuousAt
  have earlier (u : ℝ) (hu : 0 ≤ u) (low : d u < 1) : ∃ s ∈ Ioo 0 u, d s ≤ 1/2 := by
    have hu' : 0 < u := hu.lt_of_ne (by rintro rfl; linarith)
    obtain ⟨b, hb, eq⟩ := exists_hasDerivAt_eq_slope d v hu' cd.continuousOn (fun r _ => hd r)
    have hbv : v b < 0 := eq.trans_lt <|
      div_neg_of_neg_of_pos (by linarith) (by linarith)
    obtain ⟨s, hs, eq'⟩ := exists_hasDerivAt_eq_slope v (fun r => d r + e r) hb.1
      cv.continuousOn (fun r _ => hdv r)
    refine ⟨s, ⟨hs.1, hs.2.trans hb.2⟩, acceleration (he s hs.1.le) ?_⟩
    exact eq'.trans_lt (div_neg_of_neg_of_pos (by linarith) (by simpa using hb.1))
  by_contra! h
  obtain ⟨x, hx, hdx⟩ := earlier t ht h
  have compact : IsCompact (Icc 0 t ∩ {y | d y ≤ 1/2}) :=
    isCompact_Icc.inter_right (isClosed_le cd continuous_const)
  obtain ⟨a, ha⟩ := compact.exists_isLeast ⟨x, ⟨hx.1.le, hx.2.le⟩, hdx⟩
  obtain ⟨ha0, hat⟩ := ha.1.1
  obtain ⟨b, hb, hb'⟩ := earlier a ha0 (lt_of_le_of_lt ha.1.2 (by norm_num))
  exact hb.2.not_ge (ha.2 (show b ∈ _ from ⟨⟨hb.1.le, hb.2.le.trans hat⟩, hb'⟩))

lemma inside : cylinder := by
  intro d v e h0 hv hd hdv he t h w Y Z ht heq hy ht'
  have hl := tilt d v e h0 hv hd hdv he t ht
  have hw : 1 ≤ h-w := by linarith
  have hp : 0 < h-w := by linarith
  refine ⟨hl, by positivity, (div_le_iff₀ hp).mpr (by linarith), ?_⟩
  rw [div_pow, div_pow, ← add_div, div_le_iff₀ (by positivity)]
  refine ht'.trans ?_
  nlinarith [mul_nonneg (show 0 ≤ h-2*w by linarith) (show 0 ≤ 3*h-2*w by linarith)]

end

end OMA.S_mo_457971

open OMA.S_mo_457971

theorem OMA.solution : type_of% @OMA.S_mo_457971.main := by
  exact ⟨⟨table, actual_chart⟩, curved, marked, fixed_marks, inside⟩
