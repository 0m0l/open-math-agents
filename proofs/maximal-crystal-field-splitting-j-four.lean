import OMAStatements.S_maximal_crystal_field_splitting_j_four

-- Credit: @pankajarm
-- Problem formalized by @SpicyTrading after Mulak and Mulak.
-- We project out the top spin, using an explicit biquadratic identity.
open Matrix Finset
open scoped ComplexConjugate
open OMA.S_maximal_crystal_field_splitting_j_four
noncomputable section
namespace CrystalBound
abbrev I9 := Fin 9
abbrev M9 := Matrix I9 I9 ℂ
abbrev Vec := I9 → ℂ

def c (i : I9) : ℝ := (8 : ℕ).choose i.val
def signAt (i : I9) : ℂ := (-1) ^ i.val
def FlipReal (u : Vec) : Prop := ∀ i, conj (u i) = signAt i * u i.rev
def size (u : Vec) : ℝ := ∑ i, c i * Complex.normSq (u i)
def tp (u v : Vec) (d : Fin 17) : ℂ :=
  ∑ i : I9, ∑ j : I9, if i.val+j.val = d.val then
    (c i : ℂ) * c j * u i * v j else 0
def mass (u v : Vec) : ℝ :=
  ∑ d : Fin 17, Complex.normSq (tp u v d) / ((16 : ℕ).choose d.val : ℝ)

-- The product of two real spin vectors has squared top-component norm at least
-- 1/26 times the product of the squared norms. The remainder is a sum of
-- absolute squares in spins 0, 1, 2 and 3. The polynomial identity uses
-- only the conjugation symmetry, and is checked by ring below.
def residual (u v : Vec) : ℝ :=
      (85 / 3) * Complex.normSq ((1) * u 0 * v 8 + (-8) * u 1 * v 7 + (28) * u 2 * v 6 + (-56) * u 3 * v 5 + (70) * u 4 * v 4 + (-56) * u 5 * v 3 + (28) * u 6 * v 2 + (-8) * u 7 * v 1 + (1) * u 8 * v 0) +
      (1408 / 15) * Complex.normSq ((1) * u 0 * v 7 + (-7) * u 1 * v 6 + (21) * u 2 * v 5 + (-35) * u 3 * v 4 + (35) * u 4 * v 3 + (-21) * u 5 * v 2 + (7) * u 6 * v 1 + (-1) * u 7 * v 0) +
      (704 / 15) * Complex.normSq ((1) * u 0 * v 8 + (-6) * u 1 * v 7 + (14) * u 2 * v 6 + (-14) * u 3 * v 5 + (14) * u 5 * v 3 + (-14) * u 6 * v 2 + (6) * u 7 * v 1 + (-1) * u 8 * v 0) +
      (1408 / 15) * Complex.normSq ((1) * u 1 * v 8 + (-7) * u 2 * v 7 + (21) * u 3 * v 6 + (-35) * u 4 * v 5 + (35) * u 5 * v 4 + (-21) * u 6 * v 3 + (7) * u 7 * v 2 + (-1) * u 8 * v 1) +
      (6272 / 33) * Complex.normSq ((1) * u 0 * v 6 + (-6) * u 1 * v 5 + (15) * u 2 * v 4 + (-20) * u 3 * v 3 + (15) * u 4 * v 2 + (-6) * u 5 * v 1 + (1) * u 6 * v 0) +
      (6272 / 33) * Complex.normSq ((1) * u 0 * v 7 + (-5) * u 1 * v 6 + (9) * u 2 * v 5 + (-5) * u 3 * v 4 + (-5) * u 4 * v 3 + (9) * u 5 * v 2 + (-5) * u 6 * v 1 + (1) * u 7 * v 0) +
      (3136 / 99) * Complex.normSq ((1) * u 0 * v 8 + (-2) * u 1 * v 7 + (-8) * u 2 * v 6 + (34) * u 3 * v 5 + (-50) * u 4 * v 4 + (34) * u 5 * v 3 + (-8) * u 6 * v 2 + (-2) * u 7 * v 1 + (1) * u 8 * v 0) +
      (6272 / 33) * Complex.normSq ((1) * u 1 * v 8 + (-5) * u 2 * v 7 + (9) * u 3 * v 6 + (-5) * u 4 * v 5 + (-5) * u 5 * v 4 + (9) * u 6 * v 3 + (-5) * u 7 * v 2 + (1) * u 8 * v 1) +
      (6272 / 33) * Complex.normSq ((1) * u 2 * v 8 + (-6) * u 3 * v 7 + (15) * u 4 * v 6 + (-20) * u 5 * v 5 + (15) * u 6 * v 4 + (-6) * u 7 * v 3 + (1) * u 8 * v 2) +
      (784 / 3) * Complex.normSq ((1) * u 0 * v 5 + (-5) * u 1 * v 4 + (10) * u 2 * v 3 + (-10) * u 3 * v 2 + (5) * u 4 * v 1 + (-1) * u 5 * v 0) +
      392 * Complex.normSq ((1) * u 0 * v 6 + (-4) * u 1 * v 5 + (5) * u 2 * v 4 + (-5) * u 4 * v 2 + (4) * u 5 * v 1 + (-1) * u 6 * v 0) +
      (784 / 5) * Complex.normSq ((1) * u 0 * v 7 + (-2) * u 1 * v 6 + (-4) * u 2 * v 5 + (15) * u 3 * v 4 + (-15) * u 4 * v 3 + (4) * u 5 * v 2 + (2) * u 6 * v 1 + (-1) * u 7 * v 0) +
      (196 / 15) * Complex.normSq ((1) * u 0 * v 8 + (4) * u 1 * v 7 + (-26) * u 2 * v 6 + (36) * u 3 * v 5 + (-36) * u 5 * v 3 + (26) * u 6 * v 2 + (-4) * u 7 * v 1 + (-1) * u 8 * v 0) +
      (784 / 5) * Complex.normSq ((1) * u 1 * v 8 + (-2) * u 2 * v 7 + (-4) * u 3 * v 6 + (15) * u 4 * v 5 + (-15) * u 5 * v 4 + (4) * u 6 * v 3 + (2) * u 7 * v 2 + (-1) * u 8 * v 1) +
      392 * Complex.normSq ((1) * u 2 * v 8 + (-4) * u 3 * v 7 + (5) * u 4 * v 6 + (-5) * u 6 * v 4 + (4) * u 7 * v 3 + (-1) * u 8 * v 2) +
      (784 / 3) * Complex.normSq ((1) * u 3 * v 8 + (-5) * u 4 * v 7 + (10) * u 5 * v 6 + (-10) * u 6 * v 5 + (5) * u 7 * v 4 + (-1) * u 8 * v 3)

def high (u v : Vec) : ℝ :=
      130 * Complex.normSq ((1) * u 0 * v 0) +
      520 * Complex.normSq ((1) * u 0 * v 1 + (1) * u 1 * v 0) +
      (52 / 3) * Complex.normSq ((7) * u 0 * v 2 + (16) * u 1 * v 1 + (7) * u 2 * v 0) +
      728 * Complex.normSq ((1) * u 0 * v 3 + (4) * u 1 * v 2 + (4) * u 2 * v 1 + (1) * u 3 * v 0) +
      14 * Complex.normSq ((5) * u 0 * v 4 + (32) * u 1 * v 3 + (56) * u 2 * v 2 + (32) * u 3 * v 1 + (5) * u 4 * v 0) +
      (280 / 3) * Complex.normSq ((1) * u 0 * v 5 + (10) * u 1 * v 4 + (28) * u 2 * v 3 + (28) * u 3 * v 2 + (10) * u 4 * v 1 + (1) * u 5 * v 0) +
      (140 / 11) * Complex.normSq ((1) * u 0 * v 6 + (16) * u 1 * v 5 + (70) * u 2 * v 4 + (112) * u 3 * v 3 + (70) * u 4 * v 2 + (16) * u 5 * v 1 + (1) * u 6 * v 0) +
      (8 / 11) * Complex.normSq ((1) * u 0 * v 7 + (28) * u 1 * v 6 + (196) * u 2 * v 5 + (490) * u 3 * v 4 + (490) * u 4 * v 3 + (196) * u 5 * v 2 + (28) * u 6 * v 1 + (1) * u 7 * v 0) +
      (1 / 99) * Complex.normSq ((1) * u 0 * v 8 + (64) * u 1 * v 7 + (784) * u 2 * v 6 + (3136) * u 3 * v 5 + (4900) * u 4 * v 4 + (3136) * u 5 * v 3 + (784) * u 6 * v 2 + (64) * u 7 * v 1 + (1) * u 8 * v 0) +
      (8 / 11) * Complex.normSq ((1) * u 1 * v 8 + (28) * u 2 * v 7 + (196) * u 3 * v 6 + (490) * u 4 * v 5 + (490) * u 5 * v 4 + (196) * u 6 * v 3 + (28) * u 7 * v 2 + (1) * u 8 * v 1) +
      (140 / 11) * Complex.normSq ((1) * u 2 * v 8 + (16) * u 3 * v 7 + (70) * u 4 * v 6 + (112) * u 5 * v 5 + (70) * u 6 * v 4 + (16) * u 7 * v 3 + (1) * u 8 * v 2) +
      (280 / 3) * Complex.normSq ((1) * u 3 * v 8 + (10) * u 4 * v 7 + (28) * u 5 * v 6 + (28) * u 6 * v 5 + (10) * u 7 * v 4 + (1) * u 8 * v 3) +
      14 * Complex.normSq ((5) * u 4 * v 8 + (32) * u 5 * v 7 + (56) * u 6 * v 6 + (32) * u 7 * v 5 + (5) * u 8 * v 4) +
      728 * Complex.normSq ((1) * u 5 * v 8 + (4) * u 6 * v 7 + (4) * u 7 * v 6 + (1) * u 8 * v 5) +
      (52 / 3) * Complex.normSq ((7) * u 6 * v 8 + (16) * u 7 * v 7 + (7) * u 8 * v 6) +
      520 * Complex.normSq ((1) * u 7 * v 8 + (1) * u 8 * v 7) +
      130 * Complex.normSq ((1) * u 8 * v 8)

def energy (u : Vec) : ℝ :=
      1 * Complex.normSq (u 0) +
      8 * Complex.normSq (u 1) +
      28 * Complex.normSq (u 2) +
      56 * Complex.normSq (u 3) +
      70 * Complex.normSq (u 4) +
      56 * Complex.normSq (u 5) +
      28 * Complex.normSq (u 6) +
      8 * Complex.normSq (u 7) +
      1 * Complex.normSq (u 8)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 15000000 in
lemma cert (u v : Vec) (hu : FlipReal u) (hv : FlipReal v) :
    high u v = 5 * energy u * energy v + residual u v := by
  unfold FlipReal at hu hv
  have u0 : conj (u 0) = u 8 := by rw [hu 0]; norm_num [signAt, show (0 : Fin 9).rev = 8 by decide]
  have u1 : conj (u 1) = -u 7 := by rw [hu 1]; norm_num [signAt, show (1 : Fin 9).rev = 7 by decide]
  have u2 : conj (u 2) = u 6 := by rw [hu 2]; norm_num [signAt, show (2 : Fin 9).rev = 6 by decide]
  have u3 : conj (u 3) = -u 5 := by rw [hu 3]; norm_num [signAt, show (3 : Fin 9).rev = 5 by decide]
  have u4 : conj (u 4) = u 4 := by rw [hu 4]; norm_num [signAt, show (4 : Fin 9).rev = 4 by decide]
  have u5 : conj (u 5) = -u 3 := by rw [hu 5]; norm_num [signAt, show (5 : Fin 9).rev = 3 by decide]
  have u6 : conj (u 6) = u 2 := by rw [hu 6]; norm_num [signAt, show (6 : Fin 9).rev = 2 by decide]
  have u7 : conj (u 7) = -u 1 := by rw [hu 7]; norm_num [signAt, show (7 : Fin 9).rev = 1 by decide]
  have u8 : conj (u 8) = u 0 := by rw [hu 8]; norm_num [signAt, show (8 : Fin 9).rev = 0 by decide]
  have v0 : conj (v 0) = v 8 := by rw [hv 0]; norm_num [signAt, show (0 : Fin 9).rev = 8 by decide]
  have v1 : conj (v 1) = -v 7 := by rw [hv 1]; norm_num [signAt, show (1 : Fin 9).rev = 7 by decide]
  have v2 : conj (v 2) = v 6 := by rw [hv 2]; norm_num [signAt, show (2 : Fin 9).rev = 6 by decide]
  have v3 : conj (v 3) = -v 5 := by rw [hv 3]; norm_num [signAt, show (3 : Fin 9).rev = 5 by decide]
  have v4 : conj (v 4) = v 4 := by rw [hv 4]; norm_num [signAt, show (4 : Fin 9).rev = 4 by decide]
  have v5 : conj (v 5) = -v 3 := by rw [hv 5]; norm_num [signAt, show (5 : Fin 9).rev = 3 by decide]
  have v6 : conj (v 6) = v 2 := by rw [hv 6]; norm_num [signAt, show (6 : Fin 9).rev = 2 by decide]
  have v7 : conj (v 7) = -v 1 := by rw [hv 7]; norm_num [signAt, show (7 : Fin 9).rev = 1 by decide]
  have v8 : conj (v 8) = v 0 := by rw [hv 8]; norm_num [signAt, show (8 : Fin 9).rev = 0 by decide]
  apply Complex.ofReal_injective
  unfold high residual energy
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
  simp only [Complex.normSq_eq_conj_mul_self]
  simp only [map_mul, map_add, map_neg,
    map_one, map_ofNat, u0, u1, u2, u3, u4, u5, u6, u7, u8, v0, v1, v2, v3, v4, v5, v6, v7, v8]
  ring

-- The coordinates of a spin vector carry weights choose(8,i). On the tensor square, projection onto functions of i+j is weighted averaging on each antidiagonal.

set_option maxHeartbeats 3000000 in
lemma cVals : c 0 = 1 ∧ c 1 = 8 ∧ c 2 = 28 ∧ c 3 = 56 ∧ c 4 = 70 ∧
    c 5 = 56 ∧ c 6 = 28 ∧ c 7 = 8 ∧ c 8 = 1 := by
  norm_num [c, Nat.choose]

lemma size_eq (u : Vec) : size u = energy u := by
  norm_num [size, energy, Fin.sum_univ_succ, c, Nat.choose]
  ring!

set_option maxHeartbeats 3000000 in
lemma tp_diag (u v : Vec) (d : Fin 17) :
    tp u v d = ∑ i : I9, (if i.val ≤ d.val ∧ d.val < i.val + 9 then
      (c i : ℂ) * c (⟨(d.val-i.val)%9, Nat.mod_lt _ (by decide)⟩) *
       u i * v ⟨(d.val-i.val)%9, Nat.mod_lt _ (by decide)⟩ else 0) := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : i.val ≤ d.val ∧ d.val < i.val + 9
  · rw [if_pos e, Finset.sum_eq_single (⟨(d.val-i.val)%9, Nat.mod_lt _ (by decide)⟩ : I9)]
    · rw [if_pos (by simp only; omega)]
    · intro j _ hj
      rw [if_neg (by intro he; apply hj; ext; simp only; omega)]
    · simp
  · rw [if_neg e]
    exact Finset.sum_eq_zero fun j _ => if_neg (by omega)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 25000000 in
lemma mass_eq (u v : Vec) : 130 * mass u v = high u v := by
  unfold mass high
  apply Complex.ofReal_injective
  simp only [tp_diag, Fin.sum_univ_succ, Fintype.sum_empty]
  norm_num [c, Nat.choose]
  push_cast
  simp only [Complex.normSq_eq_conj_mul_self, map_mul, map_add, map_ofNat]
  ring

set_option maxHeartbeats 3000000 in
lemma mass_lower (u v : Vec) (hu : FlipReal u) (hv : FlipReal v) :
    size u * size v ≤ 26 * mass u v := by
  have hn : 0 ≤ residual u v := by
    unfold residual
    simp only [← Complex.sq_norm]
    positivity
  rw [size_eq, size_eq]
  linarith only [hn, cert u v hu hv, mass_eq u v]

-- Weighted Hermitian products for vectors and tensors in these coordinates.

def cw (i : I9) : ℂ := c i
def wt (i j : I9) : ℂ := cw i * cw j
def bin (k : Fin 17) : ℂ := (16 : ℕ).choose k.val
def tag (i j : I9) : Fin 17 := ⟨i.val + j.val, by omega⟩
def ip (u v : Vec) : ℂ := ∑ i, cw i * conj (u i) * v i
def frob (a b : M9) : ℂ := ∑ i, ∑ j, wt i j * conj (a i j) * b i j
def tensor (u v : Vec) : M9 := Matrix.of fun i j => u i * v j
def av (u v : Vec) : M9 := Matrix.of fun i j => tp u v (tag i j) / bin (tag i j)
def flat (F : Fin 17 → ℂ) : M9 := Matrix.of fun i j => F (tag i j)
lemma cw_star (i : I9) : conj (cw i) = cw i := by simp [cw]
lemma bin_star (i : Fin 17) : conj (bin i) = bin i := by simp [bin]
lemma wt_star (i j : I9) : conj (wt i j) = wt i j := by simp [wt,cw_star]
lemma bin_nz (k : Fin 17) : bin k ≠ 0 := by
  unfold bin
  exact_mod_cast (Nat.choose_pos (show k.val ≤ 16 by omega)).ne'
lemma ip_size (x : Vec) : ip x x = (size x : ℂ) := by
  simp [ip, size, cw, Complex.normSq_eq_conj_mul_self, mul_assoc]
lemma ip_conj (x y : Vec) : conj (ip x y) = ip y x := by
  simp only [ip, map_sum, map_mul, cw_star, starRingEnd_self_apply]
  exact sum_congr rfl fun i _ => by ring
lemma tensor_frob (x y u v : Vec) : frob (tensor x y) (tensor u v) = ip x u * ip y v := by
  simp only [frob, tensor, of_apply, ip, wt, map_mul, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
lemma frob_conj (a b : M9) : conj (frob a b) = frob b a := by
  simp only [frob, map_sum, map_mul, wt_star, starRingEnd_self_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
lemma frob_sub (a b c' : M9) : frob a (b - c') = frob a b - frob a c' := by
  simp only [frob, Matrix.sub_apply, mul_sub, sum_sub_distrib]
lemma frob_sub' (a b c' : M9) : frob (a - b) c' = frob a c' - frob b c' := by
  simp only [← frob_conj c', frob_sub, map_sub]
lemma frob_nn (a : M9) : 0 ≤ (frob a a).re := by
  have h : frob a a = ((∑ i, ∑ j, c i * c j * Complex.normSq (a i j) : ℝ) : ℂ) := by
    simp [frob, wt, cw, Complex.normSq_eq_conj_mul_self, mul_assoc]
  rw [h, Complex.ofReal_re]
  unfold c
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (Complex.normSq_nonneg _)

lemma diag_sum (f : I9 → I9 → ℂ) (g : Fin 17 → ℂ) :
    (∑ i, ∑ j, g (tag i j) * f i j) =
    ∑ k : Fin 17, g k * (∑ i, ∑ j, if i.val + j.val = k.val then f i j else 0) := by
  simp only [Finset.mul_sum, mul_ite, mul_zero]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (f := fun k j => if i.val + j.val = k.val then g k * f i j else 0)]
  refine sum_congr rfl fun j _ => ?_
  simp [show ∀ k, i.val + j.val = (k : Fin 17).val ↔ tag i j = k from
    fun k => ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩]

lemma proj_tensor (g : Fin 17 → ℂ) (u v : Vec) :
    frob (flat g) (tensor u v) = ∑ k, conj (g k) * tp u v k := by
  unfold tp
  rw [← diag_sum (fun i j => (c i : ℂ) * c j * u i * v j) (fun k => conj (g k))]
  simp only [frob, flat, tensor, wt, cw, of_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

-- Vandermonde gives the denominator of each average. Its squared length is mass.

set_option maxHeartbeats 5000000 in
lemma bin_sum (k : Fin 17) :
    (∑ i : I9, ∑ j : I9, if i.val + j.val = k.val then wt i j else 0) = bin k := by
  have h : (∑ i : I9, ∑ j : I9, if i.val + j.val = k.val then
      Nat.choose 8 i.val * Nat.choose 8 j.val else 0) = Nat.choose 16 k.val := by
    revert k
    decide +kernel
  simp only [wt, cw, c, bin]
  rw [← h]
  simp only [Nat.cast_sum, apply_ite (Nat.cast : ℕ → ℂ), Nat.cast_mul, Nat.cast_zero, Complex.ofReal_natCast]

lemma flat_flat (f g : Fin 17 → ℂ) :
    frob (flat f) (flat g) = ∑ k, conj (f k) * g k * bin k := by
  have hs := diag_sum wt (fun k => conj (f k) * g k)
  simp only [bin_sum] at hs
  rw [← hs]
  simp only [frob, flat, of_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma av_flat (u v : Vec) : av u v = flat (fun k => tp u v k / bin k) := rfl

lemma proj_orth (f : Fin 17 → ℂ) (u v : Vec) :
    frob (flat f) (av u v) = frob (flat f) (tensor u v) := by
  rw [av_flat, flat_flat, proj_tensor]
  refine sum_congr rfl fun k _ => ?_
  field_simp [bin_nz k]

lemma av_av (u v : Vec) : frob (av u v) (av u v) = (mass u v : ℂ) := by
  conv_lhs => lhs; rw [av_flat]
  rw [proj_orth, proj_tensor]
  simp only [mass, Complex.ofReal_sum, Complex.ofReal_div, Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_natCast, map_div₀, map_natCast, bin]
  exact sum_congr rfl fun k _ => by ring

lemma tp_comm (u v : Vec) (k : Fin 17) : tp u v k = tp v u k := by
  unfold tp
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Nat.add_comm]
  split <;> ring

lemma tp_diff (x y : Vec) (k : Fin 17) :
    tp (x + y) (x - y) k = tp x x k - tp y y k := by
  have h : tp (x+y) (x-y) k = tp x x k - tp x y k + tp y x k - tp y y k := by
    simp only [tp, ← sum_sub_distrib, ← sum_add_distrib, Pi.add_apply, Pi.sub_apply]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split <;> ring
  rw [h, tp_comm x y]
  ring

lemma av_diff (x y : Vec) :
    frob (av (x+y) (x-y)) (tensor x x - tensor y y) = (mass (x+y) (x-y) : ℂ) := by
  rw [← av_av, av_flat, flat_flat, frob_sub, proj_tensor, proj_tensor, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [tp_diff]
  field_simp [bin_nz k]

lemma pair_size (x y : Vec) (hx : size x = 1) (hy : size y = 1) (ho : ip x y = 0) :
    size (x+y) = 2 ∧ size (x-y) = 2 := by
  have ho' : ip y x = 0 := by rw [← ip_conj, ho, map_zero]
  have hf : ip (x+y) (x+y) = ip x x + ip x y + ip y x + ip y y := by
    simp only [ip, ← sum_add_distrib, Pi.add_apply, map_add]
    exact sum_congr rfl fun i _ => by ring
  have hg : ip (x-y) (x-y) = ip x x - ip x y - ip y x + ip y y := by
    simp only [ip, ← sum_sub_distrib, ← sum_add_distrib, Pi.sub_apply, map_sub]
    exact sum_congr rfl fun i _ => by ring
  simp only [ip_size, hx, hy, ho, ho', Complex.ofReal_one] at hf hg
  constructor
  · apply Complex.ofReal_injective; rw [hf]; norm_num
  · apply Complex.ofReal_injective; rw [hg]; norm_num

-- For two orthonormal real eigenvectors x,y we subtract the projection of xxᵀ−yyᵀ. Completing a square gives the sharp constant.

lemma frob_smul (a b : M9) (s : ℝ) : frob a (s • b) = (s : ℂ) * frob a b := by
  simp only [frob, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

lemma frob_smul' (a b : M9) (s : ℝ) : frob (s • a) b = (s : ℂ) * frob a b := by
  rw [← frob_conj, frob_smul, map_mul, Complex.conj_ofReal, frob_conj]

lemma matrix_bound (a : M9) (x y : Vec) (hx : size x = 1) (hy : size y = 1)
    (hr : FlipReal x) (hs : FlipReal y) (ho : ip x y = 0)
    (ht : ∀ g, frob (flat g) a = 0) (z : ℝ)
    (hz : frob (tensor x x - tensor y y) a = (z : ℂ)) :
    13 * z^2 ≤ 24 * (frob a a).re := by
  have hr' : FlipReal (x+y) := fun i => by
    simp only [Pi.add_apply, map_add, hr i, hs i, mul_add]
  have hs' : FlipReal (x-y) := fun i => by
    simp only [Pi.sub_apply, map_sub, hr i, hs i, mul_sub]
  have h := mass_lower _ _ hr' hs'
  obtain ⟨h1,h2⟩ := pair_size x y hx hy ho
  rw [h1,h2] at h
  have ho' : ip y x = 0 := by rw [← ip_conj, ho, map_zero]
  let b := tensor x x - tensor y y - av (x+y) (x-y)
  have hb : frob b b = 2 - (mass (x+y) (x-y) : ℂ) := by
    dsimp only [b]
    rw [frob_sub', frob_sub, frob_sub (av _ _), av_diff, av_av,
      ← frob_conj (av _ _) _, av_diff, Complex.conj_ofReal]
    simp only [frob_sub, frob_sub', tensor_frob, ip_size, hx, hy, ho, ho', Complex.ofReal_one]
    ring
  have hba : frob b a = (z : ℂ) := by
    dsimp only [b]; rw [frob_sub', hz, av_flat, ht, sub_zero]
  have hab : frob a b = (z : ℂ) := by rw [← frob_conj, hba, Complex.conj_ofReal]
  let s := (13:ℝ)/24*z
  have hv := frob_nn (a - s • b)
  rw [frob_sub, frob_sub', frob_sub', frob_smul', frob_smul', frob_smul, frob_smul,
     hb, hba, hab] at hv
  have ht' : 0 ≤ (frob a a).re - s*z - (s*z - s*(s*(2 - mass (x+y) (x-y)))) := by
    simpa [Complex.mul_re, Complex.mul_im] using hv
  dsimp only [s] at ht'
  nlinarith only [ht', mul_le_mul_of_nonneg_right h (sq_nonneg z)]

-- Reverse the second matrix index and absorb its alternating sign. Symmetry in these coordinates gives a real structure commuting with the field.

def d (i : I9) : ℂ := (Real.sqrt (c i) : ℂ)
lemma cpos (i : I9) : 0 < c i := by
  unfold c
  exact_mod_cast Nat.choose_pos (show i.val ≤ 8 by omega)
lemma cwnz (i : I9) : cw i ≠ 0 := by
  unfold cw
  exact_mod_cast (cpos i).ne'
lemma dnz (i : I9) : d i ≠ 0 := by
  unfold d
  exact_mod_cast (Real.sqrt_pos.mpr (cpos i)).ne'
lemma dsq (i : I9) : d i ^ 2 = cw i := by
  unfold d cw
  exact_mod_cast Real.sq_sqrt (cpos i).le
lemma cr (i : I9) : c i.rev = c i := by
  unfold c
  rw [show (i.rev).val = 8-i.val by simp only [Fin.rev]; omega, Nat.choose_symm (show i.val ≤ 8 by omega)]
lemma dr (i : I9) : d i.rev = d i := by simp [d, cr]
lemma dc (i : I9) : conj (d i) = d i := by simp [d]
lemma esq (i : I9) : signAt i ^ 2 = 1 := by
  unfold signAt; rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
lemma er (i : I9) : signAt i.rev = signAt i := by
  fin_cases i <;> norm_num [signAt, Fin.rev]
lemma ec (i : I9) : conj (signAt i) = signAt i := by simp [signAt]
lemma em (i : I9) : signAt i * signAt i = 1 := by rw [← sq, esq]
lemma en (i : I9) : signAt i ≠ 0 := by simp [signAt]

def transform (a : M9) : M9 := Matrix.of fun i j => signAt j * a i j.rev / (d i * d j)
def timeRev (u : Vec) : Vec := fun i => signAt i * conj (u i.rev)
def unscale (u : Vec) : Vec := fun i => u i / d i
def Regular (a : M9) : Prop := (∀ i j, transform a i j = transform a j i) ∧
  ∀ g, frob (flat g) (transform a) = 0

lemma timeRev_comm {a : M9} (ha : a.IsHermitian) (hr : Regular a) (i j : I9) :
    a i j.rev * signAt j = signAt i * conj (a i.rev j) := by
  have h := hr.1 i j
  simp only [transform, of_apply] at h
  rw [mul_comm (d j), div_left_inj' (mul_ne_zero (dnz _) (dnz _))] at h
  rw [show conj (a i.rev j) = a j i.rev from ha.apply _ _, mul_comm (a i j.rev), h]

lemma timeRev_mul {a : M9} (ha : a.IsHermitian) (hr : Regular a) (u : Vec) :
    a *ᵥ timeRev u = timeRev (a *ᵥ u) := by
  funext i
  simp only [mulVec, dotProduct, timeRev, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_bij' (fun j _ => j.rev) (fun j _ => j.rev)
    (by simp) (by simp) (by simp) (by simp) ?_
  intro j _
  have h := timeRev_comm ha hr i j.rev
  rw [Fin.rev_rev, er] at h
  rw [← mul_assoc, h, mul_assoc]

-- Within each eigenspace we can choose a unit vector fixed by time reversal.

lemma rev_add (x y : Vec) : timeRev (x+y) = timeRev x + timeRev y := by
  ext i : 1
  simp [timeRev, mul_add]
lemma rev_rev (x : Vec) : timeRev (timeRev x) = x := by
  funext i
  simp only [timeRev, map_mul, er, ec, Fin.rev_rev, starRingEnd_self_apply, ← mul_assoc, em, one_mul]
lemma rev_real (x : Vec) (r : ℝ) : timeRev (r • x) = r • timeRev x := by
  funext i
  simp only [timeRev, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

lemma eigen_real {a : M9} (ha : a.IsHermitian) (hr : Regular a) (j : I9) :
    ∃ z : Vec, z ≠ 0 ∧ timeRev z = z ∧ a *ᵥ z = ha.eigenvalues j • z := by
  let v := (ha.eigenvectorBasis j).ofLp
  have hv : a *ᵥ v = ha.eigenvalues j • v := ha.mulVec_eigenvectorBasis j
  have ht : a *ᵥ timeRev v = ha.eigenvalues j • timeRev v := by
    rw [timeRev_mul ha hr, hv, rev_real]
  by_cases h : v + timeRev v = 0
  · have he := eq_neg_of_add_eq_zero_right h
    have hn : v ≠ 0 := by
      intro hv0
      have hzero : ha.eigenvectorBasis j = 0 := by
        ext i
        exact congrFun hv0 i
      exact (ha.eigenvectorBasis.orthonormal.ne_zero j) hzero
    refine ⟨Complex.I • v, smul_ne_zero Complex.I_ne_zero hn, ?_, ?_⟩
    · have e : timeRev (Complex.I • v) = (-Complex.I) • timeRev v := by
        funext i
        simp only [timeRev, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_I]
        ring
      rw [e, he, neg_smul, smul_neg, neg_neg]
    · rw [Matrix.mulVec_smul, hv, smul_comm]
  · refine ⟨v+timeRev v, h, ?_, ?_⟩
    · rw [rev_add, rev_rev, add_comm]
    · rw [Matrix.mulVec_add, hv, ht, smul_add]

lemma flip_unscale (v : Vec) (hv : timeRev v = v) :
    FlipReal (unscale v) := by
  intro i
  have e := congrFun hv i.rev
  simp only [timeRev, Fin.rev_rev, er] at e
  simp only [unscale, map_div₀, dc, dr, ← e, ← mul_div_assoc, ← mul_assoc, em, one_mul]

lemma unscale_size (v : Vec) : size (unscale v) = ∑ i, Complex.normSq (v i) := by
  apply Complex.ofReal_injective
  rw [← ip_size, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [unscale, map_div₀, dc, ← dsq]
  field_simp [dnz i]

lemma eigen_unit {a : M9} (ha : a.IsHermitian) (hr : Regular a) (j : I9) :
    ∃ z : Vec, size (unscale z) = 1 ∧ timeRev z = z ∧ a *ᵥ z = ha.eigenvalues j • z := by
  obtain ⟨v, hn, ht, he⟩ := eigen_real ha hr j
  let s := ∑ i, Complex.normSq (v i)
  have hp : 0 < s := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨i, mem_univ _, Complex.normSq_pos.mpr hi⟩
  let r := (Real.sqrt s)⁻¹
  refine ⟨r • v, ?_, by rw [rev_real, ht], by rw [Matrix.mulVec_smul, he, smul_comm]⟩
  rw [unscale_size]
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.normSq_ofReal, ← mul_sum]
  change r * r * s = 1
  rw [← sq, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']

-- Evaluate the matrix inequality on the largest and smallest eigenvalues.

lemma ei_ip (x y : Vec) :
    ip (unscale x) (unscale y) = star x ⬝ᵥ y := by
  refine sum_congr rfl fun i _ => ?_
  simp only [unscale, map_div₀, dc, ← dsq, Pi.star_apply, Complex.star_def]
  field_simp [dnz i]

lemma tensor_transform (a : M9) (x y : Vec) (hy : timeRev y = y) :
    frob (tensor (unscale x) (unscale y)) (transform a) = star x ⬝ᵥ (a *ᵥ y) := by
  simp only [frob, dotProduct, mulVec, Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  refine Finset.sum_bij' (fun j _ => j.rev) (fun j _ => j.rev)
    (by simp) (by simp) (by simp) (by simp) ?_
  intro j _
  have e := congrFun hy j.rev
  simp only [timeRev, Fin.rev_rev, er] at e
  simp only [wt, tensor, transform, unscale, of_apply, map_mul, map_div₀, dc,
    ← dsq, Pi.star_apply, Complex.star_def]
  rw [← e]
  field_simp [dnz i, dnz j]

lemma tf_diag {a : M9} {x : Vec} (hx : size (unscale x) = 1)
    (hr : timeRev x = x) {l : ℝ} (he : a *ᵥ x = l • x) :
    frob (tensor (unscale x) (unscale x)) (transform a) = (l : ℂ) := by
  rw [tensor_transform _ _ _ hr, he, dotProduct_smul, ← ei_ip, ip_size, hx,
    Complex.ofReal_one, Complex.real_smul, mul_one]

lemma different_orth {a : M9} (ha : a.IsHermitian) {x y : Vec} {l m : ℝ}
    (hx : a *ᵥ x = l • x) (hy : a *ᵥ y = m • y) (h : l ≠ m) :
    ip (unscale x) (unscale y) = 0 := by
  rw [ei_ip]
  have hs : star (a *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (a *ᵥ y) := by
    rw [Matrix.star_mulVec, ha.eq, dotProduct_mulVec]
  rw [hx, hy, star_smul, star_trivial, smul_dotProduct, dotProduct_smul,
    Complex.real_smul, Complex.real_smul] at hs
  exact (mul_eq_mul_right_iff.mp hs).resolve_left (by exact_mod_cast h)

lemma transform_energy {a : M9} (ha : a.IsHermitian) :
    frob (transform a) (transform a) = (a * a).trace := by
  unfold Matrix.trace
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_bij' (fun j _ => j.rev) (fun j _ => j.rev)
    (by simp) (by simp) (by simp) (by simp) ?_
  intro j _
  simp only [wt, transform, of_apply, map_div₀, map_mul, dc, ec, ← dsq]
  rw [show conj (a i j.rev) = a j.rev i from ha.apply _ _]
  field_simp [dnz i, dnz j]
  ring_nf
  simp [esq]

open Unitary
lemma tr_sq {a : M9} (h : a.IsHermitian) :
    (a*a).trace = ((∑ i, h.eigenvalues i ^ 2 : ℝ) : ℂ) := by
  conv_lhs =>
    rw [h.spectral_theorem, ← map_mul, conjStarAlgAut_apply, trace_mul_cycle,
      coe_star_mul_self, one_mul, diagonal_mul_diagonal, trace_diagonal]
  simp [pow_two]

lemma upper_sq {a : M9} (ha : a.IsHermitian) (hr : Regular a) :
    13 * splitting ha ^ 2 ≤ 24 * ∑ i, ha.eigenvalues i ^ 2 := by
  obtain ⟨i, hi⟩ := Finite.exists_max ha.eigenvalues
  obtain ⟨j, hj⟩ := Finite.exists_min ha.eigenvalues
  have hu : (⨆ k, ha.eigenvalues k) = ha.eigenvalues i :=
    le_antisymm (ciSup_le hi) (le_ciSup (Set.finite_range _).bddAbove i)
  have hl : (⨅ k, ha.eigenvalues k) = ha.eigenvalues j :=
    le_antisymm (ciInf_le (Set.finite_range _).bddBelow j) (le_ciInf hj)
  rw [splitting, hu, hl]
  by_cases h : ha.eigenvalues i = ha.eigenvalues j
  · rw [h, sub_self, zero_pow (by decide), mul_zero]
    positivity
  obtain ⟨x, hx, ex, fx⟩ := eigen_unit ha hr i
  obtain ⟨y, hy, ey, fy⟩ := eigen_unit ha hr j
  have hz : frob (tensor (unscale x) (unscale x) - tensor (unscale y) (unscale y))
      (transform a) = ((ha.eigenvalues i - ha.eigenvalues j : ℝ) : ℂ) := by
    rw [frob_sub', tf_diag hx ex fx, tf_diag hy ey fy, Complex.ofReal_sub]
  have hq := matrix_bound _ _ _ hx hy (flip_unscale _ ex) (flip_unscale _ ey)
    (different_orth ha fx fy h) hr.2 _ hz
  rw [transform_energy ha, tr_sq ha, Complex.ofReal_re] at hq
  exact hq

-- In the binomial basis all generators are integral. The finite identities below check symmetry, the antidiagonal sums and a four-term expansion of an extremizer.
abbrev Table := I9 → I9 → ℤ
def rise (z : Table) : Table := fun i j =>
  if i.val < 8 then (8 - (i.val : ℤ)) * z (i+1) j else 0
def ladder (z : Table) : Table := fun i j =>
  (if 0 < i.val then (i.val : ℤ) * z (i-1) j else 0) -
  (if j.val < 8 then ((j.val : ℤ) + 1) * z i (j+1) else 0)
def first (k : ℕ) : Table := rise^[k] (fun i j => if i = j then 1 else 0)
def wave (k n : ℕ) : Table := ladder^[n] (first k)
def Zentry (z : Table) (i j : I9) : ℤ :=
  (-1) ^ j.val * (Nat.choose 8 i.val : ℤ) * z i j.rev
def shape (z : Table) (t : ℕ) : Prop :=
  (∀ i j : I9, Zentry z i j = Zentry z j i ∧
    (i.val + j.val ≠ t → Zentry z i j = 0)) ∧
  ∑ i : I9, ∑ j : I9, Zentry z i j = 0

instance shapeDec (z : Table) (t : ℕ) : Decidable (shape z t) := by
  unfold shape
  infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma tables2 : ∀ n : Fin 5, shape (wave 2 n.val) (6+n.val) := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma tables4 : ∀ n : Fin 9, shape (wave 4 n.val) (4+n.val) := by decide +kernel
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma tables6 : ∀ n : Fin 13, shape (wave 6 n.val) (2+n.val) := by decide +kernel

def tetr : Table := fun i j =>
  if i.val + 4 = j.val then
    (![840, 56, -28, 8, 12, 0, 0, 0, 0] : I9 → ℤ) i
  else if j.val + 4 = i.val then
    (![840, 56, -28, 8, 12, 0, 0, 0, 0] : I9 → ℤ) i.rev
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
lemma expansion : ∀ i j, 21555072000 * tetr i j =
   2286144000 * wave 4 0 i j + 23587200 * wave 6 2 i j +
   56700 * wave 4 8 i j + 13 * wave 6 10 i j := by decide +kernel

-- Transport the integer identities back to the original basis.
def fieldOf (z : Table) : M9 :=
  Matrix.of fun i j => d i * (z i j : ℂ) / d j

lemma tf_entry (z : Table) (i j : I9) :
    wt i j * transform (fieldOf z) i j = (Zentry z i j : ℂ) := by
  have ecw : (↑(Nat.choose 8 i.val) : ℂ) = cw i := by simp [cw, c]
  simp only [wt, transform, fieldOf, of_apply, Zentry, dr, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, ecw, ← dsq, signAt]
  field_simp [dnz i,dnz j]

lemma shape_regular {z : Table} {t : ℕ} (h : shape z t) : Regular (fieldOf z) := by
  constructor
  · intro i j
    apply mul_left_cancel₀ (show wt i j ≠ 0 from mul_ne_zero (cwnz _) (cwnz _))
    rw [tf_entry, (h.1 i j).1, show wt i j = wt j i from mul_comm _ _, tf_entry]
  · intro g
    let k : Fin 17 := ⟨t%17, Nat.mod_lt _ (by decide)⟩
    have e : (∑ i, ∑ j, (Zentry z i j : ℂ)) = 0 := by
      simpa only [Int.cast_sum, Int.cast_zero] using congrArg (Int.cast (R := ℂ)) h.2
    rw [← mul_zero (conj (g k)), ← e]
    simp only [frob, flat, of_apply, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mul_comm (wt i j), mul_assoc, tf_entry]
    by_cases hs : i.val + j.val = t
    · have ht : tag i j = k := by
        apply Fin.ext
        change i.val + j.val = t%17
        omega
      rw [ht]
    · simp [(h.1 i j).2 hs]

lemma regular_add {a b : M9} (ha : Regular a) (hb : Regular b) : Regular (a+b) := by
  have h : transform (a+b) = transform a + transform b := by
    ext i j : 2
    simp [transform, mul_add, add_div]
  constructor
  · simp only [h, Matrix.add_apply]
    exact fun i j => by rw [ha.1 i j,hb.1 i j]
  · intro g
    rw [h]
    have eqn : frob (flat g) (transform a + transform b) =
        frob (flat g) (transform a) + frob (flat g) (transform b) := by
      simp only [frob, Matrix.add_apply, mul_add, sum_add_distrib]
    rw [eqn,ha.2,hb.2,add_zero]

lemma regular_smul (r : ℂ) {a : M9} (ha : Regular a) : Regular (r • a) := by
  have h : transform (r • a) = r • transform a := by
    ext i j : 2
    simp only [transform, of_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro i j
    simp only [h, Matrix.smul_apply, ha.1 i j]
  · intro g
    rw [h]
    have e : frob (flat g) (r • transform a) = r * frob (flat g) (transform a) := by
      simp only [frob, Matrix.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [e,ha.2,mul_zero]

-- Conjugation by diag(sqrt(choose(8,i))) converts the integer shifts into the physical operators.

set_option maxHeartbeats 3000000 in
lemma j_up (i : I9) (h : i.val < 8) :
    Jplus i (i+1) * d (i+1) = ((8:ℂ) - i.val) * d i := by
  have he : ∀ x y a b : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ a → 0 ≤ b → x*y = a^2*b →
      Real.sqrt x * Real.sqrt y = a * Real.sqrt b := by
    intro x y a b hx hy ha hb hz
    rw [← Real.sqrt_mul hx, hz, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha]
  simp only [Jplus, of_apply, d]
  rw [if_pos (by omega)]
  norm_cast
  apply he
  all_goals fin_cases i <;> norm_num [c, Nat.choose, Fin.val_add] at *

set_option maxHeartbeats 3000000 in
lemma j_down (i : I9) (h : 0 < i.val) :
    Jminus i (i-1) * d (i-1) = (i.val : ℂ) * d i := by
  have hh : (i-1).val < 8 := by omega
  have e := j_up (i-1) hh
  rw [sub_add_cancel] at e
  have e' : Jminus i (i-1) = Jplus (i-1) i := by
    simp [Jminus, Jplus, Matrix.conjTranspose_apply, show (i-1).val+1 = i.val by omega]
  rw [e']
  apply mul_right_cancel₀ (dnz i)
  rw [mul_right_comm, e, mul_assoc, mul_assoc, ← sq, ← sq, dsq, dsq]
  all_goals fin_cases i <;> norm_num [cw, c, Nat.choose, Fin.val_sub] at *

lemma raise_mat (z : Table) : Jplus * fieldOf z = fieldOf (rise z) := by
  ext i j : 2
  rw [Matrix.mul_apply]
  by_cases h : i.val < 8
  · rw [sum_eq_single (i+1)]
    · simp only [fieldOf, of_apply, rise, if_pos h, Int.cast_mul, Int.cast_sub, Int.cast_ofNat,
        Int.cast_natCast]
      rw [← mul_div_assoc, ← mul_assoc, j_up i h]
      ring
    · intro b _ hb
      have e : i.val+1 ≠ b.val := by intro he; apply hb; apply Fin.ext; omega
      simp [Jplus, e]
    · simp
  · simp only [fieldOf, of_apply, rise, if_neg h, Int.cast_zero, mul_zero, zero_div]
    exact sum_eq_zero fun b _ => by simp [Jplus, show i.val + 1 ≠ b.val by omega]

lemma lower_left (z : Table) (i j : I9) :
    (Jminus * fieldOf z) i j =
    d i * (↑(if 0 < i.val then (i.val : ℤ) * z (i-1) j else 0) : ℂ) / d j := by
  rw [Matrix.mul_apply]
  by_cases h : 0 < i.val
  · rw [sum_eq_single (i-1)]
    · simp only [fieldOf, of_apply, if_pos h, Int.cast_mul, Int.cast_natCast]
      rw [← mul_div_assoc, ← mul_assoc, j_down i h]
      ring
    · intro b _ hb
      have e : b.val+1 ≠ i.val := by intro he; apply hb; apply Fin.ext; omega
      simp [Jminus, Jplus, e]
    · simp
  · simp only [if_neg h, Int.cast_zero, mul_zero, zero_div]
    exact sum_eq_zero fun b _ => by simp [Jminus, Jplus, show b.val + 1 ≠ i.val by omega]

lemma lower_right (z : Table) (i j : I9) :
    (fieldOf z * Jminus) i j =
    d i * (↑(if j.val < 8 then ((j.val : ℤ) + 1) * z i (j+1) else 0) : ℂ) / d j := by
  rw [Matrix.mul_apply]
  by_cases h : j.val < 8
  · rw [sum_eq_single (j+1)]
    · have ht := j_down (j+1) (by omega)
      rw [add_sub_cancel_right, show (j+1).val = j.val + 1 by omega, Nat.cast_add, Nat.cast_one] at ht
      simp only [fieldOf, of_apply, if_pos h, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast]
      field_simp [dnz j, dnz (j+1)]
      linear_combination (d i * (z i (j+1) : ℂ)) * ht
    · intro b _ hb
      have e : j.val+1 ≠ b.val := by intro he; apply hb; apply Fin.ext; omega
      simp [Jminus,Jplus,e]
    · simp
  · simp only [if_neg h, Int.cast_zero, mul_zero, zero_div]
    exact sum_eq_zero fun b _ => by simp [Jminus, Jplus, show j.val + 1 ≠ b.val by omega]

lemma wave_field (k n : ℕ) :
    (fun X : M9 => Jminus * X - X * Jminus)^[n] (Jplus^k) = fieldOf (wave k n) := by
  induction n with
  | zero =>
    simp only [wave, Function.iterate_zero_apply]
    induction k with
    | zero =>
      ext i j : 2
      simp only [first, Function.iterate_zero_apply, pow_zero, Matrix.one_apply, fieldOf, of_apply]
      by_cases e : i = j <;> simp [e,dnz]
    | succ k ih =>
      rw [pow_succ', ih, raise_mat]
      unfold first
      rw [Function.iterate_succ_apply']
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ext i j : 2
    simp only [Matrix.sub_apply, lower_left, lower_right]
    unfold wave
    rw [Function.iterate_succ_apply' ladder]
    simp only [fieldOf, of_apply, ladder, Int.cast_sub, mul_sub, sub_div]

-- Both constraints are linear, so they hold on the entire complex span.

lemma rank_regular {k : ℕ} {t : ℕ} (hs : ∀ n : Fin (2*k+1), shape (wave k n.val) (t+n.val))
    {a : M9} (ha : a ∈ V k) : Regular a := by
  unfold V at ha
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨n, rfl⟩ := hx
    dsimp only
    rw [wave_field]
    exact shape_regular (hs n)
  | zero =>
    constructor
    · simp [transform]
    · simp [transform, frob]
  | add _ _ _ _ ha hb => exact regular_add ha hb
  | smul r _ _ ha => exact regular_smul r ha

lemma reg_crystal {a : M9} (h : IsCrystalField a) : Regular a := by
  obtain ⟨b,hb,e,he,rfl⟩ := Submodule.mem_sup.mp h.2
  obtain ⟨d₁,h₁,d₂,h₂,rfl⟩ := Submodule.mem_sup.mp hb
  exact regular_add (regular_add (rank_regular (t:=6) tables2 h₁)
    (rank_regular (t:=4) tables4 h₂)) (rank_regular (t:=2) tables6 he)

lemma wave_in (k n : ℕ) (h : n < 2*k+1) : fieldOf (wave k n) ∈ V k := by
  rw [← wave_field]
  exact Submodule.subset_span (Set.mem_range_self (⟨n,h⟩ : Fin (2*k+1)))

lemma tetr_in : fieldOf tetr ∈ V 2 ⊔ V 4 ⊔ V 6 := by
  have e : fieldOf tetr =
      ((7/66 : ℂ) • fieldOf (wave 4 0) + (1/380160 : ℂ) • fieldOf (wave 4 8)) +
      ((13/11880 : ℂ) • fieldOf (wave 6 2) + (13/21555072000 : ℂ) • fieldOf (wave 6 10)) := by
    ext i j : 2
    have h := congrArg (Int.cast (R := ℂ)) (expansion i j)
    push_cast at h
    simp only [fieldOf, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination (d i / d j / 21555072000) * h
  rw [e]
  exact Submodule.add_mem_sup (Submodule.mem_sup_right
    ((V 4).add_mem ((V 4).smul_mem _ (wave_in 4 0 (by decide)))
      ((V 4).smul_mem _ (wave_in 4 8 (by decide)))))
    ((V 6).add_mem ((V 6).smul_mem _ (wave_in 6 2 (by decide)))
      ((V 6).smul_mem _ (wave_in 6 10 (by decide))))

-- The extremizer has trace of its square 43680. The two displayed eigenvectors already attain the bound.

lemma tetr_sym : (fieldOf tetr).IsHermitian := by
  have ht : ∀ i j : I9, (Nat.choose 8 i.val : ℤ) * tetr i j =
      (Nat.choose 8 j.val : ℤ) * tetr j i := by decide +kernel
  ext i j : 2
  simp only [conjTranspose_apply, fieldOf, of_apply, Complex.star_def, map_div₀,
    map_mul, dc, map_intCast]
  have h : cw i * (tetr i j : ℂ) = cw j * (tetr j i : ℂ) := by
    simpa [cw,c] using congrArg (Int.cast (R := ℂ)) (ht i j)
  rw [← dsq, ← dsq] at h
  field_simp [dnz i,dnz j]
  linear_combination -h

lemma tetr_tr : (fieldOf tetr * fieldOf tetr).trace = 43680 := by
  have hz : (∑ i, ∑ j, tetr i j * tetr j i) = 43680 := by decide +kernel
  have e := congrArg (Int.cast (R := ℂ)) hz
  push_cast at e
  rw [← e]
  unfold Matrix.trace
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, fieldOf, of_apply]
  refine sum_congr rfl fun j _ => ?_
  field_simp [dnz i, dnz j]

def outerPair : I9 → ℤ := fun i => if i.val = 0 ∨ i.val = 8 then 1 else 0
def center : I9 → ℤ := fun i => if i.val = 4 then 1 else 0
def liftV (w : I9 → ℤ) : Vec := fun i => d i * (w i : ℂ)

lemma field_action (z : Table) (v w : I9 → ℤ) (b : ℤ)
    (h : ∀ i, (∑ j, z i j * v j) = b * w i) :
    fieldOf z *ᵥ liftV v = (b : ℂ) • liftV w := by
  funext i
  have he := congrArg (Int.cast (R := ℂ)) (h i)
  push_cast at he
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, fieldOf, of_apply, liftV]
  rw [mul_left_comm, ← he, mul_sum]
  exact sum_congr rfl fun j _ => by field_simp [dnz j]

lemma tetr_pair (r : ℝ) (h : r^2 = 35) :
    24 * r ∈ Set.range tetr_sym.eigenvalues := by
  let x := liftV outerPair
  let y := liftV center
  have hx : fieldOf tetr *ᵥ x = (24:ℂ) • y := by
    simpa only [Int.cast_ofNat] using field_action tetr outerPair center 24 (by decide +kernel)
  have hy : fieldOf tetr *ᵥ y = (840:ℂ) • x := by
    simpa only [Int.cast_ofNat] using field_action tetr center outerPair 840 (by decide +kernel)
  let z : Vec := (r : ℂ) • x + y
  have hn : z ≠ 0 := by
    intro e
    have hz := congrFun e 4
    simp [z, x, y, liftV, center, outerPair, dnz] at hz
  have hv : fieldOf tetr *ᵥ z = ((24:ℂ) * r) • z := by
    have hs : (r:ℂ)^2 = 35 := by exact_mod_cast h
    dsimp only [z]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hx, hy, smul_add, smul_smul, smul_smul,
      mul_assoc, ← sq, hs, mul_comm (r : ℂ), add_comm]
    norm_num
  rw [← tetr_sym.spectrum_real_eq_range_eigenvalues]
  apply spectrum.of_algebraMap_mem ℂ
  rw [← Matrix.spectrum_toLpLin 2]
  apply Module.End.HasEigenvalue.mem_spectrum
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := WithLp.toLp 2 z)
  constructor
  · rw [Module.End.mem_eigenspace_iff, Matrix.toLpLin_apply, WithLp.ofLp_toLp, hv]
    simp [Algebra.algebraMap_eq_smul_one]
  · simpa using hn

lemma ratio_le {a : M9} (h : IsCrystalField a) :
    splitting h.1 / width h.1 ≤ Real.sqrt (216 / 13) := by
  have h1 := upper_sq h.1 (reg_crystal h)
  have h2 : width h.1 ^ 2 = 1/9 * ∑ i, h.1.eigenvalues i ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 216/13)
  by_cases hw : width h.1 = 0
  · rw [hw,div_zero]; exact Real.sqrt_nonneg _
  have hw' := lt_of_le_of_ne (show 0 ≤ width h.1 from Real.sqrt_nonneg _) (Ne.symm hw)
  rw [div_le_iff₀ hw']
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hw'.le)
  rw [mul_pow, hs, h2]
  linarith

lemma tetr_ratio : splitting tetr_sym / width tetr_sym = Real.sqrt (216 / 13) := by
  let r : ℝ := Real.sqrt 35
  have hr : r^2 = 35 := Real.sq_sqrt (by norm_num)
  obtain ⟨i, hi⟩ := tetr_pair r hr
  obtain ⟨j, hj⟩ := tetr_pair (-r) (by rw [neg_sq, hr])
  have hu := le_ciSup (Set.finite_range tetr_sym.eigenvalues).bddAbove i
  have hl := ciInf_le (Set.finite_range tetr_sym.eigenvalues).bddBelow j
  have hb : 48 * r ≤ splitting tetr_sym := by
    unfold splitting
    linarith
  have ht := tetr_tr
  rw [tr_sq tetr_sym] at ht
  have ht' : ∑ k, tetr_sym.eigenvalues k ^ 2 = 43680 := by exact_mod_cast ht
  have hw : width tetr_sym ^ 2 = 1/9 * 43680 := by
    rw [width, ht', Real.sq_sqrt (by norm_num)]
  have hp : 0 < width tetr_sym := by
    rw [width, ht']
    positivity
  refine le_antisymm (ratio_le ⟨tetr_sym, tetr_in⟩) ?_
  rw [le_div_iff₀ hp]
  apply le_trans _ hb
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 216/13), hw, mul_pow, hr]
  norm_num

lemma finish : IsGreatest
    {r : ℝ | ∃ (H : M9) (hH : IsCrystalField H), H ≠ 0 ∧ r = splitting hH.1 / width hH.1}
    (Real.sqrt (216/13)) := by
  constructor
  · refine ⟨fieldOf tetr, ⟨tetr_sym,tetr_in⟩, ?_, tetr_ratio.symm⟩
    intro e
    have h := tetr_tr
    rw [e, zero_mul, Matrix.trace_zero] at h
    norm_num at h
  · rintro _ ⟨a,h,_,rfl⟩
    exact ratio_le h
end CrystalBound
end

theorem OMA.solution : type_of% @OMA.S_maximal_crystal_field_splitting_j_four.main :=
  CrystalBound.finish
