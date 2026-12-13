import OMAStatements.S_mo_104444

-- Credit: @WahajAB

/-!
# Montgomery's problem via character sums for a single box of cubics

A reciprocal pair of unit roots of two cubics from the box yields a
common root of the first cubic and the reverse of the second. Their
Bézout matrix has a Hankel adjugate. This gives a progression without
dividing by any matrix entry. The asymmetric box forces a nonzero
determinant, independently of the modulus and both root positions.

The three estimates below concern the first moment of the root count
and cancellation in two disjoint families of Dirichlet characters.
In the latter two the summands are squares, not absolute squares.
The cutoffs need not agree. All three estimates remain hypotheses.

The source is https://mathoverflow.net/questions/104444. For the Bézout
adjugate identity see N. Coxon, arXiv:1412.6011, Lemma 4.6. The
2026-12-12 09:10 UTC note at https://lefttosolve.com/p/mo-104444
also proposes the scaled adjugate viewpoint.
-/

namespace OMA.R_mo_104444_R3

open OMA.S_mo_104444
open scoped Classical

/-- One cubic at a time: a lower bound on the total number of unit roots. -/
def H1 : Prop :=
  ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], 1 < N → ¬ N.Prime → N₀ ≤ N →
    let h := 4 * ⌈(N : ℝ) ^ ((1 : ℝ) / 6)⌉₊
    let roots := Finset.univ.filter (fun t : (Fin 4 → Fin h) × ZMod N =>
      (↑(t.1 0).val : ZMod N) + ↑(t.1 1).val * t.2 + ↑(t.1 2).val * t.2 ^ 2 +
        ↑(6*h + (t.1 3).val) * t.2 ^ 3 = 0)
    let W := fun χ : DirichletCharacter ℂ N => ∑ t ∈ roots, χ t.2
    (N.totient : ℝ) * h ^ 4 ≤ 2 * N * (W 1).re

/-- A one-sided second moment estimate for primitive nonprincipal characters. -/
def H2 : Prop :=
  ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], 1 < N → ¬ N.Prime → N₀ ≤ N →
    let h := 4 * ⌈(N : ℝ) ^ ((1 : ℝ) / 6)⌉₊
    let roots := Finset.univ.filter (fun t : (Fin 4 → Fin h) × ZMod N =>
      (↑(t.1 0).val : ZMod N) + ↑(t.1 1).val * t.2 + ↑(t.1 2).val * t.2 ^ 2 +
        ↑(6*h + (t.1 3).val) * t.2 ^ 3 = 0)
    let W := fun χ : DirichletCharacter ℂ N => ∑ t ∈ roots, χ t.2
    let P := Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ ≠ 1 ∧ χ.IsPrimitive)
    (-((N.totient : ℝ) ^ 2 * h ^ 8) ≤ 10 * (N : ℝ) ^ 2 * (∑ χ ∈ P, W χ ^ 2).re)

/-- The same scale for the imprimitive nonprincipal contribution. -/
def H3 : Prop :=
  ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], 1 < N → ¬ N.Prime → N₀ ≤ N →
    let h := 4 * ⌈(N : ℝ) ^ ((1 : ℝ) / 6)⌉₊
    let roots := Finset.univ.filter (fun t : (Fin 4 → Fin h) × ZMod N =>
      (↑(t.1 0).val : ZMod N) + ↑(t.1 1).val * t.2 + ↑(t.1 2).val * t.2 ^ 2 +
        ↑(6*h + (t.1 3).val) * t.2 ^ 3 = 0)
    let W := fun χ : DirichletCharacter ℂ N => ∑ t ∈ roots, χ t.2
    let I := Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ ≠ 1 ∧ ¬ χ.IsPrimitive)
    (-((N.totient : ℝ) ^ 2 * h ^ 8) ≤ 10 * (N : ℝ) ^ 2 * (∑ χ ∈ I, W χ ^ 2).re)

/-- Orthogonality counts ordered pairs with reciprocal second coordinates. -/
lemma reciprocal {N : ℕ} [NeZero N] {ι : Type} (S : Finset (ι × ZMod N))
    (W : DirichletCharacter ℂ N → ℂ) (hw : ∀ χ, W χ = ∑ t ∈ S, χ t.2)
    (hp : 0 < (∑ χ, W χ ^ 2).re) :
    ∃ u ∈ S, ∃ v ∈ S, u.2 * v.2 = 1 := by
  by_contra! h
  have hz : (∑ χ, W χ ^ 2) = 0 := by
    simp only [hw, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun v hv => ?_
    simp_rw [← map_mul]
    exact DirichletCharacter.sum_characters_eq_zero ℂ (h v hv u hu)
  rw [hz, Complex.zero_re] at hp
  exact lt_irrefl _ hp

private lemma principal_real {N : ℕ} [NeZero N] {ι : Type} (S : Finset (ι × ZMod N)) :
    (∑ t ∈ S, (1 : DirichletCharacter ℂ N) t.2).im = 0 := by
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases h : IsUnit t.2
  · rw [MulChar.one_apply h, Complex.one_im]
  · rw [MulChar.map_nonunit _ h, Complex.zero_im]

private lemma split_moment {N : ℕ} [NeZero N] (W : DirichletCharacter ℂ N → ℂ) :
    (∑ χ, W χ ^ 2) =
      W 1 ^ 2 +
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ ≠ 1 ∧ χ.IsPrimitive),
        W χ ^ 2) +
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ ≠ 1 ∧ ¬ χ.IsPrimitive),
        W χ ^ 2) := by
  have hp : W 1 ^ 2 =
      ∑ χ : DirichletCharacter ℂ N, if χ = 1 then W χ ^ 2 else 0 := by simp
  rw [hp, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun χ _ => ?_
  by_cases hx : χ = 1
  · simp [hx]
  by_cases hy : χ.IsPrimitive <;> simp [hx, hy]

private lemma positive_total {N : ℕ} [NeZero N] {h : ℕ} (hh : 0 < h)
    (W : DirichletCharacter ℂ N → ℂ) (hr : (W 1).im = 0)
    (hp : (N.totient : ℝ) * h ^ 4 ≤ 2 * N * (W 1).re)
    (hP : -((N.totient : ℝ) ^ 2 * h ^ 8) ≤ 10 * (N : ℝ) ^ 2 *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ ≠ 1 ∧ χ.IsPrimitive),
        W χ ^ 2).re)
    (hI : -((N.totient : ℝ) ^ 2 * h ^ 8) ≤ 10 * (N : ℝ) ^ 2 *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ ≠ 1 ∧ ¬ χ.IsPrimitive),
        W χ ^ 2).re) :
    0 < (∑ χ, W χ ^ 2).re := by
  rw [split_moment, Complex.add_re, Complex.add_re, pow_two (W 1), Complex.mul_re, hr]
  have ht := Nat.totient_pos.mpr (NeZero.pos N)
  have hq := pow_le_pow_left₀ (by positivity) hp 2
  have hv : 0 < (N.totient : ℝ) ^ 2 * (h : ℝ) ^ 8 := by positivity
  by_contra! hz
  have hz' := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (N : ℝ)) hz
  linarith only [hP, hI, hq, hv, hz']

/-- The rows of the Bézout matrix annihilate the shared root vector. -/
private lemma bezout_kernel {R : Type} [CommRing R]
    (a b c d e f g j r : R) (hF : a + b*r + c*r^2 + d*r^3 = 0)
    (hG : e + f*r + g*r^2 + j*r^3 = 0) :
    let A := b*e - a*f
    let B := c*e - a*g
    let C := d*e - a*j
    let D := C + (c*f - b*g)
    let E := d*f - b*j
    let F := d*g - c*j
    (A + B*r + C*r^2 = 0) ∧ (B + D*r + E*r^2 = 0) ∧ (C + E*r + F*r^2 = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (b + c*r + d*r^2) * hG - (f + g*r + j*r^2) * hF
  · linear_combination (c + d*r) * hG - (g + j*r) * hF
  · linear_combination d * hG - j * hF

private lemma reverse_kernel {R : Type} [CommRing R] (j g f e r s : R)
    (hs : j + g*s + f*s^2 + e*s^3 = 0) (hrs : r*s = 1) :
    e + f*r + g*r^2 + j*r^3 = 0 := by
  calc
    _ = e*(r*s)^3 + f*r*(r*s)^2 + g*r^2*(r*s) + j*r^3 := by rw [hrs]; ring
    _ = (j + g*s + f*s^2 + e*s^3) * r^3 := by ring
    _ = 0 := by rw [hs, zero_mul]

/-- No cofactor need be a unit: this works over every commutative ring. -/
private lemma adj_progression {R : Type} [CommRing R] (A B C D E F r : R)
    (hP : B*E - C*D = A*F - C^2) (k₀ : A + B*r + C*r^2 = 0)
    (k₁ : B + D*r + E*r^2 = 0) (k₂ : C + E*r + F*r^2 = 0) :
    C*E - B*F = (D*F - E^2)*r ∧ B*E - C*D = (D*F - E^2)*r^2 ∧
    B*C - A*E = (D*F - E^2)*r^3 ∧ A*D - B^2 = (D*F - E^2)*r^4 := by
  have h₁ : C*E - B*F = (D*F - E^2)*r := by linear_combination E*k₂ - F*k₁
  have h₂ : B*E - C*D = (D*F - E^2)*r^2 := by
    rw [hP, pow_two r, ← mul_assoc, ← h₁]
    linear_combination F*k₀ - C*k₂
  have h₃ : B*C - A*E = (D*F - E^2)*r^3 := by
    rw [show (3 : ℕ) = 2+1 by rfl, pow_succ r 2, ← mul_assoc, ← h₂]
    linear_combination C*k₁ - E*k₀
  refine ⟨h₁, h₂, h₃, ?_⟩
  rw [show (4 : ℕ) = 2+2 by rfl, pow_add r 2 2, ← mul_assoc, ← h₂]
  linear_combination D*k₀ - B*k₁

private lemma adj_det (A B C D E F : ℤ) (hP : B*E - C*D = A*F - C^2) :
    hankelDet ![D*F-E^2, C*E-B*F, B*E-C*D, B*C-A*E, A*D-B^2] =
      (A*(D*F-E^2) + B*(C*E-B*F) + C*(B*E-C*D))^2 := by
  have h :
      Matrix.det !![A*D-B^2, B*C-A*E, B*E-C*D;
                    B*C-A*E, A*F-C^2, C*E-B*F;
                    B*E-C*D, C*E-B*F, D*F-E^2] =
        (A*(D*F-E^2) + B*(C*E-B*F) + C*(B*E-C*D))^2 := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
    ring
  rw [← hP] at h
  exact h

private lemma off_bound {a b c d L : ℤ} (ha : 0 ≤ a ∧ a ≤ L) (hb : 0 ≤ b ∧ b ≤ 7*L)
    (hc : 0 ≤ c ∧ c ≤ L) (hd : 0 ≤ d ∧ d ≤ L) :
    |a*b - c*d| ≤ 8*L^2 := by
  have hl := ha.1.trans ha.2
  have hx := mul_le_mul ha.2 hb.2 hb.1 hl
  have hy := mul_le_mul hc.2 hd.2 hd.1 hl
  have hx' := mul_nonneg ha.1 hb.1
  have hy' := mul_nonneg hc.1 hd.1
  rw [abs_le]
  constructor <;> linarith [sq_nonneg L]

private lemma minor_bound {a b c d L : ℤ} {x y z w : ℤ}
    (ha : |a| ≤ x*L) (hb : |b| ≤ y*L) (hc : |c| ≤ z*L) (hd : |d| ≤ w*L) :
    |a*b - c*d| ≤ (x*y + z*w)*L^2 := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hx := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hy := mul_le_mul hc hd (abs_nonneg _) ((abs_nonneg _).trans hc)
  linarith only [hx,hy]

/-- The central diagonal dominates the four off-antidiagonal entries. -/
private lemma adj_bounds {A B C D E F L : ℤ} (hl : 0 < L)
    (hA : |A| ≤ 8*L) (hB : |B| ≤ 8*L) (hC : 30*L ≤ C ∧ C ≤ 50*L)
    (hD : 30*L ≤ D ∧ D ≤ 50*L) (hE : |E| ≤ 8*L) (hF : |F| ≤ 8*L) :
    (A*(D*F-E^2) + B*(C*E-B*F) + C*(B*E-C*D)) < 0 ∧
    (∀ i : Fin 5, |![D*F-E^2, C*E-B*F, B*E-C*D, B*C-A*E, A*D-B^2] i| ≤ 3000*L^2) := by
  have c₀ : 0 ≤ C := by linarith [hC.1]
  have d₀ : 0 ≤ D := by linarith [hD.1]
  have c₁ : |C| ≤ 50*L := by rw [abs_of_nonneg c₀]; exact hC.2
  have d₁ : |D| ≤ 50*L := by rw [abs_of_nonneg d₀]; exact hD.2
  have X := minor_bound d₁ hF hE hE
  have Y := minor_bound c₁ hE hB hF
  have Z := minor_bound hB hE c₁ d₁
  have V := minor_bound hB c₁ hA hE
  have W := minor_bound hA d₁ hB hB
  rw [← pow_two] at X W
  constructor
  · have hCD := mul_le_mul hC.1 hD.1 (by positivity) c₀
    have hBE : B*E ≤ (8*L)*(8*L) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hB hE (abs_nonneg _) (by positivity))
    have hz : 836 * L^2 ≤ -(B*E - C*D) := by linarith only [hCD,hBE]
    have hCZ := mul_le_mul hC.1 hz (by positivity) c₀
    have hAX : A*(D*F-E^2) ≤ (8*L)*((50*8+8*8)*L^2) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hA X (abs_nonneg _) (by positivity))
    have hBY : B*(C*E-B*F) ≤ (8*L)*((50*8+8*8)*L^2) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hB Y (abs_nonneg _) (by positivity))
    linarith only [hCZ,hAX,hBY,show 0 < L^3 by positivity]
  · intro i
    fin_cases i
    · exact X.trans (by linarith only [sq_nonneg L])
    · exact Y.trans (by linarith only [sq_nonneg L])
    · exact Z.trans (by linarith only [sq_nonneg L])
    · exact V.trans (by linarith only [sq_nonneg L])
    · exact W.trans (by linarith only [sq_nonneg L])

private lemma make_progression {N : ℕ} {L a b c d e f g j : ℤ}
    (hl : 0 < L) (ha : 0 ≤ a ∧ a ≤ L) (hb : 0 ≤ b ∧ b ≤ L) (hc : 0 ≤ c ∧ c ≤ L)
    (hd : 6*L ≤ d ∧ d ≤ 7*L) (he : 6*L ≤ e ∧ e ≤ 7*L)
    (hf : 0 ≤ f ∧ f ≤ L) (hg : 0 ≤ g ∧ g ≤ L) (hj : 0 ≤ j ∧ j ≤ L)
    (r s : ZMod N) (hrs : r*s = 1)
    (hr : (a : ZMod N) + b*r + c*r^2 + d*r^3 = 0)
    (hs : (j : ZMod N) + g*s + f*s^2 + e*s^3 = 0) :
    ∃ v : Fin 5 → ℤ, (∃ p m : ZMod N, ∀ i : Fin 5, (v i : ZMod N) = p*m^(i : ℕ)) ∧
      (∀ i : Fin 5, |v i| ≤ 3000*L^4) ∧ hankelDet v ≠ 0 := by
  let A := b*e - a*f
  let B := c*e - a*g
  let C := d*e - a*j
  let D := C + (c*f - b*g)
  let E := d*f - b*j
  let F := d*g - c*j
  let v : Fin 5 → ℤ := ![D*F-E^2, C*E-B*F, B*E-C*D, B*C-A*E, A*D-B^2]
  have hP : B*E-C*D = A*F-C^2 := by dsimp [A,B,C,D,E,F]; ring
  have he' : 0 ≤ e ∧ e ≤ 7*L := ⟨by linarith [he.1], he.2⟩
  have hd' : 0 ≤ d ∧ d ≤ 7*L := ⟨by linarith [hd.1], hd.2⟩
  have hA : |A| ≤ 8*L^2 := off_bound hb he' ha hf
  have hB : |B| ≤ 8*L^2 := off_bound hc he' ha hg
  have hE : |E| ≤ 8*L^2 := by dsimp [E]; rw [mul_comm d f]; exact off_bound hf hd' hb hj
  have hF : |F| ≤ 8*L^2 := by dsimp [F]; rw [mul_comm d g]; exact off_bound hg hd' hc hj
  have hx := mul_le_mul hd.1 he.1 (by positivity) hd'.1
  have hy := mul_le_mul hd.2 he.2 he'.1 (by positivity)
  have hz := mul_le_mul ha.2 hj.2 hj.1 hl.le
  have hC : 30*L^2 ≤ C ∧ C ≤ 50*L^2 := by
    dsimp [C]
    constructor <;> linarith only [hx,hy,hz,mul_nonneg ha.1 hj.1,sq_nonneg L]
  have hD : 30*L^2 ≤ D ∧ D ≤ 50*L^2 := by
    dsimp [D,C]
    constructor <;> linarith only [hx,hy,hz,mul_nonneg ha.1 hj.1,sq_nonneg L,
      mul_le_mul hc.2 hf.2 hf.1 hl.le, mul_le_mul hb.2 hg.2 hg.1 hl.le,
      mul_nonneg hc.1 hf.1, mul_nonneg hb.1 hg.1]
  obtain ⟨hdet, hsize⟩ := adj_bounds (by positivity) hA hB hC hD hE hF
  refine ⟨v, ?_, ?_, ?_⟩
  · have k :
        ((A : ZMod N) + B*r + C*r^2 = 0) ∧
        ((B : ZMod N) + D*r + E*r^2 = 0) ∧
        ((C : ZMod N) + E*r + F*r^2 = 0) := by
      dsimp [A,B,C,D,E,F]
      push_cast
      exact bezout_kernel _ _ _ _ _ _ _ _ _ hr (reverse_kernel _ _ _ _ _ _ hs hrs)
    have hP' : (B : ZMod N)*E-C*D = A*F-C^2 := by
      have hz := congrArg (fun z : ℤ => (z : ZMod N)) hP
      simpa only [Int.cast_mul, Int.cast_sub, Int.cast_pow] using hz
    obtain ⟨q₁,q₂,q₃,q₄⟩ := adj_progression _ _ _ _ _ _ _ hP' k.1 k.2.1 k.2.2
    refine ⟨(D : ZMod N)*F-E^2,r,?_⟩
    intro i
    fin_cases i <;> simp [v, Matrix.cons_val, q₁,q₂,q₃,q₄]
  · intro i
    exact (hsize i).trans_eq (by ring)
  · dsimp only [v]
    rw [adj_det _ _ _ _ _ _ hP]
    exact pow_ne_zero _ hdet.ne

private lemma from_roots {N h : ℕ} [NeZero N] (hh : 0 < h)
    (u v : (Fin 4 → Fin h) × ZMod N) (hrs : u.2 * v.2 = 1)
    (hu : (↑(u.1 0).val : ZMod N) + ↑(u.1 1).val * u.2 + ↑(u.1 2).val * u.2 ^ 2 +
      ↑(6*h + (u.1 3).val) * u.2 ^ 3 = 0)
    (hv : (↑(v.1 0).val : ZMod N) + ↑(v.1 1).val * v.2 + ↑(v.1 2).val * v.2 ^ 2 +
      ↑(6*h + (v.1 3).val) * v.2 ^ 3 = 0) :
    ∃ a : Fin 5 → ℤ, (∃ c m : ZMod N, ∀ i : Fin 5, (a i : ZMod N) = c*m^(i : ℕ)) ∧
      (∀ i : Fin 5, |a i| ≤ 3000*(h : ℤ)^4) ∧ hankelDet a ≠ 0 := by
  have lo (i : Fin h) : 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ h := by omega
  have hi (i : Fin h) : 6*(h : ℤ) ≤ ((6*h+i.val : ℕ) : ℤ) ∧
      ((6*h+i.val : ℕ) : ℤ) ≤ 7*(h : ℤ) := by omega
  apply make_progression (by exact_mod_cast hh) (lo (u.1 0)) (lo (u.1 1)) (lo (u.1 2))
    (hi (u.1 3)) (hi (v.1 3)) (lo (v.1 2)) (lo (v.1 1)) (lo (v.1 0)) u.2 v.2 hrs
  · simpa only [Int.cast_natCast] using hu
  · simpa only [Int.cast_natCast] using hv

private lemma height {N : ℕ} (hn : 1 < N) :
    let h := 4 * ⌈(N : ℝ) ^ ((1 : ℝ) / 6)⌉₊
    0 < h ∧ 3000 * (h : ℝ)^4 ≤ 12288000 * (N : ℝ)^((2 : ℝ)/3) := by
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn.le
  have hx := Real.one_le_rpow hn' (show (0 : ℝ) ≤ 1/6 by norm_num)
  let x := (N : ℝ) ^ ((1 : ℝ)/6)
  have hy : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr (lt_of_lt_of_le zero_lt_one hx)
  refine ⟨Nat.mul_pos (by decide) hy, ?_⟩
  have hc : ((4 * ⌈x⌉₊ : ℕ) : ℝ) ≤ 8*x := by
    push_cast
    have h₁ : 1 ≤ x := hx
    linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]
  calc
    _ ≤ (3000 : ℝ) * (8*x)^4 := by gcongr
    _ = 12288000 * x^4 := by ring
    _ = 12288000 * (N : ℝ)^((2 : ℝ)/3) := by
      dsimp [x]
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_104444.main := by
  rintro ⟨n₁,h₁⟩ ⟨n₂,h₂⟩ ⟨n₃,h₃⟩
  let U := n₁ + n₂ + n₃
  let C : ℝ := 12288000 + U
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro N hn hp
  have hn' : 1 ≤ (N : ℝ) := by exact_mod_cast hn.le
  have hc : 0 < C := by dsimp [C]; positivity
  by_cases hsmall : N < U
  · have hnU : (N : ℝ) ≤ C := by
      have hv : (N : ℝ) ≤ U := by exact_mod_cast hsmall.le
      dsimp [C]
      linarith
    have hb : (N : ℝ) ≤ C * (N : ℝ) ^ ((2 : ℝ) / 3) :=
      hnU.trans (le_mul_of_one_le_right hc.le (Real.one_le_rpow hn' (by norm_num)))
    refine ⟨![0,0,(N : ℤ),0,0], ⟨0,0,?_⟩, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [Matrix.cons_val]
    · intro i
      have hz := le_trans (show (0:ℝ) ≤ N by positivity) hb
      fin_cases i <;> simp [Matrix.cons_val,hb,hz]
    · have hn₀ : N ≠ 0 := by omega
      simp [hankelDet, Matrix.det_fin_three, Matrix.cons_val, hn₀]
  let _ : NeZero N := ⟨by omega⟩
  let h := 4 * ⌈(N : ℝ) ^ ((1 : ℝ) / 6)⌉₊
  let roots := Finset.univ.filter (fun t : (Fin 4 → Fin h) × ZMod N =>
    (↑(t.1 0).val : ZMod N) + ↑(t.1 1).val * t.2 + ↑(t.1 2).val * t.2 ^ 2 +
      ↑(6*h + (t.1 3).val) * t.2 ^ 3 = 0)
  let W := fun χ : DirichletCharacter ℂ N => ∑ t ∈ roots, χ t.2
  obtain ⟨hh,hsize⟩ := height hn
  have he := positive_total hh W (principal_real roots) (h₁ N hn hp (by dsimp [U] at hsmall; omega))
    (h₂ N hn hp (by dsimp [U] at hsmall; omega)) (h₃ N hn hp (by dsimp [U] at hsmall; omega))
  obtain ⟨u,hu,v,hv,hrs⟩ := reciprocal roots W (fun _ => rfl) he
  obtain ⟨a,ha,hb,hd⟩ := from_roots hh u v hrs (Finset.mem_filter.mp hu).2
    (Finset.mem_filter.mp hv).2
  refine ⟨a,ha,?_,hd⟩
  intro i
  have hb' : (|a i| : ℝ) ≤ 3000 * (h : ℝ)^4 := by exact_mod_cast hb i
  apply (hb'.trans hsize).trans
  exact mul_le_mul_of_nonneg_right (by dsimp [C]; simp) (by positivity)

end OMA.R_mo_104444_R3
