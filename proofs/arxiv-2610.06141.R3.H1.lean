import OMAReductions.R_arxiv_2610_06141_R3

/-!
# Dimension three of Deregowska–Lewandowska, Conjecture 1.1

Theorem `CubeThree.dimension_three` handles every three-dimensional
subspace, without a codimension restriction. It leaves H2 open.

Use a maximal absolute minor to obtain a coordinate chart. Its 2-by-2
minor inequalities do two separate jobs:

* They bound the sum of the two widths of every coordinate pair.
  A simultaneous shear then gives three unit vectors with pair bound
  23/14. Iterated clipping forces a packing as in R3 or projection
  constant at least 322/277.
* For a row of mass d ≥ 161/71, the same minor inequalities give
  a common scalar in four intervals at each ambient coordinate.
  Projecting this single witness forces λ ≥ 4d/(1+3d).

Credit: @zxcipo753 for R3, including its packing theorem. The clipping
bootstrap uses the argument of @mariebks, LTS note #2520220, building on
Deregowska–Lewandowska, arXiv:2612.13590, Proposition 2.1. Here it is
applied down to 4/3, and the infimum need not be attained.
-/

noncomputable section

namespace CubeThree

open OMA.R_arxiv_2610_06141_R3 OMA.S_arxiv_2610_06141

variable {N : ℕ} {V : Submodule ℝ (Fin N → ℝ)}

abbrev Three := Fin 3 → ℝ

/-- Evaluation on any three coordinates. -/
def sample (V : Submodule ℝ (Fin N → ℝ)) (k : Fin 3 → Fin N) : V →ₗ[ℝ] Three where
  toFun v i := (v : Fin N → ℝ) (k i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def arr (E : Three ≃ₗ[ℝ] V) (k : Fin 3 → Fin N) :=
  LinearMap.toMatrix' ((sample V k).comp E.toLinearMap)

lemma some_det (E : Three ≃ₗ[ℝ] V) : ∃ k : Fin 3 → Fin N, (arr E k).det ≠ 0 := by
  let x : Fin N → Three := fun j i => (E (Pi.single i 1) : Fin N → ℝ) j
  have sep (a b c : ℝ) (h : ∀ j, x j 0 * a + x j 1 * b + x j 2 * c = 0) :
      a = 0 ∧ b = 0 ∧ c = 0 := by
    have ht : E ![a,b,c] = 0 := by
      have ex : (![a,b,c] : Three) =
          a • Pi.single 0 1 + b • Pi.single 1 1 + c • Pi.single 2 1 := by
        ext i; fin_cases i <;> simp
      rw [ex, map_add, map_add, map_smul, map_smul, map_smul]
      apply Subtype.ext
      ext j
      change a * x j 0 + b * x j 1 + c * x j 2 = 0
      simpa only [mul_comm] using h j
    have h0 : (![a,b,c] : Three) = 0 := E.injective (ht.trans (map_zero E).symm)
    exact ⟨congrFun h0 0, congrFun h0 1, congrFun h0 2⟩
  by_contra! he
  have pair (i j : Fin N) : x i 0 * x j 1 - x i 1 * x j 0 = 0 := by
    refine (sep (x i 1 * x j 2 - x i 2 * x j 1)
      (x i 2 * x j 0 - x i 0 * x j 2) _ ?_).2.2
    intro k
    have hk := he ![i,j,k]
    rw [Matrix.det_fin_three] at hk
    change x i 0 * x j 1 * x k 2 - x i 0 * x j 2 * x k 1 - x i 1 * x j 0 * x k 2 +
      x i 1 * x j 2 * x k 0 + x i 2 * x j 0 * x k 1 - x i 2 * x j 1 * x k 0 = 0 at hk
    linarith only [hk]
  have first (j : Fin N) : x j 0 = 0 := by
    refine (sep (-(x j 1)) (x j 0) 0 ?_).2.1
    intro i
    linarith only [pair j i]
  exact one_ne_zero (sep 1 0 0 (by intro i; simp [first i])).1

/-- Work in coordinates realizing a maximal absolute minor. -/
structure Chart (V : Submodule ℝ (Fin N → ℝ)) where
  k : Fin 3 → Fin N
  E : Three ≃ₗ[ℝ] V
  spec : ∀ (v : V) i, (v : Fin N → ℝ) (k i) = E.symm v i
  maximal : ∀ h, |(arr E h).det| ≤ 1

theorem chart_exists (V : Submodule ℝ (Fin N → ℝ)) (h : Module.finrank ℝ V = 3) :
    Nonempty (Chart V) := by
  obtain ⟨F⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (R := ℝ) (M := Three) (M' := V) (by simp [h])
  obtain ⟨l, hl⟩ := some_det F
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun k => |(arr F k).det|) ⟨l, Finset.mem_univ _⟩
  have hp := (abs_pos.mpr hl).trans_le (hk l (Finset.mem_univ _))
  let T := (sample V k).comp F.toLinearMap
  have hu : IsUnit (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3))
      (Pi.basisFun ℝ (Fin 3)) T).det := by
    rw [LinearMap.toMatrix_eq_toMatrix']
    exact isUnit_iff_ne_zero.mpr (abs_pos.mp hp)
  let L := LinearEquiv.ofIsUnitDet hu
  let E := L.symm.trans F
  refine ⟨k, E, ?_, ?_⟩
  · intro v i
    change sample V k v i = sample V k (F (F.symm v)) i
    rw [F.apply_symm_apply]
  · intro h
    have prod : arr E h * arr F k = arr F h := by
      unfold arr
      rw [← LinearMap.toMatrix'_comp]
      congr 1
      apply LinearMap.ext
      intro u
      funext i
      change sample V h (F (L.symm (L u))) i = sample V h (F u) i
      rw [L.symm_apply_apply]
    apply le_of_mul_le_mul_right _ hp
    rw [← abs_mul, ← Matrix.det_mul, prod, one_mul]
    exact hk h (Finset.mem_univ _)

namespace Chart

variable (c : Chart V)

def axis (i : Fin 3) : V := c.E (Pi.single i 1)
def row (p : Fin N) (i : Fin 3) : ℝ := (c.axis i : Fin N → ℝ) p

@[simp] lemma pivot (i j : Fin 3) : c.row (c.k i) j = if i = j then 1 else 0 := by
  rw [row, c.spec, axis, c.E.symm_apply_apply, Pi.single_apply]

lemma minor (a b d : Fin N) :
    |c.row a 0 * c.row b 1 * c.row d 2 - c.row a 0 * c.row b 2 * c.row d 1 -
      c.row a 1 * c.row b 0 * c.row d 2 + c.row a 1 * c.row b 2 * c.row d 0 +
      c.row a 2 * c.row b 0 * c.row d 1 - c.row a 2 * c.row b 1 * c.row d 0| ≤ 1 := by
  have h := c.maximal ![a,b,d]
  rw [Matrix.det_fin_three] at h
  exact h

lemma entry (p : Fin N) (i : Fin 3) : |c.row p i| ≤ 1 := by
  fin_cases i
  · simpa using c.minor p (c.k 1) (c.k 2)
  · simpa using c.minor (c.k 0) p (c.k 2)
  · simpa using c.minor (c.k 0) (c.k 1) p

lemma two (p q : Fin N) (i j : Fin 3) :
    |c.row p i * c.row q j - c.row p j * c.row q i| ≤ 1 := by
  have h01 := c.minor p q (c.k 2)
  have h02 := c.minor p (c.k 1) q
  have h12 := c.minor (c.k 0) p q
  simp only [pivot] at h01 h02 h12
  fin_cases i <;> fin_cases j <;>
    simp_all [mul_comm, abs_sub_comm] <;> rw [abs_sub_comm] <;> assumption

lemma expand (v : V) (p : Fin N) :
    (v : Fin N → ℝ) p = ∑ i, c.row p i * (v : Fin N → ℝ) (c.k i) := by
  have hv : v = ∑ i, (v : Fin N → ℝ) (c.k i) • c.axis i := by
    calc
      v = c.E (c.E.symm v) := (c.E.apply_symm_apply v).symm
      _ = _ := by
        conv_lhs => rw [pi_eq_sum_single (c.E.symm v)]
        simp only [map_sum, map_smul, axis, c.spec]
  conv_lhs => rw [hv]
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, row, mul_comm]

lemma norm_axis (i : Fin 3) : ‖c.axis i‖ = 1 := by
  apply le_antisymm
  · change ‖(c.axis i : Fin N → ℝ)‖ ≤ _
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun p => by rw [Real.norm_eq_abs]; exact c.entry p i
  · have h : |c.row (c.k i) i| ≤ ‖c.axis i‖ := pi_coord_abs_le_norm (c.axis i : Fin N → ℝ) (c.k i)
    simpa using h

lemma dist (h : Module.finrank ℝ V = 3) {D : ℝ} (hD : 0 ≤ D)
    (hrow : ∀ p, (∑ i, |c.row p i|) ≤ D) : distanceToSupSpace V ≤ D := by
  let T := c.E.symm.toContinuousLinearEquiv
  have hT : ‖T.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    rw [one_mul]
    change ‖c.E.symm u‖ ≤ ‖u‖
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    rw [Real.norm_eq_abs, ← c.spec]
    exact pi_coord_abs_le_norm _ _
  have hT' : ‖T.symm.toContinuousLinearMap‖ ≤ D := by
    apply ContinuousLinearMap.opNorm_le_bound _ hD
    intro x
    change ‖(c.E x : Fin N → ℝ)‖ ≤ D * ‖x‖
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hD (norm_nonneg _))]
    intro p
    rw [Real.norm_eq_abs, c.expand]
    calc
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |c.row p i| * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, c.spec, c.E.symm_apply_apply]
        exact mul_le_mul_of_nonneg_left (pi_coord_abs_le_norm _ _) (abs_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hrow p) (norm_nonneg _)
  apply le_trans (b := ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖)
  · apply csInf_le (distSet_bddBelow V)
    change ∃ T' : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ),
      ‖T'.toContinuousLinearMap‖ * ‖T'.symm.toContinuousLinearMap‖ =
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖
    rw [h]
    exact ⟨T, rfl⟩
  · simpa using mul_le_mul hT hT' (norm_nonneg T.symm.toContinuousLinearMap) zero_le_one

end Chart

/-- If the absolute 2-by-2 minor is at most one, the best plus and minus
bounds sum to at most three. -/
lemma pair_sum {a b x y : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hm : |a*y - b*x| ≤ 1) :
    |a+b| + |x-y| ≤ 3 := by
  have lo : 0 ≤ (1-a)*(1+y) := mul_nonneg (by linarith [(abs_le.mp ha).2])
    (by linarith [(abs_le.mp hy).1])
  have hi : 0 ≤ (1-b)*(1-x) := mul_nonneg (by linarith [(abs_le.mp hb).2])
    (by linarith [(abs_le.mp hx).2])
  obtain ⟨ha₀,ha₁⟩ := abs_le.mp ha
  obtain ⟨hb₀,hb₁⟩ := abs_le.mp hb
  obtain ⟨hx₀,hx₁⟩ := abs_le.mp hx
  obtain ⟨hy₀,hy₁⟩ := abs_le.mp hy
  obtain ⟨hm₀,hm₁⟩ := abs_le.mp hm
  rw [abs_eq_max_neg, abs_eq_max_neg]
  all_goals
    simp only [add_max, max_add, max_le_iff]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      nlinarith

/-- The three-coordinate simultaneous shear estimate. -/
lemma shear_aux {x y z a d : ℝ} (ha : a ≤ 1/2) (hd : d ≤ 1) (hd' : 0 ≤ d)
    (h : x+y ≤ 3/2+a) (k : x+y-2*z ≤ 3-d) :
    (1-a/2)*(x+y) - d*z/2 ≤ 23/14 := by
  have h1 := mul_le_mul_of_nonneg_left h (show 0 ≤ 1-a/2-d/4 by linarith)
  have h2 := mul_le_mul_of_nonneg_left k (show 0 ≤ d/4 by linarith)
  linarith only [h1,h2,sq_nonneg (a-1/14),sq_nonneg (d-(3/2-a)/2)]

def Bands (x y a : ℝ) : Prop :=
  |x+y| ≤ 3/2+a ∧ |x-y| ≤ 3/2-a ∧ |a| ≤ 1/2

lemma Bands.swap {x y a : ℝ} (h : Bands x y a) : Bands y x a := by
  simpa only [Bands, add_comm y x, abs_sub_comm y x] using h

lemma Bands.neg {x y a : ℝ} (h : Bands x y a) : Bands (-x) (-y) a := by
  unfold Bands
  rw [← neg_add, show -x - -y = -(x-y) by ring, abs_neg, abs_neg]
  exact h

lemma Bands.flip {x y a : ℝ} (h : Bands x y a) : Bands x (-y) (-a) := by
  simpa only [Bands, sub_neg_eq_add, ← sub_eq_add_neg, abs_neg] using And.intro h.2.1
    (And.intro h.1 h.2.2)

lemma shear_upper {x y z a b c : ℝ}
    (h : Bands x y a) (k : Bands x z b) (l : Bands y z c) :
    (1-a/2)*(x+y) - (b+c)*z/2 ≤ 23/14 := by
  have aux {z b c : ℝ} (k : Bands x z b) (l : Bands y z c) (hd : 0 ≤ b+c) :
      (1-a/2)*(x+y) - (b+c)*z/2 ≤ 23/14 := by
    apply shear_aux (abs_le.mp h.2.2).2 _ hd ((le_abs_self _).trans h.1)
    · linarith [(abs_le.mp k.2.1).2, (abs_le.mp l.2.1).2]
    · linarith [(abs_le.mp k.2.2).2, (abs_le.mp l.2.2).2]
  rcases le_total 0 (b+c) with hd|hd
  · exact aux k l hd
  · linarith only [aux k.flip l.flip (by linarith)]

lemma shear_abs {x y z a b c : ℝ}
    (h : Bands x y a) (k : Bands x z b) (l : Bands y z c) :
    |(1-a/2)*(x+y) - (b+c)*z/2| ≤ 23/14 := by
  exact abs_le.mpr ⟨by linarith only [shear_upper h.neg k.neg l.neg], shear_upper h k l⟩

lemma shear_bound {x y z a b c : ℝ}
    (h : Bands x y a) (k : Bands x z b) (l : Bands y z c) :
    |x-a/2*y-b/2*z| + |y-a/2*x-c/2*z| ≤ 23/14 := by
  have hp := abs_le.mp (shear_abs h k l)
  have hm := abs_le.mp (shear_abs h.flip k l.swap.flip.swap)
  rw [abs_eq_max_neg, abs_eq_max_neg]
  simp only [add_max, max_add, max_le_iff]
  constructor <;> constructor <;> linarith only [hp.1,hp.2,hm.1,hm.2]

/-- A frame of three unit vectors with the indicated pairwise bound. -/
def Pack (V : Submodule ℝ (Fin N → ℝ)) (s : ℝ) : Prop :=
  ∃ v : Fin 3 → V, (∀ i, ‖v i‖ = 1) ∧ ∀ i j, i ≠ j → ∀ p : Fin N,
    |(v i : Fin N → ℝ) p| + |(v j : Fin N → ℝ) p| ≤ s

lemma normalize_pack {v : Fin 3 → V} {s d : ℝ} (hd : 0 < d)
    (hl : ∀ i, d ≤ ‖v i‖) (hu : ∀ i j, i ≠ j → ∀ p : Fin N,
      |(v i : Fin N → ℝ) p| + |(v j : Fin N → ℝ) p| ≤ s * d) :
    Pack V s := by
  let u : Fin 3 → V := fun i => ‖v i‖⁻¹ • v i
  have pos (i) := hd.trans_le (hl i)
  have norm (i) : ‖u i‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (pos i).ne'
  have part (i) (p : Fin N) : |(u i : Fin N → ℝ) p| * d ≤ |(v i : Fin N → ℝ) p| := by
    change |‖v i‖⁻¹ * (v i : Fin N → ℝ) p| * d ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.mpr (pos i)), mul_comm, ← mul_assoc, ← div_eq_mul_inv]
    simpa using mul_le_mul_of_nonneg_right ((div_le_one (pos i)).mpr (hl i))
      (abs_nonneg ((v i : Fin N → ℝ) p))
  refine ⟨u, norm, fun i j hij p => ?_⟩
  apply le_of_mul_le_mul_right _ hd
  rw [add_mul]
  exact (add_le_add (part i p) (part j p)).trans (hu i j hij p)

namespace Chart

variable (c : Chart V)

def bias (i j : Fin 3) : ℝ := ‖c.axis i + c.axis j‖ - 3/2

lemma bias_symm (i j : Fin 3) : c.bias i j = c.bias j i := by
  unfold bias; rw [add_comm]

lemma bands (i j : Fin 3) (h : i ≠ j) (p : Fin N) :
    Bands (c.row p i) (c.row p j) (c.bias i j) := by
  have : Nonempty (Fin N) := ⟨p⟩
  obtain ⟨q, hq⟩ := exists_coord_abs_eq_norm ((c.axis i + c.axis j : V) : Fin N → ℝ)
  change |c.row q i + c.row q j| = ‖c.axis i + c.axis j‖ at hq
  have aux (r : Fin N) : |c.row r i + c.row r j| ≤ ‖c.axis i + c.axis j‖ :=
    pi_coord_abs_le_norm ((c.axis i + c.axis j : V) : Fin N → ℝ) r
  have upper := aux (c.k i)
  rw [pivot, pivot, if_pos rfl, if_neg h, add_zero, abs_one] at upper
  have lower := pair_sum (c.entry q i) (c.entry q j) (c.entry p i) (c.entry p j) (c.two q p i j)
  have tri : ‖c.axis i + c.axis j‖ ≤ 2 := by
    simpa [c.norm_axis, one_add_one_eq_two] using norm_add_le (c.axis i) (c.axis j)
  unfold Bands bias
  refine ⟨by linarith [aux p], by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

def tilt (i : Fin 3) : V :=
  c.axis i - ∑ j, if i = j then 0 else (c.bias i j / 2) • c.axis j

lemma tilt_formula (i j k : Fin 3) (h : i ≠ j) (g : i ≠ k) (l : j ≠ k) (p : Fin N) :
    (c.tilt i : Fin N → ℝ) p =
    c.row p i - c.bias i j / 2 * c.row p j - c.bias i k / 2 * c.row p k := by
  have eq : (Finset.univ : Finset (Fin 3)) = {i,j,k} := by
    symm
    apply Finset.eq_univ_of_card
    simp [h,g,l]
  rw [tilt, eq, Finset.sum_insert (by simp [h,g]), Finset.sum_insert (by simp [l]),
    Finset.sum_singleton, if_pos rfl, if_neg h, if_neg g, zero_add]
  change c.row p i - (c.bias i j / 2 * c.row p j + c.bias i k / 2 * c.row p k) = _
  ring

lemma tilt_norm (i : Fin 3) : 1 ≤ ‖c.tilt i‖ := by
  have h : (c.tilt i : Fin N → ℝ) (c.k i) = 1 := by
    have he : ∀ j k, i ≠ j → i ≠ k → j ≠ k → (c.tilt i : Fin N → ℝ) (c.k i) = 1 :=
      fun j k hij hik hjk => by rw [c.tilt_formula i j k hij hik hjk]; simp [hij,hik]
    fin_cases i
    · exact he 1 2 (by decide) (by decide) (by decide)
    · exact he 0 2 (by decide) (by decide) (by decide)
    · exact he 0 1 (by decide) (by decide) (by decide)
  have hh := pi_coord_abs_le_norm (c.tilt i : Fin N → ℝ) (c.k i)
  rw [h, abs_one] at hh
  exact hh

include c in
lemma starter : Pack V (23/14) := by
  apply normalize_pack (v := c.tilt) zero_lt_one c.tilt_norm
  intro i j hij p
  obtain ⟨k,hik,hjk⟩ : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
    exact (show ∀ a b : Fin 3, ∃ k : Fin 3, a ≠ k ∧ b ≠ k by decide) i j
  rw [mul_one, c.tilt_formula i j k hij hik hjk, c.tilt_formula j i k hij.symm hjk hik,
    c.bias_symm j i]
  exact shear_bound (c.bands i j hij p) (c.bands i k hik p) (c.bands j k hjk p)

end Chart

/-- Signed excess over the interval of radius s−1. -/
def excess (s x : ℝ) := if 0 ≤ x then max 0 (x-(s-1)) else -(max 0 (-x-(s-1)))

lemma abs_excess (s x : ℝ) : |excess s x| = max 0 (|x|-(s-1)) := by
  unfold excess
  split_ifs with h
  · rw [abs_of_nonneg h, abs_of_nonneg (le_max_left _ _)]
  · rw [abs_neg, abs_of_nonneg (le_max_left _ _), abs_of_neg (lt_of_not_ge h)]

lemma excess_error {s : ℝ} (h : 1 ≤ s) (x : ℝ) : |excess s x - x| ≤ s-1 := by
  unfold excess
  split_ifs <;> rw [max_def] <;> split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma excess_pair {s x y : ℝ} (h : s ≤ 2) (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (hp : |x|+|y| ≤ s) : |excess s x| + |excess s y| ≤ 2-s := by
  rw [abs_excess, abs_excess]
  simp only [max_add, add_max, max_le_iff]
  constructor <;> constructor <;> linarith

lemma proj_pair (P : (Fin N → ℝ) →L[ℝ] V)
    {x y : Fin N → ℝ} {a : ℝ} (ha : 0 ≤ a) (xy : ∀ j, |x j|+|y j| ≤ a) (p : Fin N) :
    |(P x : Fin N → ℝ) p| + |(P y : Fin N → ℝ) p| ≤ ‖P‖ * a := by
  have aux (u : Fin N → ℝ) (hu : ∀ j, |u j| ≤ a) :
      |(P u : Fin N → ℝ) p| ≤ ‖P‖ * a := by
    apply (pi_coord_abs_le_norm (P u : Fin N → ℝ) p).trans
    apply (P.le_opNorm u).trans
    exact mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg ha).mpr
      fun j => by rw [Real.norm_eq_abs]; exact hu j) (norm_nonneg P)
  have hp := aux (x+y) fun j => (abs_add_le _ _).trans (xy j)
  have hm := aux (x-y) fun j => (abs_sub _ _).trans (xy j)
  rw [map_add] at hp
  rw [map_sub] at hm
  change |(P x : Fin N → ℝ) p + (P y : Fin N → ℝ) p| ≤ _ at hp
  change |(P x : Fin N → ℝ) p - (P y : Fin N → ℝ) p| ≤ _ at hm
  rcases abs_le.mp hp with ⟨hp₁, hp₂⟩
  rcases abs_le.mp hm with ⟨hm₁, hm₂⟩
  rw [abs_eq_max_neg, abs_eq_max_neg]
  simp only [max_add, add_max, max_le_iff]
  constructor <;> constructor <;> linarith

/-- Projection-and-renormalization step (LTS note 2520220). -/
lemma improve (P : (Fin N → ℝ) →L[ℝ] V) (hP : ∀ v : V, P (v : Fin N → ℝ) = v)
    {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) (hd : 0 < 1-‖P‖*(s-1))
    (h : Pack V s) : Pack V (‖P‖ * (2-s) / (1-‖P‖*(s-1))) := by
  obtain ⟨v, hv, hp⟩ := h
  let u (i : Fin 3) (p : Fin N) := excess s ((v i : Fin N → ℝ) p)
  have err (i) : ‖P (u i) - v i‖ ≤ ‖P‖*(s-1) := by
    have hu : ‖u i - (v i : Fin N → ℝ)‖ ≤ s-1 := by
      apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr h1)).mpr
      intro j
      rw [Real.norm_eq_abs]
      exact excess_error h1 _
    rw [← hP (v i), ← map_sub]
    exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg P))
  apply normalize_pack (v := fun i => P (u i)) hd
  · intro i
    have ht := norm_sub_le (P (u i)) (P (u i)-v i)
    rw [sub_sub_cancel, hv] at ht
    linarith [err i]
  · intro i j hij p
    rw [div_mul_cancel₀ _ hd.ne']
    apply proj_pair P (sub_nonneg.mpr h2) _ p
    intro q
    have hv' (a) : |(v a : Fin N → ℝ) q| ≤ 1 :=
      (pi_coord_abs_le_norm (v a : Fin N → ℝ) q).trans_eq (hv a)
    exact excess_pair h2 (hv' i) (hv' j) (hp i j hij q)

/-- In dimension three a pair bound of 4/3 implies the stronger
sum-of-excess formulation in R3. -/
lemma small_pack (h : Module.finrank ℝ V = 3) {s : ℝ} (hs : s ≤ 4/3) (hp : Pack V s) :
    ∃ v : Fin (Module.finrank ℝ V) → V, (∀ i, ‖v i‖ = 1) ∧
      ∀ j : Fin N, (∑ i, max (0 : ℝ) (2 * |(v i : Fin N → ℝ) j| - 1)) ≤ 1 := by
  rw [h]
  obtain ⟨v,hv,hij⟩ := hp
  refine ⟨v,hv,fun p => ?_⟩
  have hv' (a) : |(v a : Fin N → ℝ) p| ≤ 1 :=
    (pi_coord_abs_le_norm (v a : Fin N → ℝ) p).trans_eq (hv a)
  have h01 := hij 0 1 (by decide) p
  have h02 := hij 0 2 (by decide) p
  have h12 := hij 1 2 (by decide) p
  rw [Fin.sum_univ_three]
  simp only [max_add, add_max, max_le_iff]
  repeat' first | constructor | linarith only [hs, h01,h02,h12,hv' 0,hv' 1,hv' 2]

lemma pack_inf {M : ℝ} (h : 4/3 ≤ M) (k : M ≤ 23/14) :
    322/277 * (M^2-2*M+2) ≤ M := by
  have h1 := mul_nonneg (show 0 ≤ M-4/3 by linarith)
    (show 0 ≤ 23/14-M by linarith)
  linarith only [h1,k]

/-- Take the infimum of all achievable pair bounds. This avoids any
compactness assumption on a sequence of improved frames. -/
lemma projection_lower (hV : V ≠ ⊥) (start : Pack V (23/14))
    (floor : ∀ s, Pack V s → 4/3 ≤ s) :
    322/277 ≤ projectionConstant V := by
  let B : Set ℝ := {s | Pack V s}
  let m := sInf B
  have ne : B.Nonempty := ⟨_,start⟩
  have hl : 4/3 ∈ lowerBounds B := fun {_} hp => floor _ hp
  have hb : BddBelow B := ⟨_,hl⟩
  have h1 : 4/3 ≤ m := le_csInf ne hl
  have h2 : m ≤ 23/14 := csInf_le hb start
  apply le_csInf (projSet_nonempty V)
  rintro r ⟨P,hP,rfl⟩
  by_contra! hlt
  have hP1 := one_le_proj_norm hV P hP
  have hp : 0 < (m-1)*‖P‖ := mul_pos (by linarith) (by linarith)
  have h3 : (m-‖P‖*(2-m))/((m-1)*‖P‖) ≤ m := by
    apply le_csInf ne
    intro s (hs : Pack V s)
    rw [div_le_iff₀ hp]
    let t := min s (23/14)
    have ht : Pack V t := by
      rcases le_total s (23/14) with a | a
      · simpa only [t, min_eq_left a] using hs
      · simpa only [t, min_eq_right a] using start
    have ht1 := floor _ ht
    have ht2 : t ≤ 23/14 := min_le_right _ _
    have hpos : 0 < 1-‖P‖*(t-1) := by
      have aux := mul_le_mul (le_of_lt hlt) (show t-1 ≤ 23/14-1 by linarith)
        (show 0 ≤ t-1 by linarith) (by norm_num)
      linarith
    have hh : m ≤ ‖P‖*(2-t)/(1-‖P‖*(t-1)) :=
      csInf_le hb (improve P hP (by linarith) (by linarith) hpos ht)
    rw [le_div_iff₀ hpos] at hh
    have hts : t ≤ s := min_le_left _ _
    linarith only [hh, mul_le_mul_of_nonneg_right hts hp.le]
  rw [div_le_iff₀ hp] at h3
  have hq : 0 < m^2-2*m+2 := by nlinarith [sq_nonneg (m-1)]
  linarith only [h3,pack_inf h1 h2,mul_lt_mul_of_pos_right hlt hq]

lemma row_scalar {a b d : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hd : 161/71 ≤ d) (h : d-1 ≤ |a|+|b|) :
    4*d/3 ≤ (4*d/3-|a|)*|b| + (4*d/3-|b|)*|a| := by
  have aux : 0 ≤ (|a|+|b|-(d-1)) * (8*d-3*(|a|+|b|+d-1)) :=
    mul_nonneg (by linarith) (by linarith)
  have n : 0 ≤ (d-161/71)*(d-1+90/71) := mul_nonneg (by linarith) (by linarith)
  linarith only [aux,n,sq_nonneg (|a|-|b|)]

lemma axis_pair {a b x y C : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : 0 ≤ C)
    (hm : |x*b-y*a| ≤ 1) (h : C ≤ (C-|a|)*|b| + (C-|b|)*|a|) :
    |C*x/a - C*y/b| ≤ (C-|a|)/|a| + (C-|b|)/|b| := by
  rw [div_sub_div _ _ ha hb, abs_div, abs_mul,
    show C*x*b-a*(C*y) = C*(x*b-y*a) by ring, abs_mul, abs_of_nonneg hc]
  have hp := mul_pos (abs_pos.mpr ha) (abs_pos.mpr hb)
  rw [div_le_iff₀ hp, add_mul, ← mul_assoc, div_mul_cancel₀ _ (abs_ne_zero.mpr ha),
    mul_comm |a| |b|, ← mul_assoc, div_mul_cancel₀ _ (abs_ne_zero.mpr hb)]
  exact (mul_le_of_le_one_right hc hm).trans h

/-- Intersect the four intervals, one from each of three rows and the unit bound. -/
lemma clip_intervals {r x : Three} {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ i, r i ≠ 0) (hx : ∀ i, |x i| ≤ 1)
    (hm : ∀ i j, |x i * r j - x j * r i| ≤ 1)
    (hs : ∀ i j, i ≠ j → C ≤ (C-|r i|)*|r j| + (C-|r j|)*|r i|)
    (hl : ∀ i, |r i| ≤ C) :
    ∃ u : ℝ, |u| ≤ 1 ∧ ∀ i, |C * x i - u * r i| ≤ C - |r i| := by
  let z := fun i => C * x i / r i
  let t := fun i => (C - |r i|) / |r i|
  have ht (i) : 0 ≤ t i := div_nonneg (by exact sub_nonneg.mpr (hl i)) (abs_nonneg _)
  have hz (i) : |z i| ≤ t i + 1 := by
    dsimp [z,t]
    rw [abs_div, abs_mul, abs_of_nonneg hC, sub_div, div_self (abs_ne_zero.mpr (hr i)),
      sub_add_cancel]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hC (hx i)) (abs_nonneg _)
  have hp (i j) : z i - t i ≤ z j + t j := by
    by_cases h : i = j
    · subst j; linarith [ht i]
    have h1 : |z i - z j| ≤ t i + t j :=
      axis_pair (hr i) (hr j) hC (hm i j) (hs i j h)
    linarith [(abs_le.mp h1).2]
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => z i - t i)
    Finset.univ_nonempty
  let u := max (-1) (z j - t j)
  refine ⟨u, abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) ?_⟩, ?_⟩
  · linarith [(abs_le.mp (hz j)).2]
  · intro i
    have hlow : z i - t i ≤ u := (hj i (Finset.mem_univ _)).trans (le_max_right _ _)
    have hupp : u ≤ z i + t i := max_le (by linarith [(abs_le.mp (hz i)).1]) (hp j i)
    have hd : |z i-u| ≤ t i := abs_le.mpr ⟨by linarith, by linarith⟩
    have he : (z i-u)*r i = C*x i-u*r i := by
      unfold z; rw [sub_mul, div_mul_cancel₀ _ (hr i)]
    rw [← he, abs_mul]
    exact (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans_eq
      (div_mul_cancel₀ _ (abs_ne_zero.mpr (hr i)))

namespace Chart

variable (c : Chart V)

def mass (p : Fin N) := ∑ i, |c.row p i|

lemma three (r : Three) (i j : Fin 3) (h : i ≠ j) :
    ∃ l, (∑ a, |r a|) = |r i| + |r j| + |r l| := by
  obtain ⟨l,hi,hj⟩ := (show ∀ a b : Fin 3, ∃ k : Fin 3, a ≠ k ∧ b ≠ k by decide) i j
  have eq : (Finset.univ : Finset (Fin 3)) = {i,j,l} := by
    symm; apply Finset.eq_univ_of_card; simp [h,hi,hj]
  refine ⟨l, ?_⟩
  rw [eq, Finset.sum_insert (by simp [h,hi]), Finset.sum_insert (by simp [hj]),
    Finset.sum_singleton, add_assoc]

lemma large_row {p : Fin N} (h : 161/71 ≤ c.mass p) :
    ∃ u : Fin N → ℝ, ‖u‖ ≤ 1 ∧
      ∀ i, ‖(4*c.mass p/3) • (c.axis i : Fin N → ℝ) - c.row p i • u‖ ≤
        4*c.mass p/3 - |c.row p i| := by
  let C := 4*c.mass p/3
  have hC : 1 ≤ C := by unfold C; linarith
  have hl (i) : |c.row p i| ≤ C := (c.entry p i).trans hC
  have hs (i j) (hij : i ≠ j) : c.mass p-1 ≤ |c.row p i|+|c.row p j| := by
    obtain ⟨l,hh⟩ := three (c.row p) i j hij
    unfold mass; linarith only [hh,c.entry p l]
  have hn (i) : c.row p i ≠ 0 := by
    obtain ⟨j,hij⟩ := (show ∀ i : Fin 3, ∃ j, i ≠ j by decide) i
    apply abs_pos.mp
    linarith [hs i j hij, c.entry p j]
  have he (q) := clip_intervals (r := c.row p) (x := c.row q) (C := C)
    (by linarith) hn (c.entry q) (c.two q p)
    (fun i j hij => row_scalar (c.entry p i) (c.entry p j) h (hs i j hij)) hl
  choose u hu hdist using he
  refine ⟨u, (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun i => by rw [Real.norm_eq_abs]; exact hu i), ?_⟩
  intro i
  apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr (hl i))).mpr
  intro j
  rw [Real.norm_eq_abs, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    mul_comm (c.row p i)]
  exact hdist j i

/-- A common scalar witness turns control of every 2-by-2 minor into an
estimate for the distortion at every large coordinate. -/
lemma charge {p : Fin N} (hd : 161/71 ≤ c.mass p)
    (P : (Fin N → ℝ) →L[ℝ] V) (hP : ∀ v : V, P (v : Fin N → ℝ) = v) :
    (4*c.mass p)/(1+3*c.mass p) ≤ ‖P‖ := by
  obtain ⟨u, hu, hb⟩ := c.large_row hd
  let C := 4*c.mass p/3
  have hi (i) : C - ‖P‖ * (C - |c.row p i|) ≤ c.row p i * (P u : Fin N → ℝ) (c.k i) := by
    let w := C • (c.axis i : Fin N → ℝ) - c.row p i • u
    have hw : (P w : Fin N → ℝ) (c.k i) ≤ ‖P‖ * (C - |c.row p i|) :=
      (le_abs_self _).trans ((pi_coord_abs_le_norm (P w : Fin N → ℝ) _).trans
        ((P.le_opNorm w).trans (mul_le_mul_of_nonneg_left (hb i) (norm_nonneg P))))
    unfold w at hw
    rw [map_sub, map_smul, map_smul, hP] at hw
    change C * c.row (c.k i) i - c.row p i * (P u : Fin N → ℝ) (c.k i) ≤ _ at hw
    rw [pivot, if_pos rfl, mul_one] at hw
    linarith only [hw]
  have ht : (∑ i, (C - ‖P‖ * (C - |c.row p i|))) ≤ ‖P‖ := by
    have hpu := (P.le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg P) hu)
    calc
      _ ≤ _ := Finset.sum_le_sum fun i _ => hi i
      _ = (P u : Fin N → ℝ) p := (c.expand (P u) p).symm
      _ ≤ _ := (le_abs_self _).trans ((pi_coord_abs_le_norm (P u : Fin N → ℝ) p).trans hpu)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  change (3 : ℕ) * C - ‖P‖ * ((3 : ℕ) * C - c.mass p) ≤ ‖P‖ at ht
  unfold C at ht
  rw [div_le_iff₀ (by linarith : 0 < 1+3*c.mass p)]
  linarith only [ht]

end Chart

/-- The conjecture for *all* three-dimensional subspaces, in arbitrary
ambient dimension. -/
theorem dimension_three (h : Module.finrank ℝ V = 3)
    (hlam : projectionConstant V < 4/3) :
    distanceToSupSpace V ≤ projectionConstant V / (4-3*projectionConstant V) := by
  have hV : V ≠ ⊥ := by
    intro he
    rw [he] at h
    simp at h
  by_cases hpack : ∃ v : Fin (Module.finrank ℝ V) → V, (∀ i, ‖v i‖ = 1) ∧
      ∀ j : Fin N, (∑ i, max (0 : ℝ) (2 * |(v i : Fin N → ℝ) j| - 1)) ≤ 1
  · exact conjecture_of_hasPackingBasis hV hpack hlam
  obtain ⟨c⟩ := chart_exists V h
  have hlow := projection_lower hV c.starter (by
    intro s hs
    exact le_of_not_gt fun hlt => hpack (small_pack h hlt.le hs))
  have hpos : 0 < 4-3*projectionConstant V := by linarith
  have hcut : 161/71 ≤ projectionConstant V / (4-3*projectionConstant V) := by
    rw [le_div_iff₀ hpos]
    linarith only [hlow]
  apply c.dist h (by linarith only [hcut])
  intro p
  change c.mass p ≤ _
  rcases le_total (c.mass p) (161/71) with hp | hp
  · exact hp.trans hcut
  have hbound : (4*c.mass p)/(1+3*c.mass p) ≤ projectionConstant V := by
    apply le_csInf (projSet_nonempty V)
    rintro r ⟨P,hP,rfl⟩
    exact c.charge hp P hP
  rw [div_le_iff₀ (by linarith : 0 < 1+3*c.mass p)] at hbound
  rw [le_div_iff₀ hpos]
  linarith only [hbound]

end CubeThree

end

theorem OMA.solution : OMA.R_arxiv_2610_06141_R3.H1 := by
  intro N V h _ _ _ hlam
  exact CubeThree.dimension_three h hlam

