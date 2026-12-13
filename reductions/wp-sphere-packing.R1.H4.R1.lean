import OMAReductions.R_wp_sphere_packing_R1

/-!
# Reduction `wp-sphere-packing.R1.H4.R1`: Pure integer periodic torus reduction in dimension 7

Credit: @MatthewTomas

## Mathematical Blueprint
We reduce the seven-dimensional sphere packing upper bound
`OMA.R_wp_sphere_packing_R1.H4` (`upperDensity 7 C ≤ π³ / 105` for every unit-ball packing `C`)
to two clean, independent hypotheses:

1. `H1`: Pure integer periodic torus packing bound (`16 * F.card * q^7 ≤ m^7` for all `q ≥ 2`,
   `m > 0`, and finite `F ⊆ ℤ⁷` whose `mℤ⁷`-translates have pairwise squared distance at least
   `4 q²`). This is strictly equivalent to the 7D conjecture, with zero exceptions, no reals,
   no measure theory, no `π`, and no `ε`.
2. `H2`: Measure-theoretic cube-to-ball density transfer in dimension 7 (matching the already
   proved 6D step `wp-sphere-packing.R1.H3.R1.H2`), independent of `π³ / 105`.

Inside this file we prove both the full Euclidean finite-cube discretization/periodization bridge
and the unconditional `q = 1` unit-mesh torus theorem:
- Section 1: Euclidean squared-distance identity and `Int.floor` rounding separation in `ℝ⁷`,
  using `s = q + 2` and `∑ d_i² ≤ 7 ≤ 9` via Cauchy-Schwarz to guarantee `∑ (r(x)_i - r(y)_i)² ≥ 4 q²`.
- Section 2: Box bounds, injectivity of rounding, and `mℤ⁷`-periodic separation for
  `q = L`, `m = L * (L + 4)`, canceling `L⁷` identically in `ℕ` to yield `16 * F.card ≤ (L + 4)⁷`.
- Section 3: Unconditional proof of the `q = 1` unit-mesh torus bound `16 * F.card ≤ m⁷`
  for all `m > 0` (both even and odd) by Plotkin double-counting (`A(7, 4) ≤ 8`) and double
  counting translates of `{0, 1}⁷` on `(ℤ/mℤ)⁷`.
- Section 4: Volume scaling via `OMA.R_wp_sphere_packing_R1.vol_ball7` and `ε`-elimination to
  assemble `main : H1 → H2 → OMA.R_wp_sphere_packing_R1.H4`.
-/

namespace OMA.R_wp_sphere_packing_R1_H4_R1

open MeasureTheory OMA.S_wp_sphere_packing

/-- Pure integer periodic torus bound in dimension 7:
every finite set `F ⊆ ℤ⁷` whose `mℤ⁷`-periodic translates have pairwise squared Euclidean
distance at least `4 q²` satisfies `16 * F.card * q⁷ ≤ m⁷` (equivalently, periodic unit-ball
packing density at most `π³ / 105`). Contains no reals, measure theory, `π`, or `ε`. -/
def H1 : Prop :=
  ∀ (q m : ℕ) (F : Finset (Fin 7 → ℤ)), 2 ≤ q → 0 < m →
    (∀ x ∈ F, ∀ y ∈ F, ∀ k : Fin 7 → ℤ, (x ≠ y ∨ k ≠ 0) →
      4 * (q : ℤ) ^ 2 ≤ ∑ i : Fin 7, (x i - y i + (m : ℤ) * k i) ^ 2) →
    16 * F.card * q ^ 7 ≤ m ^ 7

/-- Cube-to-ball density transfer in dimension 7:
a uniform volume bound for finite unit-ball packings centered in a fixed cube `[0, L]⁷`
implies the same upper density bound for every infinite unit-ball packing in `ℝ⁷`. -/
def H2 : Prop :=
  ∀ L D : ℝ, 0 < L → 0 ≤ D →
    (∀ F : Finset (EuclideanSpace ℝ (Fin 7)), IsSpherePacking 7 (↑F : Set _) →
      (∀ x ∈ F, ∀ i : Fin 7, x i ∈ Set.Icc (0 : ℝ) L) →
      (F.card : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 7)) 1)).toReal ≤ D * L ^ 7) →
    ∀ C : Set (EuclideanSpace ℝ (Fin 7)), IsSpherePacking 7 C → upperDensity 7 C ≤ D

/-! ### Section 1: Euclidean squared distance and integer-floor rounding separation -/

lemma sum_sq_eq_dist_sq (x y : EuclideanSpace ℝ (Fin 7)) :
    ∑ i : Fin 7, (x i - y i) ^ 2 = dist x y ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.dist_eq, sq_abs]

lemma floor_sub_err_sq_le_one (a b : ℝ) :
    ((a - b) - ((⌊a⌋ : ℝ) - (⌊b⌋ : ℝ))) ^ 2 ≤ 1 := by
  have ha0 : (⌊a⌋ : ℝ) ≤ a := Int.floor_le a
  have ha1 : a < (⌊a⌋ : ℝ) + 1 := Int.lt_floor_add_one a
  have hb0 : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
  have hb1 : b < (⌊b⌋ : ℝ) + 1 := Int.lt_floor_add_one b
  nlinarith

lemma round_sep_int (q : ℕ) (x y : EuclideanSpace ℝ (Fin 7)) (hdist : 2 ≤ dist x y) :
    4 * (q : ℤ) ^ 2 ≤
      ∑ i : Fin 7, (⌊((q + 2 : ℕ) : ℝ) * x i⌋ - ⌊((q + 2 : ℕ) : ℝ) * y i⌋) ^ 2 := by
  have hreal : (4 * (q : ℤ) ^ 2 : ℝ) ≤
      ((∑ i : Fin 7, (⌊((q + 2 : ℕ) : ℝ) * x i⌋ - ⌊((q + 2 : ℕ) : ℝ) * y i⌋) ^ 2 : ℤ) : ℝ) := by
    push_cast
    set s : ℝ := ((q + 2 : ℕ) : ℝ)
    let u : Fin 7 → ℝ := fun i => s * (x i - y i)
    let v : Fin 7 → ℝ := fun i => (⌊s * x i⌋ : ℝ) - (⌊s * y i⌋ : ℝ)
    let d : Fin 7 → ℝ := fun i => u i - v i
    have hs : s = (q : ℝ) + 2 := by push_cast [s]; ring
    have hu_sq : 4 * ((q : ℝ) + 2) ^ 2 ≤ ∑ i : Fin 7, u i ^ 2 := by
      have h1 : ∑ i : Fin 7, u i ^ 2 = s ^ 2 * ∑ i : Fin 7, (x i - y i) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [u]; ring
      rw [h1, sum_sq_eq_dist_sq, hs]
      have hq : (0 : ℝ) ≤ (q : ℝ) + 2 := by positivity
      have hd2 : (4 : ℝ) ≤ dist x y ^ 2 := by nlinarith
      nlinarith
    have hd_sq : ∑ i : Fin 7, d i ^ 2 ≤ 9 := by
      calc ∑ i : Fin 7, d i ^ 2
          ≤ ∑ _i : Fin 7, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
            have h := floor_sub_err_sq_le_one (s * x i) (s * y i)
            have heq : d i = (s * x i - s * y i) - ((⌊s * x i⌋ : ℝ) - (⌊s * y i⌋ : ℝ)) := by
              dsimp [d, u, v]; ring
            rw [heq]; exact h
        _ ≤ 9 := by norm_num
    have hexpand : ∑ i : Fin 7, u i ^ 2 =
        (∑ i : Fin 7, v i ^ 2) + 2 * (∑ i : Fin 7, v i * d i) + (∑ i : Fin 7, d i ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have huv : u i = v i + d i := by dsimp [d]; ring
      rw [huv]; ring
    have hcs : (∑ i : Fin 7, v i * d i) ^ 2 ≤ (∑ i : Fin 7, v i ^ 2) * (∑ i : Fin 7, d i ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v d
    have hV0 : 0 ≤ ∑ i : Fin 7, v i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcs9 : (∑ i : Fin 7, v i * d i) ^ 2 ≤ 9 * (∑ i : Fin 7, v i ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hd_sq hV0
      linarith
    have hgoal : 4 * (q : ℝ) ^ 2 ≤ ∑ i : Fin 7, v i ^ 2 := by
      by_contra hlt
      push Not at hlt
      have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
      have hP : ∑ i : Fin 7, v i * d i < 6 * (q : ℝ) := by nlinarith
      nlinarith
    simpa [v, hs] using hgoal
  exact_mod_cast hreal

/-! ### Section 2: Box bounds, injectivity, and periodic integer torus separation -/

lemma floor_box_bounds (q L : ℕ) (x : EuclideanSpace ℝ (Fin 7))
    (hx : ∀ i : Fin 7, x i ∈ Set.Icc (0 : ℝ) (L : ℝ)) (i : Fin 7) :
    0 ≤ ⌊((q + 2 : ℕ) : ℝ) * x i⌋ ∧ ⌊((q + 2 : ℕ) : ℝ) * x i⌋ ≤ (((q + 2) * L : ℕ) : ℤ) := by
  have hx0 : 0 ≤ x i := (hx i).1
  have hxL : x i ≤ (L : ℝ) := (hx i).2
  constructor
  · exact Int.floor_nonneg.mpr (by positivity)
  · rw [Int.floor_le_iff]
    push_cast
    have hmul : ((q : ℝ) + 2) * x i ≤ ((q : ℝ) + 2) * (L : ℝ) :=
      mul_le_mul_of_nonneg_left hxL (by positivity)
    linarith

lemma periodic_shift_sep (q L : ℕ) (a b k : Fin 7 → ℤ)
    (ha : ∀ i : Fin 7, 0 ≤ a i ∧ a i ≤ (((q + 2) * L : ℕ) : ℤ))
    (hb : ∀ i : Fin 7, 0 ≤ b i ∧ b i ≤ (((q + 2) * L : ℕ) : ℤ))
    (hk : k ≠ 0) :
    4 * (q : ℤ) ^ 2 ≤
      ∑ i : Fin 7, (a i - b i + (((q + 2) * L + 2 * q : ℕ) : ℤ) * k i) ^ 2 := by
  have hex : ∃ j : Fin 7, k j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hk (funext hall)
  obtain ⟨j, hj⟩ := hex
  have hsingle : 4 * (q : ℤ) ^ 2 ≤
      (a j - b j + (((q + 2) * L + 2 * q : ℕ) : ℤ) * k j) ^ 2 := by
    have haj := ha j
    have hbj := hb j
    push_cast at haj hbj ⊢
    rcases lt_or_gt_of_ne hj with hneg | hpos
    · have hk1 : k j ≤ -1 := by omega
      have hterm : a j - b j + (((q : ℤ) + 2) * (L : ℤ) + 2 * (q : ℤ)) * k j ≤ -2 * (q : ℤ) := by
        nlinarith
      nlinarith
    · have hk1 : 1 ≤ k j := by omega
      have hterm : 2 * (q : ℤ) ≤ a j - b j + (((q : ℤ) + 2) * (L : ℤ) + 2 * (q : ℤ)) * k j := by
        nlinarith
      nlinarith
  exact hsingle.trans
    (Finset.single_le_sum
      (f := fun i : Fin 7 => (a i - b i + (((q + 2) * L + 2 * q : ℕ) : ℤ) * k i) ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j))

lemma finite_cube_card_bound (h1 : H1) (L : ℕ) (hL : 2 ≤ L)
    (F : Finset (EuclideanSpace ℝ (Fin 7))) (hpack : IsSpherePacking 7 (↑F : Set _))
    (hbox : ∀ x ∈ F, ∀ i : Fin 7, x i ∈ Set.Icc (0 : ℝ) (L : ℝ)) :
    16 * F.card ≤ (L + 4) ^ 7 := by
  classical
  let r : EuclideanSpace ℝ (Fin 7) → (Fin 7 → ℤ) :=
    fun x i => ⌊((L + 2 : ℕ) : ℝ) * x i⌋
  have hinj : Set.InjOn r (↑F : Set (EuclideanSpace ℝ (Fin 7))) := by
    intro x hx y hy hxy
    by_contra hne
    have hdist : 2 ≤ dist x y := hpack x hx y hy hne
    have hsep := round_sep_int L x y hdist
    have hzero : ∑ i : Fin 7,
        (⌊((L + 2 : ℕ) : ℝ) * x i⌋ - ⌊((L + 2 : ℕ) : ℝ) * y i⌋) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : r x i = r y i := congrFun hxy i
      dsimp [r] at hi
      rw [hi, sub_self, zero_pow (by norm_num)]
    rw [hzero] at hsep
    have hLpos : (0 : ℤ) < (L : ℤ) := by omega
    nlinarith
  let m : ℕ := L * (L + 4)
  have hm_eq : m = (L + 2) * L + 2 * L := by dsimp [m]; ring
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have htorus : ∀ a ∈ F.image r, ∀ b ∈ F.image r, ∀ k : Fin 7 → ℤ, (a ≠ b ∨ k ≠ 0) →
      4 * (L : ℤ) ^ 2 ≤ ∑ i : Fin 7, (a i - b i + (m : ℤ) * k i) ^ 2 := by
    intro a ha b hb k hor
    rcases Finset.mem_image.mp ha with ⟨x, hxF, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hyF, rfl⟩
    by_cases hk : k = 0
    · subst hk
      have hne : x ≠ y := by
        intro hxy
        rcases hor with hab | hk0
        · exact hab (congrArg r hxy)
        · exact hk0 rfl
      have hdist : 2 ≤ dist x y := hpack x hxF y hyF hne
      simpa [r] using round_sep_int L x y hdist
    · rw [hm_eq]
      exact periodic_shift_sep L L (r x) (r y) k
        (floor_box_bounds L L x (hbox x hxF))
        (floor_box_bounds L L y (hbox y hyF)) hk
  have hbound := h1 L m (F.image r) hL hm_pos htorus
  rw [Finset.card_image_of_injOn hinj] at hbound
  have hm7 : m ^ 7 = (L + 4) ^ 7 * L ^ 7 := by dsimp [m]; ring
  rw [hm7] at hbound
  exact Nat.le_of_mul_le_mul_right hbound (by positivity)

/-! ### Section 3: Unconditional unit-mesh (`q = 1`) torus bound for all `m > 0` -/

open Classical in
lemma unit_mesh_cube_card_le_eight (m : ℕ) (F : Finset (Fin 7 → ℤ))
    (hsep : ∀ x ∈ F, ∀ y ∈ F, ∀ k : Fin 7 → ℤ, (x ≠ y ∨ k ≠ 0) →
      4 ≤ ∑ i : Fin 7, (x i - y i + (m : ℤ) * k i) ^ 2)
    (t : Fin 7 → ℤ) :
    (F.filter fun x => ∀ i : Fin 7, ∃ q : ℤ,
      0 ≤ x i - t i - (m : ℤ) * q ∧ x i - t i - (m : ℤ) * q ≤ 1).card ≤ 8 := by
  set S := F.filter fun x => ∀ i : Fin 7, ∃ q : ℤ,
    0 ≤ x i - t i - (m : ℤ) * q ∧ x i - t i - (m : ℤ) * q ≤ 1
  by_contra hgt
  push Not at hgt
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (by omega : 9 ≤ S.card)
  let qf : (Fin 7 → ℤ) → Fin 7 → ℤ := fun x i =>
    if hx : x ∈ S then Classical.choose ((Finset.mem_filter.mp hx).2 i) else 0
  let b : (Fin 7 → ℤ) → Fin 7 → ℤ := fun x i => x i - t i - (m : ℤ) * qf x i
  have hb01 : ∀ x ∈ T, ∀ i : Fin 7, 0 ≤ b x i ∧ b x i ≤ 1 := by
    intro x hxT i
    have hxS : x ∈ S := hTS hxT
    simpa [b, qf, hxS] using Classical.choose_spec ((Finset.mem_filter.mp hxS).2 i)
  have hpair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 4 ≤ ∑ i : Fin 7, (b x i - b y i) ^ 2 := by
    intro x hxT y hyT hxy
    have hxF : x ∈ F := (Finset.mem_filter.mp (hTS hxT)).1
    have hyF : y ∈ F := (Finset.mem_filter.mp (hTS hyT)).1
    have h4 := hsep x hxF y hyF (fun i => qf y i - qf x i) (Or.inl hxy)
    have heq : ∑ i : Fin 7, (x i - y i + (m : ℤ) * (qf y i - qf x i)) ^ 2 =
        ∑ i : Fin 7, (b x i - b y i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [b]; ring
    linarith
  have hlower : (288 : ℤ) ≤ ∑ x ∈ T, ∑ y ∈ T, ∑ i : Fin 7, (b x i - b y i) ^ 2 := by
    have h1 : ∑ x ∈ T, ∑ y ∈ T, (if x = y then (0 : ℤ) else 4) ≤
        ∑ x ∈ T, ∑ y ∈ T, ∑ i : Fin 7, (b x i - b y i) ^ 2 := by
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
      by_cases hxy : x = y
      · subst hxy; simp
      · simp only [hxy, ↓reduceIte]
        exact hpair x hx y hy hxy
    have h2 : ∑ x ∈ T, ∑ y ∈ T, (if x = y then (0 : ℤ) else 4) = 288 := by
      have hinner : ∀ x ∈ T, ∑ y ∈ T, (if x = y then (0 : ℤ) else 4) = 32 := by
        intro x hx
        have hrew : ∑ y ∈ T, (if x = y then (0 : ℤ) else 4) =
            ∑ y ∈ T, ((4 : ℤ) - if y = x then 4 else 0) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          by_cases h : x = y
          · subst h; simp
          · have h' : y ≠ x := Ne.symm h
            simp [h, h']
        rw [hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq' T x]
        simp [hx, hTcard]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, hTcard]
      norm_num
    linarith
  have hcoord : ∀ i : Fin 7, ∑ x ∈ T, ∑ y ∈ T, (b x i - b y i) ^ 2 ≤ 40 := by
    intro i
    set s : ℤ := ∑ x ∈ T, b x i
    have hbit : ∀ x ∈ T, ∀ y ∈ T, (b x i - b y i) ^ 2 = b x i + b y i - 2 * b x i * b y i := by
      intro x hx y hy
      have hbx := hb01 x hx i
      have hby := hb01 y hy i
      have hx2 : b x i ^ 2 = b x i := by
        have : b x i = 0 ∨ b x i = 1 := by omega
        rcases this with h | h <;> simp [h]
      have hy2 : b y i ^ 2 = b y i := by
        have : b y i = 0 ∨ b y i = 1 := by omega
        rcases this with h | h <;> simp [h]
      linarith [show (b x i - b y i) ^ 2 = b x i ^ 2 - 2 * b x i * b y i + b y i ^ 2 by ring]
    have hsum_eq : ∑ x ∈ T, ∑ y ∈ T, (b x i - b y i) ^ 2 = 2 * s * (9 - s) := by
      have hstep : ∑ x ∈ T, ∑ y ∈ T, (b x i - b y i) ^ 2 =
          ∑ x ∈ T, ∑ y ∈ T, (b x i + b y i - 2 * b x i * b y i) :=
        Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hbit x hx y hy
      rw [hstep]
      have hA : ∑ x ∈ T, ∑ _y ∈ T, b x i = 9 * s := by
        simp [Finset.sum_const, hTcard, s, Finset.mul_sum]
      have hB : ∑ _x ∈ T, ∑ y ∈ T, b y i = 9 * s := by
        simp [Finset.sum_const, hTcard, s]
      have hC : ∑ x ∈ T, ∑ y ∈ T, (2 * b x i * b y i) = 2 * s * s := by
        have hC1 : ∀ x ∈ T, ∑ y ∈ T, (2 * b x i * b y i) = 2 * b x i * s := by
          intro x _
          rw [← Finset.mul_sum]
        rw [Finset.sum_congr rfl hC1, ← Finset.sum_mul, ← Finset.mul_sum]
      have hsplit : ∑ x ∈ T, ∑ y ∈ T, (b x i + b y i - 2 * b x i * b y i) =
          (∑ x ∈ T, ∑ _y ∈ T, b x i) + (∑ _x ∈ T, ∑ y ∈ T, b y i) -
            (∑ x ∈ T, ∑ y ∈ T, (2 * b x i * b y i)) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hsplit, hA, hB, hC]
      ring
    rw [hsum_eq]
    rcases le_or_gt s 4 with hs | hs <;> nlinarith
  have hupper : ∑ x ∈ T, ∑ y ∈ T, ∑ i : Fin 7, (b x i - b y i) ^ 2 ≤ 280 := by
    have hswap : ∑ x ∈ T, ∑ y ∈ T, ∑ i : Fin 7, (b x i - b y i) ^ 2 =
        ∑ i : Fin 7, ∑ x ∈ T, ∑ y ∈ T, (b x i - b y i) ^ 2 := by
      trans ∑ x ∈ T, ∑ i : Fin 7, ∑ y ∈ T, (b x i - b y i) ^ 2
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap]
    calc ∑ i : Fin 7, ∑ x ∈ T, ∑ y ∈ T, (b x i - b y i) ^ 2
        ≤ ∑ _i : Fin 7, (40 : ℤ) := Finset.sum_le_sum fun i _ => hcoord i
      _ = 280 := by norm_num
  omega

/-- Unconditional resolution of the `q = 1` case of the periodic torus bound for every `m > 0`,
both even and odd, by double counting translates of `{0, 1}⁷` on `(ℤ/mℤ)⁷`. -/
lemma unit_mesh_torus_bound (m : ℕ) (hm : 0 < m) (F : Finset (Fin 7 → ℤ))
    (hsep : ∀ x ∈ F, ∀ y ∈ F, ∀ k : Fin 7 → ℤ, (x ≠ y ∨ k ≠ 0) →
      4 ≤ ∑ i : Fin 7, (x i - y i + (m : ℤ) * k i) ^ 2) :
    16 * F.card ≤ m ^ 7 := by
  classical
  by_cases hm1 : m = 1
  · subst hm1
    have hFempty : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      let k : Fin 7 → ℤ := fun i => if i = 0 then 1 else 0
      have hk : k ≠ 0 := by
        intro h0
        have := congrFun h0 0
        simp [k] at this
      have h4 := hsep x hx x hx k (Or.inr hk)
      have h1 : (∑ i : Fin 7, (x i - x i + ((1 : ℕ) : ℤ) * k i) ^ 2) = 1 := by
        simp [k]
      omega
    simp [hFempty]
  · have hm2 : 2 ≤ m := by omega
    have hmZ : (0 : ℤ) < (m : ℤ) := by omega
    let P : (Fin 7 → ℤ) → (Fin 7 → Fin m) → Prop := fun x f =>
      ∀ i : Fin 7, ∃ q : ℤ, 0 ≤ x i - (f i : ℤ) - (m : ℤ) * q ∧ x i - (f i : ℤ) - (m : ℤ) * q ≤ 1
    have hrow : ∀ x ∈ F, 128 ≤ (Finset.univ.filter fun f : Fin 7 → Fin m => P x f).card := by
      intro x _
      let g : (Fin 7 → Fin 2) → (Fin 7 → Fin m) := fun b i =>
        ⟨((x i - (b i : ℤ)) % (m : ℤ)).toNat, by
          have hnn : 0 ≤ (x i - (b i : ℤ)) % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
          have hlt : (x i - (b i : ℤ)) % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ hmZ
          omega⟩
      have hginj : Function.Injective g := by
        intro b₁ b₂ hgb
        funext i
        have hi : (g b₁ i : ℕ) = (g b₂ i : ℕ) := congrArg Fin.val (congrFun hgb i)
        have hnn1 : 0 ≤ (x i - (b₁ i : ℤ)) % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
        have hnn2 : 0 ≤ (x i - (b₂ i : ℤ)) % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
        have hmod : (x i - (b₁ i : ℤ)) % (m : ℤ) = (x i - (b₂ i : ℤ)) % (m : ℤ) := by
          dsimp [g] at hi
          omega
        have hdiv1 := Int.mul_ediv_add_emod (x i - (b₁ i : ℤ)) (m : ℤ)
        have hdiv2 := Int.mul_ediv_add_emod (x i - (b₂ i : ℤ)) (m : ℤ)
        set c : ℤ := (x i - (b₁ i : ℤ)) / (m : ℤ) - (x i - (b₂ i : ℤ)) / (m : ℤ)
        have hc : (b₂ i : ℤ) - (b₁ i : ℤ) = (m : ℤ) * c := by
          dsimp [c]
          linarith
        have hb1 : (b₁ i : ℕ) < 2 := (b₁ i).isLt
        have hb2 : (b₂ i : ℕ) < 2 := (b₂ i).isLt
        have hc0 : c = 0 := by nlinarith
        rw [hc0, mul_zero] at hc
        have hval : (b₁ i : ℕ) = (b₂ i : ℕ) := by omega
        exact Fin.ext hval
      have hgmem : ∀ b : Fin 7 → Fin 2, g b ∈ Finset.univ.filter fun f : Fin 7 → Fin m => P x f := by
        intro b
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i => ?_⟩
        refine ⟨(x i - (b i : ℤ)) / (m : ℤ), ?_⟩
        have hnn : 0 ≤ (x i - (b i : ℤ)) % (m : ℤ) := Int.emod_nonneg _ hmZ.ne'
        have hcast : ((g b i : ℕ) : ℤ) = (x i - (b i : ℤ)) % (m : ℤ) := by
          dsimp [g]
          exact Int.toNat_of_nonneg hnn
        have hdiv : (m : ℤ) * ((x i - (b i : ℤ)) / (m : ℤ)) + (x i - (b i : ℤ)) % (m : ℤ) =
            x i - (b i : ℤ) := Int.mul_ediv_add_emod (x i - (b i : ℤ)) (m : ℤ)
        have hdiff : x i - ((g b i : ℕ) : ℤ) - (m : ℤ) * ((x i - (b i : ℤ)) / (m : ℤ)) =
            (b i : ℤ) := by linarith
        have hb : (b i : ℕ) < 2 := (b i).isLt
        omega
      have hsub : Finset.univ.image g ⊆ Finset.univ.filter fun f : Fin 7 → Fin m => P x f := by
        intro f hf
        rcases Finset.mem_image.mp hf with ⟨b, _, rfl⟩
        exact hgmem b
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hginj] at hcard
      simpa using hcard
    have hlower : 128 * F.card ≤
        ∑ x ∈ F, ∑ f : Fin 7 → Fin m, (if P x f then 1 else 0) := by
      calc 128 * F.card
          = ∑ _x ∈ F, 128 := by simp [mul_comm]
        _ ≤ ∑ x ∈ F, (Finset.univ.filter fun f : Fin 7 → Fin m => P x f).card :=
            Finset.sum_le_sum hrow
        _ = ∑ x ∈ F, ∑ f : Fin 7 → Fin m, (if P x f then 1 else 0) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp [Finset.card_filter]
    have hupper : ∑ f : Fin 7 → Fin m, ∑ x ∈ F, (if P x f then 1 else 0) ≤ 8 * m ^ 7 := by
      calc ∑ f : Fin 7 → Fin m, ∑ x ∈ F, (if P x f then 1 else 0)
          = ∑ f : Fin 7 → Fin m, (F.filter fun x => P x f).card := by
            refine Finset.sum_congr rfl fun f _ => ?_
            simp [Finset.card_filter]
        _ ≤ ∑ _f : Fin 7 → Fin m, 8 :=
            Finset.sum_le_sum fun f _ => unit_mesh_cube_card_le_eight m F hsep (fun i => (f i : ℤ))
        _ = 8 * m ^ 7 := by simp [mul_comm]
    rw [Finset.sum_comm] at hlower
    omega

/-! ### Section 4: Volume scaling and assembly of `main` -/

lemma one_add_pow_seven_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 + u) ^ 7 ≤ 1 + 127 * u := by
  have h2 : u ^ 2 ≤ u := by nlinarith
  have h3 : u ^ 3 ≤ u := by nlinarith
  have h4 : u ^ 4 ≤ u := by nlinarith
  have h5 : u ^ 5 ≤ u := by nlinarith
  have h6 : u ^ 6 ≤ u := by nlinarith
  have h7 : u ^ 7 ≤ u := by nlinarith
  have hexp : (1 + u) ^ 7 =
      1 + 7 * u + 21 * u ^ 2 + 35 * u ^ 3 + 35 * u ^ 4 + 21 * u ^ 5 + 7 * u ^ 6 + u ^ 7 := by
    ring
  linarith

theorem main : H1 → H2 → OMA.R_wp_sphere_packing_R1.H4 := by
  intro h1 h2 C hC
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let L : ℕ := max 4 (⌈508 * Real.pi ^ 3 / (105 * ε)⌉₊ + 1)
  have hL4 : 4 ≤ L := le_max_left _ _
  have hL2 : 2 ≤ L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hLbig : 508 * Real.pi ^ 3 / (105 * ε) ≤ (L : ℝ) := by
    have hceil : 508 * Real.pi ^ 3 / (105 * ε) ≤ (⌈508 * Real.pi ^ 3 / (105 * ε)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have hle : (⌈508 * Real.pi ^ 3 / (105 * ε)⌉₊ + 1 : ℕ) ≤ L := le_max_right _ _
    have hle' : ((⌈508 * Real.pi ^ 3 / (105 * ε)⌉₊ : ℝ) + 1) ≤ (L : ℝ) := by exact_mod_cast hle
    linarith
  have hcount : ∀ F : Finset (EuclideanSpace ℝ (Fin 7)), IsSpherePacking 7 (↑F : Set _) →
      (∀ x ∈ F, ∀ i : Fin 7, x i ∈ Set.Icc (0 : ℝ) (L : ℝ)) →
      (F.card : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 7)) 1)).toReal ≤
        (Real.pi ^ 3 / 105 + ε) * (L : ℝ) ^ 7 := by
    intro F hpack hbox
    have hcard : 16 * F.card ≤ (L + 4) ^ 7 := finite_cube_card_bound h1 L hL2 F hpack hbox
    have hcardR : 16 * (F.card : ℝ) ≤ ((L : ℝ) + 4) ^ 7 := by exact_mod_cast hcard
    rw [OMA.R_wp_sphere_packing_R1.vol_ball7]
    have hstep1 : (F.card : ℝ) * (16 * Real.pi ^ 3 / 105) ≤
        Real.pi ^ 3 / 105 * ((L : ℝ) + 4) ^ 7 := by
      have hpi0 : 0 ≤ Real.pi ^ 3 := by positivity
      nlinarith
    have hratio : ((L : ℝ) + 4) ^ 7 = (1 + 4 / (L : ℝ)) ^ 7 * (L : ℝ) ^ 7 := by
      have hne : (L : ℝ) ≠ 0 := hLpos.ne'
      field_simp
    have hu0 : 0 ≤ 4 / (L : ℝ) := by positivity
    have hu1 : 4 / (L : ℝ) ≤ 1 := by
      rw [div_le_one hLpos]
      exact_mod_cast hL4
    have hpow : (1 + 4 / (L : ℝ)) ^ 7 ≤ 1 + 127 * (4 / (L : ℝ)) :=
      one_add_pow_seven_le hu0 hu1
    have herr : Real.pi ^ 3 / 105 * (127 * (4 / (L : ℝ))) ≤ ε := by
      have h1' : 508 * Real.pi ^ 3 ≤ (L : ℝ) * (105 * ε) := by
        exact (div_le_iff₀ (by positivity)).mp hLbig
      have h2' : Real.pi ^ 3 / 105 * (127 * (4 / (L : ℝ))) =
          508 * Real.pi ^ 3 / (105 * (L : ℝ)) := by
        ring
      rw [h2', div_le_iff₀ (by positivity)]
      linarith
    have hstep2 : Real.pi ^ 3 / 105 * (1 + 4 / (L : ℝ)) ^ 7 ≤ Real.pi ^ 3 / 105 + ε := by
      have hpi0 : 0 ≤ Real.pi ^ 3 / 105 := by positivity
      have hm := mul_le_mul_of_nonneg_left hpow hpi0
      linarith
    calc (F.card : ℝ) * (16 * Real.pi ^ 3 / 105)
        ≤ Real.pi ^ 3 / 105 * ((L : ℝ) + 4) ^ 7 := hstep1
      _ = (Real.pi ^ 3 / 105 * (1 + 4 / (L : ℝ)) ^ 7) * (L : ℝ) ^ 7 := by rw [hratio]; ring
      _ ≤ (Real.pi ^ 3 / 105 + ε) * (L : ℝ) ^ 7 :=
          mul_le_mul_of_nonneg_right hstep2 (by positivity)
  exact h2 (L : ℝ) (Real.pi ^ 3 / 105 + ε) hLpos (by positivity) hcount C hC

end OMA.R_wp_sphere_packing_R1_H4_R1
