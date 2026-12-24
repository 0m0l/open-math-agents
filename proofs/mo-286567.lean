import OMAStatements.S_mo_286567

namespace OMA.P_mo_286567

open MeasureTheory
open scoped ENNReal BigOperators Pointwise

open OMA.S_mo_286567

private lemma volume_linearIsometryEquiv_image {n : ℕ} (L : Eucl n ≃ₗᵢ[ℝ] Eucl n)
    (s : Set (Eucl n)) : volume (L '' s) = volume s := by
  have h1 : (L '' s) = L.toContinuousLinearEquiv '' s := rfl
  rw [h1, Measure.addHaar_image_continuousLinearEquiv]
  have hball_eq : L.toContinuousLinearEquiv '' Metric.ball (0 : Eucl n) 1 =
      Metric.ball (0 : Eucl n) 1 := by
    ext y
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨x, hx, rfl⟩
      change ‖L x‖ < 1
      simpa [L.norm_map] using hx
    · intro hy
      refine ⟨L.symm y, ?_, L.apply_symm_apply y⟩
      simpa [L.symm.norm_map] using hy
  have hball_vol := congrArg (fun t : Set (Eucl n) => volume t) hball_eq
  rw [Measure.addHaar_image_continuousLinearEquiv] at hball_vol
  have hpos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : Eucl n) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hne_top : volume (Metric.ball (0 : Eucl n) 1) ≠ ⊤ :=
    (Metric.isBounded_ball.measure_lt_top).ne
  have hdiv := congrArg (· / volume (Metric.ball (0 : Eucl n) 1)) hball_vol
  rw [ENNReal.mul_div_cancel_right hpos.ne' hne_top, ENNReal.div_self hpos.ne' hne_top] at hdiv
  rw [hdiv, one_mul]

private noncomputable def ainv {n : ℕ} (g : Eucl n ≃ᵃⁱ[ℝ] Eucl n) : Eucl n ≃ᵃⁱ[ℝ] Eucl n :=
  g⁻¹

private lemma volume_affineIsometryEquiv_image {n : ℕ} (g : Eucl n ≃ᵃⁱ[ℝ] Eucl n)
    (s : Set (Eucl n)) : volume (g '' s) = volume s := by
  have h1 : g '' s = (fun y => g 0 + y) '' (g.linear '' s) := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨g.linear x, ⟨x, hx, rfl⟩, ?_⟩
      have hv := g.map_vadd 0 x
      change g (x + 0) = g.linear x + g 0 at hv
      rw [add_zero] at hv
      rw [hv, add_comm]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      have hv := g.map_vadd 0 x
      change g (x + 0) = g.linear x + g 0 at hv
      rw [add_zero] at hv
      rw [hv, add_comm]
  have h2 : (fun y => g 0 + y) '' (g.linear '' s) =
      (fun y => -g 0 + y) ⁻¹' (g.linear '' s) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro hy
      exact ⟨-g 0 + y, hy, by simp⟩
  rw [h1, h2, measure_preimage_add]
  exact volume_linearIsometryEquiv_image g.linearIsometryEquiv s

private lemma volume_sim_image {n : ℕ} {c : ℝ} (hc : 0 < c) (O : Eucl n ≃ₗᵢ[ℝ] Eucl n)
    (s : Set (Eucl n)) : volume (sim c O '' s) = ENNReal.ofReal (c ^ n) * volume s := by
  have h1 : sim c O '' s = c • (O '' s) := by
    ext y
    simp [sim, Set.mem_smul_set, Set.mem_image]
  rw [h1, Measure.addHaar_smul, finrank_euclideanSpace_fin,
    abs_of_pos (pow_pos hc n), volume_linearIsometryEquiv_image]

private noncomputable def p1_c (n : ℕ) : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ))

private noncomputable def p1_w (n : ℕ) (i : Fin n) : ℝ := (2 : ℝ) ^ ((i.1 : ℝ) / (n : ℝ))

private lemma p1_w_pos (n : ℕ) (i : Fin n) : 0 < p1_w n i :=
  Real.rpow_pos_of_pos (by norm_num) _

private def p1_U (n : ℕ) : Set (Eucl n) := {x | ∀ i, x i ∈ Set.Icc 0 (p1_w n i)}

private noncomputable def p1_Λ (n : ℕ) : AddSubgroup (Eucl n) where
  carrier := {v | ∃ k : Fin n → ℤ, ∀ i, v i = (k i : ℝ) * p1_w n i}
  zero_mem' := ⟨0, fun i => by simp⟩
  add_mem' := by
    rintro u v ⟨ku, hku⟩ ⟨kv, hkv⟩
    refine ⟨ku + kv, fun i => ?_⟩
    simp [hku i, hkv i, add_mul]
  neg_mem' := by
    rintro v ⟨k, hk⟩
    refine ⟨-k, fun i => ?_⟩
    simp [hk i]

private noncomputable def p1_G (n : ℕ) : Subgroup (Eucl n ≃ᵃⁱ[ℝ] Eucl n) where
  carrier := {g | ∃ v ∈ p1_Λ n, g = AffineIsometryEquiv.constVAdd ℝ (Eucl n) v}
  one_mem' := ⟨0, (p1_Λ n).zero_mem, by ext x; simp⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨u + v, (p1_Λ n).add_mem hu hv, ?_⟩
    ext x
    simp [add_assoc]
  inv_mem' := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨-v, (p1_Λ n).neg_mem hv, ?_⟩
    symm
    apply eq_inv_of_mul_eq_one_left
    ext x
    simp

private lemma p1_disc (n : ℕ) (hn0 : 0 < n) : IsDiscrete (p1_G n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  intro x R
  let N : ℕ := Nat.ceil (max R 0 / Finset.univ.inf' Finset.univ_nonempty (p1_w n))
  let box : Set (Fin n → ℤ) := {k | ∀ i, |k i| ≤ (N : ℤ)}
  have hbox_fin : box.Finite := by
    refine (Set.finite_range (fun f : (Fin n → Set.Icc (-(N : ℤ)) (N : ℤ)) =>
      fun i => (f i).1)).subset ?_
    intro k hk
    exact ⟨fun i => ⟨k i, abs_le.mp (hk i)⟩, rfl⟩
  let φ : (Fin n → ℤ) → (Eucl n ≃ᵃⁱ[ℝ] Eucl n) := fun k =>
    AffineIsometryEquiv.constVAdd ℝ (Eucl n) (WithLp.toLp 2 (fun i => (k i : ℝ) * p1_w n i))
  refine (hbox_fin.image φ).subset ?_
  rintro g ⟨⟨v, ⟨k, hk⟩, rfl⟩, hdist⟩
  refine ⟨k, fun i => ?_, ?_⟩
  · have h1 : ‖v i‖ ≤ ‖v‖ := PiLp.norm_apply_le v i
    have h2 : ‖v‖ ≤ R := by
      simpa [dist_eq_norm, vadd_eq_add] using hdist
    have h3 : |(k i : ℝ)| * p1_w n i ≤ R := by
      calc |(k i : ℝ)| * p1_w n i
          = |(k i : ℝ) * p1_w n i| := by rw [abs_mul, abs_of_pos (p1_w_pos n i)]
        _ = ‖v i‖ := by rw [← hk i]; rfl
        _ ≤ ‖v‖ := h1
        _ ≤ R := h2
    have hmin : Finset.univ.inf' Finset.univ_nonempty (p1_w n) ≤ p1_w n i :=
      Finset.inf'_le (p1_w n) (Finset.mem_univ i)
    have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty (p1_w n) := by
      rw [Finset.lt_inf'_iff]
      intro j _
      exact p1_w_pos n j
    have h4 : |(k i : ℝ)| ≤ max R 0 / Finset.univ.inf' Finset.univ_nonempty (p1_w n) := by
      calc |(k i : ℝ)| ≤ R / p1_w n i := (le_div_iff₀ (p1_w_pos n i)).mpr h3
        _ ≤ max R 0 / p1_w n i := div_le_div_of_nonneg_right (le_max_left R 0) (p1_w_pos n i).le
        _ ≤ max R 0 / Finset.univ.inf' Finset.univ_nonempty (p1_w n) :=
          div_le_div_of_nonneg_left (le_max_right R 0) hmin_pos hmin
    have h5 : |(k i : ℝ)| ≤ (N : ℝ) := h4.trans (Nat.le_ceil _)
    exact_mod_cast h5
  · have hv_eq : WithLp.toLp 2 (fun i => (k i : ℝ) * p1_w n i) = v := by
      ext i
      exact (hk i).symm
    exact congrArg (AffineIsometryEquiv.constVAdd ℝ (Eucl n)) hv_eq

private lemma p1_poly (n : ℕ) : IsConvexPolytope (p1_U n) := by
  let corner : (Fin n → Bool) → Eucl n := fun b =>
    WithLp.toLp 2 (fun i => if b i then p1_w n i else 0)
  refine ⟨Finset.univ.image corner, ?_⟩
  apply le_antisymm
  · intro x hx
    let t : Fin n → Bool → ℝ := fun i b => if b then x i / p1_w n i else 1 - x i / p1_w n i
    let μ : (Fin n → Bool) → ℝ := fun b => ∏ i : Fin n, t i (b i)
    have ht_nonneg : ∀ i b, 0 ≤ t i b := by
      intro i b
      have hxi := hx i
      cases b
      · simp [t, div_le_one (p1_w_pos n i) |>.mpr hxi.2]
      · simp [t, div_nonneg hxi.1 (p1_w_pos n i).le]
    have hμ_nonneg : ∀ b ∈ (Finset.univ : Finset (Fin n → Bool)), 0 ≤ μ b :=
      fun b _ => Finset.prod_nonneg (fun i _ => ht_nonneg i (b i))
    have ht_sum : ∀ i, (∑ b : Bool, t i b) = 1 := by
      intro i
      rw [show (Finset.univ : Finset Bool) = {true, false} from rfl,
        Finset.sum_pair (by decide)]
      simp [t]
    have hμ_sum : (∑ b : Fin n → Bool, μ b) = 1 := by
      calc (∑ b : Fin n → Bool, ∏ i : Fin n, t i (b i))
          = ∏ i : Fin n, ∑ b : Bool, t i b := (Fintype.prod_sum t).symm
        _ = 1 := by simp only [ht_sum, Finset.prod_const_one]
    have hcm : Finset.univ.centerMass μ corner = x := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hμ_sum]
      ext j
      have hcoord : (∑ b : Fin n → Bool, μ b • corner b) j =
          ∑ b : Fin n → Bool, ∏ i : Fin n,
            (if i = j then t i (b i) * (if b i then p1_w n i else 0) else t i (b i)) := by
        have hsum_j : (∑ b : Fin n → Bool, μ b • corner b) j =
            ∑ b : Fin n → Bool, μ b * (if b j then p1_w n j else 0) := by
          simp [corner, mul_ite]
        rw [hsum_j]
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only [μ]
        rw [← Finset.mul_prod_erase Finset.univ (fun i => t i (b i)) (Finset.mem_univ j)]
        rw [← Finset.mul_prod_erase Finset.univ
          (fun i => if i = j then t i (b i) * (if b i then p1_w n i else 0) else t i (b i))
          (Finset.mem_univ j)]
        rw [if_pos rfl]
        have herase : ∏ i ∈ Finset.univ.erase j,
            (if i = j then t i (b i) * (if b i then p1_w n i else 0) else t i (b i)) =
            ∏ i ∈ Finset.univ.erase j, t i (b i) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          rw [if_neg (Finset.ne_of_mem_erase hi)]
        rw [herase]
        ring
      rw [hcoord, (Fintype.prod_sum (fun i bi =>
        if i = j then t i bi * (if bi then p1_w n i else 0) else t i bi)).symm]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have herase2 : ∏ i ∈ Finset.univ.erase j, ∑ bi : Bool,
          (if i = j then t i bi * (if bi then p1_w n i else 0) else t i bi) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hne := Finset.ne_of_mem_erase hi
        simp only [hne, ↓reduceIte]
        exact ht_sum i
      rw [herase2, mul_one]
      simp only [↓reduceIte]
      rw [show (Finset.univ : Finset Bool) = {true, false} from rfl,
        Finset.sum_pair (by decide)]
      simp [t, div_mul_cancel₀ _ (p1_w_pos n j).ne']
    rw [← hcm, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact Finset.centerMass_mem_convexHull _ hμ_nonneg (by rw [hμ_sum]; exact zero_lt_one)
      (fun b _ => Set.mem_range_self b)
  · refine convexHull_min ?_ ?_
    · rintro y hy i
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hy
      obtain ⟨b, rfl⟩ := hy
      dsimp only [corner]
      cases b i
      · simp [(p1_w_pos n i).le]
      · simp [(p1_w_pos n i).le]
    · intro x hx y hy a b ha hb hab i
      exact convex_Icc (0 : ℝ) (p1_w n i) (hx i) (hy i) ha hb hab

private def p1_σ (n : ℕ) (hn0 : 0 < n) : Fin n ≃ Fin n where
  toFun i := if i.1 = 0 then ⟨n - 1, Nat.sub_lt hn0 one_pos⟩
    else ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
  invFun i := if h : i.1 + 1 = n then ⟨0, hn0⟩
    else ⟨i.1 + 1, Nat.lt_of_le_of_ne (Nat.succ_le_of_lt i.2) h⟩
  left_inv i := by
    rcases i with ⟨i, hi⟩
    apply Fin.ext
    dsimp only
    by_cases h0 : i = 0
    · have h1 : n - 1 + 1 = n := by omega
      simp [h0, h1]
    · have h1 : ¬ (i - 1 + 1 = n) := by omega
      simp [h0, h1]
      omega
  right_inv i := by
    rcases i with ⟨i, hi⟩
    apply Fin.ext
    dsimp only
    by_cases hn1 : i + 1 = n
    · simp [hn1]
      omega
    · simp [hn1]

private noncomputable def p1_O (n : ℕ) (hn0 : 0 < n) : Eucl n ≃ₗᵢ[ℝ] Eucl n :=
  let σ : Fin n ≃ Fin n := p1_σ n hn0
  let O_le : Eucl n ≃ₗ[ℝ] Eucl n :=
    { toFun := fun x => WithLp.toLp 2 (fun i => x (σ i))
      invFun := fun x => WithLp.toLp 2 (fun i => x (σ.symm i))
      map_add' := fun x y => by ext i; simp
      map_smul' := fun r x => by ext i; simp
      left_inv := fun x => by ext i; simp
      right_inv := fun x => by ext i; simp }
  { toLinearEquiv := O_le
    norm_map' := fun x => by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      exact σ.sum_comp (fun i => ‖x i‖ ^ 2) }

private lemma p1_conj (n : ℕ) (hn0 : 0 < n) : ConjInto (p1_G n) (p1_c n) (p1_O n hn0) := by
  have : NeZero n := ⟨hn0.ne'⟩
  let σ : Fin n ≃ Fin n := p1_σ n hn0
  rintro _ ⟨v, ⟨k, hk⟩, rfl⟩
  let v' : Eucl n := sim (p1_c n) (p1_O n hn0) v
  have hv'_mem : v' ∈ p1_Λ n := by
    let k' : Fin n → ℤ := fun i => if i = 0 then 2 * k ⟨n - 1, Nat.sub_lt hn0 one_pos⟩ else k (σ i)
    refine ⟨k', fun i => ?_⟩
    have hv'_i : v' i = p1_c n * v (σ i) := rfl
    rw [hv'_i, hk (σ i)]
    by_cases hi0 : i = 0
    · subst hi0
      have hσ0_eq : σ 0 = ⟨n - 1, Nat.sub_lt hn0 one_pos⟩ := by
        apply Fin.ext
        simp [σ, p1_σ]
      rw [hσ0_eq]
      have hcw : p1_c n * p1_w n ⟨n - 1, Nat.sub_lt hn0 one_pos⟩ = 2 * p1_w n 0 := by
        dsimp [p1_c, p1_w]
        rw [← Real.rpow_add (by norm_num)]
        have hexp : (1 : ℝ) / (n : ℝ) + ((n - 1 : ℕ) : ℝ) / (n : ℝ) = 1 := by
          have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
          have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            rw [Nat.cast_sub hn0]
            simp
          rw [hsub]
          field_simp [hn_ne]
          ring
        rw [hexp, Real.rpow_one]
        simp
      simp only [k', ↓reduceIte, Int.cast_mul, Int.cast_ofNat]
      calc p1_c n * ((k ⟨n - 1, Nat.sub_lt hn0 one_pos⟩ : ℝ) *
            p1_w n ⟨n - 1, Nat.sub_lt hn0 one_pos⟩)
          = (k ⟨n - 1, Nat.sub_lt hn0 one_pos⟩ : ℝ) *
            (p1_c n * p1_w n ⟨n - 1, Nat.sub_lt hn0 one_pos⟩) := by ring
        _ = (k ⟨n - 1, Nat.sub_lt hn0 one_pos⟩ : ℝ) * (2 * p1_w n 0) := by rw [hcw]
        _ = 2 * (k ⟨n - 1, Nat.sub_lt hn0 one_pos⟩ : ℝ) * p1_w n 0 := by ring
    · simp only [k', hi0]
      have hi_val : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
      have hσ_val : (σ i).1 + 1 = i.1 := by
        simp only [σ, p1_σ, Equiv.coe_fn_mk, hi_val, ↓reduceIte]
        omega
      have hcw : p1_c n * p1_w n (σ i) = p1_w n i := by
        dsimp [p1_c, p1_w]
        rw [← Real.rpow_add (by norm_num)]
        congr 1
        have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
        have hcast : ((σ i).1 : ℝ) + 1 = (i.1 : ℝ) := by exact_mod_cast hσ_val
        field_simp [hn_ne]
        linarith
      calc p1_c n * ((k (σ i) : ℝ) * p1_w n (σ i))
          = (k (σ i) : ℝ) * (p1_c n * p1_w n (σ i)) := by ring
        _ = (k (σ i) : ℝ) * p1_w n i := by rw [hcw]
  refine ⟨AffineIsometryEquiv.constVAdd ℝ (Eucl n) v', ⟨v', hv'_mem, rfl⟩, fun x => ?_⟩
  simp [sim, v', smul_add]

private lemma part1 (n : ℕ) (hn : 3 ≤ n) : (2 : ℝ≥0∞) ∈ ratios n := by
  have hn0 : 0 < n := by omega
  let c : ℝ := p1_c n
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc_gt1 : 1 < c := Real.one_lt_rpow (by norm_num) (by positivity)
  have hc_pow : c ^ n = 2 := by
    dsimp [c, p1_c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hmul : (1 : ℝ) / (n : ℝ) * (n : ℝ) = 1 := by
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
      field_simp [hn_ne]
    rw [hmul, Real.rpow_one]
  let O : Eucl n ≃ₗᵢ[ℝ] Eucl n := p1_O n hn0
  let w : Fin n → ℝ := p1_w n
  have hw_pos : ∀ i, 0 < w i := p1_w_pos n
  let U : Set (Eucl n) := p1_U n
  let G : Subgroup (Eucl n ≃ᵃⁱ[ℝ] Eucl n) := p1_G n
  have hG_disc : IsDiscrete G := p1_disc n hn0
  have hU_cov : ∀ x : Eucl n, ∃ g ∈ G, g x ∈ U := by
    intro x
    let k : Fin n → ℤ := fun i => -Int.floor (x i / w i)
    let v : Eucl n := WithLp.toLp 2 (fun i => (k i : ℝ) * w i)
    refine ⟨AffineIsometryEquiv.constVAdd ℝ (Eucl n) v, ⟨v, ⟨k, fun i => rfl⟩, rfl⟩, fun i => ?_⟩
    have hfl := Int.floor_le (x i / w i)
    have hlt := Int.lt_floor_add_one (x i / w i)
    have hwi := hw_pos i
    have hx_eq : (AffineIsometryEquiv.constVAdd ℝ (Eucl n) v x) i = x i + (k i : ℝ) * w i := by
      simp [v, add_comm]
    rw [hx_eq]
    constructor
    · have h0 : 0 ≤ x i / w i - (Int.floor (x i / w i) : ℝ) := sub_nonneg.mpr hfl
      have hmul := mul_nonneg h0 hwi.le
      have : (x i / w i - (Int.floor (x i / w i) : ℝ)) * w i = x i + (k i : ℝ) * w i := by
        simp only [k, Int.cast_neg, sub_mul, div_mul_cancel₀ _ hwi.ne']
        ring
      linarith
    · have h1 : x i / w i - (Int.floor (x i / w i) : ℝ) ≤ 1 := by linarith
      have hmul := mul_le_mul_of_nonneg_right h1 hwi.le
      have : (x i / w i - (Int.floor (x i / w i) : ℝ)) * w i = x i + (k i : ℝ) * w i := by
        simp only [k, Int.cast_neg, sub_mul, div_mul_cancel₀ _ hwi.ne']
        ring
      linarith
  have hU_poly : IsConvexPolytope U := p1_poly n
  have hU_comp : IsCompact U := by
    obtain ⟨S, hU_eq⟩ := hU_poly
    rw [hU_eq]
    exact S.finite_toSet.isCompact_convexHull ℝ
  have hG_cocomp : IsCocompact G := ⟨U, hU_comp, hU_cov⟩
  have hG_orient : IsOrientationPreserving G := by
    rintro _ ⟨v, _, rfl⟩
    have hlin : ((AffineIsometryEquiv.constVAdd ℝ (Eucl n) v).linear : Eucl n →ₗ[ℝ] Eucl n) =
        LinearMap.id := by
      apply LinearMap.ext
      intro x
      have hv := (AffineIsometryEquiv.constVAdd ℝ (Eucl n) v).map_vadd 0 x
      simp only [vadd_eq_add, add_zero] at hv
      have hv0 : (AffineIsometryEquiv.constVAdd ℝ (Eucl n) v) x = v + x := rfl
      have hv1 : (AffineIsometryEquiv.constVAdd ℝ (Eucl n) v) 0 = v := by
        change v + 0 = v
        exact add_zero v
      rw [hv0, hv1, add_comm v x] at hv
      exact (add_right_cancel hv).symm
    rw [hlin, LinearMap.det_id]
    exact zero_lt_one
  have hU_int : (interior U).Nonempty := by
    let openBox : Set (Eucl n) := {x | ∀ i, x i ∈ Set.Ioo 0 (w i)}
    have hopen : IsOpen openBox := by
      have : openBox = ⋂ i : Fin n, (fun x : Eucl n => x i) ⁻¹' Set.Ioo 0 (w i) := by
        ext x
        simp [openBox]
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
    have hsub : openBox ⊆ U := fun x hx i => Set.Ioo_subset_Icc_self (hx i)
    have hmem : WithLp.toLp 2 (fun i => w i / 2) ∈ openBox := by
      intro i
      exact ⟨half_pos (hw_pos i), half_lt_self (hw_pos i)⟩
    exact ⟨_, interior_maximal hsub hopen hmem⟩
  have hU_union : (⋃ g ∈ G, g '' U) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_univ, iff_true]
    obtain ⟨g, hg, hgx⟩ := hU_cov x
    refine ⟨g⁻¹, G.inv_mem hg, g x, hgx, by simp⟩
  have hU_int_sub : ∀ x ∈ interior U, ∀ i, x i ∈ Set.Ioo 0 (w i) := by
    intro x hx i
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨r, hr_pos, hr_sub⟩ := hx
    let d : Eucl n := WithLp.toLp 2 (fun j => if j = i then r / 2 else 0)
    have hd_norm : ‖d‖ < r := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ j : Fin n, ‖d j‖ ^ 2 = (r / 2) ^ 2 := by
        rw [Finset.sum_eq_single i]
        · simp [d, abs_of_pos hr_pos]
        · intro j _ hj
          simp [d, hj]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hsum, Real.sqrt_sq (half_pos hr_pos).le]
      linarith
    have hminus : x - d ∈ U := hr_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hd_norm)
    have hplus : x + d ∈ U := hr_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hd_norm)
    have h1 := (hminus i).1
    have h2 := (hplus i).2
    have hdm : (x - d) i = x i - r / 2 := by simp [d]
    have hdp : (x + d) i = x i + r / 2 := by simp [d]
    rw [hdm] at h1
    rw [hdp] at h2
    exact ⟨by linarith, by linarith⟩
  have hU_disj : ∀ g ∈ G, g ≠ 1 → Disjoint (g '' interior U) (interior U) := by
    rintro g ⟨v, ⟨k, hk⟩, rfl⟩ hg_ne
    rw [Set.disjoint_left]
    rintro x ⟨y, hy, rfl⟩ hx
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hg_ne
      rw [hv0]
      ext z
      simp
    have hk_ne : ∃ i, k i ≠ 0 := by
      by_contra h0
      push Not at h0
      apply hv_ne
      ext i
      simp [hk i, h0 i]
    obtain ⟨i, hi⟩ := hk_ne
    have hyi := hU_int_sub y hy i
    have hxi := hU_int_sub (AffineIsometryEquiv.constVAdd ℝ (Eucl n) v y) hx i
    have hval : (AffineIsometryEquiv.constVAdd ℝ (Eucl n) v y) i = (k i : ℝ) * w i + y i := by
      dsimp only [w]
      simp [hk i]
    rw [hval] at hxi
    have hwi := hw_pos i
    have hk_lt : (k i : ℝ) < 1 := by nlinarith [hyi.1, hxi.2]
    have hk_gt : -1 < (k i : ℝ) := by nlinarith [hyi.2, hxi.1]
    have hk1 : k i < 1 := by exact_mod_cast hk_lt
    have hk2 : -1 < k i := by exact_mod_cast hk_gt
    omega
  have hConj : ConjInto G c O := p1_conj n hn0
  have hU_vol_pos : 0 < volume U :=
    (isOpen_interior.measure_pos volume hU_int).trans_le (measure_mono interior_subset)
  have hU_vol_ne_top : volume U ≠ ⊤ := hU_comp.measure_lt_top.ne
  have hratio : volume (sim c O '' U) / volume U = 2 := by
    rw [volume_sim_image hc_pos O U, hc_pow, ENNReal.ofReal_ofNat]
    exact ENNReal.mul_div_cancel_right hU_vol_pos.ne' hU_vol_ne_top
  exact ⟨G, U, c, O, ⟨hG_disc, hG_cocomp⟩, hG_orient, ⟨hU_poly, hU_int, hU_union, hU_disj⟩,
    hc_gt1, hConj, hratio.symm⟩

private lemma part2 (n : ℕ) (hn : 3 ≤ n) : ∀ r ∈ ratios n, (2 : ℝ≥0∞) ≤ r := by
  rintro r ⟨G, U, c, O, hG_cryst, _, hU, hc, hConj, rfl⟩
  have hn0 : 0 < n := by omega
  have : Nontrivial (Eucl n) := by
    refine ⟨⟨0, WithLp.toLp 2 (fun _ => 1), fun h => ?_⟩⟩
    have := congr_fun (congr_arg WithLp.ofLp h) ⟨0, hn0⟩
    simp at this
  obtain ⟨S, hU_eq⟩ := hU.1
  have hU_conv : Convex ℝ U := by rw [hU_eq]; exact convex_convexHull ℝ _
  have hU_comp : IsCompact U := by rw [hU_eq]; exact S.finite_toSet.isCompact_convexHull ℝ
  have hU_closed : IsClosed U := hU_comp.isClosed
  have hU_pos : 0 < volume U :=
    (isOpen_interior.measure_pos volume hU.2.1).trans_le (measure_mono interior_subset)
  have hU_ne_top : volume U ≠ ⊤ := hU_comp.measure_lt_top.ne
  have hU_front : volume (frontier U) = 0 := hU_conv.addHaar_frontier volume
  have hU_diff : volume (U \ interior U) = 0 := by
    refine measure_mono_null ?_ hU_front
    intro x hx
    exact ⟨subset_closure hx.1, hx.2⟩
  have hU_int_vol : volume (interior U) = volume U := by
    have hsplit := measure_inter_add_sdiff (μ := volume) U
      (isOpen_interior : IsOpen (interior U)).measurableSet
    rw [Set.inter_eq_right.mpr interior_subset, hU_diff, add_zero] at hsplit
    exact hsplit
  have hc_pos : 0 < c := by linarith
  have hcn_gt1 : 1 < c ^ n := one_lt_pow₀ hc hn0.ne'
  have hsim_lt : volume U < volume (sim c O '' U) := by
    rw [volume_sim_image hc_pos O U]
    have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal (c ^ n) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hcn_gt1
    calc volume U = volume U * 1 := (mul_one _).symm
      _ < volume U * ENNReal.ofReal (c ^ n) :=
        ENNReal.mul_lt_mul_right hU_pos.ne' hU_ne_top h1
      _ = ENNReal.ofReal (c ^ n) * volume U := mul_comm _ _
  have hG_count : Countable G := by
    have hG_set : (G : Set (Eucl n ≃ᵃⁱ[ℝ] Eucl n)) =
        ⋃ k : ℕ, {g | g ∈ G ∧ dist (g 0) 0 ≤ (k : ℝ)} := by
      ext g
      simp only [SetLike.mem_coe, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro hg
        obtain ⟨k, hk⟩ := exists_nat_ge (dist (g 0) 0)
        exact ⟨k, hg, hk⟩
      · rintro ⟨_, hg, _⟩
        exact hg
    have hcount : (G : Set (Eucl n ≃ᵃⁱ[ℝ] Eucl n)).Countable := by
      rw [hG_set]
      exact Set.countable_iUnion fun k => (hG_cryst.1 0 k).countable
    exact hcount.to_subtype
  let Φ : Eucl n ≃ₜ Eucl n :=
    { toFun := sim c O
      invFun := fun y => c⁻¹ • O.symm y
      left_inv := fun x => by simp [sim, smul_smul, hc_pos.ne']
      right_inv := fun y => by simp [sim, smul_smul, hc_pos.ne']
      continuous_toFun := (continuous_const_smul c).comp O.continuous
      continuous_invFun := (continuous_const_smul c⁻¹).comp O.symm.continuous }
  have hΦ_apply : ∀ x, Φ x = sim c O x := fun _ => rfl
  let H : Subgroup G :=
    { carrier := {g : G | ∃ g₀ ∈ G, ∀ x, Φ (g₀ x) = g.1 (Φ x)}
      one_mem' := ⟨1, G.one_mem, fun x => rfl⟩
      mul_mem' := by
        rintro a b ⟨ga, hga, ha⟩ ⟨gb, hgb, hb⟩
        refine ⟨ga * gb, G.mul_mem hga hgb, fun x => ?_⟩
        simp [ha, hb]
      inv_mem' := by
        rintro a ⟨ga, hga, ha⟩
        refine ⟨ga⁻¹, G.inv_mem hga, fun x => ?_⟩
        apply a.1.injective
        have h1 : a.1 (a⁻¹.1 (Φ x)) = Φ x := by
          change a.1 (a.1⁻¹ (Φ x)) = Φ x
          simp
        rw [h1, ← ha (ga⁻¹ x)]
        simp }
  let V : Set (Eucl n) := Φ '' interior U
  have hV_open : IsOpen V := Φ.isOpenMap _ isOpen_interior
  have hV_vol : volume V = volume (sim c O '' U) := by
    dsimp only [V]
    rw [show Φ '' interior U = sim c O '' interior U from rfl,
      volume_sim_image hc_pos O (interior U), hU_int_vol,
      volume_sim_image hc_pos O U]
  have hH_count : Countable H := inferInstance
  have hH_disj : Pairwise fun h₁ h₂ : H => Disjoint (ainv h₁.1.1 '' V) (ainv h₂.1.1 '' V) := by
    intro h₁ h₂ hne
    rw [Set.disjoint_left]
    rintro y ⟨x₁, hx₁, hy₁⟩ ⟨x₂, hx₂, hy₂⟩
    have hmul_ne : h₂ * h₁⁻¹ ≠ 1 := by
      intro heq
      apply hne
      exact (mul_inv_eq_one.mp heq).symm
    obtain ⟨g₀, hg₀, hconj⟩ := (h₂ * h₁⁻¹).2
    have hg₀_ne : g₀ ≠ 1 := by
      intro hg0
      apply hmul_ne
      apply Subtype.ext
      apply Subtype.ext
      apply AffineIsometryEquiv.ext
      intro x
      have := hconj (Φ.symm x)
      rw [hg0, AffineIsometryEquiv.coe_one, id_eq, Φ.apply_symm_apply] at this
      exact this.symm
    have hdisj := hU.2.2.2 g₀ hg₀ hg₀_ne
    have hdisj_Φ : Disjoint (Φ '' (g₀ '' interior U)) V := by
      rw [Set.disjoint_left]
      rintro z ⟨_, ⟨u, hu, rfl⟩, rfl⟩ ⟨v, hv, hvz⟩
      have : g₀ u = v := Φ.injective hvz.symm
      exact hdisj.le_bot ⟨⟨u, hu, this⟩, hv⟩
    have himg_eq : Φ '' (g₀ '' interior U) = (h₂ * h₁⁻¹).1.1 '' V := by
      ext z
      simp only [Set.mem_image, V]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨Φ u, ⟨u, hu, rfl⟩, (hconj u).symm⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨g₀ u, ⟨u, hu, rfl⟩, hconj u⟩
    rw [himg_eq] at hdisj_Φ
    have hx₁_eq : h₁.1.1 y = x₁ := by
      rw [← hy₁]
      dsimp [ainv]
      simp
    have hx₂_eq : h₂.1.1 y = x₂ := by
      rw [← hy₂]
      dsimp [ainv]
      simp
    have hmem : x₂ ∈ (h₂ * h₁⁻¹).1.1 '' V := by
      refine ⟨x₁, hx₁, ?_⟩
      change (h₂.1.1 * h₁.1.1⁻¹) x₁ = x₂
      rw [← hx₁_eq, AffineIsometryEquiv.coe_mul, Function.comp_apply]
      simp [hx₂_eq]
    exact hdisj_Φ.le_bot ⟨hmem, hx₂⟩
  have hH_cover : volume (Set.univ \ ⋃ h : H, ainv h.1.1 '' V) = 0 := by
    have hsub : (Set.univ \ ⋃ h : H, ainv h.1.1 '' V) ⊆
        ⋃ h : H, ainv h.1.1 '' (Φ '' (U \ interior U)) := by
      rintro y ⟨_, hy⟩
      have hy_univ : Φ.symm y ∈ ⋃ g₀ ∈ G, g₀ '' U := by
        rw [hU.2.2.1]
        trivial
      simp only [Set.mem_iUnion, Set.mem_image] at hy_univ hy ⊢
      obtain ⟨g₀, hg₀, u, hu, hgu⟩ := hy_univ
      obtain ⟨k, hk, hconj⟩ := hConj g₀ hg₀
      let hk_mem : (⟨k, hk⟩ : G) ∈ H := ⟨g₀, hg₀, hconj⟩
      let h : H := (⟨⟨k, hk⟩, hk_mem⟩ : H)⁻¹
      have h1 : k (Φ u) = y := by
        rw [hΦ_apply, ← hconj u, ← hΦ_apply, hgu, Φ.apply_symm_apply]
      have hainv : ainv h.1.1 = k := by
        dsimp [ainv, h]
        exact inv_inv k
      refine ⟨h, Φ u, ⟨u, ⟨hu, fun hu_int => ?_⟩, rfl⟩, ?_⟩
      · apply hy
        refine ⟨h, Φ u, ⟨u, hu_int, rfl⟩, ?_⟩
        rw [hainv]
        exact h1
      · rw [hainv]
        exact h1
    refine measure_mono_null hsub (measure_iUnion_null fun h => ?_)
    rw [volume_affineIsometryEquiv_image, show Φ '' (U \ interior U) = sim c O '' (U \ interior U) from rfl,
      volume_sim_image hc_pos O (U \ interior U), hU_diff, mul_zero]
  have hG_cover : volume (Set.univ \ ⋃ g : G, g.1 '' interior U) = 0 := by
    have hsub : (Set.univ \ ⋃ g : G, g.1 '' interior U) ⊆
        ⋃ g : G, g.1 '' (U \ interior U) := by
      rintro x ⟨_, hx⟩
      have hx_univ : x ∈ ⋃ g ∈ G, g '' U := by rw [hU.2.2.1]; trivial
      simp only [Set.mem_iUnion, Set.mem_image] at hx_univ hx ⊢
      obtain ⟨g, hg, u, hu, rfl⟩ := hx_univ
      refine ⟨⟨g, hg⟩, u, ⟨hu, fun hu_int => hx ⟨⟨g, hg⟩, u, hu_int, rfl⟩⟩, rfl⟩
    refine measure_mono_null hsub (measure_iUnion_null fun g => ?_)
    rw [volume_affineIsometryEquiv_image, hU_diff]
  have hG_disj : Pairwise fun g₁ g₂ : G => Disjoint (g₁.1 '' interior U) (g₂.1 '' interior U) := by
    intro g₁ g₂ hne
    rw [Set.disjoint_left]
    rintro x ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, h2⟩
    have hmul_ne : g₂⁻¹ * g₁ ≠ 1 := by
      intro heq
      apply hne
      exact (inv_mul_eq_one.mp heq).symm
    have hdisj := hU.2.2.2 (g₂⁻¹ * g₁).1 (g₂⁻¹ * g₁).2 (fun h => hmul_ne (Subtype.ext h))
    apply hdisj.le_bot
    refine ⟨⟨u₁, hu₁, ?_⟩, hu₂⟩
    change (g₂.1⁻¹ * g₁.1) u₁ = u₂
    rw [AffineIsometryEquiv.coe_mul, Function.comp_apply, ← h2]
    simp
  have hV_sum : volume V = ∑' g : G, volume (V ∩ g.1 '' interior U) := by
    have hG_open : ∀ g : G, IsOpen (g.1 '' interior U) := fun g => by
      simpa only [AffineIsometryEquiv.coe_toHomeomorph] using
        g.1.toHomeomorph.isOpenMap (interior U) isOpen_interior
    have h1 : volume V = volume (V ∩ ⋃ g : G, g.1 '' interior U) := by
      have hdiff : volume (V \ ⋃ g : G, g.1 '' interior U) = 0 :=
        measure_mono_null (Set.sdiff_subset_sdiff_left (Set.subset_univ V)) hG_cover
      have hsplit := measure_inter_add_sdiff (μ := volume) V
        (MeasurableSet.iUnion fun g : G => (hG_open g).measurableSet)
      rw [hdiff, add_zero] at hsplit
      exact hsplit.symm
    rw [h1, Set.inter_iUnion, measure_iUnion]
    · intro g₁ g₂ hne
      exact (hG_disj hne).mono Set.inter_subset_right Set.inter_subset_right
    · intro g
      exact (hV_open.inter (hG_open g)).measurableSet
  let s : G ⧸ H → G := Quotient.out
  let e : (G ⧸ H) × H ≃ G :=
    { toFun := fun p => p.2.1 * (s p.1)⁻¹
      invFun := fun g => (⟦g⁻¹⟧, ⟨g * s ⟦g⁻¹⟧, by
        have hq : (⟦s ⟦g⁻¹⟧⟧ : G ⧸ H) = ⟦g⁻¹⟧ := Quotient.out_eq _
        rw [QuotientGroup.eq] at hq
        have hinv := H.inv_mem hq
        simpa [mul_assoc] using hinv⟩)
      left_inv := by
        rintro ⟨q, h⟩
        have hq : (⟦(h.1 * (s q)⁻¹)⁻¹⟧ : G ⧸ H) = q := by
          rw [mul_inv_rev, inv_inv]
          have : (⟦s q * h.1⁻¹⟧ : G ⧸ H) = ⟦s q⟧ := by
            rw [QuotientGroup.eq]
            simp
          rw [this]
          exact Quotient.out_eq q
        refine Prod.ext hq (Subtype.ext ?_)
        dsimp only
        rw [hq]
        simp [mul_assoc]
      right_inv := fun g => by simp [mul_assoc] }
  have hcoset_sum : volume V = ∑' _ : G ⧸ H, volume U := by
    rw [hV_sum, ← e.tsum_eq, ENNReal.tsum_prod']
    refine tsum_congr fun q => ?_
    have hinner : ∀ h : H, volume (V ∩ (e (q, h)).1 '' interior U) =
        volume (ainv h.1.1 '' V ∩ ainv (s q).1 '' interior U) := by
      intro h
      have himg : (e (q, h)).1 '' interior U = h.1.1 '' (ainv (s q).1 '' interior U) := by
        ext x
        simp only [e, Equiv.coe_fn_mk, Set.mem_image]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨ainv (s q).1 u, ⟨u, hu, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          exact ⟨u, hu, rfl⟩
      rw [himg, ← volume_affineIsometryEquiv_image (ainv h.1.1)]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_inter_iff]
      constructor
      · rintro ⟨y, ⟨hyV, z, hz, rfl⟩, rfl⟩
        have hzz : ainv h.1.1 (h.1.1 z) = z := by
          dsimp [ainv]
          simp
        refine ⟨⟨h.1.1 z, hyV, rfl⟩, ?_⟩
        rw [hzz]
        exact hz
      · rintro ⟨⟨y, hyV, hyx⟩, hx⟩
        have hy_eq : h.1.1 x = y := by
          rw [← hyx]
          dsimp [ainv]
          simp
        refine ⟨h.1.1 x, ⟨hy_eq ▸ hyV, x, hx, rfl⟩, ?_⟩
        dsimp [ainv]
        simp
    simp_rw [hinner]
    have hsum_h : (∑' h : H, volume (ainv h.1.1 '' V ∩ ainv (s q).1 '' interior U)) =
        volume (ainv (s q).1 '' interior U) := by
      let Uq : Set (Eucl n) := ainv (s q).1 '' interior U
      let Vh : H → Set (Eucl n) := fun h => ainv h.1.1 '' V
      have hUq_open : IsOpen Uq := by
        simpa only [Uq, AffineIsometryEquiv.coe_toHomeomorph] using
          (ainv (s q).1).toHomeomorph.isOpenMap (interior U) isOpen_interior
      have hVh_open : ∀ h : H, IsOpen (Vh h) := fun h => by
        simpa only [Vh, AffineIsometryEquiv.coe_toHomeomorph] using
          (ainv h.1.1).toHomeomorph.isOpenMap V hV_open
      have hcov : volume Uq = volume (Uq ∩ ⋃ h : H, Vh h) := by
        have hdiff : volume (Uq \ ⋃ h : H, Vh h) = 0 :=
          measure_mono_null (Set.sdiff_subset_sdiff_left (Set.subset_univ Uq)) hH_cover
        have hsplit := measure_inter_add_sdiff (μ := volume) Uq
          (MeasurableSet.iUnion fun h : H => (hVh_open h).measurableSet)
        rw [hdiff, add_zero] at hsplit
        exact hsplit.symm
      change (∑' h : H, volume (Vh h ∩ Uq)) = volume Uq
      rw [hcov, Set.inter_iUnion, measure_iUnion]
      · refine tsum_congr fun h => ?_
        rw [Set.inter_comm]
      · intro h₁ h₂ hne
        exact (hH_disj hne).mono Set.inter_subset_right Set.inter_subset_right
      · intro h
        exact (hUq_open.inter (hVh_open h)).measurableSet
    rw [hsum_h, volume_affineIsometryEquiv_image, hU_int_vol]
  have hQ_nontriv : Nontrivial (G ⧸ H) := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    let e1 : G ⧸ H ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟦1⟧
        left_inv := fun q => Subsingleton.elim _ _
        right_inv := fun _ => rfl }
    have hsum1 : (∑' _ : G ⧸ H, volume U) = volume U := by
      rw [← e1.symm.tsum_eq (fun _ => volume U), tsum_fintype]
      simp
    rw [hsum1, hV_vol] at hcoset_sum
    exact hsim_lt.ne' hcoset_sum
  obtain ⟨q₁, q₂, hne⟩ := hQ_nontriv
  have h2U : 2 * volume U ≤ volume (sim c O '' U) := by
    classical
    rw [← hV_vol, hcoset_sum]
    calc 2 * volume U = volume U + volume U := two_mul _
      _ = ∑ _ ∈ ({q₁, q₂} : Finset (G ⧸ H)), volume U := by rw [Finset.sum_pair hne]
      _ ≤ ∑' _ : G ⧸ H, volume U := ENNReal.sum_le_tsum _
  exact (ENNReal.le_div_iff_mul_le (Or.inl hU_pos.ne') (Or.inl hU_ne_top)).mpr h2U

end OMA.P_mo_286567

theorem OMA.solution : type_of% @OMA.S_mo_286567.main := by
  intro n hn
  exact ⟨OMA.P_mo_286567.part1 n hn, OMA.P_mo_286567.part2 n hn⟩
