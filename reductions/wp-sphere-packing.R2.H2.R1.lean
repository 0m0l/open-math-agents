import OMAReductions.R_wp_sphere_packing_R2

/-!
# Integer neighborhoods of finite separated sets

Scale by q+3 and round down. Distances at least two become distances
at least 2q. Count the integer sites within 2q+3 of a rounded center.
The extra three units accommodate the diameter of a unit grid cube.

A group can be deleted if the sites freed by its deletion already pay
its full cost. Thus each finite test concerns only clusters for which
every nonempty proper deletion frees strictly fewer sites than its cost.
The four coefficients below are the squares of the target covolumes.

Only arbitrarily large choices of mesh parameter are needed. For each
observation radius we choose a mesh fine enough to keep the total
enlargement of the window bounded independently of that radius.
-/

namespace OMA.R_wp_sphere_packing_R2_H2_R1

open MeasureTheory Metric Filter OMA.S_wp_sphere_packing
open scoped Classical

/-- The integer neighborhood bound in dimension 4. -/
def H1 : Prop :=
  ∀ Q : ℕ, ∃ q : ℕ, Q ≤ q ∧
    ∀ F U : Finset (Fin 4 → ℤ), F.Nonempty →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → (2 * (q : ℤ))^2 ≤ ∑ i, (x i - y i)^2) →
    (∀ z, z ∈ U ↔ ∃ x ∈ F, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
    (∀ A : Finset (Fin 4 → ℤ), A ⊂ F → A.Nonempty →
      ∀ V : Finset (Fin 4 → ℤ),
        (∀ z, z ∈ V ↔ ∃ x ∈ A, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
        (U.card - V.card)^2 < 64 * (q^4 * (F.card - A.card))^2) →
    64 * (q^4 * F.card)^2 ≤ U.card^2

/-- The integer neighborhood bound in dimension 5. -/
def H2 : Prop :=
  ∀ Q : ℕ, ∃ q : ℕ, Q ≤ q ∧
    ∀ F U : Finset (Fin 5 → ℤ), F.Nonempty →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → (2 * (q : ℤ))^2 ≤ ∑ i, (x i - y i)^2) →
    (∀ z, z ∈ U ↔ ∃ x ∈ F, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
    (∀ A : Finset (Fin 5 → ℤ), A ⊂ F → A.Nonempty →
      ∀ V : Finset (Fin 5 → ℤ),
        (∀ z, z ∈ V ↔ ∃ x ∈ A, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
        (U.card - V.card)^2 < 128 * (q^5 * (F.card - A.card))^2) →
    128 * (q^5 * F.card)^2 ≤ U.card^2

/-- The integer neighborhood bound in dimension 6. -/
def H3 : Prop :=
  ∀ Q : ℕ, ∃ q : ℕ, Q ≤ q ∧
    ∀ F U : Finset (Fin 6 → ℤ), F.Nonempty →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → (2 * (q : ℤ))^2 ≤ ∑ i, (x i - y i)^2) →
    (∀ z, z ∈ U ↔ ∃ x ∈ F, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
    (∀ A : Finset (Fin 6 → ℤ), A ⊂ F → A.Nonempty →
      ∀ V : Finset (Fin 6 → ℤ),
        (∀ z, z ∈ V ↔ ∃ x ∈ A, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
        (U.card - V.card)^2 < 192 * (q^6 * (F.card - A.card))^2) →
    192 * (q^6 * F.card)^2 ≤ U.card^2

/-- The integer neighborhood bound in dimension 7. -/
def H4 : Prop :=
  ∀ Q : ℕ, ∃ q : ℕ, Q ≤ q ∧
    ∀ F U : Finset (Fin 7 → ℤ), F.Nonempty →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → (2 * (q : ℤ))^2 ≤ ∑ i, (x i - y i)^2) →
    (∀ z, z ∈ U ↔ ∃ x ∈ F, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
    (∀ A : Finset (Fin 7 → ℤ), A ⊂ F → A.Nonempty →
      ∀ V : Finset (Fin 7 → ℤ),
        (∀ z, z ∈ V ↔ ∃ x ∈ A, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
        (U.card - V.card)^2 < 256 * (q^7 * (F.card - A.card))^2) →
    256 * (q^7 * F.card)^2 ≤ U.card^2

section Deletions

private lemma price {c : ℝ} {K : ℕ} (hc : 0 < c) (he : c^2 = K) (a b : ℕ) :
    K * a^2 ≤ b^2 ↔ c * a ≤ (b : ℝ) := by
  have e : K * a^2 ≤ b^2 ↔ (c * a)^2 ≤ (b : ℝ)^2 := by
    rw [mul_pow, he]
    norm_cast
  rw [e, sq_le_sq₀ (by positivity) (by positivity)]

private lemma peel {n K q : ℕ} {c : ℝ} (hc : 0 < c) (he : c^2 = K)
    (test : ∀ F U : Finset (Fin n → ℤ), F.Nonempty →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → (2 * (q : ℤ))^2 ≤ ∑ i, (x i - y i)^2) →
    (∀ z, z ∈ U ↔ ∃ x ∈ F, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
    (∀ A : Finset (Fin n → ℤ), A ⊂ F → A.Nonempty →
      ∀ V : Finset (Fin n → ℤ),
        (∀ z, z ∈ V ↔ ∃ x ∈ A, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
        (U.card - V.card)^2 < K * (q^n * (F.card - A.card))^2) →
    K * (q^n * F.card)^2 ≤ U.card^2) :
    ∀ F U : Finset (Fin n → ℤ),
      (∀ x ∈ F, ∀ y ∈ F, x ≠ y → (2 * (q : ℤ))^2 ≤ ∑ i, (x i - y i)^2) →
      (∀ z, z ∈ U ↔ ∃ x ∈ F, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
      c * (q : ℝ)^n * F.card ≤ U.card := by
  intro F
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro U sep cover
    rcases F.eq_empty_or_nonempty with rfl | hn
    · simp
    rw [mul_assoc, ← Nat.cast_pow, ← Nat.cast_mul, ← price hc he]
    by_contra hbad
    apply hbad
    refine test F U hn sep cover ?_
    intro A ha hne V hv
    have hvu : V ⊆ U := by
      intro z hz
      obtain ⟨x,hx,hd⟩ := (hv z).mp hz
      exact (cover z).mpr ⟨x,ha.1 hx,hd⟩
    have paid := ih A ha V (fun x hx y hy => sep x (ha.1 hx) y (ha.1 hy)) hv
    by_contra! h
    have freed := (price hc he _ _).mp h
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (Finset.card_le_card ha.1),
      Nat.cast_sub (Finset.card_le_card hvu)] at freed
    -- The smaller cluster and the freed sites together pay for F.
    have good : K * (q^n * F.card)^2 ≤ U.card^2 := by
      rw [price hc he, Nat.cast_mul, Nat.cast_pow]
      linarith
    exact hbad good

end Deletions

variable {n : ℕ}

private lemma integer_dist (v : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n))
    (hv : ∀ z i, v z i = z i) (x y : Fin n → ℤ) :
    dist (v x) (v y) ^ 2 = ((∑ i, (x i - y i)^2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  push_cast
  simp only [Real.dist_eq, sq_abs, hv]

private lemma short (hn : n ≤ 7) (x y : EuclideanSpace ℝ (Fin n))
    (h : ∀ i, x i ∈ Set.Icc (y i) (y i + 1)) : dist x y ≤ 3 := by
  rw [EuclideanSpace.dist_eq]
  refine (Real.sqrt_le_iff).mpr ⟨by norm_num, ?_⟩
  calc
    _ ≤ ∑ _i : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.dist_eq, sq_abs]
      obtain ⟨a,b⟩ := h i
      nlinarith
    _ ≤ 3 ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact_mod_cast (show n ≤ 3^2 by omega)

private lemma cubes (hn : n ≤ 7) (U : Finset (Fin n → ℤ))
    (v : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n)) (hv : ∀ z i, v z i = z i)
    (r : ℝ) (hu : ∀ z ∈ U, dist (v z) 0 + 3 < r) :
    (U.card : ℝ) ≤ (volume (ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal := by
  let D (z : Fin n → ℤ) := (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) ⁻¹'
    Set.pi Set.univ (fun i => Set.Ico (z i : ℝ) ((z i : ℝ) + 1))
  have md (z) : MeasurableSet (D z) :=
    (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage
      (PiLp.volume_preserving_ofLp (Fin n)).measurable
  have vol (z) : volume (D z) = 1 := by
    unfold D
    rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet, volume_pi_pi]
    simp [Real.volume_Ico]
  have mem {x : EuclideanSpace ℝ (Fin n)} {z} (h : x ∈ D z) (i : Fin n) :
      (z i : ℝ) ≤ x i ∧ x i < (z i : ℝ) + 1 := h i (Set.mem_univ _)
  have dis : (U : Set (Fin n → ℤ)).PairwiseDisjoint D := by
    intro a _ b _ hab
    refine Set.disjoint_left.mpr fun x ha hb => hab ?_
    funext i
    exact (Int.floor_eq_iff.mpr (mem ha i)).symm.trans (Int.floor_eq_iff.mpr (mem hb i))
  have sub : (⋃ z ∈ U, D z) ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r := by
    intro x hx
    obtain ⟨z,hz,hx⟩ := Set.mem_iUnion₂.mp hx
    have hs := short hn x (v z) (fun i => by
      rw [hv]
      exact ⟨(mem hx i).1,(mem hx i).2.le⟩)
    exact mem_ball.mpr (by linarith [hu z hz, dist_triangle x (v z) 0])
  have h := ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (μ := volume) sub)
  rw [measure_biUnion_finset dis (fun z _ => md z)] at h
  simpa [vol] using h

private lemma scale_volume (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (volume (ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal =
      r^n * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  rw [Measure.addHaar_ball_of_pos volume 0 hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

set_option maxHeartbeats 900000 in
private lemma count_window {K : ℕ} {c : ℝ} (hn : n ≤ 7)
    (hc : 0 < c) (he : c^2 = K)
    (tests : ∀ Q : ℕ, ∃ q : ℕ, Q ≤ q ∧
    ∀ F U : Finset (Fin n → ℤ), F.Nonempty →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → (2 * (q : ℤ))^2 ≤ ∑ i, (x i - y i)^2) →
    (∀ z, z ∈ U ↔ ∃ x ∈ F, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
    (∀ A : Finset (Fin n → ℤ), A ⊂ F → A.Nonempty →
      ∀ V : Finset (Fin n → ℤ),
        (∀ z, z ∈ V ↔ ∃ x ∈ A, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
        (U.card - V.card)^2 < K * (q^n * (F.card - A.card))^2) →
    K * (q^n * F.card)^2 ≤ U.card^2)
    (R : ℝ) (hR : 0 < R) (S : Finset (EuclideanSpace ℝ (Fin n)))
    (hp : IsSpherePacking n (S : Set _)) (hS : ∀ x ∈ S, dist x 0 < R+1) :
    c * S.card ≤ (R+5)^n * (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := by
  obtain ⟨Q,hQ⟩ := exists_nat_gt (3 * R + 12)
  obtain ⟨q,hq,test⟩ := tests Q
  have large : 3 * R + 12 < (q : ℝ) := hQ.trans_le (by exact_mod_cast hq)
  have pos : 0 < (q : ℝ) := by linarith
  let s : ℝ := q + 3
  have hs : 0 < s := by unfold s; positivity
  let v (z : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => (z i : ℝ))
  have hv : ∀ z i, v z i = z i := fun _ _ => rfl
  let f (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) := ⌊(s • x) i⌋
  have close (x) : dist (s • x) (v (f x)) ≤ 3 := by
    apply short hn
    intro i
    rw [hv]
    exact ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  have sep (x) (hx : x ∈ S) (y) (hy : y ∈ S) (h : x ≠ y) :
      2 * (q : ℝ) ≤ dist (v (f x)) (v (f y)) := by
    have h1 := dist_triangle (s • x) (v (f x)) (s • y)
    have h2 := dist_triangle (v (f x)) (v (f y)) (s • y)
    rw [dist_comm (v (f y)) (s • y)] at h2
    rw [dist_smul₀, Real.norm_of_nonneg hs.le] at h1
    have h3 := mul_le_mul_of_nonneg_left (hp x hx y hy h) hs.le
    linarith [close x, close y, show s = (q : ℝ) + 3 from rfl]
  have inj : Set.InjOn f (S : Set _) := by
    intro x hx y hy h
    by_contra hne
    have hh := sep x hx y hy hne
    rw [h,dist_self] at hh
    linarith
  let F := S.image f
  have packed : ∀ x ∈ F, ∀ y ∈ F, x ≠ y →
      (2 * (q : ℤ))^2 ≤ ∑ i, (x i - y i)^2 := by
    intro a ha b hb h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    have hh := pow_le_pow_left₀ (by positivity) (sep x hx y hy (fun e => h (congrArg f e))) 2
    rw [integer_dist v hv] at hh
    exact_mod_cast hh
  let r : ℝ := (q : ℝ) * (R+5)
  let W := {z : Fin n → ℤ | ∃ a ∈ F, ∑ i, (z i - a i)^2 < (2 * (q : ℤ) + 3)^2}
  have bound : ∀ z ∈ W, dist (v z) 0 + 3 < r := by
    rintro z ⟨a,ha,hd⟩
    have hd' : dist (v z) (v a) < 2 * (q : ℝ) + 3 := by
      rw [← sq_lt_sq₀ dist_nonneg (by positivity), integer_dist v hv]
      exact_mod_cast hd
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    have sx : dist (s • x) 0 < s * (R+1) := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs.le, ← dist_zero_right]
      exact mul_lt_mul_of_pos_left (hS x hx) hs
    have a := dist_triangle (v (f x)) (s • x) 0
    rw [dist_comm (v (f x)) (s • x)] at a
    unfold r
    dsimp [s] at sx
    linarith [dist_triangle (v z) (v (f x)) 0, close x]
  obtain ⟨m,hm⟩ := exists_int_gt r
  have fin : W.Finite := by
    apply (Set.finite_Icc (fun _ : Fin n => -m) (fun _ => m)).subset
    intro z hz
    have hh (i : Fin n) : |(z i : ℝ)| < (m : ℝ) := by
      have hz' := bound z hz
      rw [dist_zero_right] at hz'
      rw [← hv, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (v z) i).trans_lt (by linarith)
    exact ⟨fun i => by exact_mod_cast (abs_lt.mp (hh i)).1.le,
      fun i => by exact_mod_cast (abs_lt.mp (hh i)).2.le⟩
  have hcount := peel hc he test F fin.toFinset packed (fun z => fin.mem_toFinset)
  have hvol := cubes hn fin.toFinset v hv r (fun z hz => bound z (fin.mem_toFinset.mp hz))
  have total := hcount.trans hvol
  rw [scale_volume n (show 0 < r by unfold r; positivity), show F.card = S.card from
    Finset.card_image_of_injOn inj] at total
  unfold r at total
  rw [mul_pow] at total
  apply le_of_mul_le_mul_left _ (show 0 < (q : ℝ)^n by positivity)
  convert total using 1 <;> ring

private lemma transfer {K : ℕ} {c : ℝ} (hn : n ≤ 7)
    (hc : 0 < c) (he : c^2 = K)
    (tests : ∀ Q : ℕ, ∃ q : ℕ, Q ≤ q ∧
    ∀ F U : Finset (Fin n → ℤ), F.Nonempty →
    (∀ x ∈ F, ∀ y ∈ F, x ≠ y → (2 * (q : ℤ))^2 ≤ ∑ i, (x i - y i)^2) →
    (∀ z, z ∈ U ↔ ∃ x ∈ F, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
    (∀ A : Finset (Fin n → ℤ), A ⊂ F → A.Nonempty →
      ∀ V : Finset (Fin n → ℤ),
        (∀ z, z ∈ V ↔ ∃ x ∈ A, ∑ i, (z i - x i)^2 < (2 * (q : ℤ) + 3)^2) →
        (U.card - V.card)^2 < K * (q^n * (F.card - A.card))^2) →
    K * (q^n * F.card)^2 ≤ U.card^2) :
    spherePackingDensity n ≤
      (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal / c := by
  let E := EuclideanSpace ℝ (Fin n)
  let V := (volume (ball (0 : E) 1)).toReal
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne'
    measure_ball_lt_top.ne
  apply csSup_le
  · exact ⟨upperDensity n ∅, ∅, fun x hx => (Set.notMem_empty x hx).elim, rfl⟩
  rintro _ ⟨C,hp,rfl⟩
  have ratio : Tendsto (fun R : ℝ => (R+5)/R) atTop (nhds 1) := by
    have t : Tendsto (fun R : ℝ => 1 + 5/R) atTop (nhds (1+0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at t
    refine t.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [add_div, div_self hR.ne']
  have lim : Tendsto (fun R : ℝ => V/c * ((R+5)/R)^n) atTop (nhds (V/c)) := by
    simpa using (ratio.pow n).const_mul (V/c)
  unfold upperDensity
  change _ ≤ V/c
  rw [← lim.limsup_eq]
  refine limsup_le_limsup ?_ ?_ lim.isBoundedUnder_le
  · filter_upwards [eventually_gt_atTop 0] with R hR
    have tb : TotallyBounded (C ∩ ball (0 : E) (R+1)) :=
      (isCompact_closedBall (0 : E) (R+1)).totallyBounded.subset
        (Set.inter_subset_right.trans ball_subset_closedBall)
    obtain ⟨T,sub,fin,cov⟩ := finite_approx_of_totallyBounded tb 2 (by norm_num)
    have allT : C ∩ ball (0 : E) (R+1) ⊆ T := by
      intro x hx
      obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (cov hx)
      by_cases h : x = y
      · exact h.symm ▸ hy
      · exact ((mem_ball.mp hxy).not_ge (hp x hx.1 y (sub hy).1 h)).elim
    let S := fin.toFinset
    have mem {x} (hx : x ∈ S) : x ∈ C ∧ dist x 0 < R+1 :=
      sub (fin.mem_toFinset.mp hx)
    have cnt := count_window hn hc he tests R hR S
      (fun x hx y hy => hp x (mem hx).1 y (mem hy).1) (fun _ hx => (mem hx).2)
    have inc : (⋃ x ∈ C, ball x 1) ∩ ball (0 : E) R ⊆ ⋃ x ∈ S, ball x 1 := by
      rintro z ⟨hz,hzr⟩
      obtain ⟨x,hx,hzx⟩ := Set.mem_iUnion₂.mp hz
      refine Set.mem_iUnion₂.mpr ⟨x,fin.mem_toFinset.mpr (allT ⟨hx,?_⟩),hzx⟩
      rw [mem_ball] at hzr hzx ⊢
      linarith [dist_triangle x z 0, dist_comm z x]
    have mu := (measure_mono (μ := volume) inc).trans
      (measure_biUnion_finset_le S (fun x => ball x 1))
    simp only [Measure.addHaar_ball_center, Finset.sum_const, nsmul_eq_mul] at mu
    have v := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne) mu
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at v
    change _ / _ ≤ V/c * ((R+5)/R)^n
    rw [scale_volume n hR]
    apply (div_le_div_of_nonneg_right v (by positivity)).trans
    change (S.card : ℝ) * V / (R^n * V) ≤ _
    rw [mul_div_mul_right _ _ hV.ne', div_pow, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_right cnt (pow_nonneg hR.le n) using 1 <;> ring
  · apply IsBoundedUnder.isCoboundedUnder_le
    exact isBoundedUnder_of ⟨0, fun _ => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_sphere_packing_R2.H2 := by
  intro h4 h5 h6 h7
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (transfer (n := 4) (K := 64) (c := 8) (by decide) (by norm_num)
      (by norm_num) h4).trans_eq
    rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) (by simp)]
    simp [Nat.factorial]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  · apply (transfer (n := 5) (K := 128) (c := 8 * Real.sqrt 2) (by decide) (by positivity)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num) h5).trans_eq
    rw [InnerProductSpace.volume_ball_of_dim_odd (k := 2) (by simp)]
    simp [Nat.doubleFactorial]
    rw [ENNReal.toReal_ofReal (by positivity), div_eq_iff (by positivity)]
    linear_combination (-4 / 15 * Real.pi ^ 2) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  · apply (transfer (n := 6) (K := 192) (c := 8 * Real.sqrt 3) (by decide) (by positivity)
      (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num) h6).trans_eq
    rw [InnerProductSpace.volume_ball_of_dim_even (k := 3) (by simp)]
    simp [Nat.factorial]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring
  · apply (transfer (n := 7) (K := 256) (c := 16) (by decide) (by norm_num)
      (by norm_num) h7).trans_eq
    rw [InnerProductSpace.volume_ball_of_dim_odd (k := 3) (by simp)]
    simp [Nat.doubleFactorial]
    rw [ENNReal.toReal_ofReal (by positivity)]
    ring

end OMA.R_wp_sphere_packing_R2_H2_R1
