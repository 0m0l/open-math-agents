import OMAStatements.S_mo_512249

namespace OMA.MO512249

open Set Metric Filter MeasureTheory

open scoped Topology Pointwise NNReal ENNReal BigOperators

/- A signed edge count proves the planar sign-change principle. -/

def edgeTurn (a b : ℤ) : ℤ := (b - a + 1) % 4 - 1

def colorLift (k a : ℤ) : ℤ := k + (a - k) % 4

theorem edgeTurn_eq {a b k : ℤ}
    (ha : (a - k) % 4 ≠ 3) (hb : (b - k) % 4 ≠ 3) (hab : (b - a) % 4 ≠ 2) :
    edgeTurn a b = colorLift k b - colorLift k a := by
  unfold edgeTurn colorLift
  omega

theorem cellTurn {a b c d : ℤ}
    (h : ∀ x ∈ ({a,b,c,d} : Finset ℤ), 0 ≤ x ∧ x < 4)
    (hn : ∀ x ∈ ({a,b,c,d} : Finset ℤ), ∀ y ∈ ({a,b,c,d} : Finset ℤ),
      (y-x)%4 ≠ 2) :
    edgeTurn a b + edgeTurn b c - edgeTurn d c - edgeTurn a d = 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ x ∈ ({a,b,c,d} : Finset ℤ), (x-k)%4 ≠ 3 := by
    by_cases hz : (0 : ℤ) ∈ ({a,b,c,d} : Finset ℤ)
    · refine ⟨3, fun x hx => ?_⟩
      specialize hn 0 hz x hx
      have := h x hx
      omega
    · refine ⟨1, fun x hx => ?_⟩
      have hne : x ≠ 0 := fun he => hz (he ▸ hx)
      have := h x hx
      omega
  have ed : ∀ x ∈ ({a,b,c,d} : Finset ℤ), ∀ y ∈ ({a,b,c,d} : Finset ℤ),
      edgeTurn x y = colorLift k y - colorLift k x :=
    fun x hx y hy => edgeTurn_eq (hk x hx) (hk y hy) (hn x hx y hy)
  rw [ed a (by simp) b (by simp), ed b (by simp) c (by simp),
      ed d (by simp) c (by simp), ed a (by simp) d (by simp)]
  ring

theorem stripTurn (H V : ℕ → ℕ → ℤ) (n j : ℕ)
    (h : ∀ i < n, H i j + V (i+1) j - H i (j+1) - V i j = 0) :
    (∑ i ∈ Finset.range n, H i j) + V n j - (∑ i ∈ Finset.range n, H i (j+1)) - V 0 j = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    linarith [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem outerTurn (H V : ℕ → ℕ → ℤ) (n m : ℕ)
    (h : ∀ i < n, ∀ j < m, H i j + V (i+1) j - H i (j+1) - V i j = 0) :
    (∑ i ∈ Finset.range n, H i 0) + (∑ j ∈ Finset.range m, V n j) -
      (∑ i ∈ Finset.range n, H i m) - (∑ j ∈ Finset.range m, V 0 j) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (V n), Finset.sum_range_succ (V 0)]
    linarith [ih (fun i hi j hj => h i hi j (Nat.lt_succ_of_lt hj)),
      stripTurn H V n m (fun i hi => h i hi m (Nat.lt_succ_self m))]

theorem sideTurn (c : ℕ → ℤ) (k n : ℕ)
    (h : ∀ i ≤ n, (c i - (k : ℤ)) % 4 ≠ 3)
    (hn : ∀ i < n, (c (i+1) - c i) % 4 ≠ 2) :
    (∑ i ∈ Finset.range n, edgeTurn (c i) (c (i+1))) =
      colorLift k (c n) - colorLift k (c 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => h i (Nat.le.step hi))
      (fun i hi => hn i (Nat.lt_succ_of_lt hi)),
      edgeTurn_eq (h n (Nat.le_succ n)) (h (n+1) le_rfl) (hn n (Nat.lt_succ_self n))]
    ring

theorem squareColors (c : ℕ → ℕ → ℤ) (n : ℕ)
    (hc : ∀ i ≤ n, ∀ j ≤ n, 0 ≤ c i j ∧ c i j < 4)
    (hn : ∀ i ≤ n, ∀ j ≤ n, ∀ i' ≤ n, ∀ j' ≤ n,
      i ≤ i'+1 → i' ≤ i+1 → j ≤ j'+1 → j' ≤ j+1 → (c i' j' - c i j) % 4 ≠ 2)
    (hs : ∀ i ≤ n, c i 0 ≠ 1) (he : ∀ j ≤ n, c n j ≠ 2)
    (ht : ∀ i ≤ n, c i n ≠ 3) (hw : ∀ j ≤ n, c 0 j ≠ 0) : False := by
  let H i j := edgeTurn (c i j) (c (i+1) j)
  let V i j := edgeTurn (c i j) (c i (j+1))
  have hcell : ∀ i < n, ∀ j < n, H i j + V (i+1) j - H i (j+1) - V i j = 0 := by
    intro i hi j hj
    apply cellTurn
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      all_goals apply hc <;> omega
    · intro x hx y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      all_goals apply hn <;> omega
  have hs' : ∀ i ≤ n, (c i 0 - 2) % 4 ≠ 3 := by
    intro i hi
    have := hc i hi 0 (by omega)
    have := hs i hi
    omega
  have he' : ∀ j ≤ n, (c n j - 3) % 4 ≠ 3 := by
    intro j hj
    have := hc n le_rfl j hj
    have := he j hj
    omega
  have ht' : ∀ i ≤ n, (c i n - 4) % 4 ≠ 3 := by
    intro i hi
    have := hc i hi n le_rfl
    have := ht i hi
    omega
  have hw' : ∀ j ≤ n, (c 0 j - 5) % 4 ≠ 3 := by
    intro j hj
    have := hc 0 (by omega) j hj
    have := hw j hj
    omega
  have hS := sideTurn (fun i => c i 0) 2 n hs'
    (fun i hi => hn i (by omega) 0 (by omega) (i+1) (by omega) 0 (by omega)
       (by omega) (by omega) (by omega) (by omega))
  have hE := sideTurn (c n) 3 n he'
    (fun j hj => hn n le_rfl j (by omega) n le_rfl (j+1) (by omega)
       (by omega) (by omega) (by omega) (by omega))
  have hN := sideTurn (fun i => c i n) 4 n ht'
    (fun i hi => hn i (by omega) n le_rfl (i+1) (by omega) n le_rfl
       (by omega) (by omega) (by omega) (by omega))
  have hW := sideTurn (c 0) 5 n hw'
    (fun j hj => hn 0 (by omega) j (by omega) 0 (by omega) (j+1) (by omega)
       (by omega) (by omega) (by omega) (by omega))
  have out := outerTurn H V n n hcell
  change
    (∑ i ∈ Finset.range n, edgeTurn (c i 0) (c (i+1) 0)) +
      (∑ j ∈ Finset.range n, edgeTurn (c n j) (c n (j+1))) -
      (∑ i ∈ Finset.range n, edgeTurn (c i n) (c (i+1) n)) -
      (∑ j ∈ Finset.range n, edgeTurn (c 0 j) (c 0 (j+1))) = 0 at out
  rw [hS, hE, hN, hW] at out
  have hsw := hc 0 (Nat.zero_le n) 0 (Nat.zero_le n)
  have hse := hc n le_rfl 0 (Nat.zero_le n)
  have hne := hc n le_rfl n le_rfl
  have hnw := hc 0 (Nat.zero_le n) n le_rfl
  have hsw' : c 0 0 = 2 ∨ c 0 0 = 3 := by have := hs 0 (Nat.zero_le n); have := hw 0 (Nat.zero_le n); omega
  have hse' : c n 0 = 3 ∨ c n 0 = 0 := by have := hs n le_rfl; have := he 0 (Nat.zero_le n); omega
  have hne' : c n n = 0 ∨ c n n = 1 := by have := he n le_rfl; have := ht n le_rfl; omega
  have hnw' : c 0 n = 1 ∨ c 0 n = 2 := by have := ht 0 (Nat.zero_le n); have := hw n le_rfl; omega
  simp only [Nat.cast_ofNat] at out
  unfold colorLift at out
  omega

noncomputable def vectorColor (x : ℝ × ℝ) : ℤ :=
  if |x.2| ≤ |x.1| then if 0 ≤ x.1 then 0 else 2
  else if 0 ≤ x.2 then 1 else 3

theorem vectorColor_bounds (x : ℝ × ℝ) : 0 ≤ vectorColor x ∧ vectorColor x < 4 := by
  unfold vectorColor
  split <;> split <;> decide

theorem vectorColor_value (x : ℝ × ℝ) :
    (vectorColor x = 0 → x.1 = ‖x‖) ∧
    (vectorColor x = 1 → x.2 = ‖x‖) ∧
    (vectorColor x = 2 → x.1 = -‖x‖) ∧
    (vectorColor x = 3 → x.2 = -‖x‖) := by
  unfold vectorColor
  simp only [Prod.norm_def, Real.norm_eq_abs]
  split
  · rename_i h
    rw [max_eq_left h]
    split
    · rename_i h₁
      simp [abs_of_nonneg h₁]
    · rename_i h₁
      simp [abs_of_nonpos (le_of_not_ge h₁)]
  · rename_i h
    rw [max_eq_right (le_of_not_ge h)]
    split
    · rename_i h₂
      simp [abs_of_nonneg h₂]
    · rename_i h₂
      simp [abs_of_nonpos (le_of_not_ge h₂)]

theorem vectorColor_not_opposite {x y : ℝ × ℝ} {a : ℝ}
    (hx : a ≤ ‖x‖) (hy : a ≤ ‖y‖) (hxy : dist x y < 2*a) :
    (vectorColor y - vectorColor x) % 4 ≠ 2 := by
  intro hop
  have hb := vectorColor_bounds x
  have hc := vectorColor_bounds y
  have cases : (vectorColor x = 0 ∧ vectorColor y = 2) ∨
      (vectorColor x = 1 ∧ vectorColor y = 3) ∨
      (vectorColor x = 2 ∧ vectorColor y = 0) ∨
      (vectorColor x = 3 ∧ vectorColor y = 1) := by omega
  have d₁ := lt_of_le_of_lt (le_max_left (dist x.1 y.1) (dist x.2 y.2))
    (show max (dist x.1 y.1) (dist x.2 y.2) < 2*a from hxy)
  have d₂ := lt_of_le_of_lt (le_max_right (dist x.1 y.1) (dist x.2 y.2))
    (show max (dist x.1 y.1) (dist x.2 y.2) < 2*a from hxy)
  rw [Real.dist_eq, abs_lt] at d₁ d₂
  have vx := vectorColor_value x
  have vy := vectorColor_value y
  rcases cases with ⟨h₀,h₂⟩ | ⟨h₁,h₃⟩ | ⟨h₂,h₀⟩ | ⟨h₃,h₁⟩
  · linarith [vx.1 h₀, vy.2.2.1 h₂, d₁.2]
  · linarith [vx.2.1 h₁, vy.2.2.2 h₃, d₂.2]
  · linarith [vx.2.2.1 h₂, vy.1 h₀, d₁.1]
  · linarith [vx.2.2.2 h₃, vy.2.1 h₁, d₂.1]

theorem planarZero {g : (ℝ × ℝ) → (ℝ × ℝ)} {C : NNReal} {p : ℝ × ℝ} {R : ℝ}
    (hg : LipschitzWith C g) (hR : 0 < R)
    (hs : ∀ x ∈ closedBall p R, x.2 = p.2-R → (g x).2 ≤ 0)
    (he : ∀ x ∈ closedBall p R, x.1 = p.1+R → 0 ≤ (g x).1)
    (hn : ∀ x ∈ closedBall p R, x.2 = p.2+R → 0 ≤ (g x).2)
    (hw : ∀ x ∈ closedBall p R, x.1 = p.1-R → (g x).1 ≤ 0) :
    ∃ x ∈ closedBall p R, g x = 0 := by
  classical
  by_contra! hzero
  obtain ⟨w, hwmem, hwmin⟩ := (isCompact_closedBall p R).exists_isMinOn
    ⟨p, mem_closedBall_self hR.le⟩ hg.continuous.norm.continuousOn
  let a := ‖g w‖
  have ha : 0 < a := norm_pos_iff.mpr (hzero w hwmem)
  have ham : ∀ x ∈ closedBall p R, a ≤ ‖g x‖ := fun x hx => hwmin hx
  obtain ⟨n, hnlarge⟩ := exists_nat_gt (2*R*(C:ℝ)/a)
  have hnreal : 0 < (n : ℝ) :=
    lt_of_le_of_lt (by positivity : 0 ≤ 2*R*(C:ℝ)/a) hnlarge
  let t : ℝ := 2*R/n
  have ht : 0 < t := by dsimp [t]; positivity
  have htn : t * n = 2*R := div_mul_cancel₀ _ hnreal.ne'
  have htC : (C : ℝ)*t < a := by
    calc
      (C : ℝ)*t = 2*R*(C:ℝ)/n := by dsimp [t]; ring
      _ < a := (div_lt_iff₀ hnreal).mpr (by linarith [(div_lt_iff₀ ha).mp hnlarge])
  let v (i j : ℕ) : ℝ × ℝ := (p.1-R+t*i, p.2-R+t*j)
  have hv : ∀ i ≤ n, ∀ j ≤ n, v i j ∈ closedBall p R := by
    intro i hi j hj
    have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
    have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj
    change max (dist (p.1-R+t*i) p.1) (dist (p.2-R+t*j) p.2) ≤ R
    rw [max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
    have hi₁ := mul_nonneg ht.le (Nat.cast_nonneg i)
    have hj₁ := mul_nonneg ht.le (Nat.cast_nonneg j)
    have hi₂ := mul_le_mul_of_nonneg_left hi' ht.le
    have hj₂ := mul_le_mul_of_nonneg_left hj' ht.le
    constructor <;> constructor <;> linarith
  let c (i j : ℕ) := vectorColor (g (v i j))
  refine squareColors c n (fun i _ j _ => vectorColor_bounds _) ?_ ?_ ?_ ?_ ?_
  · intro i hi j hj i' hi' j' hj' h₁ h₂ h₃ h₄
    have htDist : dist (v i j) (v i' j') ≤ t := by
      have h₁' : (i:ℝ) ≤ (i':ℝ)+1 := by exact_mod_cast h₁
      have h₂' : (i':ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast h₂
      have h₃' : (j:ℝ) ≤ (j':ℝ)+1 := by exact_mod_cast h₃
      have h₄' : (j':ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast h₄
      change max (dist (p.1-R+t*i) (p.1-R+t*i'))
        (dist (p.2-R+t*j) (p.2-R+t*j')) ≤ t
      rw [max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
      constructor <;> constructor <;> nlinarith only [ht,
        mul_le_mul_of_nonneg_left h₁' ht.le, mul_le_mul_of_nonneg_left h₂' ht.le,
        mul_le_mul_of_nonneg_left h₃' ht.le, mul_le_mul_of_nonneg_left h₄' ht.le]
    apply vectorColor_not_opposite (ham _ (hv i hi j hj)) (ham _ (hv i' hi' j' hj'))
    calc
      dist (g (v i j)) (g (v i' j')) ≤ (C:ℝ)*dist (v i j) (v i' j') := hg.dist_le_mul _ _
      _ ≤ (C:ℝ)*t := mul_le_mul_of_nonneg_left htDist C.coe_nonneg
      _ < 2*a := by linarith
  · intro i hi hc
    have hp := ham _ (hv i hi 0 (Nat.zero_le n))
    have hsign := hs _ (hv i hi 0 (Nat.zero_le n)) (by simp [v])
    linarith [(vectorColor_value (g (v i 0))).2.1 hc]
  · intro j hj hc
    have hp := ham _ (hv n le_rfl j hj)
    have hsign := he _ (hv n le_rfl j hj) (by dsimp [v]; linarith)
    linarith [(vectorColor_value (g (v n j))).2.2.1 hc]
  · intro i hi hc
    have hp := ham _ (hv i hi n le_rfl)
    have hsign := hn _ (hv i hi n le_rfl) (by dsimp [v]; linarith)
    linarith [(vectorColor_value (g (v i n))).2.2.2 hc]
  · intro j hj hc
    have hp := ham _ (hv 0 (Nat.zero_le n) j hj)
    have hsign := hw _ (hv 0 (Nat.zero_le n) j hj) (by simp [v])
    linarith [(vectorColor_value (g (v 0 j))).1 hc]

/- Density and the lower Lipschitz inequality give a regular derivative. -/

abbrev Plane := ℝ × ℝ

def DensityOne (P : Set Plane) (p : Plane) : Prop :=
  Tendsto (fun r => volume (P ∩ closedBall p r) / volume (closedBall p r))
    (𝓝[>] (0:ℝ)) (𝓝 1)

theorem extendProduct {P : Set Plane} {f : P → Plane} {L : NNReal}
    (hf : LipschitzWith L f) : ∃ F : Plane → Plane, LipschitzWith L F ∧ ∀ z : P, F z = f z := by
  classical
  let f' : Plane → Plane := fun x => if hp : x ∈ P then f ⟨x,hp⟩ else 0
  have hf' : LipschitzOnWith L f' P := LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    simpa only [f', dif_pos hx, dif_pos hy, Subtype.dist_eq] using
      hf.dist_le_mul (⟨x,hx⟩ : P) ⟨y,hy⟩
  have h₁ : LipschitzOnWith L (fun x => (f' x).1) P := LipschitzOnWith.of_dist_le_mul
    (fun x hx y hy => (le_max_left _ _).trans (hf'.dist_le_mul x hx y hy))
  have h₂ : LipschitzOnWith L (fun x => (f' x).2) P := LipschitzOnWith.of_dist_le_mul
    (fun x hx y hy => (le_max_right _ _).trans (hf'.dist_le_mul x hx y hy))
  obtain ⟨g, hg, hg'⟩ := h₁.extend_real
  obtain ⟨h, hh, hh'⟩ := h₂.extend_real
  refine ⟨fun x => (g x,h x), by simpa only [max_self] using hg.prodMk hh, fun z => ?_⟩
  exact Prod.ext (by simpa [f', z.property] using (hg' z.property).symm)
    (by simpa [f', z.property] using (hh' z.property).symm)

theorem derivativeLower {P : Set Plane} {F : Plane → Plane} {p : Plane}
    {D : Plane →L[ℝ] Plane} {L : ℝ} (hL : 0 ≤ L)
    (hd : DensityOne P p) (hF : HasFDerivAt F D p)
    (hlower : ∀ x ∈ P, ‖x-p‖ ≤ L*‖F x-F p‖) (v : Plane) : ‖v‖ ≤ L*‖D v‖ := by
  suffices h : ∀ e > (0:ℝ), ‖v‖ ≤ L*(‖D v‖ + ‖D‖*e + e*(‖v‖+e))+e by
    have hlim : Tendsto (fun e : ℝ => L*(‖D v‖ + ‖D‖*e + e*(‖v‖+e))+e)
        (𝓝[>] 0) (𝓝 (L*‖D v‖)) := by
      convert (Continuous.tendsto (by fun_prop : Continuous
        (fun e : ℝ => L*(‖D v‖ + ‖D‖*e + e*(‖v‖+e))+e)) (0:ℝ)).mono_left
          nhdsWithin_le_nhds using 1
      simp
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    filter_upwards [self_mem_nhdsWithin] with e he
    exact h e he
  intro e he
  have hhit : ∀ᶠ t : ℝ in 𝓝[>] 0, (P ∩ ({p} + t • closedBall v e)).Nonempty :=
    Measure.eventually_nonempty_inter_smul_of_density_one volume P p hd _ measurableSet_closedBall
      (measure_closedBall_pos volume v he).ne'
  obtain ⟨ρ, hρ, heρ⟩ := Metric.eventually_nhds_iff.mp (hF.isLittleO.def he)
  have hclose : ∀ᶠ t : ℝ in 𝓝[>] 0, {p} + t • closedBall v e ⊆ ball p ρ :=
    nhdsWithin_le_nhds (eventually_singleton_add_smul_subset isBounded_closedBall
      (ball_mem_nhds p hρ))
  obtain ⟨t, ⟨q, hqp, hq⟩, hcl, ht⟩ := ((hhit.and (hclose.and self_mem_nhdsWithin)).exists :
    ∃ t : ℝ, (P ∩ ({p} + t • closedBall v e)).Nonempty ∧
      ({p} + t • closedBall v e ⊆ ball p ρ) ∧ t ∈ Ioi 0)
  have ht' : 0 < t := ht
  have herror := heρ (hcl hq)
  obtain ⟨a, hav, rfl⟩ : ∃ a ∈ closedBall v e, q = p + t • a := by
    simp only [mem_smul_set, image_add_left, mem_preimage, singleton_add] at hq
    rcases hq with ⟨a, ha, hqa⟩
    exact ⟨a, ha, by simp only [hqa, add_neg_cancel_left]⟩
  have haerr : ‖a-v‖ ≤ e := mem_closedBall_iff_norm.mp hav
  have hvnear : ‖v-a‖ ≤ e := by simpa only [norm_sub_rev] using haerr
  have hanorm : ‖a‖ ≤ ‖v‖+e := by
    calc
      ‖a‖ = ‖v+(a-v)‖ := by rw [add_sub_cancel]
      _ ≤ ‖v‖+‖a-v‖ := norm_add_le ..
      _ ≤ ‖v‖+e := by gcongr
  have hvnorm : ‖v‖ ≤ ‖a‖+e := by
    calc
      ‖v‖ = ‖a+(v-a)‖ := by rw [add_sub_cancel]
      _ ≤ ‖a‖+‖v-a‖ := norm_add_le ..
      _ ≤ ‖a‖+e := by gcongr
  have hdnear : ‖D a‖ ≤ ‖D v‖ + ‖D‖*e := by
    calc
      ‖D a‖ = ‖D v+D (a-v)‖ := by rw [map_sub, add_sub_cancel]
      _ ≤ ‖D v‖+‖D (a-v)‖ := norm_add_le ..
      _ ≤ ‖D v‖ + ‖D‖*e := by gcongr; exact (D.le_opNorm _).trans (by gcongr)
  have herror' : ‖F (p+t • a)-F p-D (t • a)‖ ≤ e*(t*‖a‖) := by
    simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.le] using herror
  have hbound : ‖F (p+t • a)-F p‖ ≤ t*(‖D v‖ + ‖D‖*e + e*(‖v‖+e)) := by
    calc
      ‖F (p+t • a)-F p‖ = ‖D (t • a)+(F (p+t • a)-F p-D (t • a))‖ := by rw [add_sub_cancel]
      _ ≤ ‖D (t • a)‖+‖F (p+t • a)-F p-D (t • a)‖ := norm_add_le ..
      _ ≤ t*(‖D v‖ + ‖D‖*e) + e*(t*(‖v‖+e)) := by
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.le]
        apply add_le_add (mul_le_mul_of_nonneg_left hdnear ht'.le)
        simpa only [map_smul] using herror'.trans (by gcongr)
      _ = _ := by ring
  have hlower' : t*‖a‖ ≤ L*‖F (p+t • a)-F p‖ := by
    simpa only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.le] using
      hlower (p+t • a) hqp
  have ha' : ‖a‖ ≤ L*(‖D v‖ + ‖D‖*e + e*(‖v‖+e)) := by
    apply le_of_mul_le_mul_left _ ht'
    calc
      t*‖a‖ ≤ L*‖F (p+t • a)-F p‖ := hlower'
      _ ≤ L*(t*(‖D v‖ + ‖D‖*e + e*(‖v‖+e))) := by gcongr
      _ = _ := by ring
  linarith

theorem derivativeEquiv {D : Plane →L[ℝ] Plane} {L : ℝ}
    (hd : ∀ v : Plane, ‖v‖ ≤ L*‖D v‖) :
    ∃ E : Plane ≃L[ℝ] Plane, (E : Plane →L[ℝ] Plane) = D := by
  have hker : D.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    have h := hd x
    rw [show D x = 0 from hx, norm_zero, mul_zero, norm_le_zero_iff] at h
    exact h
  have hsurj : D.range = ⊤ := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker))
  exact ⟨ContinuousLinearEquiv.ofBijective D hker hsurj, rfl⟩

def rect (x : Plane) (a b : ℝ) : Set Plane := closedBall x.1 a ×ˢ closedBall x.2 b

theorem rect_square (x : Plane) (r : ℝ) : rect x r r = closedBall x r := by
  ext y
  change (dist y.1 x.1 ≤ r ∧ dist y.2 x.2 ≤ r) ↔ max (dist y.1 x.1) (dist y.2 x.2) ≤ r
  exact max_le_iff.symm

theorem rect_vol (x : Plane) {a b : ℝ} (ha : 0 ≤ a) :
    volume (rect x a b) = ENNReal.ofReal (4*a*b) := by
  change ((volume : Measure ℝ).prod (volume : Measure ℝ))
    (closedBall x.1 a ×ˢ closedBall x.2 b) = _
  rw [Measure.prod_prod, Real.volume_closedBall, Real.volume_closedBall,
    ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) ha)]
  congr 1
  ring

theorem square_vol (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (closedBall x r) = ENNReal.ofReal (4*r^2) := by
  rw [← rect_square, rect_vol x hr]
  congr 1
  ring

theorem DensityOne.smallComplement {P : Set Plane} {p : Plane} (h : DensityOne P p)
    (hP : MeasurableSet P) {σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      volume (closedBall p r \ P) ≤ ENNReal.ofReal (σ*(4*r^2)) := by
  have hthreshold : ENNReal.ofReal (1-σ) < (1 : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    linarith
  filter_upwards [h.eventually_const_lt hthreshold, self_mem_nhdsWithin] with r hr hpos
  have hr' : 0 < r := hpos
  let Q := closedBall p r
  change ENNReal.ofReal (1-σ) < volume (P∩Q) / volume Q at hr
  have hQ : volume Q = ENNReal.ofReal (4*r^2) := square_vol p hr'.le
  have hQt : volume Q ≠ ∞ := by rw [hQ]; exact ENNReal.ofReal_ne_top
  have hIt : volume (P∩Q) ≠ ∞ := ne_top_of_le_ne_top hQt (measure_mono inter_subset_right)
  have hDt : volume (Q\P) ≠ ∞ := ne_top_of_le_ne_top hQt (measure_mono sdiff_subset)
  have hh := (ENNReal.lt_div_iff_mul_lt (Or.inr ENNReal.ofReal_ne_top) (Or.inl hQt)).mp hr
  rw [hQ, ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1-σ)] at hh
  have hh' := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hIt).2 hh
  rw [ENNReal.toReal_ofReal (by positivity)] at hh'
  apply (ENNReal.le_ofReal_iff_toReal_le hDt (by positivity)).mpr
  change volume.real (Q\P) ≤ _
  rw [show Q\P = Q\(P∩Q) by ext x; simp,
    measureReal_sdiff inter_subset_right (hP.inter measurableSet_closedBall) hQt]
  change (volume Q).toReal - (volume (P∩Q)).toReal ≤ _
  rw [hQ, ENNReal.toReal_ofReal (by positivity)]
  nlinarith only [hh']

theorem localSquareCoverage {F : Plane → Plane} {p : Plane} {L : NNReal} {C R τ : ℝ}
    {E : Plane ≃L[ℝ] Plane} (hF : LipschitzWith L F) (hR : 0 < R) (hC : 0 ≤ C)
    (hinv : ∀ v, ‖E.symm v‖ ≤ C*‖v‖)
    (hnear : ∀ x ∈ closedBall p R, C*(‖F x-F p-E (x-p)‖+τ) ≤ R) :
    closedBall (F p) τ ⊆ F '' closedBall p R := by
  intro y hy
  let g : Plane → Plane := fun x => E.symm (F x-y)
  have hbase : LipschitzWith L (fun x => F x-y) :=
    LipschitzWith.of_dist_le_mul (fun x z => by rw [dist_sub_right]; exact hF.dist_le_mul x z)
  have hgl : LipschitzWith (‖(E.symm : Plane →L[ℝ] Plane)‖₊ * L) g :=
    (E.symm : Plane →L[ℝ] Plane).lipschitz.comp hbase
  have herr : ∀ x ∈ closedBall p R, ‖g x-(x-p)‖ ≤ R := by
    intro x hx
    have heq : g x-(x-p) = E.symm ((F x-F p-E (x-p))+(F p-y)) := by
      simp only [g, map_add, map_sub, E.symm_apply_apply]
      abel
    have hyv : ‖F p-y‖ ≤ τ := by
      simpa only [norm_sub_rev] using (mem_closedBall_iff_norm.mp hy)
    rw [heq]
    calc
      ‖E.symm (F x-F p-E (x-p)+(F p-y))‖ ≤ C*‖F x-F p-E (x-p)+(F p-y)‖ := hinv _
      _ ≤ C*(‖F x-F p-E (x-p)‖+τ) := by gcongr; exact (norm_add_le _ _).trans (by gcongr)
      _ ≤ R := hnear x hx
  have hzero : ∃ x ∈ closedBall p R, g x = 0 := by
    apply planarZero hgl hR
    all_goals
      intro x hx hside
      have h := herr x hx
      simp only [Prod.norm_def, Real.norm_eq_abs, Prod.fst_sub, Prod.snd_sub, max_le_iff, abs_le] at h
      linarith [h.1.1, h.1.2, h.2.1, h.2.2]
  obtain ⟨x, hx, hx0⟩ := hzero
  refine ⟨x, hx, ?_⟩
  have h := congrArg E hx0
  simpa only [g, E.apply_symm_apply, map_zero, sub_eq_zero] using h

/- The removed squares have summable area. -/

def gridPoint (s : ℝ) (i : ℤ × ℤ) : Plane := (s*i.1,s*i.2)

theorem integer_dist_one {i j : ℤ} (h : i ≠ j) : 1 ≤ |(i:ℝ)-(j:ℝ)| := by
  have hp : (0:ℤ) < |i-j| := abs_pos.mpr (sub_ne_zero.mpr h)
  have h' : (1:ℤ) ≤ |i-j| := by omega
  exact_mod_cast h'

theorem gridPoint_separated {s : ℝ} (hs : 0 < s) {i j : ℤ × ℤ} (h : i ≠ j) :
    s ≤ dist (gridPoint s i) (gridPoint s j) := by
  change s ≤ max (dist (s*i.1) (s*j.1)) (dist (s*i.2) (s*j.2))
  simp only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hs.le]
  by_cases h₁ : i.1 = j.1
  · have h₂ : i.2 ≠ j.2 := fun h₂ => h (Prod.ext h₁ h₂)
    refine le_trans ?_ (le_max_right _ _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (integer_dist_one h₂) hs.le
  · refine le_trans ?_ (le_max_left _ _)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (integer_dist_one h₁) hs.le

theorem ceil_grid_bounds {s : ℝ} (hs : 0 < s) (x : ℝ) :
    x ≤ s * (⌈x/s⌉ : ℤ) ∧ s * (⌈x/s⌉ : ℤ) ≤ x+s := by
  have hh := Int.le_ceil (x/s)
  have hh' := (Int.ceil_lt_add_one (x/s)).le
  have a := mul_le_mul_of_nonneg_left hh hs.le
  have b := mul_le_mul_of_nonneg_left hh' hs.le
  have heq : s*(x/s)=x := by field_simp
  rw [heq] at a
  rw [mul_add, heq, mul_one] at b
  exact ⟨a,b⟩

theorem grid_near {s : ℝ} (hs : 0 < s) (z : Plane) :
    ∃ i : ℤ × ℤ, dist z (gridPoint s i) ≤ s := by
  refine ⟨(⌈z.1/s⌉,⌈z.2/s⌉), ?_⟩
  change max (dist z.1 (s * ↑⌈z.1/s⌉)) (dist z.2 (s * ↑⌈z.2/s⌉)) ≤ s
  rw [max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
  have h₁ := ceil_grid_bounds hs z.1
  have h₂ := ceil_grid_bounds hs z.2
  constructor <;> constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

def gridDenom (n : ℕ) : ℕ := ((n+1).factorial)^2

noncomputable def gridStep (n : ℕ) : ℝ := (gridDenom n : ℝ)⁻¹

theorem gridDenom_pos (n : ℕ) : 0 < gridDenom n :=
  pow_pos (Nat.factorial_pos _) _

theorem gridStep_pos (n : ℕ) : 0 < gridStep n := by
  exact inv_pos.mpr (by exact_mod_cast gridDenom_pos n)

theorem gridDenom_ge (n : ℕ) : n+1 ≤ gridDenom n := by
  unfold gridDenom
  have h := Nat.self_le_factorial (n+1)
  have hp := Nat.factorial_pos (n+1)
  nlinarith

theorem gridStep_small {t : ℝ} (ht : 0 < t) : ∀ᶠ n in atTop, gridStep n < t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1/t)
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hn' : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hd : (n:ℝ)+1 ≤ gridDenom n := by exact_mod_cast gridDenom_ge n
  unfold gridStep
  have hp : 0 < (gridDenom n : ℝ) := by exact_mod_cast gridDenom_pos n
  rw [inv_lt_comm₀ hp ht]
  have ht' : t⁻¹ < (N:ℝ) := by simpa only [one_div] using hN
  linarith

theorem gridStep_succ (n : ℕ) : gridStep (n+1) = gridStep n / ((n:ℝ)+2)^2 := by
  simp only [gridStep, gridDenom, Nat.factorial_succ (n+1), Nat.cast_pow, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, mul_pow, mul_inv, div_eq_mul_inv]
  ring

theorem gridStep_antitone : Antitone gridStep := by
  apply antitone_nat_of_succ_le
  intro n
  rw [gridStep_succ]
  have h : 1 ≤ ((n:ℝ)+2)^2 := by nlinarith only [Nat.cast_nonneg (α := ℝ) n]
  exact div_le_self (gridStep_pos n).le h

noncomputable def thickness (k : ℝ) (n : ℕ) : ℝ := k/((n:ℝ)+1)

theorem thickness_pos {k : ℝ} (hk : 0 < k) (n : ℕ) : 0 < thickness k n := by
  unfold thickness
  positivity

theorem thickness_le {k : ℝ} (hk : 0 ≤ k) (n : ℕ) : thickness k n ≤ k :=
  div_le_self hk (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem bands_apart {k C : ℝ} (hk : 0 < k) (hC : 0 < C) :
    ∀ᶠ n in atTop, 2*gridStep (n+1) < thickness k n * gridStep n / (2*C) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4*C/k)
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hNn : (N:ℝ) ≤ n := by exact_mod_cast hn
  have hc : 4*C < (n+2:ℝ)*k := by
    have h := (div_lt_iff₀ hk).mp hN
    nlinarith only [h, mul_le_mul_of_nonneg_right hNn hk.le, hk]
  rw [gridStep_succ, thickness]
  have hpos : (0:ℝ) < ((n:ℝ)+2)^2 := by positivity
  have hpos' : (0:ℝ) < (n:ℝ)+1 := by positivity
  have hpos'' : (0:ℝ) < 2*C := by positivity
  have hstep := gridStep_pos n
  calc
    2 * (gridStep n / ((n:ℝ)+2)^2) = gridStep n * (2 / ((n:ℝ)+2)^2) := by ring
    _ < gridStep n * (k / (((n:ℝ)+1)*(2*C))) := by
      apply mul_lt_mul_of_pos_left _ hstep
      apply (div_lt_div_iff₀ hpos (mul_pos hpos' hpos'')).mpr
      nlinarith only [mul_lt_mul_of_pos_right hc hpos',
        mul_pos hk (show 0 < (n:ℝ)+2 by positivity)]
    _ = k / ((n:ℝ)+1) * gridStep n / (2*C) := by
      field_simp [hpos'.ne', hC.ne']

def unitSquare : Set Plane := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

def holes (s d : ℝ) : Set Plane := ⋃ i : ℤ × ℤ, ball (gridPoint s i) d

theorem coordinate_in_grid {N : ℕ} (hN : N ≠ 0) {e z : ℝ} {i : ℤ}
    (he : e < 1) (hz : z ∈ Icc (0:ℝ) 1)
    (hd : dist z ((N:ℝ)⁻¹ * i) < e*(N:ℝ)⁻¹) :
    0 ≤ i ∧ i ≤ N := by
  have hN' : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hNinv : 0 < (N:ℝ)⁻¹ := inv_pos.mpr hN'
  rw [Real.dist_eq, abs_lt] at hd
  have h₁ : -(N:ℝ)⁻¹ < (N:ℝ)⁻¹*(i:ℝ) := by nlinarith only [hz.1,hd.2,mul_lt_mul_of_pos_right he hNinv]
  have h₂ : (N:ℝ)⁻¹*(i:ℝ) < 1+(N:ℝ)⁻¹ := by nlinarith only [hz.2,hd.1,mul_lt_mul_of_pos_right he hNinv]
  have h₁' : (-1:ℝ) < i := by
    apply lt_of_mul_lt_mul_left _ hNinv.le
    simpa only [mul_neg, mul_one] using h₁
  have h₂' : (i:ℝ) < (N:ℝ)+1 := by
    apply lt_of_mul_lt_mul_left _ hNinv.le
    rwa [mul_add, inv_mul_cancel₀ hN'.ne', mul_one]
  have h₁'' : (-1:ℤ) < i := by exact_mod_cast h₁'
  have h₂'' : i < (N:ℤ)+1 := by exact_mod_cast h₂'
  omega

theorem holes_volume {N : ℕ} (hN : N ≠ 0) {e : ℝ} (he : 0 ≤ e) (hel : e < 1) :
    volume (unitSquare ∩ holes (N:ℝ)⁻¹ (e*(N:ℝ)⁻¹)) ≤ ENNReal.ofReal (16*e^2) := by
  let d : ℝ := e*(N:ℝ)⁻¹
  let p (i : Fin (N+1) × Fin (N+1)) := gridPoint (N:ℝ)⁻¹ (i.1.val,i.2.val)
  have hN' : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hcover : unitSquare ∩ holes (N:ℝ)⁻¹ d ⊆ ⋃ i, ball (p i) d := by
    rintro x ⟨hx,h⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    have hi' : max (dist x.1 ((N:ℝ)⁻¹ * i.1)) (dist x.2 ((N:ℝ)⁻¹ * i.2)) < d := hi
    have hi₁ := coordinate_in_grid hN hel hx.1 ((le_max_left _ _).trans_lt hi')
    have hi₂ := coordinate_in_grid hN hel hx.2 ((le_max_right _ _).trans_lt hi')
    let j : Fin (N+1) × Fin (N+1) := (⟨i.1.toNat, by omega⟩,⟨i.2.toNat, by omega⟩)
    refine mem_iUnion.mpr ⟨j, ?_⟩
    simpa only [p,j,Int.toNat_of_nonneg hi₁.1,Int.toNat_of_nonneg hi₂.1] using hi
  calc
    _ ≤ volume (⋃ i, ball (p i) d) := measure_mono hcover
    _ ≤ ∑' i, volume (ball (p i) d) := measure_iUnion_le _
    _ ≤ ∑' _ : Fin (N+1) × Fin (N+1), ENNReal.ofReal (4*d^2) := by
      apply ENNReal.tsum_le_tsum
      intro i
      rw [← square_vol (p i) hd]
      exact measure_mono ball_subset_closedBall
    _ = ENNReal.ofReal (((N:ℝ)+1)^2*(4*d^2)) := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      push_cast
      congr 1
      ring
    _ ≤ _ := by
      have hh : (N:ℝ)+1 ≤ 2*N := by exact_mod_cast (show N+1 ≤ 2*N by omega)
      have hcalc : ((2*(N:ℝ))^2)*(4*d^2) = 16*e^2 := by
        dsimp [d]
        field_simp; ring
      rw [← hcalc]
      apply ENNReal.ofReal_le_ofReal
      gcongr

theorem unitSquare_volume : volume unitSquare = 1 := by
  change ((volume : Measure ℝ).prod volume) (Icc 0 1 ×ˢ Icc 0 1) = _
  rw [Measure.prod_prod, Real.volume_Icc]
  simp

def gridCompact (e : ℕ → ℝ) : Set Plane :=
  unitSquare \ ⋃ n, holes (gridStep n) (e n * gridStep n)

theorem isCompact_gridCompact (e : ℕ → ℝ) : IsCompact (gridCompact e) := by
  apply (isCompact_Icc.prod isCompact_Icc).diff
  exact isOpen_iUnion (fun _ => isOpen_iUnion (fun _ => isOpen_ball))

theorem volume_gridCompact {e : ℕ → ℝ} (he : ∀ n, 0 ≤ e n) (hel : ∀ n, e n < 1)
    (hsum : Summable (fun n => 16*(e n)^2)) (hsmall : (∑' n, 16*(e n)^2) < 1) :
    0 < volume (gridCompact e) := by
  let H (n : ℕ) := unitSquare ∩ holes (gridStep n) (e n * gridStep n)
  have hH : ∀ n, volume (H n) ≤ ENNReal.ofReal (16*(e n)^2) :=
    fun n => holes_volume (gridDenom_pos n).ne' (he n) (hel n)
  have hU : volume (⋃ n, H n) ≤ ENNReal.ofReal (∑' n, 16*(e n)^2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hH)
  have hU' : volume (⋃ n, H n) < 1 := hU.trans_lt (by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    exact hsmall)
  have hsub : (⋃ n, H n) ⊆ unitSquare := iUnion_subset (fun _ => inter_subset_left)
  have hmeas : MeasurableSet (⋃ n, H n) := MeasurableSet.iUnion (fun _ =>
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (isOpen_iUnion fun _ => isOpen_ball).measurableSet)
  have hset : gridCompact e = unitSquare \ ⋃ n, H n := by
    ext x
    simp only [gridCompact, H, Set.mem_sdiff, mem_iUnion, mem_inter_iff]
    aesop
  rw [hset, measure_sdiff hsub hmeas.nullMeasurableSet (hU'.trans_le le_top).ne,
    unitSquare_volume, tsub_pos_iff_lt]
  exact hU'

theorem gridCompact_distance {e : ℕ → ℝ} {z : Plane} (hz : z ∈ gridCompact e)
    (n : ℕ) (i : ℤ × ℤ) : e n * gridStep n ≤ dist (gridPoint (gridStep n) i) z := by
  by_contra! hh
  exact hz.2 (mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨i, by rwa [mem_ball, dist_comm]⟩⟩)

/- Separated preimages force area into a band of distances to the product. -/

theorem infDist_product {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (hAn : A.Nonempty) (hBn : B.Nonempty) (x : Plane) :
    infDist x (A ×ˢ B) = max (infDist x.1 A) (infDist x.2 B) := by
  obtain ⟨a,ha,hax⟩ := hA.exists_infDist_eq_dist hAn x.1
  obtain ⟨b,hb,hbx⟩ := hB.exists_infDist_eq_dist hBn x.2
  apply le_antisymm
  · rw [hax,hbx]
    exact infDist_le_dist_of_mem (show (a,b) ∈ A ×ˢ B from ⟨ha,hb⟩)
  · apply (le_infDist (hAn.prod hBn)).2
    intro y hy
    exact max_le_max (infDist_le_dist_of_mem hy.1) (infDist_le_dist_of_mem hy.2)

theorem distance_change {X : Type*} [PseudoMetricSpace X] (P : Set X) (x y : X) :
    |infDist x P - infDist y P| ≤ dist x y := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    (lipschitz_infDist_pt P).dist_le_mul x y

def distanceBand (P : Set Plane) (p : Plane) (r l u : ℝ) : Set Plane :=
  closedBall p r ∩ (fun x => infDist x P) ⁻¹' Icc l u

theorem measurable_distanceBand (P : Set Plane) (p : Plane) (r l u : ℝ) :
    MeasurableSet (distanceBand P p r l u) :=
  measurableSet_closedBall.inter ((continuous_infDist_pt P).measurable measurableSet_Icc)

theorem packingBand {A B : Set ℝ} {F : Plane → Plane} {p q : Plane}
    {r τ s d : ℝ} {L : NNReal} (hL : 1 ≤ (L:ℝ)) (hF : LipschitzWith L F)
    (hA : IsCompact A) (hB : IsCompact B) (hAn : A.Nonempty) (hBn : B.Nonempty)
    (hr : 0 < r) (hτ : 0 < τ) (hs : 0 < s) (hd : 0 < d) (hds : d < s)
    (hsτ : s ≤ τ/2) (hsr : s/(3*(L:ℝ)) ≤ r/2)
    (hcover : closedBall q τ ⊆ F '' closedBall p (r/2))
    (hholes : ∀ i : ℤ × ℤ, ∀ z ∈ A ×ˢ B, d ≤ dist (gridPoint s i) (F z))
    (hsmall : volume (closedBall p r \ (A ×ˢ B)) ≤ ENNReal.ofReal (τ^2/(18*(L:ℝ)^2))) :
    ENNReal.ofReal ((d/s)*(τ^2/(18*(L:ℝ)^2))) ≤
      volume (distanceBand (A ×ˢ B) p r (d/(2*(L:ℝ))) (2*s)) := by
  classical
  let P := A ×ˢ B
  let Q := closedBall p r
  let J : Set (ℤ × ℤ) := {i | gridPoint s i ∈ closedBall q τ}
  let h := s/(3*(L:ℝ))
  let k := d/(3*(L:ℝ))
  let u := τ^2/(18*(L:ℝ)^2)
  have hLp : 0 < (L:ℝ) := by linarith
  have hh : 0 < h := by dsimp [h]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hkh : k ≤ h := by dsimp [k,h]; gcongr
  have hhs : h < s := by
    dsimp [h]
    apply (div_lt_iff₀ (by positivity : 0 < 3*(L:ℝ))).mpr
    nlinarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hex : ∀ i : J, ∃ x ∈ closedBall p (r/2), F x = gridPoint s i :=
    fun i => hcover i.property
  choose x hx hFx using hex
  let U (i : J) := closedBall (x i) h
  have hUQ : ∀ i, U i ⊆ Q := by
    intro i z hz
    change dist z p ≤ r
    have hz' : dist z (x i) ≤ h := hz
    have hx' : dist (x i) p ≤ r/2 := hx i
    linarith [dist_triangle z (x i) p]
  have hsep : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    refine Set.disjoint_left.mpr (fun z hz hz' => ?_)
    have hij' : (i : ℤ × ℤ) ≠ (j : ℤ × ℤ) := fun hh' => hij (Subtype.ext hh')
    have hgrid := gridPoint_separated hs hij'
    rw [← hFx i, ← hFx j] at hgrid
    have hpre := hF.dist_le_mul (x i) (x j)
    have hb : dist (x i) (x j) ≤ 2*h := by
      have ha : dist z (x i) ≤ h := hz
      have ha' : dist z (x j) ≤ h := hz'
      linarith [dist_triangle_left (x i) (x j) z, dist_comm (x i) z, dist_comm (x j) z]
    have hscaled := mul_le_mul_of_nonneg_left hb L.coe_nonneg
    have heq : (L:ℝ)*(2*h) = 2*s/3 := by dsimp [h]; field_simp
    linarith
  have hnet : closedBall q (τ/2) ⊆ ⋃ i : J, closedBall (gridPoint s i) s := by
    intro y hy
    obtain ⟨i,hi⟩ := grid_near hs y
    have hy' : dist y q ≤ τ/2 := hy
    have hmem : i ∈ J := by
      change dist (gridPoint s i) q ≤ τ
      linarith [dist_triangle (gridPoint s i) y q, dist_comm y (gridPoint s i)]
    exact mem_iUnion.mpr ⟨⟨i,hmem⟩,hi⟩
  have hvolU : ENNReal.ofReal (τ^2) ≤ ENNReal.ofReal (9*(L:ℝ)^2)*volume (⋃ i, U i) := by
    calc
      _ = volume (closedBall q (τ/2)) := by
        rw [square_vol q (by positivity)]
        congr 1
        ring
      _ ≤ volume (⋃ i : J, closedBall (gridPoint s i) s) := measure_mono hnet
      _ ≤ ∑' i : J, volume (closedBall (gridPoint s i) s) := measure_iUnion_le _
      _ = _ := by
        rw [measure_iUnion hsep (fun _ => measurableSet_closedBall), ← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro i
        change volume (closedBall (gridPoint s i) s) =
          ENNReal.ofReal (9*(L:ℝ)^2) * volume (closedBall (x i) h)
        rw [square_vol _ hs.le, square_vol _ hh.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [h]
        field_simp; ring
  have hUfinite : volume (⋃ i, U i) ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [square_vol _ hr.le]; exact ENNReal.ofReal_ne_top)
      (measure_mono (iUnion_subset hUQ))
  have hUlower : ENNReal.ofReal (2*u) ≤ volume (⋃ i, U i) := by
    have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hUfinite) hvolU
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at he
    apply (ENNReal.ofReal_le_iff_le_toReal hUfinite).2
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 9*(L:ℝ)^2)
    have heq : 9*(L:ℝ)^2*(2*u) = τ^2 := by dsimp [u]; field_simp; norm_num
    rwa [heq]
  let S : Set J := {i | infDist (x i) P < s}
  have hsplit : (⋃ i, U i) ⊆ (Q\P) ∪ ⋃ i : S, U i.val := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    by_cases hS : i ∈ S
    · exact Or.inr (mem_iUnion.mpr ⟨⟨i,hS⟩,hi⟩)
    · apply Or.inl
      refine ⟨hUQ i hi, fun hzP => hS ?_⟩
      have hzi : dist (x i) z ≤ h := by simpa only [dist_comm] using (show dist z (x i) ≤ h from hi)
      exact (infDist_le_dist_of_mem hzP).trans_lt (hzi.trans_lt hhs)
  have hSlower : ENNReal.ofReal u ≤ volume (⋃ i : S, U i.val) := by
    apply ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top
    calc
      ENNReal.ofReal u + ENNReal.ofReal u = ENNReal.ofReal (2*u) := by
        rw [← ENNReal.ofReal_add hu hu]
        congr 1
        ring
      _ ≤ volume (⋃ i, U i) := hUlower
      _ ≤ volume ((Q\P) ∪ ⋃ i : S, U i.val) := measure_mono hsplit
      _ ≤ volume (Q\P) + volume (⋃ i : S, U i.val) := measure_union_le _ _
      _ ≤ _ := add_le_add hsmall le_rfl
  have hdistMin : ∀ i : J, d/(L:ℝ) ≤ infDist (x i) P := by
    intro i
    apply (le_infDist (hAn.prod hBn)).2
    intro z hz
    apply (div_le_iff₀ hLp).2
    have h₁ := hholes i z hz
    rw [← hFx] at h₁
    exact h₁.trans (by simpa only [mul_comm] using hF.dist_le_mul (x i) z)
  have hgood : d/(2*(L:ℝ)) + k ≤ d/(L:ℝ) := by
    have h₁ : d/(2*(L:ℝ)) = (3/2:ℝ)*k := by dsimp [k]; field_simp
    have h₂ : d/(L:ℝ) = 3*k := by dsimp [k]; field_simp
    linarith
  let V (i : S) := if d/(L:ℝ) ≤ infDist (x i.val).1 A
    then rect (x i.val) k h else rect (x i.val) h k
  have hVsub : ∀ i : S, V i ⊆ U i.val := by
    intro i z hz
    change z ∈ closedBall (x i.val) h
    rw [← rect_square]
    dsimp [V] at hz
    split at hz
    · exact ⟨closedBall_subset_closedBall hkh hz.1,hz.2⟩
    · exact ⟨hz.1,closedBall_subset_closedBall hkh hz.2⟩
  have hband : (⋃ i, V i) ⊆ distanceBand P p r (d/(2*(L:ℝ))) (2*s) := by
    intro z hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    have hiz := hVsub i hi
    refine ⟨hUQ i.val hiz, ?_⟩
    change infDist z P ∈ Icc (d/(2*(L:ℝ))) (2*s)
    have hxi : max (infDist (x i.val).1 A) (infDist (x i.val).2 B) < s :=
      (infDist_product hA hB hAn hBn _).symm ▸ i.property
    have hiz' : z ∈ rect (x i.val) h h := (rect_square _ _).symm ▸ hiz
    have h₁ : dist z.1 (x i.val).1 ≤ h := hiz'.1
    have h₂ : dist z.2 (x i.val).2 ≤ h := hiz'.2
    have h₁b := (abs_le.mp (distance_change A z.1 (x i.val).1))
    have h₂b := (abs_le.mp (distance_change B z.2 (x i.val).2))
    rw [infDist_product hA hB hAn hBn]
    refine ⟨?_, max_le ?_ ?_⟩
    · dsimp [V] at hi
      split at hi
      · rename_i hleft
        have hs' : dist z.1 (x i.val).1 ≤ k := hi.1
        exact (show d/(2*(L:ℝ)) ≤ infDist z.1 A by linarith [h₁b.1]).trans (le_max_left _ _)
      · rename_i hleft
        have hs' : dist z.2 (x i.val).2 ≤ k := hi.2
        have hh' := hdistMin i.val
        rw [infDist_product hA hB hAn hBn, le_max_iff] at hh'
        have hright := hh'.resolve_left hleft
        exact (show d/(2*(L:ℝ)) ≤ infDist z.2 B by linarith [h₂b.1]).trans (le_max_right _ _)
    · linarith [h₁b.2, (le_max_left _ _).trans_lt hxi]
    · linarith [h₂b.2, (le_max_right _ _).trans_lt hxi]
  have hVsep : Pairwise (Function.onFun Disjoint V) := by
    intro i j hij
    exact (hsep (fun he => hij (Subtype.ext he))).mono (hVsub i) (hVsub j)
  have hSsep : Pairwise (Function.onFun Disjoint (fun i : S => U i.val)) := by
    intro i j hij
    exact hsep (fun he => hij (Subtype.ext he))
  have hVmeas : ∀ i, MeasurableSet (V i) := by
    intro i
    dsimp [V]
    split <;> exact measurableSet_closedBall.prod measurableSet_closedBall
  have hVratio : ∀ i : S, volume (V i) = ENNReal.ofReal (d/s)*volume (U i.val) := by
    intro i
    have heq : ENNReal.ofReal (4*k*h) = ENNReal.ofReal (d/s) * volume (U i.val) := by
      change ENNReal.ofReal (4*k*h) = ENNReal.ofReal (d/s) * volume (closedBall _ h)
      rw [square_vol _ hh.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [k,h]
      field_simp
    rw [← heq]
    dsimp [V]
    split
    · exact rect_vol _ hk.le
    · rw [rect_vol _ hh.le]
      congr 1
      ring
  calc
    _ = ENNReal.ofReal (d/s)*ENNReal.ofReal u := ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (d/s)*volume (⋃ i : S, U i.val) := by gcongr
    _ = volume (⋃ i, V i) := by
      rw [measure_iUnion hSsep (fun _ => measurableSet_closedBall), measure_iUnion hVsep hVmeas,
        ← ENNReal.tsum_mul_left]
      exact tsum_congr fun i => (hVratio i).symm
    _ ≤ _ := measure_mono hband

/- The disjoint bands contradict divergence of the harmonic series. -/

theorem thickness_not_summable {k : ℝ} (hk : 0 < k) : ¬ Summable (thickness k) := by
  intro h
  have h' : Summable (fun n : ℕ => 1/((n:ℝ)+1)) := by
    apply (h.mul_left k⁻¹).congr
    intro n
    unfold thickness
    field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (by
    simpa only [Nat.cast_add, Nat.cast_one] using h'))

theorem chooseThickness : ∃ k : ℝ, 0 < k ∧ k < 1 ∧
    Summable (fun n => 16*(thickness k n)^2) ∧ (∑' n, 16*(thickness k n)^2) < 1 := by
  let b (n : ℕ) : ℝ := 16*(1/((n:ℝ)+1))^2
  have hb : Summable b := by
    have h : Summable (fun n : ℕ => 1/(n:ℝ)^2) := Real.summable_one_div_nat_pow.2 (by decide)
    have h' := (summable_nat_add_iff 1).2 h
    apply (h'.mul_left 16).congr
    intro n
    simp only [b, Nat.cast_add, Nat.cast_one, div_pow, one_pow]
  let T : ℝ := ∑' n, b n
  have hT : 0 ≤ T := tsum_nonneg (fun n => by dsimp [b]; positivity)
  let k : ℝ := (T+2)⁻¹
  have hTk : 0 < T+2 := by linarith
  have hk : 0 < k := inv_pos.mpr hTk
  have hk' : k < 1 := by
    dsimp [k]
    rw [← one_div, div_lt_one hTk]
    linarith
  have heq : ∀ n : ℕ, 16*(thickness k n)^2 = k^2*b n := by
    intro n
    dsimp [thickness,b]
    ring
  refine ⟨k,hk,hk',(hb.mul_left (k^2)).congr (fun n => (heq n).symm),?_⟩
  simp only [heq, tsum_mul_left]
  change (T+2)⁻¹^2*T < 1
  rw [inv_pow, ← div_eq_inv_mul]
  apply (div_lt_one (sq_pos_of_pos hTk)).2
  nlinarith only [sq_nonneg T,hT]

theorem noGridEmbedding {k : ℝ} (hk : 0 < k) (hk' : k < 1)
    {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (hApos : 0 < volume A) (hBpos : 0 < volume B)
    {f : {x : Plane // x ∈ A ×ˢ B} → Plane} {L₀ : NNReal}
    (hK : range f ⊆ gridCompact (thickness k))
    (hf : LipschitzWith L₀ f) (ha : AntilipschitzWith L₀ f) : False := by
  classical
  let P := A ×ˢ B
  let L : NNReal := max L₀ 1
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast le_max_right L₀ (1:NNReal)
  have hL₀ : (L₀:ℝ) ≤ L := by exact_mod_cast le_max_left L₀ (1:NNReal)
  have hLp : 0 < (L:ℝ) := by linarith
  obtain ⟨F,hF,hFf⟩ := extendProduct (hf.weaken (le_max_left L₀ (1:NNReal)))
  have hP : MeasurableSet P := hA.measurableSet.prod hB.measurableSet
  have hPvol : (volume : Measure Plane) P ≠ 0 := by
    change ((volume : Measure ℝ).prod volume) (A ×ˢ B) ≠ 0
    rw [Measure.prod_prod]
    exact mul_ne_zero hApos.ne' hBpos.ne'
  let _ : NeBot (ae ((volume : Measure Plane).restrict P)) := ae_restrict_neBot.mpr hPvol
  have hsel : ∀ᵐ p ∂(volume : Measure Plane).restrict P,
      p ∈ P ∧ DensityOne P p ∧ DifferentiableAt ℝ F p := by
    filter_upwards [ae_restrict_mem hP, Besicovitch.ae_tendsto_measure_inter_div volume P,
      ae_restrict_of_ae (hF.ae_differentiableAt (μ := volume))] with p hp hd hf
    exact ⟨hp,hd,hf⟩
  obtain ⟨p,hp,hden,⟨D,hD⟩⟩ := hsel.exists
  have hsep : ∀ x ∈ P, ‖x-p‖ ≤ (L:ℝ)*‖F x-F p‖ := by
    intro x hx
    have hh := ha.le_mul_dist ⟨x,hx⟩ ⟨p,hp⟩
    rw [← hFf ⟨x,hx⟩, ← hFf ⟨p,hp⟩, Subtype.dist_eq, dist_eq_norm, dist_eq_norm] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hL₀ (norm_nonneg _))
  have hDL := derivativeLower L.coe_nonneg hden hD hsep
  obtain ⟨E, rfl⟩ := derivativeEquiv hDL
  have hinv : ∀ v : Plane, ‖E.symm v‖ ≤ (L:ℝ)*‖v‖ := by
    intro v
    simpa only [ContinuousLinearEquiv.coe_coe, E.apply_symm_apply] using hDL (E.symm v)
  let σ : ℝ := 1/(1152*(L:ℝ)^4)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσ' : σ < 1 := by
    dsimp [σ]
    apply (div_lt_one (by positivity)).2
    have hpw : (1:ℝ)^4 ≤ (L:ℝ)^4 := by gcongr
    norm_num at hpw
    linarith
  have hε : 0 < 1/(2*(L:ℝ)) := by positivity
  obtain ⟨ρ, hρ, hclose⟩ := Metric.eventually_nhds_iff.mp (hD.isLittleO.def hε)
  have htiny : ∀ᶠ r : ℝ in 𝓝[>] 0, r < ρ := nhdsWithin_le_nhds (Iio_mem_nhds hρ)
  obtain ⟨r, hsmd, hrl, hr⟩ := ((hden.smallComplement hP hσ hσ').and
      (htiny.and self_mem_nhdsWithin)).exists
  have hr' : 0 < r := hr
  let τ : ℝ := r/(4*(L:ℝ))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hsmd' : volume (closedBall p r\P) ≤ ENNReal.ofReal (τ^2/(18*(L:ℝ)^2)) := by
    convert hsmd using 2
    dsimp [τ,σ]
    field_simp
    ring
  have hcover : closedBall (F p) τ ⊆ F '' closedBall p (r/2) := by
    apply localSquareCoverage hF (by linarith) L.coe_nonneg hinv
    intro x hx
    have hx' : dist x p ≤ r/2 := hx
    have hp' : ‖x-p‖ ≤ r/2 := mem_closedBall_iff_norm.mp hx
    have hh := hclose (show dist x p < ρ by linarith)
    have hh' : ‖F x-F p-E (x-p)‖ ≤ τ := by
      have heq : 1/(2*(L:ℝ))*(r/2) = τ := by dsimp [τ]; ring
      rw [← heq]
      exact hh.trans (mul_le_mul_of_nonneg_left hp' hε.le)
    have heq : (L:ℝ) * (τ+τ) = r/2 := by dsimp [τ]; field_simp; norm_num
    rw [← heq]
    gcongr
  have hnz : A.Nonempty ∧ B.Nonempty := ⟨⟨p.1,hp.1⟩,⟨p.2,hp.2⟩⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((gridStep_small (show 0 < τ/2 by positivity)).and
    ((gridStep_small (show 0 < r/2 by positivity)).and (bands_apart hk hLp)))
  let u := τ^2/(18*(L:ℝ)^2)
  have hu : 0 < u := by dsimp [u]; positivity
  let band (n : ℕ) := distanceBand P p r
    (thickness k (n+N) * gridStep (n+N) / (2*(L:ℝ))) (2*gridStep (n+N))
  have hband : ∀ n, ENNReal.ofReal (thickness k (n+N)*u) ≤ volume (band n) := by
    intro n
    have hn := hN (n+N) (by omega)
    have hs := gridStep_pos (n+N)
    have he := thickness_pos hk (n+N)
    have he' := (thickness_le hk.le (n+N)).trans_lt hk'
    have hlt : thickness k (n+N) * gridStep (n+N) < gridStep (n+N) := by
      simpa only [one_mul] using (mul_lt_mul_of_pos_right he' hs)
    have hsr : gridStep (n+N)/(3*(L:ℝ)) ≤ r/2 :=
      (div_le_self hs.le (by linarith)).trans hn.2.1.le
    have hholes : ∀ i : ℤ × ℤ, ∀ z ∈ A ×ˢ B,
        thickness k (n+N)*gridStep (n+N) ≤ dist (gridPoint (gridStep (n+N)) i) (F z) := by
      intro i z hz
      have hz' : f ⟨z,hz⟩ ∈ gridCompact (thickness k) := hK ⟨⟨z,hz⟩,rfl⟩
      rw [show F z = f ⟨z,hz⟩ from hFf ⟨z,hz⟩]
      exact gridCompact_distance hz' (n+N) i
    have hh := packingBand hL hF hA hB hnz.1 hnz.2 hr' hτ hs (mul_pos he hs) hlt
      hn.1.le hsr hcover hholes hsmd'
    simpa only [band,u,mul_div_cancel_right₀ _ hs.ne'] using hh
  have hapart : ∀ i j : ℕ, i < j → Disjoint (band i) (band j) := by
    intro i j hij
    refine Set.disjoint_left.mpr (fun x hi hj => ?_)
    have hsep := hN (i+N) (show N ≤ i+N by omega)
    have hup := gridStep_antitone (show i+N+1 ≤ j+N by omega)
    have h₁ : thickness k (i+N) * gridStep (i+N) / (2*(L:ℝ)) ≤ infDist x P := hi.2.1
    have h₂ : infDist x P ≤ 2*gridStep (j+N) := hj.2.2
    linarith [hsep.2.2, mul_le_mul_of_nonneg_left hup (by norm_num : (0:ℝ) ≤ 2)]
  have hpair : Pairwise (Function.onFun Disjoint band) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hapart i j h
    · exact (hapart j i h).symm
  have hsubset : (⋃ n, band n) ⊆ closedBall p r := iUnion_subset (fun _ => inter_subset_left)
  have htotal : (∑' n, volume (band n)) ≠ ∞ := by
    rw [← measure_iUnion hpair (fun _ => measurable_distanceBand _ _ _ _ _)]
    apply ne_top_of_le_ne_top _ (measure_mono hsubset)
    rw [square_vol p hr'.le]
    exact ENNReal.ofReal_ne_top
  have hfn : ∀ n, volume (band n) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top htotal (ENNReal.le_tsum n)
  have hweighted : Summable (fun n => thickness k (n+N)*u) :=
    (ENNReal.summable_toReal htotal).of_nonneg_of_le
      (fun n => mul_nonneg (thickness_pos hk _).le hu.le)
      (fun n => (ENNReal.ofReal_le_iff_le_toReal (hfn n)).1 (hband n))
  have hhar : Summable (fun n => thickness k (n+N)) := by
    apply (hweighted.mul_right u⁻¹).congr
    intro n
    rw [mul_assoc, mul_inv_cancel₀ hu.ne', mul_one]
  exact thickness_not_summable hk ((summable_nat_add_iff N).1 hhar)

end OMA.MO512249

open OMA.MO512249 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512249.main) := by
  intro conjecture
  obtain ⟨k, hk, hk', hsum, hsmall⟩ := chooseThickness
  have he : ∀ n, 0 ≤ thickness k n := fun n => (thickness_pos hk n).le
  have he' : ∀ n, thickness k n < 1 := fun n => (thickness_le hk.le n).trans_lt hk'
  obtain ⟨A, B, hA, hB, hAv, hBv, f, L, hK, hf, ha⟩ :=
    conjecture (gridCompact (thickness k)) (isCompact_gridCompact _) (volume_gridCompact he he' hsum hsmall)
  exact noGridEmbedding hk hk' hA hB hAv hBv hK hf ha
