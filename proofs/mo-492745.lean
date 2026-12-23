import OMAStatements.S_mo_492745

-- Credit: @NotAnonymous33

/-!
# Separating linked necklaces by an isotopy of embeddings

Source: Daniel Asimov, https://mathoverflow.net/questions/492745.

We use an isotopy of the first set, with no hypothesis that it extends to
homeomorphisms of the ambient space. The distinction matters for wild sets.

First move finitely many clopen pieces approximately from their prescribed
starting places to one point in T. Parametrize all motions with the exact
starting values by a complete space of continuous maps. For each bit and
each positive cutoff, separating opposite values of that bit after the
cutoff is open and dense. Density uses finite clopen approximation and
the possibility of perturbing a path to miss another at equal times.
Baire now gives injective time slices while staying uniformly close to T
and landing in a small round ball.
-/

namespace Isotopy

open OMA.S_mo_492745 TopologicalSpace Metric Set Filter
open scoped Topology Polynomial unitInterval

noncomputable section

abbrev Track := C(unitInterval, Space)
abbrev Movie := C(Dust, Track)

lemma open_forall {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] (P : X → Y → Prop) (ho : IsOpen {z : X × Y | P z.1 z.2}) :
    IsOpen {x | ∀ y, P x y} := by
  have h := (isClosedMap_fst_of_compactSpace _ ho.isClosed_compl).isOpen_compl
  convert h using 1
  ext x
  simp [Set.mem_image]

set_option maxHeartbeats 900000 in
/-- Make one coordinate agree only at finitely many instants, then adjust
another by a single small constant to avoid coincidence altogether. -/
lemma dense_miss (h : Track) : Dense {f : Track | ∀ t, f t ≠ h t} := by
  rw [Metric.dense_iff]
  intro f ε he
  let g : C(unitInterval, ℝ) := ⟨fun t => (f t).1 - (h t).1, by fun_prop⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 g _ (half_pos he)
  obtain ⟨s, hs, hn⟩ := (Set.Ioo_infinite (half_pos he)).exists_notMem_finite
    (Set.finite_singleton (-p.eval 0))
  let q := p + Polynomial.C s
  have hq : q ≠ 0 := by
    intro h0
    have hz := congrArg (Polynomial.eval (0 : ℝ)) h0
    simp [q] at hz
    exact hn (Set.mem_singleton_iff.mpr (by linarith))
  let R : Set unitInterval := {t | q.IsRoot (t : ℝ)}
  have hR : R.Finite :=
    (Polynomial.finite_setOfPred_isRoot hq).preimage
      (Subtype.val_injective (p := fun t => t ∈ Set.Icc (0:ℝ) 1)).injOn
  obtain ⟨c, hc, hmiss⟩ := (Set.Ioo_infinite he).exists_notMem_finite
    (hR.image (fun t => (h t).2.1 - (f t).2.1))
  let k : Track := ⟨fun t => ((h t).1 + p.eval (t : ℝ) + s, (f t).2.1 + c, (f t).2.2),
    by fun_prop⟩
  refine ⟨k, (ContinuousMap.dist_lt_iff he).mpr ?_, ?_⟩
  · intro t
    have hgt := ((p.toContinuousMapOn _ - g).norm_coe_le_norm t).trans_lt hp
    change ‖p.eval (t : ℝ) - ((f t).1 - (h t).1)‖ < ε / 2 at hgt
    rw [Real.norm_eq_abs, abs_lt] at hgt
    change dist ((h t).1 + p.eval (t : ℝ) + s, (f t).2.1 + c, (f t).2.2) (f t) < ε
    simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt]
    rcases hs with ⟨hs1, hs2⟩
    rcases hc with ⟨hc1, hc2⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · intro t heq
    have hx := congrArg Prod.fst heq
    have hy := congrArg (fun z : Space => z.2.1) heq
    change (h t).1 + p.eval (t : ℝ) + s = (h t).1 at hx
    change (f t).2.1 + c = (h t).2.1 at hy
    apply hmiss
    refine ⟨t, ?_, by dsimp; linarith⟩
    change q.eval (t : ℝ) = 0
    simp only [q, Polynomial.eval_add, Polynomial.eval_C]
    linarith

lemma dense_avoid (S : Set Track) (hs : S.Finite) :
    Dense {f : Track | ∀ h ∈ S, ∀ t, f t ≠ h t} := by
  let _ := hs.fintype
  let U := fun h : S => {f : Track | ∀ t, f t ≠ h.val t}
  have ho : ∀ h, IsOpen (U h) := by
    intro h
    apply open_forall (fun (f : Track) t => f t ≠ h.val t)
    exact isOpen_ne_fun (by fun_prop) (by fun_prop)
  apply (dense_iInter_of_isOpen ho (fun h => dense_miss h.val)).mono
  intro f hf h hm
  exact mem_iInter.mp hf ⟨h, hm⟩

/-- A finite family of locally valid choices suffices. Refine their domains
to a clopen partition to make the choice continuous. -/
lemma choose_finite {Y : Type} [TopologicalSpace Y] (P : Dust → Y → Prop)
    (ho : ∀ y, IsOpen {x | P x y}) (hex : ∀ x, ∃ y, P x y) :
    ∃ g : C(Dust, Y), (Set.range g).Finite ∧ ∀ x, P x (g x) := by
  let U : Y → Opens Dust := fun y => ⟨_, ho y⟩
  have hu : IsOpenCover U := by
    apply IsOpenCover.mk
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr (hex x)
  obtain ⟨n, W, hw, hcov, hd⟩ := hu.exists_finite_nonempty_disjoint_clopen_cover
  choose y hy using fun j => (hw j).2
  choose ix hix using fun x => Set.mem_iUnion.mp (hcov (Set.mem_univ x))
  have hi : Continuous (fun x => y (ix x)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply (continuousAt_const (y := y (ix x))).congr
    filter_upwards [(W (ix x)).isOpen.mem_nhds (hix x)] with z hz
    have eq : ix x = ix z := by
      by_contra hn
      exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (hd hn)) hz (hix z)
    exact congrArg y eq
  refine ⟨⟨_, hi⟩, (Set.finite_range y).subset ?_, fun x => hy (ix x) (hix x)⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨ix x, rfl⟩

lemma finite_approx (p : Movie) (S : Set Track) (hd : Dense S) (ε : ℝ) (he : 0 < ε) :
    ∃ f : Movie, (Set.range f).Finite ∧ ∀ x, f x ∈ S ∧ dist (f x) (p x) < ε := by
  apply choose_finite (fun x y => y ∈ S ∧ dist y (p x) < ε)
  · intro y
    by_cases hy : y ∈ S
    · simp only [hy, true_and]
      exact isOpen_lt (by fun_prop) continuous_const
    · simp [hy]
  · intro x
    obtain ⟨y, hy, h⟩ := hd.exists_dist_lt (p x) he
    exact ⟨y, hy, by rwa [dist_comm]⟩

lemma separate_bit (p : Movie) (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ q : Movie, dist q p < ε ∧ ∀ x y : Dust, x n ≠ y n → ∀ t, q x t ≠ q y t := by
  obtain ⟨f, hf, hfp⟩ := finite_approx p univ dense_univ ε he
  obtain ⟨g, _, hgp⟩ := finite_approx p _ (dense_avoid _ hf) ε he
  have hcl : IsClopen {x : Dust | x n = true} :=
    (isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply n)
  let q : Movie := ⟨fun x => if x n then f x else g x,
    Continuous.if (by simp [hcl.frontier_eq]) f.continuous g.continuous⟩
  refine ⟨q, (ContinuousMap.dist_lt_iff he).mpr ?_, ?_⟩
  · intro x
    by_cases hx : x n = true
    · simpa [q, hx] using (hfp x).2
    · simpa [q, hx] using (hgp x).2
  · intro x y h t
    have av : ∀ u v, g u t ≠ f v t := fun u v => (hgp u).1 _ ⟨v, rfl⟩ t
    cases hx : x n <;> cases hy : y n <;> simp [q, hx, hy] at h ⊢
    · exact av x y
    · exact (av y x).symm

/-- Every parameter determines a motion with exactly the prescribed start. -/
def slide (a : C(Dust, Space)) (p : Movie) (x : Dust) (t : unitInterval) : Space :=
  p x t - p x 0 + a x

def good (a : C(Dust, Space)) (n : ℕ) (δ : ℝ) : Set Movie :=
  {p | ∀ z : Dust × Dust × unitInterval, z.1 n ≠ z.2.1 n →
    δ ≤ (z.2.2 : ℝ) → slide a p z.1 z.2.2 ≠ slide a p z.2.1 z.2.2}

lemma open_good (a : C(Dust, Space)) (n : ℕ) (δ : ℝ) : IsOpen (good a n δ) := by
  have h₁ : IsOpen {z : Movie × Dust × Dust × unitInterval | z.2.1 n = z.2.2.1 n} := by
    exact (isOpen_discrete {v : Bool × Bool | v.1 = v.2}).preimage
      (show Continuous (fun z : Movie × Dust × Dust × unitInterval => (z.2.1 n, z.2.2.1 n)) by fun_prop)
  have h₂ : IsOpen {z : Movie × Dust × Dust × unitInterval | (z.2.2.2 : ℝ) < δ} :=
    isOpen_lt (by fun_prop) continuous_const
  have h₃ : IsOpen {z : Movie × Dust × Dust × unitInterval | slide a z.1 z.2.1 z.2.2.2 ≠ slide a z.1 z.2.2.1 z.2.2.2} :=
    isOpen_ne_fun (by unfold slide; fun_prop) (by unfold slide; fun_prop)
  unfold good
  apply open_forall
  convert h₁.union (h₂.union h₃) using 1
  ext z
  simp only [mem_ofPred_eq, mem_union, imp_iff_not_or, not_not, not_le]

set_option maxHeartbeats 900000 in
/-- Interpolate during a short initial interval so that the approximation
changes neither the starting value of the parameter nor that of the motion. -/
lemma dense_good (a : C(Dust, Space)) (n : ℕ) (δ : ℝ) (hd : 0 < δ) :
    Dense (good a n δ) := by
  refine (Metric.dense_iff (s := good a n δ)).mpr ?_
  intro p ε he
  let h : Movie := ContinuousMap.curry
    ⟨fun z : Dust × unitInterval => slide a p z.1 z.2, by unfold slide; fun_prop⟩
  obtain ⟨q, hq, sep⟩ := separate_bit h n ε he
  let w := fun t : unitInterval => min (1 : ℝ) ((t : ℝ) / δ)
  have hw : Continuous w := by unfold w; fun_prop
  let F : Movie := ContinuousMap.curry ⟨fun z : Dust × unitInterval =>
    p z.1 z.2 + w z.2 • (q z.1 z.2 - h z.1 z.2), by fun_prop⟩
  have h0 (x : Dust) : F x 0 = p x 0 := by
    change p x 0 + w 0 • (q x 0 - h x 0) = p x 0
    simp [w]
  have hit (x : Dust) (t : unitInterval) (ht : δ ≤ (t : ℝ)) :
      slide a F x t = q x t := by
    have h1 : w t = 1 := min_eq_left ((one_le_div hd).mpr ht)
    unfold slide
    rw [h0]
    change p x t + w t • (q x t - (p x t - p x 0 + a x)) - p x 0 + a x = q x t
    rw [h1, one_smul]
    abel
  refine ⟨F, (ContinuousMap.dist_lt_iff he).mpr ?_, ?_⟩
  · intro x
    apply (ContinuousMap.dist_lt_iff he).mpr
    intro t
    have ht := (ContinuousMap.dist_lt_iff he).mp ((ContinuousMap.dist_lt_iff he).mp hq x) t
    have hw0 : 0 ≤ w t := le_min zero_le_one (div_nonneg t.2.1 hd.le)
    change dist (p x t + w t • (q x t - h x t)) (p x t) < ε
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw0,
      ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg (min_le_left _ _)).trans_lt ht
  · rintro ⟨x, y, t⟩ hxy ht
    change slide a F x t ≠ slide a F y t
    rw [hit x t ht, hit y t ht]
    exact sep x y hxy t

lemma baire_complete (Y : Type) [MetricSpace Y] [CompleteSpace Y] : BaireSpace Y := by
  infer_instance

lemma generic (a : C(Dust, Space)) (ha : Function.Injective a)
    (p : Movie) (ε : ℝ) (he : 0 < ε) :
    ∃ q : Movie, dist p q < ε ∧ ∀ t, Function.Injective (fun x => slide a q x t) := by
  let V : ℕ × ℕ → Set Movie := fun j => good a j.1 (1 / ((j.2 : ℝ) + 1))
  have : BaireSpace Movie := baire_complete Movie
  have hD : Dense (⋂ j, V j) := dense_iInter_of_isOpen
    (fun j => open_good _ _ _) (fun j => dense_good _ _ _ (by positivity))
  obtain ⟨q, hq, hdist⟩ := hD.exists_dist_lt p he
  refine ⟨q, hdist, ?_⟩
  intro t x y heq
  by_cases ht : t = 0
  · apply ha
    simpa [ht, slide] using heq
  have ht' : 0 < (t : ℝ) := t.2.1.lt_of_ne (fun h => ht (Subtype.ext h.symm))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ht'
  funext n
  by_contra hne
  exact (mem_iInter.mp hq (n, m)) (x, y, t) hne hm.le heq

lemma rough_motion (a : C(Dust, Space)) (T : Set Space) (hp : IsPathConnected T)
    (ha : Set.range a ⊆ T) (c : Space) (hc : c ∈ T) (ε : ℝ) (he : 0 < ε) :
    ∃ p : Movie, ∀ x, dist (a x) (p x 0) < ε ∧ (∀ t, p x t ∈ T) ∧ p x 1 = c := by
  let P := fun (x : Dust) (f : Track) =>
    dist (a x) (f 0) < ε ∧ (∀ t, f t ∈ T) ∧ f 1 = c
  have ho : ∀ f, IsOpen {x | P x f} := by
    intro f
    have h₁ : IsOpen {x : Dust | dist (a x) (f 0) < ε} :=
      isOpen_lt (by fun_prop) continuous_const
    have h₂ : IsOpen { _x : Dust | (∀ t, f t ∈ T) ∧ f 1 = c} := by
      apply isOpen_const
    exact h₁.inter h₂
  have hex : ∀ x, ∃ f, P x f := by
    intro x
    obtain ⟨f, hf⟩ := hp.joinedIn _ (ha ⟨x, rfl⟩) _ hc
    refine ⟨f.toContinuousMap, ?_, hf, f.target⟩
    change dist (a x) (f 0) < ε
    rwa [f.source, dist_self]
  obtain ⟨p, _, h⟩ := choose_finite P ho hex
  exact ⟨p, h⟩

set_option maxHeartbeats 900000 in
lemma within_round {x c : Space} {δ : ℝ} (_hd : 0 < δ) (h : dist x c < δ / 4) :
    x ∈ round c (δ / 2) := by
  simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at h
  have sq (z : ℝ) (hz : -(δ / 4) < z ∧ z < δ / 4) : z^2 ≤ (δ / 4)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hz.2.le) (show 0 ≤ δ / 4 + z by linarith)]
  exact show _ + _ + _ ≤ (δ / 2)^2 from by
    nlinarith [sq _ h.1, sq _ h.2.1, sq _ h.2.2]

set_option maxHeartbeats 900000 in
lemma round_bound {x c : Space} {δ : ℝ} (hd : 0 < δ) (h : x ∈ round c (δ / 2)) :
    dist x c < δ := by
  change (x.1 - c.1)^2 + (x.2.1 - c.2.1)^2 + (x.2.2 - c.2.2)^2 ≤ (δ / 2)^2 at h
  have bnd (z : ℝ) (hz : z^2 ≤ (δ / 2)^2) : |z| < δ := by
    nlinarith [sq_abs z]
  simp only [Prod.dist_eq, max_lt_iff, Real.dist_eq]
  have h₁ := sq_nonneg (x.1 - c.1)
  have h₂ := sq_nonneg (x.2.1 - c.2.1)
  have h₃ := sq_nonneg (x.2.2 - c.2.2)
  exact ⟨bnd _ (by linarith), bnd _ (by linarith), bnd _ (by linarith)⟩

set_option maxHeartbeats 900000 in
lemma proximity (a : C(Dust, Space)) (p q : Movie) (ε : ℝ) (he : 0 < ε)
    (hq : dist p q < ε) (x : Dust) (hx : dist (a x) (p x 0) < ε) (t : unitInterval) :
    dist (slide a q x t) (p x t) < 4 * ε := by
  have h (u : unitInterval) : dist (p x u) (q x u) < ε :=
    (ContinuousMap.dist_lt_iff he).mp ((ContinuousMap.dist_lt_iff he).mp hq x) u
  have h0 : dist (a x) (q x 0) < 2 * ε := by
    linarith [dist_triangle (a x) (p x 0) (q x 0), h 0]
  have hs : dist (slide a q x t) (q x t) = dist (a x) (q x 0) := by
    rw [show slide a q x t = q x t + (a x - q x 0) by unfold slide; abel,
      dist_eq_norm, add_sub_cancel_left, dist_eq_norm]
  have ht := h t
  rw [dist_comm] at ht
  linarith [dist_triangle (slide a q x t) (q x t) (p x t)]

set_option maxHeartbeats 900000 in
theorem final_result :
    ∀ (a b : C(Dust, Space)) (T : Set Space),
      Function.Injective a → Function.Injective b →
      IsCompact T → IsPathConnected T → Set.range a ⊆ T → Disjoint T (Set.range b) →
      ∃ (H : Dust × unitInterval → Space) (c : Space) (r : ℝ),
        Continuous H ∧ (∀ x, H (x, 0) = a x) ∧
        (∀ t, Function.Injective (fun x => H (x, t))) ∧
        (∀ x t, H (x, t) ∉ Set.range b) ∧
        0 < r ∧ Disjoint (round c r) (Set.range b) ∧
        ∀ x, H (x, 1) ∈ round c r := by
  intro a b T ha _ hc hp haT hab
  obtain ⟨c, hcT⟩ := hp.nonempty
  obtain ⟨z, hz, hmin⟩ := (hc.prod (isCompact_range b.continuous)).exists_isMinOn
    (hp.nonempty.prod (Set.range_nonempty b))
    (show Continuous (fun z : Space × Space => dist z.1 z.2) by fun_prop).continuousOn
  let δ := dist z.1 z.2
  have hd : 0 < δ := dist_pos.mpr (fun h => Set.disjoint_left.mp hab hz.1 (h.symm ▸ hz.2))
  have hsep (u : Space) (hu : u ∈ T) (v : Space) (hv : v ∈ Set.range b) : δ ≤ dist u v :=
    hmin (show (u, v) ∈ T ×ˢ Set.range b from ⟨hu, hv⟩)
  have he : 0 < δ / 16 := by positivity
  obtain ⟨p, hbase⟩ := rough_motion a T hp haT c hcT _ he
  obtain ⟨q, hq, hi⟩ := generic a ha p _ he
  have hn (x : Dust) (t : unitInterval) : dist (slide a q x t) (p x t) < δ / 4 := by
    linarith [proximity a p q _ he hq x (hbase x).1 t]
  refine ⟨fun z => slide a q z.1 z.2, c, δ / 2, by unfold slide; fun_prop,
    fun x => by simp [slide], hi, ?_, half_pos hd, ?_, ?_⟩
  · intro x t h
    have hlt := hn x t
    rw [dist_comm] at hlt
    linarith [hsep (p x t) ((hbase x).2.1 t) (slide a q x t) h]
  · apply Set.disjoint_left.mpr
    intro v hv hb
    have hlt := round_bound hd hv
    rw [dist_comm] at hlt
    exact hlt.not_ge (hsep c hcT v hb)
  · intro x
    apply within_round hd
    rw [← (hbase x).2.2]
    exact hn x 1

end

end Isotopy

theorem OMA.solution : type_of% @OMA.S_mo_492745.main := by
  exact Isotopy.final_result
