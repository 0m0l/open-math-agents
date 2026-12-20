import OMAStatements.S_mo_410078

/-!
A topological criterion for MO 410078. A meet gives the common initial
part of two branches. The corresponding distance satisfies the four-point
inequality. We derive both parametrization and comparison directly.
Credit: @fallen-blossom
-/

open OMA.S_mo_410078

namespace HeightMetric

variable {X : Type*}

private def Four (d : X → X → ℝ) : Prop :=
  ∀ p q x y, d p q + d x y ≤ d p x + d q y ∨ d p q + d x y ≤ d p y + d q x

private theorem numeric (a b c d e f : ℝ)
    (h₁ : min c f ≤ a) (h₂ : min e d ≤ a)
    (h₃ : min c e ≤ b) (h₄ : min f d ≤ b) :
    c + d ≤ a + b ∨ e + f ≤ a + b := by
  rcases min_le_iff.mp h₁ with hc | hf
  · rcases min_le_iff.mp h₂ with he | hd
    · rcases min_le_iff.mp h₄ with hi | hj
      · exact Or.inr (add_le_add he hi)
      · exact Or.inl (add_le_add hc hj)
    · rcases min_le_iff.mp h₃ with hi | hj
      · exact Or.inl (by linarith)
      · rcases min_le_iff.mp h₄ with hk | hl
        · by_cases h : a ≤ b
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
  · rcases min_le_iff.mp h₂ with he | hd
    · rcases min_le_iff.mp h₃ with hi | hj
      · rcases min_le_iff.mp h₄ with hk | hl
        · exact Or.inr (by linarith)
        · by_cases h : a ≤ b
          · exact Or.inr (by linarith)
          · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · rcases min_le_iff.mp h₃ with hi | hj
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)

section Order

variable [SemilatticeInf X] (h : X → ℝ) (hs : StrictMono h)
  (chain : ∀ a b c : X, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a)

include hs chain in
private theorem fork (p q x : X) :
    min (h (p ⊓ x)) (h (q ⊓ x)) ≤ h (p ⊓ q) := by
  rcases chain (p ⊓ x) (q ⊓ x) x inf_le_right inf_le_right with hp | hq
  · exact min_le_of_left_le (hs.monotone (le_inf inf_le_left (hp.trans inf_le_left)))
  · exact min_le_of_right_le (hs.monotone (le_inf (hq.trans inf_le_left) inf_le_left))

private noncomputable def len (x y : X) : ℝ := h x + h y - 2 * h (x ⊓ y)

include hs chain in
private theorem four : Four (len h) := by
  intro p q x y
  have h₃ := fork h hs chain x y p
  have h₄ := fork h hs chain x y q
  rw [inf_comm x p, inf_comm y p] at h₃
  rw [inf_comm x q, inf_comm y q] at h₄
  unfold len
  rcases numeric _ _ _ _ _ _ (fork h hs chain p q x) (fork h hs chain p q y) h₃ h₄ with w | w
  · left; linarith
  · right; linarith

private noncomputable abbrev metric (mono : StrictMono h)
    (hc : ∀ a b c : X, a ≤ c → b ≤ c → a ≤ b ∨ b ≤ a) : MetricSpace X where
  dist := len h
  dist_self x := by unfold len; rw [inf_idem]; ring
  dist_comm x y := by unfold len; rw [inf_comm, add_comm (h x)]
  dist_triangle x y z := by
    have he := four h mono hc x z y y
    have w := he.elim id id
    unfold len at *
    rw [inf_idem, inf_comm z y] at w
    linarith
  eq_of_dist_eq_zero := by
    intro x y h₀
    change len h x y = 0 at h₀
    unfold len at h₀
    have ha := mono.monotone (inf_le_left : x ⊓ y ≤ x)
    have hb := mono.monotone (inf_le_right : x ⊓ y ≤ y)
    have ax : x ⊓ y = x := (inf_le_left : x ⊓ y ≤ x).eq_or_lt.resolve_right
      (fun hlt => by have := mono hlt; linarith)
    have ay : x ⊓ y = y := (inf_le_right : x ⊓ y ≤ y).eq_or_lt.resolve_right
      (fun hlt => by have := mono hlt; linarith)
    exact ax.symm.trans ay

variable [TopologicalSpace X] [ConnectedSpace X] [ContinuousInf X] (hh : Continuous h)

include hs hh chain in
private theorem firstHalf (x y : X) (r : ℝ) (hr : 0 ≤ r) (ht : r ≤ h x - h (x ⊓ y)) :
    ∃ p, len h x p = r ∧ len h p y = len h x y - r := by
  have ht' : Continuous (fun z => h (x ⊓ z)) := hh.comp (continuous_const.inf continuous_id)
  obtain ⟨z, hz⟩ := intermediate_value_univ y x ht' (show h x - r ∈
    Set.Icc (h (x ⊓ y)) (h (x ⊓ x)) from ⟨by linarith, by rw [inf_idem]; linarith⟩)
  let p := x ⊓ z
  have hp : h p = h x - r := hz
  have hpx : p ≤ x := inf_le_left
  have hmp : x ⊓ y ≤ p := by
    rcases chain (x ⊓ y) p x inf_le_left hpx with w | w
    · exact w
    · exact (w.eq_or_lt.resolve_right (fun hlt => by have := hs hlt; linarith)).symm.le
  have hpy : p ⊓ y = x ⊓ y :=
    le_antisymm (inf_le_inf_right y hpx) (le_inf hmp inf_le_right)
  refine ⟨p, ?_, ?_⟩
  · unfold len; rw [inf_eq_right.mpr hpx]; linarith
  · unfold len; rw [hpy]; linarith

include hs hh chain in
private theorem fill (x y : X) (r : ℝ) (hr : r ∈ Set.Icc 0 (len h x y)) :
    ∃ p, len h x p = r ∧ len h p y = len h x y - r := by
  by_cases ht : r ≤ h x - h (x ⊓ y)
  · exact firstHalf h hs chain hh x y r hr.1 ht
  have he : len h x y = len h y x := by unfold len; rw [inf_comm, add_comm (h x)]
  have ht' : len h x y - r ≤ h y - h (y ⊓ x) := by
    unfold len; rw [inf_comm y]; linarith
  obtain ⟨p, h₁, h₂⟩ := firstHalf h hs chain hh y x _ (sub_nonneg.mpr hr.2) ht'
  refine ⟨p, ?_, ?_⟩
  · rw [← he] at h₂
    unfold len at *
    rw [inf_comm p x] at h₂
    linarith
  · rw [← h₁]; unfold len; rw [inf_comm p y, add_comm (h p)]

end Order

section Metric
variable [MetricSpace X]

private theorem segments (hf : Four (dist : X → X → ℝ))
    (hi : ∀ x y : X, ∀ r ∈ Set.Icc 0 (dist x y), ∃ p, dist x p = r ∧ dist p y = dist x y - r) :
    Segments X := by
  intro x y
  have all (r : ℝ) : ∃ p : X, r ∈ Set.Icc 0 (dist x y) →
      dist x p = r ∧ dist p y = dist x y - r := by
    by_cases h : r ∈ Set.Icc 0 (dist x y)
    · obtain ⟨p, hp⟩ := hi x y r h
      exact ⟨p, fun _ => hp⟩
    · exact ⟨x, fun e => (h e).elim⟩
  choose γ hγ using all
  refine ⟨γ, ?_, ?_, ?_⟩
  · exact (dist_eq_zero.mp (hγ 0 ⟨le_rfl, dist_nonneg⟩).1).symm
  · exact dist_eq_zero.mp ((hγ _ ⟨dist_nonneg, le_rfl⟩).2.trans (sub_self _))
  intro s hs t ht
  obtain ⟨hs₁, hs₂⟩ := hγ s hs
  obtain ⟨ht₁, ht₂⟩ := hγ t ht
  have h₁ := dist_triangle x (γ t) (γ s)
  have h₂ := dist_triangle x (γ s) (γ t)
  rw [dist_comm (γ t)] at h₁
  have h₃ := hf (γ s) (γ t) x y
  rw [dist_comm (γ s) x, dist_comm (γ t) x] at h₃
  rcases le_total t s with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    rcases h₃ with h' | h' <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    rcases h₃ with h' | h' <;> linarith

private theorem compare (hf : Four (dist : X → X → ℝ))
    {Y : Type} [MetricSpace Y] (x y z : X) (u v w : Y)
    (_hu : dist u v = dist x y) (_hv : dist u w = dist x z)
    (hw : dist v w = dist y z) : Thin x y z u v w := by
  intro p q a b hp hq ha hb hc hd
  have h₁ := dist_triangle u a b
  have h₂ := dist_triangle u b a
  rw [dist_comm b a] at h₂
  have h₃ := dist_triangle v a w
  rw [dist_comm v a] at h₃
  have h₄ := dist_triangle a b w
  have e := hf p q x y
  rw [dist_comm p x, dist_comm q x] at e
  rcases e with e | e
  · have f := hf q y x z
    rw [dist_comm q x, dist_comm y x] at f
    rcases f with f | f <;> linarith
  · linarith

private theorem allModels (hf : Four (dist : X → X → ℝ)) : Comparison X := by
  refine ⟨fun _ _ => compare hf, ?_⟩
  intro κ Y inst hY x y z h
  have h₁ := dist_triangle x z y
  rw [dist_comm z y] at h₁
  have h₂ := dist_triangle y x z
  rw [dist_comm y x] at h₂
  obtain ⟨u, v, w, h₁, h₂, h₃⟩ := hY.2 _ _ _ dist_nonneg dist_nonneg dist_nonneg h₁
    (dist_triangle x y z) h₂ h
  exact ⟨u, v, w, h₁, h₂, h₃, compare hf x y z u v w h₁ h₂ h₃⟩
end Metric

private theorem continuous_of_distance {A B : Type*} [TopologicalSpace A] [MetricSpace B]
    (f : A → B) (hd : ∀ y, Continuous (fun x => dist (f x) (f y))) : Continuous f := by
  rw [Metric.continuous_iff']
  intro y ε hε
  exact (hd y).continuousAt.eventually (gt_mem_nhds (by simpa using hε :
    dist (f y) (f y) < ε))

private theorem same (T U : TopologicalSpace X) [@CompactSpace X T]
    [@T2Space X U] (hf : @Continuous X X T U (Equiv.refl X)) : U = T := by
  let h := @Continuous.homeoOfEquivCompactToT2 X X T U _ _ (Equiv.refl X) hf
  apply TopologicalSpace.ext_iff.mpr
  intro s
  have hg : @Continuous X X U T (Equiv.refl X) := @Homeomorph.continuous_invFun X X T U h
  exact ⟨fun hs => @Continuous.isOpen_preimage X X T U _ hf s hs,
    fun hs => @Continuous.isOpen_preimage X X U T _ hg s hs⟩

private theorem finish [m : MetricSpace X] (T : TopologicalSpace X)
    [hC : @CompactSpace X T] (d : X → X → ℝ) (hd : ∀ x y, dist x y = d x y)
    (hc : ∀ y, @Continuous X ℝ T _ (fun x => d x y))
    (hf : Four d) (hi : ∀ x y, ∀ r ∈ Set.Icc 0 (d x y), ∃ p,
      d x p = r ∧ d p y = d x y - r) :
    Solution X T d := by
  let U := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have h : @Continuous X X T U (Equiv.refl X) := by
    apply @continuous_of_distance X X T m (Equiv.refl X)
    intro y
    change @Continuous X ℝ T _ (fun x => dist x y)
    simp_rw [hd]
    exact hc y
  have ht : U = T := same T U h
  have hcompact : @CompactSpace X U := ht.symm ▸ hC
  have hfour : Four (dist : X → X → ℝ) := by rw [show (dist : X → X → ℝ) = d from funext fun x => funext (hd x)]; exact hf
  refine ⟨ht, hd, inferInstance, segments hfour ?_, allModels hfour⟩
  simp_rw [hd]
  exact hi

end HeightMetric

open HeightMetric

theorem OMA.solution : type_of% @OMA.S_mo_410078.main := by
  intro X T hX hconn H hins h hh hs chain
  let m := metric h hs chain
  refine ⟨m, @finish X m T hX (len h) (fun _ _ => rfl) ?_
    (four h hs chain) (fill h hs chain hh)⟩
  intro y
  unfold len
  exact (hh.add continuous_const).sub
    (continuous_const.mul (hh.comp (continuous_id.inf continuous_const)))
