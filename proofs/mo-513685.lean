import OMAStatements.S_mo_513685

open OMA.S_mo_513685
open Set Manifold Filter
open scoped Manifold ContDiff Topology

namespace OMA.P_mo_513685

variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (Model n) ∞ M]
  {f : M → ℝ} {g : Metric (n := n) (M := M)}
  {a b c d : Critical (n := n) f}

noncomputable def identity (a : Critical (n := n) f) : Hom (n := n) f g a a :=
  ⟨ContinuousMap.const _ a, le_rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun t => le_antisymm t.2.1 t.2.2,
    fun _ h => False.elim (h a.2)⟩

lemma left_top (x : Hom (n := n) f g a b) [Fact (f b ≤ f a)] : x.val ⊤ = (a : M) :=
  x.2.2.1 _ rfl

lemma right_bot (x : Hom (n := n) f g a b) [Fact (f b ≤ f a)] : x.val ⊥ = (b : M) :=
  x.2.2.2.1 _ rfl

noncomputable def rawComp (x : Hom (n := n) f g a b) (y : Hom (n := n) f g b c) :
    C(Icc (f c) (f a), M) :=
  letI : Fact (f c ≤ f b) := ⟨y.2.1⟩
  letI : Fact (f b ≤ f a) := ⟨x.2.1⟩
  ContinuousMap.concat y.val x.val

lemma lower (x : Hom (n := n) f g a b) (y : Hom (n := n) f g b c)
    (t : Icc (f c) (f a)) (ht : (t : ℝ) ≤ f b) :
    rawComp x y t = y.val ⟨t, t.2.1, ht⟩ := by
  letI : Fact (f c ≤ f b) := ⟨y.2.1⟩
  letI : Fact (f b ≤ f a) := ⟨x.2.1⟩
  exact ContinuousMap.concat_left ((left_top y).trans (right_bot x).symm) ht

lemma upper (x : Hom (n := n) f g a b) (y : Hom (n := n) f g b c)
    (t : Icc (f c) (f a)) (ht : f b ≤ t) :
    rawComp x y t = x.val ⟨t, ht, t.2.2⟩ := by
  letI : Fact (f c ≤ f b) := ⟨y.2.1⟩
  letI : Fact (f b ≤ f a) := ⟨x.2.1⟩
  exact ContinuousMap.concat_right ((left_top y).trans (right_bot x).symm) ht

/-- Away from the joining height the concatenated curve has the germ of one input. -/
lemma regular (x : Hom (n := n) f g a b) (y : Hom (n := n) f g b c)
    (t : Icc (f c) (f a)) (ht : mfderiv (Model n) 𝓘(ℝ, ℝ) f (rawComp x y t) ≠ 0) :
    RegularGerm f g (rawComp x y) t := by
  rcases lt_trichotomy (t : ℝ) (f b) with hlo | heq | hhi
  · have hval := lower x y t hlo.le
    rw [hval] at ht
    obtain ⟨η, v, hv, hh, hs, hg, hd⟩ := y.2.2.2.2.2 ⟨t, t.2.1, hlo.le⟩ ht
    refine ⟨η, v, hv.trans hval.symm, ?_, hs, hg, hd⟩
    filter_upwards [hh, gt_mem_nhds hlo] with s hη hs
    intro hsI
    exact (hη ⟨hsI.1, hs.le⟩).trans (lower x y ⟨s, hsI⟩ hs.le).symm
  · -- At the joining height the curve passes through the critical point b.
    apply (ht ?_).elim
    rw [lower x y t heq.le, y.2.2.1 _ heq]
    exact b.2
  · have hval := upper x y t hhi.le
    rw [hval] at ht
    obtain ⟨η, v, hv, hh, hs, hg, hd⟩ := x.2.2.2.2.2 ⟨t, hhi.le, t.2.2⟩ ht
    refine ⟨η, v, hv.trans hval.symm, ?_, hs, hg, hd⟩
    filter_upwards [hh, lt_mem_nhds hhi] with s hη hs
    intro hsI
    exact (hη ⟨hs.le, hsI.2⟩).trans (upper x y ⟨s, hsI⟩ hs.le).symm

noncomputable def compose (x : Hom (n := n) f g a b) (y : Hom (n := n) f g b c) : Hom (n := n) f g a c :=
  ⟨rawComp x y, by
    refine ⟨y.2.1.trans x.2.1, ?_, ?_, ?_, regular x y⟩
    · intro t ht
      rw [upper x y t (x.2.1.trans ht.ge)]
      exact x.2.2.1 _ ht
    · intro t ht
      rw [lower x y t (ht.le.trans y.2.1)]
      exact y.2.2.2.1 _ ht
    · intro t
      rcases le_total (t : ℝ) (f b) with h | h
      · rw [lower x y t h]
        exact y.2.2.2.2.1 _
      · rw [upper x y t h]
        exact x.2.2.2.2.1 _⟩

lemma continuous_compose (a b c : Critical (n := n) f) :
    Continuous (fun p : Hom (n := n) f g a b × Hom (n := n) f g b c => compose p.1 p.2) := by
  by_cases h : Nonempty (Hom (n := n) f g a b × Hom (n := n) f g b c)
  · obtain ⟨⟨x, y⟩⟩ := h
    letI : Fact (f c ≤ f b) := ⟨y.2.1⟩
    letI : Fact (f b ≤ f a) := ⟨x.2.1⟩
    let inputs (p : Hom (n := n) f g a b × Hom (n := n) f g b c) :
        {q : C(Icc (f c) (f b), M) × C(Icc (f b) (f a), M) // q.1 ⊤ = q.2 ⊥} :=
      ⟨(p.2.val, p.1.val), (left_top p.2).trans (right_bot p.1).symm⟩
    have hinputs : Continuous inputs :=
      (continuous_snd.subtype_val.prodMk continuous_fst.subtype_val).subtype_mk _
    exact (ContinuousMap.concatCM.continuous.comp hinputs).subtype_mk _
  · letI : IsEmpty (Hom (n := n) f g a b × Hom (n := n) f g b c) := not_nonempty_iff.mp h
    exact continuous_of_discreteTopology

lemma unit_left (x : Hom (n := n) f g a b) : compose (identity a) x = x := by
  apply Subtype.ext
  ext t
  exact lower (identity a) x t t.2.2

lemma unit_right (x : Hom (n := n) f g a b) : compose x (identity b) = x := by
  apply Subtype.ext
  ext t
  exact upper x (identity b) t t.2.1

lemma associative (x : Hom (n := n) f g a b) (y : Hom (n := n) f g b c) (z : Hom (n := n) f g c d) :
    compose (compose x y) z = compose x (compose y z) := by
  apply Subtype.ext
  ext t
  change rawComp (compose x y) z t = rawComp x (compose y z) t
  rcases le_total (t : ℝ) (f c) with hlo | hhi
  · rw [lower (compose x y) z t hlo, lower x (compose y z) t (hlo.trans y.2.1)]
    exact (lower y z ⟨t, t.2.1, hlo.trans y.2.1⟩ hlo).symm
  · rw [upper (compose x y) z t hhi]
    rcases le_total (t : ℝ) (f b) with hlo | hhi'
    · rw [lower x (compose y z) t hlo]
      exact (lower x y ⟨t, hhi, t.2.2⟩ hlo).trans
        (upper y z ⟨t, t.2.1, hlo⟩ hhi).symm
    · rw [upper x (compose y z) t hhi']
      exact upper x y ⟨t, hhi, t.2.2⟩ hhi'

end OMA.P_mo_513685

open OMA.P_mo_513685 in
theorem OMA.solution : type_of% @OMA.S_mo_513685.main := by
  intro n M _ _ _ _ _ _ f g _ _
  exact ⟨{
    id := identity
    comp := compose
    id_apply := fun _ _ => rfl
    comp_upper := upper
    comp_lower := lower
    id_comp := unit_left
    comp_id := unit_right
    assoc := associative
    continuous_comp := continuous_compose }⟩
