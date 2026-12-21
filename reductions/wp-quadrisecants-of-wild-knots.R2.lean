import OMAStatements.S_wp_quadrisecants_of_wild_knots

/-!
# Local straightening and separated chord configurations

Finitely many quadrisecants can be excluded on a whole closed arc around
each point. On such an arc one gets stability under perturbation at each
fixed parameter scale. The key is to label the outer two points first.
The two remaining chord coordinates then range over a compact interval,
so projection of the closed incidence relation is closed.

The geometric input only needs to examine nearby polygonal embeddings.
It asks for no control as the parameter separation tends to zero.
The other input is the passage from local straightening to tameness.
-/

namespace OMA.R_wp_quadrisecants_of_wild_knots_R2

open OMA.S_wp_quadrisecants_of_wild_knots Set Filter Topology

/-- Local ambient straightening in angular coordinates implies global tameness. -/
def H1 : Prop :=
  ∀ k : Circle → Space, Topology.IsEmbedding k →
    (∀ x : Circle, ∃ (h : Space ≃ₜ Space) (p v : Space) (d : ℝ), 0 < d ∧
      ∀ t : ℝ, |t| < d → ∃ r : ℝ, h (k (x * Circle.exp t)) = r • v + p) →
    IsTame (range k)

/-- Polygonal approximation criterion for straightening an interior point of
an embedded arc. Index zero and index one label the ends of a chord. -/
def H2 : Prop :=
  ∀ (a b : ℝ), a < 0 → 0 < b →
    ∀ f : C(Icc a b, Space), Function.Injective f →
    (∀ ε : ℝ, 0 < ε → Filter.Eventually (fun g : C(Icc a b, Space) =>
      Function.Injective g →
      (∃ (n : ℕ) (u v : Fin n → Space), range g = ⋃ i, segment ℝ (u i) (v i)) →
      ∀ t : Fin 4 → Icc a b, (∀ i j, i ≠ j → ε ≤ dist (t i) (t j)) →
        ∀ s : Fin 4 → Icc (0 : ℝ) 1, ¬ ∀ i,
          g (t i) = (s i : ℝ) • (g (t 1) - g (t 0)) + g (t 0)) (𝓝 f)) →
    ∃ (h : Space ≃ₜ Space) (p v : Space) (d : ℝ), 0 < d ∧
      ∀ t : Icc a b, |(t : ℝ)| < d → ∃ r : ℝ, h (f t) = r • v + p

/-- A finite family of four-point sets misses a full configuration in a
neighborhood of any given point, even if the point belongs to several sets. -/
lemma avoid {F : Set (Finset Space)} (hF : F.Finite) (hc : ∀ Q ∈ F, Q.card = 4)
    (x : Space) : ∃ V ∈ 𝓝 x, ∀ Q ∈ F, ¬ (Q : Set Space) ⊆ V := by
  classical
  have select (Q : F) : ∃ y ∈ Q.val, y ≠ x := by
    by_contra! h
    have hsub : Q.val ⊆ ({x} : Finset Space) := fun y hy => Finset.mem_singleton.mpr (h y hy)
    have hle := Finset.card_le_card hsub
    rw [hc _ Q.property, Finset.card_singleton] at hle
    omega
  choose y hy hn using select
  have : Finite F := hF
  refine ⟨(range y)ᶜ, (finite_range y).isClosed.isOpen_compl.mem_nhds ?_, ?_⟩
  · rintro ⟨Q, h⟩
    exact hn Q h
  · intro Q hQ hsub
    exact hsub (hy ⟨Q, hQ⟩) (mem_range_self _)

/-- The separation condition and chord equations define a closed subset
of the product with the compact parameter and coefficient cubes. -/
lemma stable {a b : ℝ} (f : C(Icc a b, Space)) (hf : Function.Injective f)
    (hfree : ∀ Q ∈ quadrisecants (range f), False)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ g in (𝓝 f : Filter C(Icc a b, Space)), ∀ t : Fin 4 → Icc a b, (∀ i j, i ≠ j → ε ≤ dist (t i) (t j)) →
      ∀ s : Fin 4 → Icc (0 : ℝ) 1, ¬ ∀ i,
        g (t i) = (s i : ℝ) • (g (t 1) - g (t 0)) + g (t 0) := by
  classical
  let D := (Fin 4 → Icc a b) × (Fin 4 → Icc (0 : ℝ) 1)
  let Z := C(Icc a b, Space) × D
  let val := fun (i : Fin 4) (z : Z) => z.1 (z.2.1 i)
  have hv (i : Fin 4) : Continuous (val i) :=
    continuous_fst.eval ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  let E : Set Z := (⋂ i : Fin 4, ⋂ j : Fin 4, ⋂ (_ : i ≠ j),
    {z : Z | ε ≤ dist (z.2.1 i) (z.2.1 j)}) ∩
    (⋂ i : Fin 4, {z : Z | val i z = (z.2.2 i : ℝ) • (val 1 z - val 0 z) + val 0 z})
  have closed : IsClosed E := by
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun _ => isClosed_le continuous_const ?_)
      (isClosed_iInter fun i => isClosed_eq (hv i) ?_)
    · exact ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).dist
        ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
    · exact ((continuous_subtype_val.comp ((continuous_apply i).comp
        (continuous_snd.comp continuous_snd))).smul ((hv 1).sub (hv 0))).add (hv 0)
  have outside : f ∉ Prod.fst '' E := by
    rintro ⟨⟨g, t, s⟩, ⟨hsep, hline⟩, rfl⟩
    simp only [mem_iInter, mem_ofPred_eq, val] at hsep hline
    have hi : Function.Injective t := by
      intro i j hij
      by_contra h
      have hle := hsep i j h
      rw [hij, dist_self] at hle
      exact he.not_ge hle
    apply hfree (Finset.univ.image (g ∘ t))
    refine ⟨by rw [Finset.card_image_of_injective _ (hf.comp hi), Finset.card_univ,
      Fintype.card_fin], ?_, ?_⟩
    · intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact mem_range_self (t i)
    · rw [collinear_iff_exists_forall_eq_smul_vadd]
      refine ⟨g (t 0), g (t 1) - g (t 0), ?_⟩
      intro y hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨s i, hline i⟩
  have hclosed : IsClosed (Prod.fst '' E) := isClosedMap_fst_of_compactSpace _ closed
  filter_upwards [hclosed.isOpen_compl.mem_nhds outside] with g hg
  intro t ht s hs
  apply hg
  refine ⟨(g, t, s), ?_, rfl⟩
  simp only [E, mem_inter_iff, mem_iInter]
  exact ⟨ht, hs⟩

theorem main : H1 → H2 → type_of% @OMA.S_wp_quadrisecants_of_wild_knots.main := by
  intro globalize straighten k hk hwild hfin
  apply hwild
  apply globalize k hk
  intro x
  obtain ⟨V, hV, hav⟩ := avoid hfin (fun _ h => h.1) (k x)
  let u : ℝ → Space := fun t => k (x * Circle.exp t)
  have hu : Continuous u := hk.continuous.comp (continuous_const.mul Circle.exp.continuous)
  have hzero : u 0 = k x := by simp [u]
  have hn : u ⁻¹' V ∈ 𝓝 (0 : ℝ) := hu.continuousAt.preimage_mem_nhds (hzero.symm ▸ hV)
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  obtain ⟨d, hd, hd'⟩ := exists_between (lt_min (lt_min (neg_pos.mpr hl) hr) Real.pi_pos)
  have hleft : l < -d := by linarith [(lt_min_iff.mp (lt_min_iff.mp hd').1).1]
  have hright : d < r := (lt_min_iff.mp (lt_min_iff.mp hd').1).2
  have hpi : d < Real.pi := (lt_min_iff.mp hd').2
  let f : C(Icc (-d) d, Space) := ⟨fun t => u t, hu.comp continuous_subtype_val⟩
  have harg (t : Icc (-d) d) : t.val ∈ Ioc (-Real.pi) Real.pi :=
    ⟨lt_of_lt_of_le (neg_lt_neg hpi) t.property.1, t.property.2.trans hpi.le⟩
  have hf : Function.Injective f := by
    intro t s h
    apply Subtype.ext
    apply Circle.exp_injOn_Ioc (by linarith : Real.pi - -Real.pi ≤ 2 * Real.pi)
      (harg t) (harg s)
    exact mul_left_cancel (hk.injective h)
  have free : ∀ Q ∈ quadrisecants (range f), False := by
    rintro Q ⟨hc, hs, hcol⟩
    have hK : (Q : Set Space) ⊆ range k := by
      intro y hy
      obtain ⟨t, rfl⟩ := hs hy
      exact ⟨x * Circle.exp t, rfl⟩
    apply hav Q ⟨hc, hK, hcol⟩
    intro y hy
    obtain ⟨t, rfl⟩ := hs hy
    exact hsub (show t.val ∈ Ioo l r from
      ⟨hleft.trans_le t.property.1, t.property.2.trans_lt hright⟩)
  have st := straighten (-d) d (neg_lt_zero.mpr hd) hd f hf
  obtain ⟨h, p, v, e, he, hline⟩ := st (by
    intro ε hε
    filter_upwards [stable f hf free ε hε] with g h
    exact fun _ _ => h)
  refine ⟨h, p, v, min d e, lt_min hd he, fun t ht => ?_⟩
  obtain ⟨htd, hte⟩ := lt_min_iff.mp ht
  exact hline ⟨t, ⟨(abs_lt.mp htd).1.le, (abs_lt.mp htd).2.le⟩⟩ hte

end OMA.R_wp_quadrisecants_of_wild_knots_R2
