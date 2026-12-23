import OMAStatements.S_mo_316622
import Mathlib

open OMA.S_mo_316622 Polynomial Set Topology

noncomputable section

-- In a countable compact group Baire gives an isolated point.
private theorem finite_compact_group (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Countable G] : Finite G := by
  obtain ⟨x, y, hy⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun g : G => {g}) (fun _ => isClosed_singleton)
    (eq_univ_of_forall fun g => mem_iUnion.mpr ⟨g, rfl⟩)
  have hx : interior ({x} : Set G) = {x} := by
    refine Subset.antisymm interior_subset (singleton_subset_iff.mpr ?_)
    have h : y = x := mem_singleton_iff.mp (interior_subset hy)
    exact h ▸ hy
  have : DiscreteTopology G :=
    (MulAction.IsPretransitive.discreteTopology_iff G x).mpr (by rw [← hx]; exact isOpen_interior)
  exact finite_of_compact_of_discrete

private abbrev K := FractionRing ℂ[X]

-- A rational function has integral degree (degree of numerator minus degree
-- of denominator), so it cannot have degree one half.
private theorem degree_obstruction (n : ℕ) (hn : 0 < n) (y : K)
    (h : y ^ (2 * n) = (algebraMap ℂ[X] K X) ^ n) : False := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective ℂ[X] y
  have hb' : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbin : algebraMap ℂ[X] K b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  rw [div_pow, div_eq_iff (pow_ne_zero _ hbin)] at h
  have he : a ^ (2 * n) = X ^ n * b ^ (2 * n) := by
    apply IsFractionRing.injective ℂ[X] K
    simpa only [map_mul, map_pow] using h
  have hd := congrArg Polynomial.natDegree he
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ hb'),
    natDegree_pow, natDegree_pow, natDegree_pow, natDegree_X] at hd
  have bad : 2 * a.natDegree = 1 + 2 * b.natDegree := by
    apply Nat.eq_of_mul_eq_mul_left hn
    convert! hd using 1 <;> ring
  omega

-- If the Galois group had order n, multiply all conjugates of a
-- (2n)-th root of X. This gives an element of the base field.
private theorem large_galois : ¬ Countable (Field.absoluteGaloisGroup K) := by
  let L := AlgebraicClosure K
  let G := L ≃ₐ[K] L
  intro hc
  have : Countable G := hc
  let _ : Fintype G := @Fintype.ofFinite G (finite_compact_group G)
  let n := Fintype.card G
  have hn : 0 < n := Fintype.card_pos
  let x := algebraMap ℂ[X] K X
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K L x)
    (show 0 < 2 * n by positivity)
  let w := ∏ σ : G, σ z
  have hw : w ∈ Set.range (algebraMap K L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) w).mpr
    intro τ
    unfold w
    rw [map_prod]
    exact Equiv.prod_comp (Equiv.mulLeft (τ : G)) (fun σ : G => σ z)
  obtain ⟨y, hy⟩ := hw
  apply degree_obstruction n hn y
  apply (algebraMap K L).injective
  rw [map_pow, hy, map_pow]
  unfold w
  rw [← Finset.prod_pow]
  have hpow (σ : G) : (σ z) ^ (2 * n) = algebraMap K L x := by
    rw [← map_pow, hz, AlgEquiv.commutes]
  change (∏ σ : G, (σ z) ^ (2 * n)) = (algebraMap K L x) ^ Fintype.card G
  simp only [hpow, Finset.prod_const, Finset.card_univ]

open scoped unitInterval

-- Pull the compact-open topology back to loops in a plane chart.
-- A whole neighborhood of each loop admits straight-line homotopies.
private theorem loops_countable {Y : Type} [TopologicalSpace Y] (p : Y)
    (s : Set ℂ) (hs : IsOpen s) (e : Y → ℂ) (he : Continuous e)
    (hes : ∀ a, e a ∈ s) (r : s → Y) (hr : Continuous r)
    (hre : ∀ a, r ⟨e a, hes a⟩ = a) : Countable (FundamentalGroup Y p) := by
  let φ : Path p p → C(I, ℂ) := fun f => ⟨fun t => e (f t), he.comp f.continuous⟩
  let _ : TopologicalSpace (Path p p) := TopologicalSpace.induced φ inferInstance
  have hφ : IsInducing φ := ⟨rfl⟩
  have : SecondCountableTopology (Path p p) := hφ.secondCountableTopology
  let B (a : Path.Homotopic.Quotient p p) := {f : Path p p | Path.Homotopic.Quotient.mk f = a}
  change Countable (Path.Homotopic.Quotient p p)
  apply Pairwise.countable_of_isOpen_disjoint (s := B)
  · intro a b hab
    exact Set.disjoint_left.mpr fun _ hf hg => hab (Eq.trans (Eq.symm hf) hg)
  · intro a
    apply isOpen_iff_mem_nhds.mpr
    intro f hf
    let H (v : Path p p × I × I) : ℂ :=
      (1 - (v.2.1 : ℝ)) • φ f v.2.2 + (v.2.1 : ℝ) • φ v.1 v.2.2
    have hcont : Continuous H := by
      have ht : Continuous (fun v : Path p p × I × I => (v.2.1 : ℝ)) := by fun_prop
      have hu : Continuous (fun v : Path p p × I × I => v.2.2) := by fun_prop
      exact (((continuous_const (y := (1 : ℝ))).sub ht).smul ((φ f).continuous.comp hu)).add
        (ht.smul ((hφ.continuous.comp continuous_fst).eval hu))
    have eq_self (t u : I) : H (f, t, u) = e (f u) := by
      simp [H, φ, sub_smul]
    have sub : ({f} : Set (Path p p)) ×ˢ (univ : Set (I × I)) ⊆ H ⁻¹' s := by
      rintro ⟨g, t, u⟩ ⟨hg, -⟩
      have eg : g = f := hg
      subst g
      change H (f, t, u) ∈ s
      rw [eq_self]
      exact hes _
    obtain ⟨V, W, hv, -, hfv, hw, hvw⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ (hs.preimage hcont) sub
    refine Filter.mem_of_superset (hv.mem_nhds (hfv (mem_singleton f))) ?_
    intro g hg
    have hmem (v : I × I) : H (g, v) ∈ s := @hvw (g, v) ⟨hg, hw (mem_univ _)⟩
    let F (v : I × I) : Y := r ⟨H (g, v), hmem v⟩
    have hF (v : I × I) (x : Y) (hx : H (g, v) = e x) : F v = x :=
      (congrArg r (Subtype.ext hx : (⟨H (g, v), hmem v⟩ : s) = ⟨e x, hes x⟩)).trans (hre x)
    have hfg : f.Homotopic g := by
      refine ⟨{ toFun := F
                continuous_toFun := hr.comp
                  ((hcont.comp (Continuous.prodMk_right g)).subtype_mk hmem)
                map_zero_left := fun u => hF (0, u) (f u) ?_
                map_one_left := fun u => hF (1, u) (g u) ?_
                prop' := ?_ }⟩
      · simp [H, φ]
      · simp [H, φ]
      · intro t u hu
        apply hF (t, u) (f u)
        rcases hu with hu | hu
        · obtain rfl : u = 0 := hu
          simp [H, φ, sub_smul]
        · obtain rfl : u = 1 := hu
          simp [H, φ, sub_smul]
    exact (Path.Homotopic.Quotient.eq.mpr hfg).symm.trans hf
  · intro a
    exact Path.Homotopic.Quotient.mk_surjective a

private def pt (z : ℂ) : ComplexPoint ℂ[X] := aeval z

private lemma plane_open {U : Set (PrimeSpectrum ℂ[X])} (hu : IsOpen U) :
    IsOpen {z : ℂ | schemePoint (pt z) ∈ U} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨_, ⟨f, rfl⟩, hzf, hfu⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hu (schemePoint (pt z)) hz
  have ho : IsOpen {w : ℂ | aeval w f ≠ (0 : ℂ)} :=
    isOpen_ne_fun f.continuous_aeval continuous_const
  refine Filter.mem_of_superset (ho.mem_nhds ?_) ?_
  · exact (PrimeSpectrum.mem_basicOpen f _).mp hzf
  · intro w hw
    exact hfu ((PrimeSpectrum.mem_basicOpen f _).mpr hw)

private theorem plane_loops {U : Set (PrimeSpectrum ℂ[X])} (hu : IsOpen U)
    (p : OpenPoint U) : Countable (FundamentalGroup (OpenPoint U) p) := by
  let s := {z : ℂ | schemePoint (pt z) ∈ U}
  let e (a : OpenPoint U) := a.val X
  have es (a : OpenPoint U) : pt (e a) = a.val := by
    change aeval (a.val X) = a.val
    rw [aeval_algHom, aeval_X_left, AlgHom.comp_id]
  have hes (a : OpenPoint U) : e a ∈ s := by
    change schemePoint (pt (e a)) ∈ U
    rw [es]
    exact a.property
  let r (z : s) : OpenPoint U := ⟨pt z.val, z.property⟩
  refine loops_countable p s (plane_open hu) e ?_ hes r ?_ (fun a => Subtype.ext (es a))
  · have h : Continuous (fun q : ComplexPoint ℂ[X] => fun f : ℂ[X] => q f) :=
      continuous_induced_dom
    exact ((continuous_apply X).comp h).comp continuous_subtype_val
  · have h : Continuous pt := by
      apply (continuous_induced_rng (f := fun q : ComplexPoint ℂ[X] => fun f : ℂ[X] => q f)).mpr
      exact continuous_pi fun f => f.continuous_aeval
    exact (h.comp continuous_subtype_val).subtype_mk _

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_316622.main) := by
  intro h
  obtain ⟨U, hu, _, p, _, ⟨e⟩, _⟩ := h ℂ[X] univ isOpen_univ Set.univ_nonempty
  have := plane_loops hu p
  exact large_galois e.surjective.countable

end
