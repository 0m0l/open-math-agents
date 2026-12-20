import OMAStatements.S_mo_509353

/-!
On the positive branch through parameter 1 any putative real coordinate
must contain a neighborhood of its value by the intermediate value
theorem. The branch through parameter -1 forces a repeated value.

Coordinates on patches descend by the quotient property and give a
continuous bijection to the finite realization. The compactness condition
upgrades it to a homeomorphism. The argument works for any finite complex.

For the functoriality obstruction it suffices to consider vertices.
Rotation invariance would force every point of the circle to be a vertex.
-/

open Set Topology OMA.S_mo_509353
open scoped ContDiff
namespace OMA.P_mo_509353
universe u v
variable {V : Type u} [Fintype V] {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

lemma node_smooth : ContDiff ℝ ∞ node := by unfold node; fun_prop

lemma node_immersion (t : ℝ) : deriv node t ≠ 0 := by
  have h1 : HasDerivAt (fun x : ℝ => x^2 - 1) (2 * t) t := by
    simpa using (((hasDerivAt_id' t).pow 2).sub_const 1)
  have h2 := (hasDerivAt_id' t).mul h1
  have hd := (h1.prodMk h2).deriv
  change deriv node t = _ at hd
  intro h
  rw [h] at hd
  have ha : (0 : ℝ) = 2 * t := congrArg Prod.fst hd
  have hb := congrArg Prod.snd hd
  simp only [Prod.snd_zero] at hb
  nlinarith

lemma node_eq {s t : ℝ} (h : node s = node t) : s = t ∨ s^2 = 1 := by
  have h1 : s^2 - 1 = t^2 - 1 := congrArg Prod.fst h
  have h2 : s * (s^2 - 1) = t * (t^2 - 1) := congrArg Prod.snd h
  rw [← h1] at h2
  by_cases e : s^2 - 1 = 0
  · right; linarith
  · exact Or.inl (mul_right_cancel₀ e h2)

lemma interval_range {f : ℝ → ℝ} {a b x : ℝ} (hx : x ∈ Ioo a b)
    (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) :
    f '' Icc a b ∈ 𝓝 (f x) := by
  have hab := (hx.1.trans hx.2).le
  have h1 := left_mem_Icc.mpr hab
  have h2 := right_mem_Icc.mpr hab
  have h3 := Ioo_subset_Icc_self hx
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hab hc hi with h|h
  · exact Filter.mem_of_superset (Icc_mem_nhds (h h1 h3 hx.1) (h h3 h2 hx.2))
      (intermediate_value_Icc hab hc)
  · exact Filter.mem_of_superset (Icc_mem_nhds (h h3 h2 hx.2) (h h1 h3 hx.1))
      (intermediate_value_Icc' hab hc)

lemma crossing : ¬ LocalCoordinate node := by
  rintro ⟨U,c,ho,h0,hc,hinj⟩
  let S := node ⁻¹' U
  let g := c ∘ node
  have cn := node_smooth.continuous
  have os : IsOpen S := ho.preimage cn
  have mem (x : ℝ) (h : x ∈ S) : node x ∈ U ∩ range node := ⟨h,mem_range_self x⟩
  have cg : ContinuousOn g S := hc.comp cn.continuousOn (fun x => mem x)
  have s1 : (1:ℝ) ∈ S := by change node 1 ∈ U; simpa [node] using h0
  have s2 : (-1:ℝ) ∈ S := by change node (-1) ∈ U; simpa [node] using h0
  obtain ⟨l,r,⟨hl,hr⟩,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (Filter.inter_mem (os.mem_nhds s1) (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)))
  obtain ⟨a,hla,ha⟩ := exists_between hl
  obtain ⟨b,hb,hbr⟩ := exists_between hr
  have all : Icc a b ⊆ S ∩ Ioi 0 :=
    fun _ hx => hsub ⟨hla.trans_le hx.1, hx.2.trans_lt hbr⟩
  have pos : Icc a b ⊆ S := fun _ hx => (all hx).1
  have gi : InjOn g (Icc a b) := by
    intro s hs t ht he
    have hst := hinj (mem s (pos hs)) (mem t (pos ht)) he
    have heq : s^2 - 1 = t^2 - 1 := congrArg Prod.fst hst
    have hs' : 0 < s := (all hs).2
    have ht' : 0 < t := (all ht).2
    nlinarith
  have hrange := interval_range (show (1:ℝ) ∈ Ioo a b from ⟨ha,hb⟩) (cg.mono pos) gi
  have heq : g (-1) = g 1 := by simp [g,node]
  rw [← heq] at hrange
  have ht : ∀ᶠ t in 𝓝 (-1 : ℝ), t ∈ S ∧ g t ∈ g '' Icc a b :=
    Filter.inter_mem (os.mem_nhds s2) ((cg.continuousAt (os.mem_nhds s2)) hrange)
  obtain ⟨t,ht,hts,y,hy,he⟩ := ht.exists_lt
  have hp : 0 < y := (all hy).2
  rcases node_eq (hinj (mem t hts) (mem y (pos hy)) he.symm) with e|e <;> nlinarith

/-- A general descent lemma. The right inverse of the parametrization
may be discontinuous. Quotient descent supplies continuity of the map
that it defines on fibers. -/
lemma weight_test (θ : X → Y) (hq : IsQuotientMap (rangeFactorization θ))
    (hcompact : IsCompact (range θ)) (K : AbstractSimplicialComplex V) :
    Nonempty (range θ ≃ₜ space K) ↔ Weights θ K := by
  let p := rangeFactorization θ
  have ps : Function.Surjective p := hq.surjective
  constructor
  · rintro ⟨e⟩
    let b : X → V → ℝ := fun x => e (p x)
    have hb : Continuous b := continuous_subtype_val.comp (e.continuous.comp hq.continuous)
    refine ⟨b, continuous_pi_iff.mp hb, ?_, ?_⟩
    · intro x y
      constructor
      · intro h
        exact congrArg Subtype.val (e.injective (Subtype.ext h))
      · intro h
        exact congrArg (fun z => (e z).val) (show p x = p y from Subtype.ext h)
    · ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact (e (p x)).property
      · intro hz
        obtain ⟨x,hx⟩ := ps (e.symm ⟨z,hz⟩)
        exact ⟨x, by simp [b,hx]⟩
  · rintro ⟨b,hc,hb,hr⟩
    let s := Function.surjInv ps
    have hs : ∀ y, p (s y) = y := Function.surjInv_eq ps
    let f : range θ → space K := fun y => ⟨b (s y), hr ▸ mem_range_self (s y)⟩
    have hf (x : X) : (f (p x)).val = b x :=
      (hb _ _).mpr (congrArg Subtype.val (hs (p x)))
    have hcont : Continuous f := by
      apply hq.continuous_iff.mpr
      change Continuous (f ∘ p)
      apply continuous_induced_rng.mpr
      change Continuous (fun x => (f (p x)).val)
      simp_rw [hf]
      exact continuous_pi hc
    have bij : Function.Bijective f := by
      constructor
      · intro y z heq
        have h : p (s y) = p (s z) :=
          Subtype.ext ((hb _ _).mp (congrArg Subtype.val heq))
        rwa [hs,hs] at h
      · rintro ⟨z,hz⟩
        rw [← hr] at hz
        obtain ⟨x,rfl⟩ := hz
        exact ⟨p x, Subtype.ext (hf x)⟩
    have : CompactSpace (range θ) := isCompact_iff_compactSpace.mp hcompact
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f bij) hcont⟩

lemma circle_case : ContDiff ℝ ∞ (fun t : ℝ => (Circle.exp t : ℂ)) ∧
    Function.Surjective Circle.exp ∧
    (∀ (t s : ℝ), Circle.exp (s + t) = Circle.exp s * Circle.exp t) ∧
    ¬ ∃ A : Set Circle, A.Finite ∧ A.Nonempty ∧
      ∀ (s : ℝ) z, z ∈ A → Circle.exp s * z ∈ A := by
  refine ⟨?_, Circle.exp_surjective, ?_, ?_⟩
  · simp_rw [Circle.coe_exp]
    have hc : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
    fun_prop
  · intros
    exact Circle.exp_add _ _
  · rintro ⟨A,hf,⟨z,hz⟩,hr⟩
    have he : A = univ := by
      apply eq_univ_of_forall
      intro w
      obtain ⟨s,hs⟩ := Circle.exp_surjective (w / z)
      have h := hr s z hz
      rwa [hs, div_mul_cancel] at h
    have hp : IsPreconnected (univ : Set Circle) := by
      rw [← Circle.exp_surjective.range_eq]
      exact isPreconnected_range Circle.exp.continuous
    have hnt : (univ : Set Circle).Nontrivial := by
      refine ⟨1, mem_univ _, -1, mem_univ _, ?_⟩
      intro h
      have eq := congrArg (fun x : Circle => (x : ℂ)) h
      norm_num at eq
    exact hp.infinite_of_nontrivial hnt (he ▸ hf)

end OMA.P_mo_509353

open OMA.P_mo_509353

theorem OMA.solution : type_of% @OMA.S_mo_509353.main := by
  exact ⟨⟨node_smooth, node_immersion, by norm_num [node], by norm_num [node], crossing⟩,
    fun _ _ _ _ θ hq hc _ _ _ K _ => weight_test θ hq hc K, circle_case⟩

