import OMAStatements.S_mo_326287

-- Problem: Generic representation of PGL(3)
-- Upstream: formal-conjectures statements/mo-326287.lean:0 (declaration OMA.S_mo_326287.main)
-- Credit: @magician-blue (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA326287

section avg
variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]

/-- `U` is a normal finite index subgroup fixing `v` and killed by `χ`. -/
def Good (σ : Representation ℂ K V) (χ : K →* ℂˣ) (U : Subgroup K) (v : V) : Prop :=
  U.Normal ∧ U.FiniteIndex ∧ (∀ u ∈ U, σ u v = v) ∧ ∀ u ∈ U, χ u = 1

noncomputable def avg (σ : Representation ℂ K V) (χ : K →* ℂˣ) (U : Subgroup K) (v : V) : V :=
  (U.index : ℂ)⁻¹ • ∑ᶠ q : K ⧸ U, ((χ q.out)⁻¹ : ℂˣ).val • σ q.out v

variable {σ : Representation ℂ K V} {χ : K →* ℂˣ} {U U' : Subgroup K} {v w : V}

lemma Good.mono (h : Good σ χ U v) (h' : Good σ χ U' w) : Good σ χ (U ⊓ U') v := by
  obtain ⟨a, b, c, d⟩ := h
  obtain ⟨a', b', _, _⟩ := h'
  exact ⟨inferInstance, inferInstance, fun u hu => c u hu.1, fun u hu => d u hu.1⟩

lemma term_eq (h3 : ∀ u ∈ U, σ u v = v) (h4 : ∀ u ∈ U, χ u = 1) {a b : K}
    (hab : (a : K ⧸ U) = b) :
    ((χ a)⁻¹ : ℂˣ).val • σ a v = ((χ b)⁻¹ : ℂˣ).val • σ b v := by
  have hu : a⁻¹ * b ∈ U := QuotientGroup.eq.1 hab
  obtain ⟨u, hu', rfl⟩ : ∃ u ∈ U, b = a * u := ⟨a⁻¹ * b, hu, by group⟩
  rw [map_mul, map_mul, h4 u hu', Module.End.mul_apply, h3 u hu', mul_one]

lemma avg_eq (h : Good σ χ U v) (r : K ⧸ U → K) (hr : ∀ q, (r q : K ⧸ U) = q) :
    avg σ χ U v = (U.index : ℂ)⁻¹ • ∑ᶠ q : K ⧸ U, ((χ (r q))⁻¹ : ℂˣ).val • σ (r q) v := by
  unfold avg
  congr 1
  refine finsum_congr fun q => term_eq h.2.2.1 h.2.2.2 ?_
  rw [hr, QuotientGroup.out_eq']

lemma avg_translate (h : Good σ χ U v) (k : K) :
    avg σ χ U (σ k v) = (χ k).val • avg σ χ U v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold avg
  rw [smul_comm (χ k).val]
  congr 1
  have : Finite (K ⧸ U) := inferInstance
  rw [smul_finsum]
  rw [← finsum_comp_equiv (Equiv.mulRight (k : K ⧸ U))
    (f := fun q : K ⧸ U => (χ k).val • ((χ q.out)⁻¹ : ℂˣ).val • σ q.out v)]
  refine finsum_congr fun q => ?_
  have e : (((q * (k : K ⧸ U) : K ⧸ U).out : K) : K ⧸ U) = ((q.out * k : K) : K ⧸ U) := by
    rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
  simp only [Equiv.coe_mulRight]
  rw [term_eq h3 h4 e, map_mul, map_mul, Module.End.mul_apply, smul_smul]
  congr 1
  rw [mul_inv]
  push_cast
  field_simp

lemma avg_fix [Finite (K ⧸ U)] (hv : ∀ k, σ k v = (χ k).val • v) : avg σ χ U v = v := by
  unfold avg
  have : ∀ q : K ⧸ U, ((χ q.out)⁻¹ : ℂˣ).val • σ q.out v = v := fun q => by
    rw [hv, smul_smul, Units.inv_mul, one_smul]
  simp only [this]
  have := Fintype.ofFinite (K ⧸ U)
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Subgroup.index, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact_mod_cast Subgroup.FiniteIndex.index_ne_zero

lemma avg_mem (h : Good σ χ U v) (k : K) : σ k (avg σ χ U v) = (χ k).val • avg σ χ U v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold avg
  rw [map_smul, smul_comm (χ k).val]
  congr 1
  have : Finite (K ⧸ U) := inferInstance
  rw [smul_finsum, map_finsum _ (Set.toFinite _)]
  rw [← finsum_comp_equiv (Equiv.mulLeft (k : K ⧸ U))
    (f := fun q : K ⧸ U => (χ k).val • ((χ q.out)⁻¹ : ℂˣ).val • σ q.out v)]
  refine finsum_congr fun q => ?_
  have e : (((k : K ⧸ U) * q : K ⧸ U).out : K ⧸ U) = ((k * q.out : K) : K ⧸ U) := by
    rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
  simp only [Equiv.coe_mulLeft]
  rw [term_eq h3 h4 e, map_smul, map_mul, map_mul, Module.End.mul_apply, smul_smul]
  congr 1
  rw [mul_inv]
  push_cast
  field_simp

lemma avg_add [Finite (K ⧸ U)] : avg σ χ U (v + w) = avg σ χ U v + avg σ χ U w := by
  unfold avg
  rw [← smul_add, ← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  simp only [map_add, smul_add]

lemma avg_smul [Finite (K ⧸ U)] (c : ℂ) : avg σ χ U (c • v) = c • avg σ χ U v := by
  unfold avg
  rw [smul_comm c]
  congr 1
  rw [smul_finsum]
  exact finsum_congr fun q => by rw [map_smul, smul_comm]

lemma avg_sum [Finite (K ⧸ U)] {ι : Type*} (s : Finset ι) (f : ι → V) :
    avg σ χ U (∑ i ∈ s, f i) = ∑ i ∈ s, avg σ χ U (f i) := by
  let L : V →ₗ[ℂ] V := ⟨⟨avg σ χ U, fun _ _ => avg_add⟩, fun c _ => avg_smul c⟩
  exact map_sum L f s

/-- The average does not depend on the subgroup. -/
lemma avg_indep_le (h : Good σ χ U v) (h' : Good σ χ U' v) : avg σ χ U' v = avg σ χ U v := by
  have f1 : Finite (K ⧸ U') := by have := h'.2.1; infer_instance
  have f2 : Finite (K ⧸ U) := by have := h.2.1; infer_instance
  have e1 : avg σ χ U' (avg σ χ U v) = avg σ χ U v := avg_fix (avg_mem h)
  rw [← e1]
  have := Fintype.ofFinite (K ⧸ U)
  have e2 : avg σ χ U' (avg σ χ U v) = avg σ χ U' ((U.index : ℂ)⁻¹ •
    ∑ᶠ q : K ⧸ U, ((χ q.out)⁻¹ : ℂˣ).val • σ q.out v) := rfl
  rw [e2, avg_smul, finsum_eq_sum_of_fintype, avg_sum]
  simp only [avg_smul, avg_translate h', smul_smul, Units.inv_mul, one_smul]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Subgroup.index, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀, one_smul]
  have := h.2.1
  exact_mod_cast Subgroup.FiniteIndex.index_ne_zero

/-- The projector onto the `χ`-eigenvectors of `K`. -/
theorem exists_proj (hg : ∀ v, ∃ U, Good σ χ U v) :
    ∃ E : V →ₗ[ℂ] V, ∀ v U, Good σ χ U v → E v = avg σ χ U v := by
  choose T hT using hg
  have key : ∀ v U, Good σ χ U v → avg σ χ (T v) v = avg σ χ U v :=
    fun v U h => avg_indep_le h (hT v)
  refine ⟨⟨⟨fun v => avg σ χ (T v) v, fun v w => ?_⟩, fun c v => ?_⟩, key⟩
  · have g1 : Good σ χ (T v ⊓ T w) v := (hT v).mono (hT w)
    have g2 : Good σ χ (T v ⊓ T w) w := by rw [inf_comm]; exact (hT w).mono (hT v)
    have g3 : Good σ χ (T v ⊓ T w) (v + w) :=
      ⟨g1.1, g1.2.1, fun u hu => by rw [map_add, g1.2.2.1 u hu, g2.2.2.1 u hu], g1.2.2.2⟩
    have : Finite (K ⧸ (T v ⊓ T w)) := by have := g1.2.1; infer_instance
    change avg σ χ (T (v + w)) (v + w) = avg σ χ (T v) v + avg σ χ (T w) w
    rw [key _ _ g3, key _ _ g1, key _ _ g2, avg_add]
  · have g1 := hT v
    have g3 : Good σ χ (T v) (c • v) :=
      ⟨g1.1, g1.2.1, fun u hu => by rw [map_smul, g1.2.2.1 u hu], g1.2.2.2⟩
    have : Finite (K ⧸ T v) := by have := g1.2.1; infer_instance
    change avg σ χ (T (c • v)) (c • v) = c • avg σ χ (T v) v
    rw [key _ _ g3, avg_smul]

end avg
end OMA326287

namespace OMA326287

/-- Schur for commuting compressions: `E` a projector on an irreducible `V` of countable dimension such
that the operators `E ρ(g) E` commute. Then the range of `E` is at most a line. -/
theorem line_of_commute {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V)
    (hirr : ∀ W : Submodule ℂ V, (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (S : Set V) (hS : S.Countable) (hspan : Submodule.span ℂ S = ⊤)
    (E : V →ₗ[ℂ] V) (hE : ∀ v, E (E v) = E v)
    (hcomm : ∀ g g' v, E (ρ g (E (ρ g' (E v)))) = E (ρ g' (E (ρ g (E v)))))
    (x y : V) (hx : E x = x) (hy : E y = y) (hx0 : x ≠ 0) : ∃ c : ℂ, y = c • x := by
  classical
  -- every vector is in the span of the orbit of a nonzero vector
  have orbit : ∀ w : V, w ≠ 0 → Submodule.span ℂ (Set.range fun g => ρ g w) = ⊤ := by
    intro w hw
    refine (hirr _ fun g u hu => ?_).resolve_left fun h => hw ?_
    · induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨k, rfl⟩ := hu
        exact Submodule.subset_span ⟨g * k, by simp [map_mul]⟩
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
    · have : w ∈ Submodule.span ℂ (Set.range fun g => ρ g w) :=
        Submodule.subset_span ⟨1, by simp⟩
      rw [h] at this
      simpa using this
  -- each compression is a scalar on the range of `E`
  have scal : ∀ g : G, ∃ c : ℂ, ∀ v, E (ρ g (E v)) = c • E v := by
    intro g
    by_contra hcon
    push_neg at hcon
    -- `T - c` is injective on the range
    let T : V →ₗ[ℂ] V := E ∘ₗ ρ g ∘ₗ E
    have hT : ∀ v, T v = E (ρ g (E v)) := fun v => rfl
    have ET : ∀ v, E (T v) = T v := fun v => hE _
    have TE : ∀ v, T (E v) = T v := fun v => by simp [hT, hE]
    have stab : ∀ (c : ℂ) (u z : V), E u = u → u ≠ 0 → T u = c • u → E z = z → T z = c • z := by
      intro c u z hu hu0 hc hz
      have hz' : z ∈ Submodule.span ℂ (Set.range fun g => ρ g u) := by rw [orbit u hu0]; trivial
      have gen : ∀ t ∈ Submodule.span ℂ (Set.range fun g => ρ g u), T t = c • E t := by
        intro t ht
        induction ht using Submodule.span_induction with
        | mem t ht =>
          obtain ⟨k, rfl⟩ := ht
          change E (ρ g (E (ρ k u))) = c • E (ρ k u)
          conv_lhs => rw [← hu]
          rw [hcomm, ← hT, hc, map_smul, map_smul]
        | zero => simp
        | add a b _ _ ha hb => rw [map_add, ha, hb, map_add, smul_add]
        | smul d a _ ha => rw [map_smul, ha, map_smul, smul_comm]
      rw [gen z hz', hz]
    have noeig : ∀ (c : ℂ) (u : V), E u = u → T u = c • u → u = 0 := by
      intro c u hu hc
      by_contra hu0
      obtain ⟨v, hv⟩ := hcon c
      exact hv (by simpa [hT, hE] using stab c u (E v) hu hu0 hc (hE v))
    -- surjectivity of `T - c` on the range
    have surj : ∀ (c : ℂ) (z : V), E z = z → ∃ u, E u = u ∧ T u - c • u = z := by
      intro c z hz
      have hw : T x - c • x ≠ 0 := fun h => hx0 (noeig c x hx (sub_eq_zero.1 h))
      have hz' : z ∈ Submodule.span ℂ (Set.range fun g => ρ g (T x - c • x)) := by
        rw [orbit _ hw]; trivial
      have gen : ∀ t ∈ Submodule.span ℂ (Set.range fun g => ρ g (T x - c • x)),
          ∃ u, E u = u ∧ T u - c • u = E t := by
        intro t ht
        induction ht using Submodule.span_induction with
        | mem t ht =>
          obtain ⟨k, rfl⟩ := ht
          refine ⟨E (ρ k x), hE _, ?_⟩
          have h1 : E (ρ k (T x)) = T (E (ρ k x)) := by
            rw [TE, hT, hT]
            have := hcomm k g x
            rw [hx] at this
            rw [hx, this]
          simp only [map_sub, map_smul, h1]
        | zero => exact ⟨0, by simp, by simp⟩
        | add a b _ _ ha hb =>
          obtain ⟨u, hu, hu'⟩ := ha
          obtain ⟨w, hw, hw'⟩ := hb
          refine ⟨u + w, by rw [map_add, hu, hw], ?_⟩
          rw [map_add, map_add, ← hu', ← hw', smul_add]; abel
        | smul d a _ ha =>
          obtain ⟨u, hu, hu'⟩ := ha
          refine ⟨d • u, by rw [map_smul, hu], ?_⟩
          rw [map_smul, map_smul, ← hu', smul_sub, smul_comm c d]
      obtain ⟨u, hu, hu'⟩ := gen z hz'
      exact ⟨u, hu, by rw [hu', hz]⟩
    choose R hR hR' using fun c => surj c x hx
    -- the vectors `(T - c)⁻¹ x` are linearly independent
    have Tcomm : ∀ (c d : ℂ) (u : V), T (T u - c • u) - d • (T u - c • u) =
        T (T u - d • u) - c • (T u - d • u) := by
      intro c d u
      simp only [map_sub, map_smul, smul_sub, smul_comm c d]; abel
    -- a product of factors `(T - c)` is injective on the range
    let F : ℂ → Module.End ℂ V := fun c => T - c • 1
    have Fap : ∀ c u, F c u = T u - c • u := fun c u => rfl
    have FE : ∀ c u, E u = u → E (F c u) = F c u := by
      intro c u hu; rw [Fap, map_sub, ET, map_smul, hu]
    have Finj : ∀ c u, E u = u → F c u = 0 → u = 0 := fun c u hu h =>
      noeig c u hu (sub_eq_zero.1 h)
    have polyinj : ∀ p : Polynomial ℂ, p ≠ 0 → ∀ u, E u = u → Polynomial.aeval T p u = 0 → u = 0 := by
      intro p hp
      have hsplit := IsAlgClosed.splits p
      rw [hsplit.eq_prod_roots]
      have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp
      generalize p.leadingCoeff = l at hl
      generalize p.roots = s
      have aux : ∀ s : Multiset ℂ, ∀ u, E u = u →
          (E (Polynomial.aeval T (s.map fun a => Polynomial.X - Polynomial.C a).prod u) =
            Polynomial.aeval T (s.map fun a => Polynomial.X - Polynomial.C a).prod u) ∧
          (Polynomial.aeval T (s.map fun a => Polynomial.X - Polynomial.C a).prod u = 0 → u = 0) := by
        intro s
        induction s using Multiset.induction_on with
        | empty => intro u hu; simp [hu]
        | cons a s ih =>
          intro u hu
          obtain ⟨i1, i2⟩ := ih u hu
          have e : Polynomial.aeval T
              ((a ::ₘ s).map fun a => Polynomial.X - Polynomial.C a).prod u =
              F a (Polynomial.aeval T (s.map fun a => Polynomial.X - Polynomial.C a).prod u) := by
            rw [Multiset.map_cons, Multiset.prod_cons, map_mul, Module.End.mul_apply, Fap]
            simp [Module.algebraMap_end_apply]
          rw [e]
          exact ⟨FE _ _ i1, fun h => i2 (Finj _ _ i1 h)⟩
      intro u hu h
      rw [map_mul, Polynomial.aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply] at h
      exact (aux s u hu).2 ((smul_eq_zero.1 h).resolve_left hl)
    have li : LinearIndependent ℂ R := by
      rw [linearIndependent_iff']
      intro s a hsum c₀ hc₀
      let Q : ℂ → Polynomial ℂ := fun c => ∏ d ∈ s.erase c, (Polynomial.X - Polynomial.C d)
      have hQ : ∀ c ∈ s, Polynomial.aeval T (∏ d ∈ s, (Polynomial.X - Polynomial.C d)) (R c) =
          Polynomial.aeval T (Q c) x := by
        intro c hc
        rw [← Finset.prod_erase_mul s _ hc, map_mul, Module.End.mul_apply]
        congr 1
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.sub_apply,
          Module.algebraMap_end_apply, hR' c]
      have h0 : Polynomial.aeval T (∑ c ∈ s, a c • Q c) x = 0 := by
        rw [map_sum, LinearMap.sum_apply]
        have := congrArg (Polynomial.aeval T (∏ d ∈ s, (Polynomial.X - Polynomial.C d))) hsum
        rw [map_zero, map_sum] at this
        rw [← this]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [map_smul, LinearMap.smul_apply, map_smul, hQ c hc]
      have hp0 : (∑ c ∈ s, a c • Q c) = 0 := by
        by_contra hne
        exact hx0 (polyinj _ hne x hx h0)
      have hev := congrArg (Polynomial.eval c₀) hp0
      rw [Polynomial.eval_finset_sum, Finset.sum_eq_single c₀, Polynomial.eval_zero,
        Polynomial.eval_smul, smul_eq_mul] at hev
      · refine (mul_eq_zero.1 hev).resolve_right ?_
        simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_ne_zero_iff.2 fun d hd => sub_ne_zero.2 (Finset.ne_of_mem_erase hd).symm
      · intro c _ hne
        rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_prod,
          Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne.symm, hc₀⟩) (by simp), mul_zero]
      · exact fun h => absurd hc₀ h
    have h1 : Module.rank ℂ V ≤ Cardinal.aleph0 := by
      have := hS.to_subtype
      calc Module.rank ℂ V = Module.rank ℂ (Submodule.span ℂ S) := by rw [hspan, rank_top]
        _ ≤ Cardinal.mk S := rank_span_le S
        _ ≤ _ := Cardinal.mk_le_aleph0
    have h2 : Cardinal.mk ℂ ≤ Cardinal.aleph0 := li.cardinal_le_rank.trans h1
    exact (Cardinal.aleph0_lt_continuum.trans_eq Cardinal.mk_complex.symm).not_ge h2
  -- conclusion
  have hy' : y ∈ Submodule.span ℂ (Set.range fun g => ρ g x) := by rw [orbit x hx0]; trivial
  have gen : ∀ t ∈ Submodule.span ℂ (Set.range fun g => ρ g x), ∃ c : ℂ, E t = c • x := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨k, rfl⟩ := ht
      obtain ⟨c, hc⟩ := scal k
      exact ⟨c, by simpa [hx] using hc x⟩
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, hc⟩ := ha
      obtain ⟨d, hd⟩ := hb
      exact ⟨c + d, by rw [map_add, hc, hd, add_smul]⟩
    | smul d a _ ha =>
      obtain ⟨c, hc⟩ := ha
      exact ⟨d * c, by rw [map_smul, hc, smul_smul]⟩
  obtain ⟨c, hc⟩ := gen y hy'
  exact ⟨c, by rw [← hc, hy]⟩

end OMA326287

namespace OMA326287

lemma avg_twist {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ K V} {χ : K →* ℂˣ} (φ : K ≃* K) (W : Subgroup K) [W.Normal] (z : V)
    (h : Good σ χ (W.comap φ.symm.toMonoidHom) z) :
    avg σ χ (W.comap φ.symm.toMonoidHom) z = (W.index : ℂ)⁻¹ •
      ∑ᶠ q : K ⧸ W, ((χ (φ q.out⁻¹))⁻¹ : ℂˣ).val • σ (φ q.out⁻¹) z := by
  have hn := h.1
  have he : W.map φ.toMonoidHom = W.comap φ.symm.toMonoidHom := Subgroup.map_equiv_eq_comap_symm φ W
  let c : K ⧸ W ≃* K ⧸ (W.comap φ.symm.toMonoidHom) := QuotientGroup.congr W _ φ he
  let e : K ⧸ W ≃ K ⧸ (W.comap φ.symm.toMonoidHom) := (Equiv.inv _).trans c.toEquiv
  have hc : ∀ k : K, c (k : K ⧸ W) = ((φ k : K) : K ⧸ (W.comap φ.symm.toMonoidHom)) := fun k => rfl
  have hi : (W.comap φ.symm.toMonoidHom).index = W.index := (Nat.card_congr e).symm
  have hr : ∀ q, ((φ ((e.symm q).out)⁻¹ : K) : K ⧸ (W.comap φ.symm.toMonoidHom)) = q := by
    intro q
    obtain ⟨p, rfl⟩ := e.surjective q
    rw [Equiv.symm_apply_apply, ← hc, QuotientGroup.mk_inv, QuotientGroup.out_eq']
    rfl
  rw [avg_eq h (fun q => φ ((e.symm q).out)⁻¹) hr, hi, ← finsum_comp_equiv e]
  simp only [Equiv.symm_apply_apply]

/-- Gelfand's trick: an anti-involution `θ` fixing `(K, χ)` and every double coset that supports an
intertwiner gives multiplicity one for `(K, χ)` in an irreducible `V` of countable dimension. -/
theorem mult_one {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V)
    (hirr : ∀ W : Submodule ℂ V, (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (S : Set V) (hS : S.Countable) (hspan : Submodule.span ℂ S = ⊤)
    (K : Subgroup G) (χ : K →* ℂˣ)
    (hg : ∀ v, ∃ U, Good (MonoidHom.comp ρ K.subtype : Representation ℂ K V) χ U v)
    (θ : G → G) (θm : ∀ a b, θ (a * b) = θ b * θ a) (θθ : ∀ g, θ (θ g) = g)
    (θK : ∀ k ∈ K, θ k ∈ K) (θχ : ∀ k : K, χ ⟨θ k, θK k k.2⟩ = χ k)
    (dich : ∀ g : G, (∃ k k' : K, (k : G) * g = g * k' ∧ χ k ≠ χ k') ∨
      ∃ k k' : K, θ g = k * g * k' ∧ χ k * χ k' = 1)
    (x y : V) (hx : ∀ k : K, ρ k x = (χ k).val • x) (hy : ∀ k : K, ρ k y = (χ k).val • y)
    (hx0 : x ≠ 0) : ∃ c : ℂ, y = c • x := by
  set σ : Representation ℂ K V := (MonoidHom.comp ρ K.subtype : Representation ℂ K V) with hσ
  have σρ : ∀ (k : K) v, σ k v = ρ k v := fun k v => rfl
  obtain ⟨E, hE⟩ := exists_proj hg
  have hmul : ∀ a b v, ρ (a * b) v = ρ a (ρ b v) := fun a b v => by rw [map_mul]; rfl
  have Efix : ∀ v, (∀ k : K, ρ k v = (χ k).val • v) → E v = v := by
    intro v hv
    obtain ⟨U, hU⟩ := hg v
    have := hU.2.1
    rw [hE v U hU, avg_fix hv]
  have Eeig : ∀ v (k : K), ρ k (E v) = (χ k).val • E v := by
    intro v k
    obtain ⟨U, hU⟩ := hg v
    rw [hE v U hU]; exact avg_mem hU k
  have Etr : ∀ v (k : K), E (ρ k v) = (χ k).val • E v := by
    intro v k
    obtain ⟨U, hU⟩ := hg v
    have hU' : Good σ χ U (σ k v) := by
      refine ⟨hU.1, hU.2.1, fun u hu => ?_, hU.2.2.2⟩
      have h1 := hU.2.2.1 (k⁻¹ * u * k) (by simpa using hU.1.conj_mem u hu k⁻¹)
      calc σ u (σ k v) = σ k (σ (k⁻¹ * u * k) v) := by
            rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
            congr 2; group
        _ = _ := by rw [h1]
    rw [← σρ, hE _ U hU', hE v U hU]; exact avg_translate hU k
  have θone : θ 1 = 1 := by
    have h := θm 1 1
    rw [mul_one] at h
    exact (mul_eq_left.1 h.symm)
  have θinv : ∀ g, θ g⁻¹ = (θ g)⁻¹ := fun g => by
    rw [eq_inv_iff_mul_eq_one, ← θm, mul_inv_cancel, θone]
  have van : ∀ (g : G) (k k' : K) v, (k : G) * g = g * k' → χ k ≠ χ k' → E (ρ g (E v)) = 0 := by
    intro g k k' v h hne
    have h1 := Etr (ρ g (E v)) k
    rw [← hmul, h, hmul, Eeig, map_smul, map_smul] at h1
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h1
    exact h1.resolve_left fun h => hne (Units.ext h).symm
  have key : ∀ g v, E (ρ (θ g) (E v)) = E (ρ g (E v)) := by
    intro g v
    rcases dich g with ⟨k, k', h, hne⟩ | ⟨k, k', h, h1⟩
    · rw [van g k k' v h hne]
      refine van (θ g) ⟨θ k', θK _ k'.2⟩ ⟨θ k, θK _ k.2⟩ v ?_ ?_
      · change θ k' * θ g = θ g * θ k
        rw [← θm, ← θm, h]
      · rw [θχ, θχ]; exact hne.symm
    · rw [h, hmul, hmul, Eeig, map_smul, map_smul, map_smul, Etr, smul_smul, ← Units.val_mul, mul_comm (χ k'), h1, Units.val_one, one_smul]
  -- the automorphism `k ↦ θ k⁻¹` of `K`
  let φ : K ≃* K :=
    { toFun := fun k => ⟨θ (k⁻¹ : K), θK _ (k⁻¹).2⟩
      invFun := fun k => ⟨θ (k⁻¹ : K), θK _ (k⁻¹).2⟩
      left_inv := fun k => Subtype.ext (by simp [θinv, θθ])
      right_inv := fun k => Subtype.ext (by simp [θinv, θθ])
      map_mul' := fun a b => Subtype.ext (by simp [θm]) }
  have φinv : ∀ k : K, ((φ k⁻¹ : K) : G) = θ k := fun k => by
    change θ ((k⁻¹)⁻¹ : K) = θ k
    rw [inv_inv]
  have χφ : ∀ k : K, χ (φ k⁻¹) = χ k := fun k => by
    rw [← θχ k]; congr 1; exact Subtype.ext (φinv k)
  have comm : ∀ g g' v, E (ρ g (E (ρ g' (E v)))) = E (ρ g' (E (ρ g (E v)))) := by
    intro g g' v
    obtain ⟨U, hU⟩ := hg (ρ g' (E v))
    obtain ⟨U', hU'⟩ := hg (ρ (θ g) (E v))
    have n1 := hU.1; have f1 := hU.2.1; have n2 := hU'.1; have f2 := hU'.2.1
    have f3 : (U'.comap φ.toMonoidHom).FiniteIndex :=
      ⟨by rw [Subgroup.index_comap_of_surjective _ φ.surjective]; exact f2.index_ne_zero⟩
    let W : Subgroup K := U ⊓ U'.comap φ.toMonoidHom
    have fW0 : W.FiniteIndex := inferInstanceAs (U ⊓ U'.comap φ.toMonoidHom).FiniteIndex
    have f4 : (W.comap φ.symm.toMonoidHom).FiniteIndex :=
      ⟨by rw [Subgroup.index_comap_of_surjective _ φ.symm.surjective]; exact fW0.index_ne_zero⟩
    have hW : Good σ χ W (ρ g' (E v)) :=
      ⟨inferInstance, inferInstance, fun u hu => hU.2.2.1 u hu.1, fun u hu => hU.2.2.2 u hu.1⟩
    have hW' : Good σ χ (W.comap φ.symm.toMonoidHom) (ρ (θ g) (E v)) := by
      have hm : ∀ u ∈ W.comap φ.symm.toMonoidHom, u ∈ U' := by
        intro u hu
        have : φ (φ.symm u) ∈ U' := hu.2
        simpa using this
      exact ⟨inferInstance, inferInstance, fun u hu => hU'.2.2.1 u (hm u hu),
        fun u hu => hU'.2.2.2 u (hm u hu)⟩
    have fW : Finite (K ⧸ W) := by have := hW.2.1; infer_instance
    have := Fintype.ofFinite (K ⧸ W)
    have e1 : E (ρ g (E (ρ g' (E v)))) = E (ρ (θ g') (E (ρ (θ g) (E v)))) := by
      rw [hE _ _ hW, hE _ _ hW', avg_twist φ W _ hW', avg]
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
      simp only [map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [χφ]
      congr 1
      rw [σρ, σρ, φinv]
      have := key (g * (q.out : K) * g') v
      rw [θm, θm] at this
      simp only [map_mul, Module.End.mul_apply] at this
      exact this.symm
    rw [e1]
    have e2 := key g' (ρ (θ g) (E v))
    rw [e2, key g v]
  have hEE : ∀ v, E (E v) = E v := fun v => Efix _ (Eeig v)
  exact line_of_commute ρ hirr S hS hspan E hEE comm x y (Efix x hx) (Efix y hy) hx0

end OMA326287

namespace OMA326287
open Matrix

section alg
variable {F : Type*} [Field F]

/-- The anti-automorphism `X ↦ D Xᵀ D⁻¹` commutes with polynomials. -/
lemma theta_aeval (D Di s : Matrix (Fin 3) (Fin 3) F) (h : D * Di = 1) (h' : Di * D = 1)
    (p : Polynomial F) :
    D * (Polynomial.aeval s p)ᵀ * Di = Polynomial.aeval (D * sᵀ * Di) p := by
  have pow : ∀ n : ℕ, D * (s ^ n)ᵀ * Di = (D * sᵀ * Di) ^ n := by
    intro n
    induction n with
    | zero => simp [h]
    | succ n ih =>
      rw [pow_succ' s, pow_succ, ← ih, transpose_mul]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Di D, h', Matrix.one_mul]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, transpose_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← pow, ← Algebra.smul_def,
      ← Algebra.smul_def, transpose_smul, Matrix.mul_smul, Matrix.smul_mul]

lemma aeval_intertwine (A s R : Matrix (Fin 3) (Fin 3) F) (h : A * R = R * s) (p : Polynomial F) :
    Polynomial.aeval A p * R = R * Polynomial.aeval s p := by
  have pw : ∀ n : ℕ, A ^ n * R = R * s ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, pow_succ,
        Matrix.mul_assoc]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Matrix.add_mul, Matrix.mul_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def,
      ← Algebra.smul_def, Matrix.mul_smul, Matrix.smul_mul, pw]

/-- Double coset identity from normal forms: `y = N s N⁻¹`, `y' = N' s N'⁻¹`, `θ s = R s R⁻¹`. -/
lemma double_coset (D Di s y y' g gi N Ni N' Ni' R Ri : Matrix (Fin 3) (Fin 3) F)
    (hD : D * Di = 1) (hD' : Di * D = 1) (hN : N * Ni = 1)
    (hN'' : Ni' * N' = 1) (hN''' : N' * Ni' = 1) (hR : R * Ri = 1)
    (hy : N * s = y * N) (hy' : N' * s = y' * N') (hg : g * y = y' * g)
    (hs : R * s = D * sᵀ * Di * R)
    (hcyc : ∀ z, z * s = s * z → ∃ p : Polynomial F, z = Polynomial.aeval s p) :
    D * gᵀ * Di = (D * Niᵀ * Di) * R * Ni' * g * N * Ri * (D * N'ᵀ * Di) := by
  have hz : (Ni' * g * N) * s = s * (Ni' * g * N) := by
    have e : Ni' * y' = s * Ni' := by
      calc Ni' * y' = Ni' * y' * (N' * Ni') := by rw [hN''', Matrix.mul_one]
        _ = Ni' * (y' * N') * Ni' := by simp only [Matrix.mul_assoc]
        _ = (Ni' * N') * s * Ni' := by rw [← hy']; simp only [Matrix.mul_assoc]
        _ = s * Ni' := by rw [hN'', Matrix.one_mul]
    calc (Ni' * g * N) * s = Ni' * g * (N * s) := by simp only [Matrix.mul_assoc]
      _ = Ni' * (g * y) * N := by rw [hy]; simp only [Matrix.mul_assoc]
      _ = (Ni' * y') * g * N := by rw [hg]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [e]; simp only [Matrix.mul_assoc]
  obtain ⟨p, hp⟩ := hcyc _ hz
  have h1 : D * (Ni' * g * N)ᵀ * Di * R = R * (Ni' * g * N) := by
    rw [hp, theta_aeval D Di s hD hD']
    exact aeval_intertwine _ _ _ hs.symm p
  have h2 : D * (Ni' * g * N)ᵀ * Di = R * (Ni' * g * N) * Ri := by
    rw [← h1, Matrix.mul_assoc _ R, hR, Matrix.mul_one]
  have h3 : gᵀ = Niᵀ * (Ni' * g * N)ᵀ * N'ᵀ := by
    rw [← transpose_mul, ← transpose_mul]
    congr 1
    calc g = (N' * Ni') * g * (N * Ni) := by rw [hN''', hN, Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  calc D * gᵀ * Di = D * Niᵀ * (Di * D) * (Ni' * g * N)ᵀ * (Di * D) * N'ᵀ * Di := by
        rw [h3, hD']; simp only [Matrix.mul_assoc, Matrix.one_mul]
    _ = (D * Niᵀ * Di) * (D * (Ni' * g * N)ᵀ * Di) * (D * N'ᵀ * Di) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h2]; simp only [Matrix.mul_assoc]

end alg

section val
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (w : F)

/-- `x ∈ P^k`, for a fixed element `w` with `0 < v w < 1`. -/
def I (k : ℤ) (x : F) : Prop := v x ≤ v w ^ k

variable {v w}

lemma I.add {k : ℤ} {x y : F} (hx : I v w k x) (hy : I v w k y) : I v w k (x + y) :=
  (v.map_add x y).trans (max_le hx hy)

lemma I.neg {k : ℤ} {x : F} (hx : I v w k x) : I v w k (-x) := by unfold I; rw [v.map_neg]; exact hx

lemma I.sub {k : ℤ} {x y : F} (hx : I v w k x) (hy : I v w k y) : I v w k (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma I.zero {k : ℤ} : I v w k 0 := by unfold I; rw [v.map_zero]; exact zero_le

lemma I.mul (hw : v w ≠ 0) {k l : ℤ} {x y : F} (hx : I v w k x) (hy : I v w l y) :
    I v w (k + l) (x * y) := by
  unfold I at *
  rw [v.map_mul, zpow_add₀ hw]
  exact mul_le_mul' hx hy

lemma I.mono (hw : v w ≠ 0) (hw1 : v w ≤ 1) {k l : ℤ} {x : F} (hx : I v w k x) (h : l ≤ k) :
    I v w l x := by
  refine le_trans hx ?_
  exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 hw) hw1 h

lemma I.sum {ι : Type*} (s : Finset ι) (f : ι → F) {k : ℤ} (h : ∀ i ∈ s, I v w k (f i)) :
    I v w k (∑ i ∈ s, f i) := v.map_sum_le h

/-- The lattice of matrices with `X i j ∈ P^(e i j)`. -/
def Lat (v : Valuation F Γ) (w : F) (e : Fin 3 → Fin 3 → ℤ) (X : Matrix (Fin 3) (Fin 3) F) : Prop :=
  ∀ i j, I v w (e i j) (X i j)

lemma Lat.mul (hw : v w ≠ 0) (hw1 : v w ≤ 1) {e f h : Fin 3 → Fin 3 → ℤ}
    (hef : ∀ i j k, h i k ≤ e i j + f j k) {X Y : Matrix (Fin 3) (Fin 3) F}
    (hX : Lat v w e X) (hY : Lat v w f Y) : Lat v w h (X * Y) := fun i k => by
  rw [Matrix.mul_apply]
  exact I.sum _ _ fun j _ => ((hX i j).mul hw (hY j k)).mono hw hw1 (hef i j k)

end val
end OMA326287

namespace OMA326287
open Matrix

section caseB
variable {F : Type*} [Field F]

/-- Case B: the normal form, depending only on trace `t`, second coefficient `e`, determinant `d`. -/
def sB (x h t e d : F) : Matrix (Fin 3) (Fin 3) F := !![0, d / (x * h), 0; 0, t, h; x, -e / h, 0]

/-- Case B: the columns `e₁`, `y² e₁ / (x h)`, `y e₁ / x`. -/
def NB (x h : F) (y : Matrix (Fin 3) (Fin 3) F) : Matrix (Fin 3) (Fin 3) F :=
  !![1, (y * y) 0 0 / (x * h), y 0 0 / x;
     0, (y * y) 1 0 / (x * h), y 1 0 / x;
     0, (y * y) 2 0 / (x * h), y 2 0 / x]

def c2 (y : Matrix (Fin 3) (Fin 3) F) : F :=
  y 0 0 * y 1 1 - y 0 1 * y 1 0 + (y 0 0 * y 2 2 - y 0 2 * y 2 0) + (y 1 1 * y 2 2 - y 1 2 * y 2 1)

lemma NB_mul (x h : F) (hx : x ≠ 0) (hh : h ≠ 0) (y : Matrix (Fin 3) (Fin 3) F) :
    NB x h y * sB x h y.trace (c2 y) y.det = y * NB x h y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [NB, sB, c2, Matrix.mul_apply, Fin.sum_univ_three, Matrix.det_fin_three,
      Matrix.trace_fin_three] <;> field_simp <;> ring

lemma sB_cyclic (x h t e d : F) (hx : x ≠ 0) (hh : h ≠ 0) (z : Matrix (Fin 3) (Fin 3) F)
    (hz : z * sB x h t e d = sB x h t e d * z) :
    ∃ p : Polynomial F, z = Polynomial.aeval (sB x h t e d) p := by
  set s := sB x h t e d with hs
  refine ⟨Polynomial.C (z 0 0) + Polynomial.C (z 2 0 / x) * Polynomial.X +
    Polynomial.C (z 1 0 / (x * h)) * Polynomial.X ^ 2, ?_⟩
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
  rw [← sub_eq_zero]
  set q := z - (z 0 0 • (1 : Matrix (Fin 3) (Fin 3) F) + (z 2 0 / x) • s +
    (z 1 0 / (x * h)) • s ^ 2) with hq
  have hc : q * s = s * q := by
    rw [hq, Matrix.sub_mul, Matrix.mul_sub, hz]
    congr 1
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, pow_two, Matrix.mul_assoc]
  have q0 : ∀ i, q i 0 = 0 := by
    intro i
    fin_cases i <;>
      simp [hq, hs, sB, pow_two, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
      field_simp <;> ring
  have q2 : ∀ i, q i 2 = 0 := by
    intro i
    have h1 := congrFun (congrFun hc i) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_three, q0, hs, sB] at h1
    simpa [hx] using h1
  have q1 : ∀ i, q i 1 = 0 := by
    intro i
    have h1 := congrFun (congrFun hc i) 2
    simp only [Matrix.mul_apply, Fin.sum_univ_three, q0, q2, hs, sB] at h1
    simpa [hh] using h1
  ext i j
  fin_cases j
  · exact q0 i
  · exact q1 i
  · exact q2 i

end caseB
end OMA326287

namespace OMA326287
open Matrix

section
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ} {w : F}

lemma I.div (hw : v w ≠ 0) {k l : ℤ} {a b : F} (ha : I v w k a) (hb : v b = v w ^ l) :
    I v w (k - l) (a / b) := by
  unfold I at *
  rw [map_div₀, hb, zpow_sub₀ hw]
  exact div_le_div_of_nonneg_right ha zero_le

lemma I.of_eq {l : ℤ} {b : F} (hb : v b = v w ^ l) : I v w l b := hb.le

/-- `x ∈ c + P^k` with `c ∈ P^l`, `l ≤ k` lies in `P^l`. -/
lemma I.of_sub (hw : v w ≠ 0) (hw1 : v w ≤ 1) {k l : ℤ} {a c : F} (h : I v w k (a - c))
    (hc : I v w l c) (hl : l ≤ k) : I v w l a := by
  have := (h.mono hw hw1 hl).add hc
  rwa [sub_add_cancel] at this

/-- Exponents of the enlarged group in case B and case A. -/
def eB (n : ℤ) : Fin 3 → Fin 3 → ℤ := ![![1, 0, -1], ![1, 1, 0], ![n + 1, n, 1]]
def eA (n : ℤ) : Fin 3 → Fin 3 → ℤ := ![![1, 0, -1], ![1, 1, 0], ![n + 1, n + 1, 1]]

/-- `y ∈ β + L*`, `β = x e₃₁ + h e₂₃`. -/
def DualB (v : Valuation F Γ) (w : F) (n : ℤ) (x h : F) (y : Matrix (Fin 3) (Fin 3) F) : Prop :=
  ∀ i j, I v w (-(eB n j i)) ((y - !![0, 0, 0; 0, 0, h; x, 0, 0]) i j)

/-- Case B: the normalising matrix lies in `1 + L`. -/
lemma NB_lat (hw : v w ≠ 0) (hw1 : v w ≤ 1) {n : ℤ} (hn : 1 ≤ n) {x h : F}
    (hx : v x = v w ^ (0 : ℤ)) (hh : v h = v w ^ (-(n + 1))) {y : Matrix (Fin 3) (Fin 3) F}
    (hy : DualB v w n x h y) : Lat v w (eB n) (NB x h y - 1) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hh0 : h ≠ 0 := by
    rintro rfl; rw [v.map_zero] at hh; exact zpow_ne_zero _ hw hh.symm
  have hxh : v (x * h) = v w ^ (-(n + 1)) := by rw [v.map_mul, hx, hh, zpow_zero, one_mul]
  have y00 : I v w (-1) (y 0 0) := by simpa [eB] using hy 0 0
  have y01 : I v w (-1) (y 0 1) := by simpa [eB] using hy 0 1
  have y02 : I v w (-(n + 1)) (y 0 2) := by simpa [eB] using hy 0 2
  have y10 : I v w 0 (y 1 0) := by simpa [eB] using hy 1 0
  have y11 : I v w (-1) (y 1 1) := by simpa [eB] using hy 1 1
  have y12 : I v w (-n) (y 1 2 - h) := by simpa [eB] using hy 1 2
  have y20 : I v w 1 (y 2 0 - x) := by simpa [eB] using hy 2 0
  have y21 : I v w 0 (y 2 1) := by simpa [eB] using hy 2 1
  have y22 : I v w (-1) (y 2 2) := by simpa [eB] using hy 2 2
  have y20' : I v w 0 (y 2 0) := I.of_sub hw hw1 y20 (I.of_eq hx) (by norm_num)
  have mul : ∀ {k l m : ℤ} {a b : F}, I v w k a → I v w l b → m ≤ k + l → I v w m (a * b) :=
    fun ha hb hm => (ha.mul hw hb).mono hw hw1 hm
  have div : ∀ {k l m : ℤ} {a b : F}, I v w k a → v b = v w ^ l → m ≤ k - l → I v w m (a / b) :=
    fun ha hb hm => (ha.div hw hb).mono hw hw1 hm
  have a01 : I v w 0 ((y * y) 0 0 / (x * h)) := by
    refine div (k := -(n + 1)) ?_ hxh (by omega)
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    exact ((mul y00 y00 (by omega)).add (mul y01 y10 (by omega))).add (mul y02 y20' (by omega))
  have a02 : I v w (-1) (y 0 0 / x) := div y00 hx (by omega)
  have a11 : I v w 1 ((y * y) 1 0 / (x * h) - 1) := by
    have e : (y * y) 1 0 / (x * h) - 1 =
        (y 1 0 * y 0 0 + y 1 1 * y 1 0 + ((y 1 2 - h) * y 2 0 + h * (y 2 0 - x))) / (x * h) := by
      rw [Matrix.mul_apply, Fin.sum_univ_three]; field_simp; ring
    rw [e]
    refine div (k := -n) ?_ hxh (by omega)
    exact ((mul y10 y00 (by omega)).add (mul y11 y10 (by omega))).add
      ((mul y12 y20' (by omega)).add (mul (I.of_eq hh) y20 (by omega)))
  have a12 : I v w 0 (y 1 0 / x) := div y10 hx (by omega)
  have a21 : I v w n ((y * y) 2 0 / (x * h)) := by
    refine div (k := -1) ?_ hxh (by omega)
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    exact ((mul y20' y00 (by omega)).add (mul y21 y10 (by omega))).add (mul y22 y20' (by omega))
  have a22 : I v w 1 (y 2 0 / x - 1) := by
    have e : y 2 0 / x - 1 = (y 2 0 - x) / x := by field_simp
    rw [e]; exact div y20 hx (by omega)
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [NB, eB] using (I.zero : I v w 1 0)
  · simpa [NB, eB] using a01
  · simpa [NB, eB] using a02
  · simpa [NB, eB] using (I.zero : I v w 1 0)
  · simpa [NB, eB] using a11
  · simpa [NB, eB] using a12
  · simpa [NB, eB] using (I.zero : I v w (n + 1) 0)
  · simpa [NB, eB] using a21
  · simpa [NB, eB] using a22

/-! ### The groups `1 + L` -/

/-- Exponents for which `1 + L` is a group. -/
def Adm (e : Fin 3 → Fin 3 → ℤ) : Prop :=
  (∀ i, e i i = 1) ∧ (∀ i j k, i ≠ j → j ≠ k → e i k ≤ e i j + e j k)

lemma Adm.le {e : Fin 3 → Fin 3 → ℤ} (h : Adm e) (i j k : Fin 3) : e i k ≤ e i j + e j k := by
  by_cases h1 : i = j
  · subst h1; rw [h.1]; omega
  · by_cases h2 : j = k
    · subst h2; rw [h.1]; omega
    · exact h.2 i j k h1 h2

lemma eB_adm {n : ℤ} (hn : 1 ≤ n) : Adm (eB n) := by
  refine ⟨fun i => by fin_cases i <;> rfl, fun i j k h1 h2 => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [eB] at h1 h2 ⊢ <;> omega

lemma eA_adm {n : ℤ} (hn : 1 ≤ n) : Adm (eA n) := by
  refine ⟨fun i => by fin_cases i <;> rfl, fun i j k h1 h2 => ?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [eA] at h1 h2 ⊢ <;> omega

end
end OMA326287

namespace OMA326287
open Matrix

section caseA
variable {F : Type*} [Field F]

/-- Case A (for `y` with `y u = 0`, `u₂ = 1`): normal form in the basis `y² e₁/(x h), u, y e₁/x`. -/
def sA (x h t e : F) : Matrix (Fin 3) (Fin 3) F := !![t, 0, h; 0, 0, 0; -e / h, 0, 0]

def NA (x h : F) (u : Fin 3 → F) (y : Matrix (Fin 3) (Fin 3) F) : Matrix (Fin 3) (Fin 3) F :=
  !![(y * y) 0 0 / (x * h), u 0, y 0 0 / x;
     (y * y) 1 0 / (x * h), 1, y 1 0 / x;
     (y * y) 2 0 / (x * h), u 2, y 2 0 / x]

lemma NA_mul (x h : F) (hx : x ≠ 0) (hh : h ≠ 0) (y : Matrix (Fin 3) (Fin 3) F) (u : Fin 3 → F)
    (h0 : y 0 0 * u 0 + y 0 1 + y 0 2 * u 2 = 0) (h1 : y 1 0 * u 0 + y 1 1 + y 1 2 * u 2 = 0)
    (h2 : y 2 0 * u 0 + y 2 1 + y 2 2 * u 2 = 0) :
    NA x h u y * sA x h y.trace (c2 y) = y * NA x h u y := by
  have e0 : y 0 1 = -(y 0 0 * u 0 + y 0 2 * u 2) := by linear_combination h0
  have e1 : y 1 1 = -(y 1 0 * u 0 + y 1 2 * u 2) := by linear_combination h1
  have e2 : y 2 1 = -(y 2 0 * u 0 + y 2 2 * u 2) := by linear_combination h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [NA, sA, c2, Matrix.mul_apply, Fin.sum_univ_three, Matrix.trace_fin_three, e0, e1, e2] <;>
    field_simp <;> ring

/-- The centraliser of the case A normal form consists of polynomials in it (`e ≠ 0`). -/
lemma sA_cyclic (x h t e : F) (hh : h ≠ 0) (he : e ≠ 0) (z : Matrix (Fin 3) (Fin 3) F)
    (hz : z * sA x h t e = sA x h t e * z) :
    ∃ p : Polynomial F, z = Polynomial.aeval (sA x h t e) p := by
  have E := fun i j => congrFun (congrFun hz i) j
  simp only [sA, Matrix.mul_apply, Fin.sum_univ_three] at E
  have z01 : z 0 1 = 0 := by
    have := E 2 1
    simpa [hh, he] using this
  have z21 : z 2 1 = 0 := by
    have := E 0 1
    simpa [hh, he, z01] using this
  have z10 : z 1 0 = 0 := by
    have := E 1 2
    simpa [hh, he] using this
  have z12 : z 1 2 = 0 := by
    have := E 1 0
    simpa [hh, he, z10] using this
  have a1 : z 0 0 * h = t * z 0 2 + h * z 2 2 := by simpa using E 0 2
  have a2 : z 2 0 * h = -e / h * z 0 2 := by simpa using E 2 2
  -- `z = z₁₁ + b s + c s²`
  refine ⟨Polynomial.C (z 1 1) + Polynomial.C (z 0 2 / h - t * ((z 1 1 - z 2 2) / e)) * Polynomial.X +
    Polynomial.C ((z 1 1 - z 2 2) / e) * Polynomial.X ^ 2, ?_⟩
  simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow,
    Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
  have b1 : z 0 0 = (t * z 0 2 + h * z 2 2) / h := by field_simp; linear_combination a1
  have b2 : z 2 0 = -e / h * z 0 2 / h := by field_simp; field_simp at a2; linear_combination a2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sA, pow_two, Matrix.mul_apply, Fin.sum_univ_three, z01, z21, z10, z12, b1, b2] <;>
    field_simp <;> ring

end caseA

section
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ} {w : F}

/-- `y ∈ β + L*`, `β = x e₃₁ + h e₁₃`. -/
def DualA (v : Valuation F Γ) (w : F) (n : ℤ) (x h : F) (y : Matrix (Fin 3) (Fin 3) F) : Prop :=
  ∀ i j, I v w (-(eA n j i)) ((y - !![0, 0, h; 0, 0, 0; x, 0, 0]) i j)

/-- Case A: the normalising matrix lies in `1 + L`. -/
lemma NA_lat (hw : v w ≠ 0) (hw1 : v w ≤ 1) {n : ℤ} (hn : 1 ≤ n) {x h : F}
    (hx : v x = v w ^ (0 : ℤ)) (hh : v h = v w ^ (-(n + 2))) {y : Matrix (Fin 3) (Fin 3) F}
    (hy : DualA v w n x h y) {u : Fin 3 → F} (hu0 : I v w 0 (u 0)) (hu2 : I v w (n + 1) (u 2)) :
    Lat v w (eA n) (NA x h u y - 1) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hh0 : h ≠ 0 := by
    rintro rfl; rw [v.map_zero] at hh; exact zpow_ne_zero _ hw hh.symm
  have hxh : v (x * h) = v w ^ (-(n + 2)) := by rw [v.map_mul, hx, hh, zpow_zero, one_mul]
  have y00 : I v w (-1) (y 0 0) := by simpa [eA] using hy 0 0
  have y01 : I v w (-1) (y 0 1) := by simpa [eA] using hy 0 1
  have y02 : I v w (-(n + 1)) (y 0 2 - h) := by simpa [eA] using hy 0 2
  have y10 : I v w 0 (y 1 0) := by simpa [eA] using hy 1 0
  have y11 : I v w (-1) (y 1 1) := by simpa [eA] using hy 1 1
  have y12 : I v w (-(n + 1)) (y 1 2) := by simpa [eA] using hy 1 2
  have y20 : I v w 1 (y 2 0 - x) := by simpa [eA] using hy 2 0
  have y21 : I v w 0 (y 2 1) := by simpa [eA] using hy 2 1
  have y22 : I v w (-1) (y 2 2) := by simpa [eA] using hy 2 2
  have y20' : I v w 0 (y 2 0) := I.of_sub hw hw1 y20 (I.of_eq hx) (by norm_num)
  have mul : ∀ {k l m : ℤ} {a b : F}, I v w k a → I v w l b → m ≤ k + l → I v w m (a * b) :=
    fun ha hb hm => (ha.mul hw hb).mono hw hw1 hm
  have div : ∀ {k l m : ℤ} {a b : F}, I v w k a → v b = v w ^ l → m ≤ k - l → I v w m (a / b) :=
    fun ha hb hm => (ha.div hw hb).mono hw hw1 hm
  have a00 : I v w 1 ((y * y) 0 0 / (x * h) - 1) := by
    have e : (y * y) 0 0 / (x * h) - 1 =
        (y 0 0 * y 0 0 + y 0 1 * y 1 0 + ((y 0 2 - h) * y 2 0 + h * (y 2 0 - x))) / (x * h) := by
      rw [Matrix.mul_apply, Fin.sum_univ_three]; field_simp; ring
    rw [e]
    refine div (k := -(n + 1)) ?_ hxh (by omega)
    exact ((mul y00 y00 (by omega)).add (mul y01 y10 (by omega))).add
      ((mul y02 y20' (by omega)).add (mul (I.of_eq hh) y20 (by omega)))
  have a10 : I v w 1 ((y * y) 1 0 / (x * h)) := by
    refine div (k := -(n + 1)) ?_ hxh (by omega)
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    exact ((mul y10 y00 (by omega)).add (mul y11 y10 (by omega))).add (mul y12 y20' (by omega))
  have a20 : I v w (n + 1) ((y * y) 2 0 / (x * h)) := by
    refine div (k := -1) ?_ hxh (by omega)
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    exact ((mul y20' y00 (by omega)).add (mul y21 y10 (by omega))).add (mul y22 y20' (by omega))
  have a02 : I v w (-1) (y 0 0 / x) := div y00 hx (by omega)
  have a12 : I v w 0 (y 1 0 / x) := div y10 hx (by omega)
  have a22 : I v w 1 (y 2 0 / x - 1) := by
    have e : y 2 0 / x - 1 = (y 2 0 - x) / x := by field_simp
    rw [e]; exact div y20 hx (by omega)
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [NA, eA] using a00
  · simpa [NA, eA] using hu0
  · simpa [NA, eA] using a02
  · simpa [NA, eA] using a10
  · simpa [NA, eA] using (I.zero : I v w 1 0)
  · simpa [NA, eA] using a12
  · simpa [NA, eA] using a20
  · simpa [NA, eA] using hu2
  · simpa [NA, eA] using a22

end
end OMA326287

namespace OMA326287
open Matrix

section
variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ} {w : F}

lemma Lat.add {e : Fin 3 → Fin 3 → ℤ} {X Y : Matrix (Fin 3) (Fin 3) F} (hX : Lat v w e X)
    (hY : Lat v w e Y) : Lat v w e (X + Y) := fun i j => (hX i j).add (hY i j)

lemma Lat.neg {e : Fin 3 → Fin 3 → ℤ} {X : Matrix (Fin 3) (Fin 3) F} (hX : Lat v w e X) :
    Lat v w e (-X) := fun i j => (hX i j).neg

lemma Lat.smul (hw : v w ≠ 0) {e : Fin 3 → Fin 3 → ℤ} {X : Matrix (Fin 3) (Fin 3) F} {c : F}
    (hc : I v w 0 c) (hX : Lat v w e X) : Lat v w e (c • X) := fun i j => by
  have := hc.mul hw (hX i j)
  rwa [zero_add] at this

lemma lat_mul_self (hw : v w ≠ 0) (hw1 : v w ≤ 1) {e : Fin 3 → Fin 3 → ℤ} (he : Adm e)
    {X Y : Matrix (Fin 3) (Fin 3) F} (hX : Lat v w e X) (hY : Lat v w e Y) : Lat v w e (X * Y) :=
  Lat.mul hw hw1 (fun i j k => he.le i j k) hX hY

/-- A two-sided inverse of an element of `1 + L` lies in `1 + L`. -/
lemma lat_inv (hw : v w ≠ 0) (hw1 : v w < 1) {e : Fin 3 → Fin 3 → ℤ} (he : Adm e)
    {g gi : Matrix (Fin 3) (Fin 3) F} (h : g * gi = 1) (hg : Lat v w e (g - 1)) :
    Lat v w e (gi - 1) := by
  obtain ⟨X, rfl⟩ : ∃ X, g = 1 + X := ⟨g - 1, by abel⟩
  rw [add_sub_cancel_left] at hg
  have hle := hw1.le
  -- characteristic polynomial of `X`
  have CH : X * X * X = X.trace • (X * X) - c2 X • X + X.det • (1 : Matrix (Fin 3) (Fin 3) F) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [c2, Matrix.mul_apply, Fin.sum_univ_three, Matrix.det_fin_three,
        Matrix.trace_fin_three] <;> ring
  have m : ∀ {k l q : ℤ} {a b : F}, I v w k a → I v w l b → q ≤ k + l → I v w q (a * b) :=
    fun ha hb hq => (ha.mul hw hb).mono hw hle hq
  have d : ∀ i, I v w 1 (X i i) := fun i => by have := hg i i; rwa [he.1] at this
  have o : ∀ i j, i ≠ j → I v w 1 (X i j * X j i) := fun i j hij =>
    m (hg i j) (hg j i) (by have := he.2 i j i hij hij.symm; rw [he.1] at this; exact this)
  have dd : ∀ i j, I v w 1 (X i i * X j j) := fun i j => m (d i) (d j) (by norm_num)
  have t1 : I v w 1 X.trace := by
    rw [Matrix.trace_fin_three]; exact ((d 0).add (d 1)).add (d 2)
  have c1 : I v w 1 (c2 X) :=
    (((dd 0 1).sub (o 0 1 (by decide))).add ((dd 0 2).sub (o 0 2 (by decide)))).add
      ((dd 1 2).sub (o 1 2 (by decide)))
  have cyc : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → I v w 1 (X i j * X j k * X k i) := fun i j k a b c =>
    m (m (hg i j) (hg j k) le_rfl) (hg k i) (by
      have h1 := he.2 i j k a b
      have h2 := he.2 i k i c.symm c
      rw [he.1] at h2; omega)
  have d1 : I v w 1 X.det := by
    have e : X.det = X 0 0 * X 1 1 * X 2 2 - X 0 0 * (X 1 2 * X 2 1) - X 0 1 * X 1 0 * X 2 2 +
        X 0 1 * X 1 2 * X 2 0 + X 0 2 * X 2 1 * X 1 0 - X 0 2 * X 2 0 * X 1 1 := by
      rw [Matrix.det_fin_three]; ring
    rw [e]
    exact ((((m (dd 0 1) (d 2) (by norm_num)).sub (m (d 0) (o 1 2 (by decide)) (by norm_num))).sub
      (m (o 0 1 (by decide)) (d 2) (by norm_num))).add
      (cyc 0 1 2 (by decide) (by decide) (by decide))).add
      (cyc 0 2 1 (by decide) (by decide) (by decide)) |>.sub
      (m (o 0 2 (by decide)) (d 1) (by norm_num))
  -- `δ = det (1 + X)` is a unit
  set δ := 1 + X.trace + c2 X + X.det with hδ
  have hδ1 : v δ = 1 := by
    have hs : I v w 1 (X.trace + c2 X + X.det) := (t1.add c1).add d1
    have : v (X.trace + c2 X + X.det) < v 1 := by
      rw [v.map_one]; refine lt_of_le_of_lt hs ?_; rwa [zpow_one]
    have h2 := v.map_add_eq_of_lt_left this
    rw [v.map_one] at h2
    rw [hδ, ← h2]; congr 1; ring
  have hδ0 : δ ≠ 0 := by rintro h0; rw [h0, v.map_zero] at hδ1; exact zero_ne_one hδ1
  -- explicit inverse
  have key : (1 + X) * (X * X - (1 + X.trace) • X + (1 + X.trace + c2 X) •
      (1 : Matrix (Fin 3) (Fin 3) F)) = δ • 1 := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, CH, hδ]
    module
  have hgi : gi = δ⁻¹ • (X * X - (1 + X.trace) • X + (1 + X.trace + c2 X) •
      (1 : Matrix (Fin 3) (Fin 3) F)) := by
    have h' : gi * (1 + X) = 1 := mul_eq_one_comm.1 h
    calc gi = δ⁻¹ • (gi * (δ • (1 : Matrix (Fin 3) (Fin 3) F))) := by
          rw [Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hδ0, one_smul]
      _ = _ := by rw [← key, ← Matrix.mul_assoc, h', Matrix.one_mul]
  have hgd : δ • gi = X * X - (1 + X.trace) • X + (1 + X.trace + c2 X) •
      (1 : Matrix (Fin 3) (Fin 3) F) := by
    rw [hgi, smul_smul, mul_inv_cancel₀ hδ0, one_smul]
  have eqn : gi - 1 =
      δ⁻¹ • (X * X - (1 + X.trace) • X - X.det • (1 : Matrix (Fin 3) (Fin 3) F)) := by
    have h5 : δ • (gi - 1) =
        X * X - (1 + X.trace) • X - X.det • (1 : Matrix (Fin 3) (Fin 3) F) := by
      rw [smul_sub, hgd, hδ]; module
    rw [← h5, smul_smul, inv_mul_cancel₀ hδ0, one_smul]
  rw [eqn]
  have hi : I v w 0 δ⁻¹ := by unfold I; rw [map_inv₀, hδ1]; simp
  have one0 : I v w 0 (1 : F) := by unfold I; simp
  refine Lat.smul hw hi ?_
  have h1 := (lat_mul_self hw hle he hg hg).add
    (Lat.smul hw (one0.add (t1.mono hw hle (by norm_num))) hg).neg
  have h2 : Lat v w e (X.det • (1 : Matrix (Fin 3) (Fin 3) F)) := fun i j => by
    by_cases hij : i = j
    · subst hij; simpa [he.1] using d1
    · simpa [hij] using (I.zero : I v w (e i j) 0)
  have h3 := h1.add h2.neg
  simpa [sub_eq_add_neg] using h3

/-- The group `1 + L`. -/
def grp (hw : v w ≠ 0) (hw1 : v w < 1) (e : Fin 3 → Fin 3 → ℤ) (he : Adm e) :
    Subgroup (GL (Fin 3) F) where
  carrier := {g | Lat v w e ((g : Matrix (Fin 3) (Fin 3) F) - 1)}
  one_mem' := fun i j => by simpa using (I.zero : I v w (e i j) 0)
  mul_mem' := by
    intro a b ha hb
    have e1 : ((a * b : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1 =
        ((a : Matrix (Fin 3) (Fin 3) F) - 1) * ((b : Matrix (Fin 3) (Fin 3) F) - 1) +
        ((a : Matrix (Fin 3) (Fin 3) F) - 1) + ((b : Matrix (Fin 3) (Fin 3) F) - 1) := by
      rw [Units.val_mul]; noncomm_ring
    change Lat v w e _
    rw [e1]
    exact ((lat_mul_self hw hw1.le he ha hb).add ha).add hb
  inv_mem' := by
    intro a ha
    exact lat_inv hw hw1 he (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) ha

end
end OMA326287

namespace OMA326287
open ValuativeRel Matrix

section dual
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {V : Type*} [AddCommGroup V] [Module 𝒪[K] V] [Module K V] [IsScalarTower 𝒪[K] K V]

/-- `M` is the `𝒪`-span of a `K`-basis. -/
def Full (K : Type*) [Field K] [ValuativeRel K] {V : Type*} [AddCommGroup V] [Module 𝒪[K] V]
    [Module K V] (M : Submodule 𝒪[K] V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (b : Module.Basis ι K V),
    M = Submodule.span 𝒪[K] (Set.range b)

-- Source: https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/EtaleOrder/LatticeHomothety.lean#L143
lemma Full.dual {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) {M : Submodule 𝒪[K] V}
    (hM : Full K M) : Full K (B.dualSubmodule M) := by
  obtain ⟨ι, _, _, b, rfl⟩ := hM
  exact ⟨ι, inferInstance, inferInstance, B.dualBasis hB b, B.dualSubmodule_span_of_basis hB b⟩

lemma Full.dual_dual {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate) (hsymm : B.IsSymm)
    {M : Submodule 𝒪[K] V} (hM : Full K M) : B.dualSubmodule (B.dualSubmodule M) = M := by
  obtain ⟨ι, _, _, b, rfl⟩ := hM
  let d := B.dualBasis hB b
  have hdd : B.dualBasis hB d = b := by
    ext i
    apply eq_of_sub_eq_zero (hB.1 _ fun v ↦ ?_)
    rw [← d.sum_repr v, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, LinearMap.BilinForm.sub_left, B.apply_dualBasis_left, hsymm.eq (b i) (d j),
      B.apply_dualBasis_left]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  rw [B.dualSubmodule_span_of_basis hB b, B.dualSubmodule_span_of_basis hB d, hdd]

/-- A finitely generated submodule containing a full lattice is a full lattice. -/
lemma Full.of_le [Module.Finite K V] {M N : Submodule 𝒪[K] V} (hM : Full K M) (h : M ≤ N)
    (hN : N.FG) : Full K N := by
  classical
  obtain ⟨ι, _, _, b, rfl⟩ := hM
  have : Module.Finite 𝒪[K] N := Module.Finite.iff_fg.2 hN
  have : Module.IsTorsionFree 𝒪[K] V := Module.IsTorsionFree.trans_faithfulSMul 𝒪[K] K V
  have : Module.Free 𝒪[K] N := inferInstance
  let c := Module.finBasis 𝒪[K] N
  have hli : LinearIndependent K (fun i => (c i : V)) := by
    have h1 : LinearIndependent 𝒪[K] (fun i => (c i : V)) :=
      c.linearIndependent.map' N.subtype (Submodule.ker_subtype _)
    exact (LinearIndependent.iff_fractionRing 𝒪[K] K).1 h1
  have hs : Submodule.span 𝒪[K] (Set.range fun i => (c i : V)) = N := by
    have := congrArg (Submodule.map N.subtype) c.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at this
    exact this
  have htop : ⊤ ≤ Submodule.span K (Set.range fun i => (c i : V)) := by
    rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : b i ∈ Submodule.span 𝒪[K] (Set.range fun i => (c i : V)) := by
      rw [hs]; exact h (Submodule.subset_span ⟨i, rfl⟩)
    exact Submodule.span_le_restrictScalars 𝒪[K] K _ h1
  refine ⟨_, inferInstance, inferInstance, Module.Basis.mk hli htop, ?_⟩
  rw [Module.Basis.coe_mk, hs]

/-- Dual of an intersection of full lattices. -/
theorem dual_inf [Module.Finite K V] {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    (hsymm : B.IsSymm) {M N : Submodule 𝒪[K] V} (hM : Full K M) (hN : Full K N) :
    B.dualSubmodule (M ⊓ N) = B.dualSubmodule M ⊔ B.dualSubmodule N := by
  have hfg : ∀ {M : Submodule 𝒪[K] V}, Full K M → M.FG := by
    rintro _ ⟨ι, _, _, b, rfl⟩
    exact Submodule.fg_span (Set.finite_range _)
  have hD : Full K (B.dualSubmodule M ⊔ B.dualSubmodule N) :=
    (hM.dual hB).of_le le_sup_left ((hfg (hM.dual hB)).sup (hfg (hN.dual hB)))
  rw [← hD.dual_dual hB hsymm]
  congr 1
  apply le_antisymm
  · intro x hx
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    rw [map_add]
    refine add_mem ?_ ?_
    · rw [hsymm.eq x a]; exact ha x hx.1
    · rw [hsymm.eq x b]; exact hb x hx.2
  · intro x hx
    refine ⟨?_, ?_⟩
    · rw [← hM.dual_dual hB hsymm]
      exact fun y hy => hx y (Submodule.mem_sup_left hy)
    · rw [← hN.dual_dual hB hsymm]
      exact fun y hy => hx y (Submodule.mem_sup_right hy)

end dual
end OMA326287

namespace OMA326287
open ValuativeRel Matrix

section intertwine
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The trace form `(X, Y) ↦ tr (X Y)`. -/
noncomputable def trB (F : Type*) [Field F] : LinearMap.BilinForm F (Matrix (Fin 3) (Fin 3) F) :=
  LinearMap.mk₂ F (fun X Y => (X * Y).trace)
    (fun X X' Y => by rw [Matrix.add_mul, trace_add])
    (fun c X Y => by rw [Matrix.smul_mul, trace_smul])
    (fun X Y Y' => by rw [Matrix.mul_add, trace_add])
    (fun c X Y => by rw [Matrix.mul_smul, trace_smul])

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma trB_apply (X Y : Matrix (Fin 3) (Fin 3) F) : trB F X Y = (X * Y).trace := rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma trB_symm : (trB F).IsSymm := ⟨fun X Y => by simp [trB_apply, Matrix.trace_mul_comm X Y]⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma trB_nondeg : (trB F).Nondegenerate := by
  have h : ∀ X : Matrix (Fin 3) (Fin 3) F, (∀ Y, trB F X Y = 0) → X = 0 := by
    intro X hX
    ext i j
    have := hX (Matrix.single j i 1)
    rw [trB_apply] at this
    simpa [Matrix.trace_mul_single] using this
  exact ⟨h, fun X hX => h X fun Y => (Matrix.trace_mul_comm X Y).trans (hX Y)⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma mem_int {x : F} : x ∈ 𝒪[F] ↔ valuation F x ≤ 1 := Iff.rfl

/-- The scaled matrix units `w^(e i j) E_ij`. -/
noncomputable def scB (w : F) (hw : w ≠ 0) (e : Fin 3 → Fin 3 → ℤ) :
    Module.Basis (Fin 3 × Fin 3) F (Matrix (Fin 3) (Fin 3) F) :=
  (Matrix.stdBasis F (Fin 3) (Fin 3)).unitsSMul fun p => (Units.mk0 w hw) ^ (e p.1 p.2)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma mem_scB (w : F) (hw : w ≠ 0) (e : Fin 3 → Fin 3 → ℤ) (X : Matrix (Fin 3) (Fin 3) F) :
    X ∈ Submodule.span 𝒪[F] (Set.range (scB w hw e)) ↔ Lat (valuation F) w e X := by
  have hs : ∀ p, scB w hw e p = Matrix.single p.1 p.2 (w ^ e p.1 p.2) := by
    intro p
    rw [scB, Module.Basis.unitsSMul_apply, Matrix.stdBasis_eq_single, Units.smul_def]
    simp [Matrix.smul_single]
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem X hX =>
      obtain ⟨p, rfl⟩ := hX
      intro i j
      rw [hs, Matrix.single_apply]
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := h
        unfold I; rw [map_zpow₀]
      · exact I.zero
    | zero => exact fun i j => I.zero
    | add X Y _ _ hX hY => exact fun i j => (hX i j).add (hY i j)
    | smul c X _ hX =>
      intro i j
      change valuation F ((c : F) * X i j) ≤ _
      rw [map_mul]
      exact (mul_le_mul' c.2 (hX i j)).trans_eq (one_mul _)
  · intro h
    have e1 : X = ∑ p : Fin 3 × Fin 3, (X p.1 p.2 / w ^ e p.1 p.2) • scB w hw e p := by
      conv_lhs => rw [Matrix.matrix_eq_sum_single X]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hs, Matrix.smul_single, smul_eq_mul, div_mul_cancel₀ _ (zpow_ne_zero _ hw)]
    rw [e1]
    refine Submodule.sum_mem _ fun p _ => ?_
    have hc : X p.1 p.2 / w ^ e p.1 p.2 ∈ 𝒪[F] := by
      rw [mem_int, map_div₀, map_zpow₀]
      exact div_le_one_of_le₀ (h p.1 p.2) zero_le
    exact Submodule.smul_mem _ (⟨_, hc⟩ : 𝒪[F]) (Submodule.subset_span ⟨p, rfl⟩)

/-- Conjugation by an invertible matrix. -/
noncomputable def cj (g gi : Matrix (Fin 3) (Fin 3) F) (h : g * gi = 1) (h' : gi * g = 1) :
    Matrix (Fin 3) (Fin 3) F ≃ₗ[F] Matrix (Fin 3) (Fin 3) F where
  toFun X := g * X * gi
  invFun X := gi * X * g
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
  left_inv X := by
    simp only [Matrix.mul_assoc, h', Matrix.mul_one]; rw [← Matrix.mul_assoc, h', Matrix.one_mul]
  right_inv X := by
    simp only [Matrix.mul_assoc, h, Matrix.mul_one]; rw [← Matrix.mul_assoc, h, Matrix.one_mul]

/-- Step 4a: if the character `X ↦ ψ (tr (β X))` of `L` is intertwined by `g`, then `g` conjugates an
element of `β + L*` to an element of `β + L*`. -/
theorem intertwine_dual (ψ : AddChar F ℂ) (hψ : ∀ x : F, (∀ c ∈ 𝒪[F], ψ (c * x) = 1) → x ∈ 𝒪[F])
    {w : F} (hw : w ≠ 0) (e : Fin 3 → Fin 3 → ℤ) (g gi b : Matrix (Fin 3) (Fin 3) F)
    (h : g * gi = 1) (h' : gi * g = 1)
    (H : ∀ X, Lat (valuation F) w e X → Lat (valuation F) w e (gi * X * g) →
      ψ ((b * X).trace) = ψ ((b * (gi * X * g)).trace)) :
    ∃ y y' : Matrix (Fin 3) (Fin 3) F, g * y = y' * g ∧
      (∀ X, Lat (valuation F) w e X → ((y - b) * X).trace ∈ 𝒪[F]) ∧
      (∀ X, Lat (valuation F) w e X → ((y' - b) * X).trace ∈ 𝒪[F]) := by
  classical
  set B := scB w hw e
  set M := Submodule.span 𝒪[F] (Set.range B) with hM
  set N := Submodule.span 𝒪[F] (Set.range (B.map (cj g gi h h'))) with hN
  have fM : Full F M := ⟨_, inferInstance, inferInstance, B, rfl⟩
  have fN : Full F N := ⟨_, inferInstance, inferInstance, B.map (cj g gi h h'), rfl⟩
  have hNm : N = M.map ((cj g gi h h').toLinearMap.restrictScalars 𝒪[F]) := by
    rw [hN, hM, Submodule.map_span, ← Set.range_comp]; rfl
  have mM : ∀ X, X ∈ M ↔ Lat (valuation F) w e X := mem_scB w hw e
  have mN : ∀ X, X ∈ N → Lat (valuation F) w e (gi * X * g) := by
    intro X hX
    rw [hNm] at hX
    obtain ⟨Y, hY, rfl⟩ := hX
    rw [← mM]
    have : gi * (g * Y * gi) * g = Y := (cj g gi h h').left_inv Y
    change gi * (g * Y * gi) * g ∈ M
    rw [this]; exact hY
  have tr1 : ∀ X, (b * (gi * X * g)).trace = (g * b * gi * X).trace := by
    intro X
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hD : b - g * b * gi ∈ (trB F).dualSubmodule (M ⊓ N) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro X hX
    have : (trB F) (b - g * b * gi) X ∈ 𝒪[F] := by
      refine hψ _ fun c hc => ?_
      have hcX : (⟨c, hc⟩ : 𝒪[F]) • X ∈ M ⊓ N := Submodule.smul_mem _ _ hX
      have h1 := H _ ((mM _).1 hcX.1) (mN _ hcX.2)
      have e2 : c * (trB F) (b - g * b * gi) X =
          (b * ((⟨c, hc⟩ : 𝒪[F]) • X)).trace - (g * b * gi * ((⟨c, hc⟩ : 𝒪[F]) • X)).trace := by
        have e3 : ((⟨c, hc⟩ : 𝒪[F]) • X) = c • X := rfl
        rw [e3, trB_apply, Matrix.sub_mul, trace_sub, Matrix.mul_smul, Matrix.mul_smul, trace_smul,
          trace_smul, smul_eq_mul, smul_eq_mul, mul_sub]
      rw [e2, AddChar.map_sub_eq_div, h1, tr1]
      refine div_self fun h0 => ?_
      have h3 := ψ.map_add_eq_mul (g * b * gi * ((⟨c, hc⟩ : 𝒪[F]) • X)).trace
        (-(g * b * gi * ((⟨c, hc⟩ : 𝒪[F]) • X)).trace)
      rw [add_neg_cancel, ψ.map_zero_eq_one, h0, zero_mul] at h3
      exact one_ne_zero h3
    exact Submodule.mem_one.2 ⟨⟨_, this⟩, rfl⟩
  rw [dual_inf trB_nondeg trB_symm fM fN] at hD
  obtain ⟨Y1, h1, Y2, h2, h12⟩ := Submodule.mem_sup.1 hD
  have int : ∀ x : F, x ∈ (1 : Submodule 𝒪[F] F) → x ∈ 𝒪[F] := by
    intro x hx
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hx
    exact y.2
  refine ⟨b + gi * Y2 * g, b - Y1, ?_, ?_, ?_⟩
  · have e1 : b - Y1 = g * b * gi + Y2 := by
      calc b - Y1 = (b - g * b * gi) - Y1 + g * b * gi := by abel
        _ = _ := by rw [← h12]; abel
    rw [e1, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_assoc, h', Matrix.mul_one]
    rw [← Matrix.mul_assoc g gi, h, Matrix.one_mul]
  · intro X hX
    rw [add_sub_cancel_left]
    have hX' : g * X * gi ∈ N := by
      rw [hNm]; exact ⟨X, (mM X).2 hX, rfl⟩
    have := int _ (h2 _ hX')
    rw [trB_apply] at this
    have e1 : (gi * Y2 * g * X).trace = (Y2 * (g * X * gi)).trace := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    rwa [e1]
  · intro X hX
    have := int _ (h1 _ ((mM X).2 hX))
    rw [trB_apply] at this
    have e1 : ((b - Y1 - b) * X).trace = -(Y1 * X).trace := by
      rw [show b - Y1 - b = -Y1 by abel, Matrix.neg_mul, trace_neg]
    rw [e1]; exact neg_mem this

end intertwine
end OMA326287

namespace OMA326287
open ValuativeRel Matrix

section char
variable {F : Type*} [Field F] [ValuativeRel F]

/-- `β` pairs `L * L` into `𝒪`, so that `1 + X ↦ ψ (tr (β X))` is a character of `1 + L`. -/
def Pair (w : F) (e : Fin 3 → Fin 3 → ℤ) (b : Matrix (Fin 3) (Fin 3) F) : Prop :=
  ∀ X Y, Lat (valuation F) w e X → Lat (valuation F) w e Y → (b * (X * Y)).trace ∈ 𝒪[F]

/-- `y ∈ β + L*`. -/
def InDual (w : F) (e : Fin 3 → Fin 3 → ℤ) (b y : Matrix (Fin 3) (Fin 3) F) : Prop :=
  ∀ X, Lat (valuation F) w e X → ((y - b) * X).trace ∈ 𝒪[F]

variable {w : F} (hw : valuation F w ≠ 0) (hw1 : valuation F w < 1) {e : Fin 3 → Fin 3 → ℤ}
  (he : Adm e) {b : Matrix (Fin 3) (Fin 3) F} (hb : Pair w e b)

/-- The character `Ψ (1 + X) = ψ (tr (β X))`. -/
noncomputable def chi (ψ : AddChar F ℂ) (h1 : ∀ x ∈ 𝒪[F], ψ x = 1) :
    grp hw hw1 e he →* ℂˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g => ψ (b * (((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1)).trace
      map_one' := by simp
      map_mul' := by
        intro g h
        have e1 : (((g * h : grp hw hw1 e he) : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1 =
            (((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) +
            (((h : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) +
            (((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) *
            (((h : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) := by
          rw [Subgroup.coe_mul, Units.val_mul]; noncomm_ring
        rw [e1, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, ψ.map_add_eq_mul,
          ψ.map_add_eq_mul, h1 _ (hb _ _ g.2 h.2), mul_one] }

lemma chi_apply (ψ : AddChar F ℂ) (h1 : ∀ x ∈ 𝒪[F], ψ x = 1) (g : grp hw hw1 e he) :
    (chi hw hw1 he hb ψ h1 g : ℂ) =
      ψ (b * (((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1)).trace := rfl

include hw hw1 he hb in
/-- `β + L*` is stable under conjugation by `1 + L`. -/
lemma InDual.conj {y N Ni : Matrix (Fin 3) (Fin 3) F} (hy : InDual w e b y) (h : N * Ni = 1)
    (h' : Ni * N = 1) (hN : Lat (valuation F) w e (N - 1)) : InDual w e b (Ni * y * N) := by
  intro X hX
  have hNi := lat_inv hw hw1 he h hN
  obtain ⟨Z, rfl⟩ : ∃ Z, N = 1 + Z := ⟨N - 1, by abel⟩
  obtain ⟨W, rfl⟩ : ∃ W, Ni = 1 + W := ⟨Ni - 1, by abel⟩
  rw [add_sub_cancel_left] at hN hNi
  have ml := fun {A B : Matrix (Fin 3) (Fin 3) F} (hA : Lat (valuation F) w e A)
    (hB : Lat (valuation F) w e B) => lat_mul_self hw hw1.le he hA hB
  have hWZ : W + Z + Z * W = 0 := by
    have : (1 + Z) * (1 + W) = 1 + (W + Z + Z * W) := by noncomm_ring
    rw [this] at h; simpa using h
  -- `N X N⁻¹ - X = Z X + X W + Z X W`
  have hc : Lat (valuation F) w e ((1 + Z) * X * (1 + W)) := by
    have : (1 + Z) * X * (1 + W) = X + Z * X + X * W + Z * (X * W) := by noncomm_ring
    rw [this]; exact ((hX.add (ml hN hX)).add (ml hX hNi)).add (ml hN (ml hX hNi))
  have e1 : (((1 + W) * y * (1 + Z) - b) * X).trace =
      ((y - b) * ((1 + Z) * X * (1 + W))).trace +
      ((b * (Z * X)).trace + (b * (X * W)).trace + (b * (Z * (X * W))).trace) := by
    have t1 : ((1 + W) * y * (1 + Z) * X).trace = (y * ((1 + Z) * X * (1 + W))).trace := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    have t2 : b * ((1 + Z) * X * (1 + W)) = b * X + b * (Z * X) + b * (X * W) + b * (Z * (X * W)) := by
      noncomm_ring
    rw [Matrix.sub_mul, trace_sub, t1, Matrix.sub_mul, trace_sub, t2, trace_add, trace_add,
      trace_add]
    ring
  rw [e1]
  exact add_mem (hy _ hc) (add_mem (add_mem (hb _ _ hN hX) (hb _ _ hX hNi)) (hb _ _ hN (ml hX hNi)))

/-- `InDual` in coordinates. -/
lemma InDual.entry (hw0 : w ≠ 0) {y : Matrix (Fin 3) (Fin 3) F} (hy : InDual w e b y) (i j : Fin 3) :
    I (valuation F) w (-(e j i)) ((y - b) i j) := by
  have h1 : Lat (valuation F) w e (Matrix.single j i (w ^ e j i)) := by
    intro k l
    rw [Matrix.single_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      unfold I; rw [map_zpow₀]
    · exact I.zero
  have h2 : valuation F (((y - b) * Matrix.single j i (w ^ e j i)).trace) ≤ 1 := hy _ h1
  rw [Matrix.trace_mul_single] at h2
  have h3 : valuation F ((y - b) i j) * valuation F w ^ e j i ≤ 1 := by
    simpa [map_mul, map_zpow₀, mul_comm] using h2
  unfold I
  rw [_root_.zpow_neg]
  have hpos : 0 < valuation F w ^ e j i :=
    zero_lt_iff.2 (zpow_ne_zero _ ((map_ne_zero _).2 hw0))
  rwa [← one_div, le_div_iff₀ hpos]

end char
end OMA326287

namespace OMA326287
open ValuativeRel Matrix

lemma lat_det {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ} {w : F}
    (hw : v w ≠ 0) (hw1 : v w < 1) {e : Fin 3 → Fin 3 → ℤ} (he : Adm e)
    {X : Matrix (Fin 3) (Fin 3) F} (hg : Lat v w e X) : v (1 + X).det = 1 := by
  have hle := hw1.le
  have m : ∀ {k l q : ℤ} {a b : F}, I v w k a → I v w l b → q ≤ k + l → I v w q (a * b) :=
    fun ha hb hq => (ha.mul hw hb).mono hw hle hq
  have d : ∀ i, I v w 1 (X i i) := fun i => by have := hg i i; rwa [he.1] at this
  have o : ∀ i j, i ≠ j → I v w 1 (X i j * X j i) := fun i j hij =>
    m (hg i j) (hg j i) (by have := he.2 i j i hij hij.symm; rw [he.1] at this; exact this)
  have dd : ∀ i j, I v w 1 (X i i * X j j) := fun i j => m (d i) (d j) (by norm_num)
  have t1 : I v w 1 X.trace := by
    rw [Matrix.trace_fin_three]; exact ((d 0).add (d 1)).add (d 2)
  have c1 : I v w 1 (c2 X) :=
    (((dd 0 1).sub (o 0 1 (by decide))).add ((dd 0 2).sub (o 0 2 (by decide)))).add
      ((dd 1 2).sub (o 1 2 (by decide)))
  have cyc : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → I v w 1 (X i j * X j k * X k i) := fun i j k a b c =>
    m (m (hg i j) (hg j k) le_rfl) (hg k i) (by
      have h1 := he.2 i j k a b
      have h2 := he.2 i k i c.symm c
      rw [he.1] at h2; omega)
  have d1 : I v w 1 X.det := by
    have e : X.det = X 0 0 * X 1 1 * X 2 2 - X 0 0 * (X 1 2 * X 2 1) - X 0 1 * X 1 0 * X 2 2 +
        X 0 1 * X 1 2 * X 2 0 + X 0 2 * X 2 1 * X 1 0 - X 0 2 * X 2 0 * X 1 1 := by
      rw [Matrix.det_fin_three]; ring
    rw [e]
    exact ((((m (dd 0 1) (d 2) (by norm_num)).sub (m (d 0) (o 1 2 (by decide)) (by norm_num))).sub
      (m (o 0 1 (by decide)) (d 2) (by norm_num))).add
      (cyc 0 1 2 (by decide) (by decide) (by decide))).add
      (cyc 0 2 1 (by decide) (by decide) (by decide)) |>.sub
      (m (o 0 2 (by decide)) (d 1) (by norm_num))
  -- `δ = det (1 + X)` is a unit
  set δ := 1 + X.trace + c2 X + X.det with hδ
  have hδ1 : v δ = 1 := by
    have hs : I v w 1 (X.trace + c2 X + X.det) := (t1.add c1).add d1
    have : v (X.trace + c2 X + X.det) < v 1 := by
      rw [v.map_one]; refine lt_of_le_of_lt hs ?_; rwa [zpow_one]
    have h2 := v.map_add_eq_of_lt_left this
    rw [v.map_one] at h2
    rw [hδ, ← h2]; congr 1; ring
  have h5 : (1 + X).det = δ := by
    rw [hδ, Matrix.det_fin_three, Matrix.trace_fin_three]
    simp [c2, Matrix.det_fin_three]; ring
  rw [h5]; exact hδ1

/-- Glue for step 4: Gelfand dichotomy from normal forms. -/
theorem dich_gen {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {w : F} (hw0 : w ≠ 0) (hw : valuation F w ≠ 0)
    (hw1 : valuation F w < 1) {e : Fin 3 → Fin 3 → ℤ} (he : Adm e)
    {b : Matrix (Fin 3) (Fin 3) F} (hb : Pair w e b) (ψ : AddChar F ℂ) (h1 : ∀ x ∈ 𝒪[F], ψ x = 1)
    (hψ : ∀ x : F, (∀ c ∈ 𝒪[F], ψ (c * x) = 1) → x ∈ 𝒪[F])
    (D Di : Matrix (Fin 3) (Fin 3) F) (hD : D * Di = 1) (hD' : Di * D = 1) (hDb : D * bᵀ * Di = b)
    (hDL : ∀ X, Lat (valuation F) w e X → Lat (valuation F) w e (D * Xᵀ * Di))
    (θ : GL (Fin 3) F → GL (Fin 3) F)
    (hθ : ∀ g, (θ g : Matrix (Fin 3) (Fin 3) F) = D * (g : Matrix (Fin 3) (Fin 3) F)ᵀ * Di)
    (NF : ∀ (y y' : Matrix (Fin 3) (Fin 3) F) (g : GL (Fin 3) F), InDual w e b y → InDual w e b y' →
      (g : Matrix (Fin 3) (Fin 3) F) * y = y' * g →
      ∃ (s : Matrix (Fin 3) (Fin 3) F) (N N' R : grp hw hw1 e he),
        ((N : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * s = y * ((N : GL (Fin 3) F) : Matrix _ _ F) ∧
        ((N' : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * s = y' * ((N' : GL (Fin 3) F) : Matrix _ _ F) ∧
        ((R : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * s =
          D * sᵀ * Di * ((R : GL (Fin 3) F) : Matrix _ _ F) ∧
        ∀ z, z * s = s * z → ∃ p : Polynomial F, z = Polynomial.aeval s p)
    (g : GL (Fin 3) F) :
    (∃ k k' : grp hw hw1 e he, (k : GL (Fin 3) F) * g = g * k' ∧
      chi hw hw1 he hb ψ h1 k ≠ chi hw hw1 he hb ψ h1 k') ∨
    ∃ k k' : grp hw hw1 e he, θ g = k * g * k' ∧
      chi hw hw1 he hb ψ h1 k * chi hw hw1 he hb ψ h1 k' = 1 := by
  by_cases H : ∃ k k' : grp hw hw1 e he, (k : GL (Fin 3) F) * g = g * k' ∧
      chi hw hw1 he hb ψ h1 k ≠ chi hw hw1 he hb ψ h1 k'
  · exact Or.inl H
  right
  have H' : ∀ k k' : grp hw hw1 e he, (k : GL (Fin 3) F) * g = g * k' →
      chi hw hw1 he hb ψ h1 k = chi hw hw1 he hb ψ h1 k' := fun k k' h => by
    by_contra hne; exact H ⟨k, k', h, hne⟩
  have θs : ∀ k : GL (Fin 3) F, (θ k : Matrix (Fin 3) (Fin 3) F) - 1 =
      D * ((k : Matrix (Fin 3) (Fin 3) F) - 1)ᵀ * Di := fun k => by
    rw [hθ, transpose_sub, transpose_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hD]
  have θK : ∀ k : grp hw hw1 e he, θ k ∈ grp hw hw1 e he := fun k => by
    change Lat _ _ _ _
    rw [θs]; exact hDL _ k.2
  have hbt : bᵀ = Di * b * D := by
    calc bᵀ = (Di * D) * bᵀ * (Di * D) := by rw [hD', Matrix.one_mul, Matrix.mul_one]
      _ = Di * (D * bᵀ * Di) * D := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hDb]
  have θχ : ∀ k : grp hw hw1 e he,
      chi hw hw1 he hb ψ h1 ⟨θ k, θK k⟩ = chi hw hw1 he hb ψ h1 k := fun k => by
    apply Units.ext
    rw [chi_apply, chi_apply]
    congr 1
    change (b * ((θ k : Matrix (Fin 3) (Fin 3) F) - 1)).trace = _
    rw [θs]
    generalize ((k : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1 = X
    calc (b * (D * Xᵀ * Di)).trace = (Di * (b * D * Xᵀ)).trace := by
          rw [Matrix.trace_mul_comm Di]; simp only [Matrix.mul_assoc]
      _ = (bᵀ * Xᵀ).trace := by rw [hbt]; simp only [Matrix.mul_assoc]
      _ = (b * X).trace := by rw [← transpose_mul, trace_transpose, Matrix.trace_mul_comm]
  obtain ⟨y, y', hgy, hy, hy'⟩ := intertwine_dual ψ hψ hw0 e (g : Matrix (Fin 3) (Fin 3) F)
    ((g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) b
    (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) (by
      intro X hX hX'
      have hdet : (1 + X).det ≠ 0 := fun h0 => by
        have := lat_det hw hw1 he hX
        rw [h0, map_zero] at this; exact zero_ne_one this
      let u : GL (Fin 3) F := Matrix.GeneralLinearGroup.mkOfDetNeZero (1 + X) hdet
      have hu : (u : Matrix (Fin 3) (Fin 3) F) = 1 + X := rfl
      have e1 : (u : Matrix (Fin 3) (Fin 3) F) - 1 = X := by rw [hu, add_sub_cancel_left]
      have e2 : ((g⁻¹ * u * g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1 =
          ((g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * X * g := by
        rw [Units.val_mul, Units.val_mul, hu, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, add_sub_cancel_left]
      have m1 : u ∈ grp hw hw1 e he := by change Lat _ _ _ _; rw [e1]; exact hX
      have m2 : g⁻¹ * u * g ∈ grp hw hw1 e he := by change Lat _ _ _ _; rw [e2]; exact hX'
      have := congrArg Units.val (H' ⟨u, m1⟩ ⟨_, m2⟩ (by change u * g = g * (g⁻¹ * u * g); group))
      rw [chi_apply, chi_apply] at this
      change ψ (b * ((u : Matrix (Fin 3) (Fin 3) F) - 1)).trace =
        ψ (b * (((g⁻¹ * u * g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1)).trace at this
      rwa [e1, e2] at this)
  obtain ⟨s, N, N', R, hN, hN', hR, hc⟩ := NF y y' g hy hy' hgy
  have iv : ∀ k : GL (Fin 3) F, (k : Matrix (Fin 3) (Fin 3) F) *
      ((k⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) = 1 := fun k => by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have iv' : ∀ k : GL (Fin 3) F, ((k⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) *
      (k : Matrix (Fin 3) (Fin 3) F) = 1 := fun k => by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have dc := double_coset D Di s y y' (g : Matrix (Fin 3) (Fin 3) F) 0
    ((N : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)
    (((N : GL (Fin 3) F)⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)
    ((N' : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)
    (((N' : GL (Fin 3) F)⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)
    ((R : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)
    (((R : GL (Fin 3) F)⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)
    hD hD' (iv _) (iv' _) (iv _) (iv _) hN hN' hgy hR hc
  refine ⟨⟨θ (N⁻¹ : grp hw hw1 e he), θK _⟩ * R * N'⁻¹, N * R⁻¹ * ⟨θ N', θK _⟩, ?_, ?_⟩
  · apply Units.ext
    rw [hθ, dc]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, hθ, Matrix.mul_assoc]
  · rw [map_mul, map_mul, map_mul, map_mul, θχ, θχ, map_inv, map_inv, map_inv]
    generalize chi hw hw1 he hb ψ h1 N = a
    generalize chi hw hw1 he hb ψ h1 N' = c
    generalize chi hw hw1 he hb ψ h1 R = d
    rw [show a⁻¹ * d * c⁻¹ = (a * d⁻¹ * c)⁻¹ by rw [mul_inv, mul_inv, inv_inv]]
    exact inv_mul_cancel _

end OMA326287

namespace OMA326287
open ValuativeRel Matrix

section
variable {F : Type*} [Field F]

lemma c2_adj (y : Matrix (Fin 3) (Fin 3) F) : c2 y = y.adjugate.trace := by
  rw [Matrix.trace_fin_three]; simp [c2, Matrix.adjugate_fin_three]; ring

/-- `trace`, `c2`, `det` are conjugation invariant. -/
lemma inv_conj {y y' g gi : Matrix (Fin 3) (Fin 3) F} (h : g * gi = 1) (hg : g * y = y' * g) :
    y'.trace = y.trace ∧ c2 y' = c2 y ∧ y'.det = y.det := by
  have h' : gi * g = 1 := mul_eq_one_comm.1 h
  have e : y' = g * y * gi := by rw [hg, Matrix.mul_assoc, h, Matrix.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [e, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h', Matrix.one_mul]
  · rw [c2_adj, c2_adj, e, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.adjugate_mul_distrib,
      h', Matrix.adjugate_one, Matrix.one_mul]
  · rw [e, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, h, Matrix.det_one,
      one_mul]

lemma inv_theta {D Di s : Matrix (Fin 3) (Fin 3) F} (h : D * Di = 1) :
    (D * sᵀ * Di).trace = s.trace ∧ c2 (D * sᵀ * Di) = c2 s ∧ (D * sᵀ * Di).det = s.det := by
  have h' : Di * D = 1 := mul_eq_one_comm.1 h
  obtain ⟨a, b, c⟩ := inv_conj (y := sᵀ) (y' := D * sᵀ * Di) h
    (by rw [Matrix.mul_assoc _ Di, h', Matrix.mul_one])
  refine ⟨a.trans (Matrix.trace_transpose s), b.trans ?_, c.trans (Matrix.det_transpose s)⟩
  simp only [c2, Matrix.transpose_apply]; ring

end
end OMA326287

namespace OMA326287
open ValuativeRel Matrix

section
variable {F : Type*} [Field F] [ValuativeRel F] {w : F} (hw : valuation F w ≠ 0)
  (hw1 : valuation F w < 1) {e : Fin 3 → Fin 3 → ℤ} (he : Adm e)

lemma lat_GL {A : Matrix (Fin 3) (Fin 3) F} (h : Lat (valuation F) w e (A - 1)) :
    ∃ k : grp hw hw1 e he, ((k : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) = A := by
  have hd := lat_det hw hw1 he h
  rw [add_sub_cancel] at hd
  exact ⟨⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A fun h0 => by
    rw [h0, map_zero] at hd; exact zero_ne_one hd, h⟩, rfl⟩

/-- The hypothesis `NF` of `dich_gen` from a normal form depending on trace, `c2`, determinant. -/
theorem NF_gen {b : Matrix (Fin 3) (Fin 3) F} (hb : Pair w e b)
    (D Di : Matrix (Fin 3) (Fin 3) F) (hD : D * Di = 1) (hDs : Dᵀ = D) (hDis : Diᵀ = Di)
    (hDb : D * bᵀ * Di = b)
    (hDL : ∀ X, Lat (valuation F) w e X → Lat (valuation F) w e (D * Xᵀ * Di))
    (S : F → F → F → Matrix (Fin 3) (Fin 3) F)
    (hS : ∀ y, InDual w e b y → ∃ N : grp hw hw1 e he,
      ((N : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * S y.trace (c2 y) y.det =
        y * ((N : GL (Fin 3) F) : Matrix _ _ F))
    (hc : ∀ y, InDual w e b y → ∀ z, z * S y.trace (c2 y) y.det = S y.trace (c2 y) y.det * z →
      ∃ p : Polynomial F, z = Polynomial.aeval (S y.trace (c2 y) y.det) p)
    (y y' : Matrix (Fin 3) (Fin 3) F) (g : GL (Fin 3) F) (hy : InDual w e b y)
    (hy' : InDual w e b y') (hg : (g : Matrix (Fin 3) (Fin 3) F) * y = y' * g) :
    ∃ (s : Matrix (Fin 3) (Fin 3) F) (N N' R : grp hw hw1 e he),
      ((N : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * s = y * ((N : GL (Fin 3) F) : Matrix _ _ F) ∧
      ((N' : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * s = y' * ((N' : GL (Fin 3) F) : Matrix _ _ F) ∧
      ((R : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * s =
        D * sᵀ * Di * ((R : GL (Fin 3) F) : Matrix _ _ F) ∧
      ∀ z, z * s = s * z → ∃ p : Polynomial F, z = Polynomial.aeval s p := by
  have iv : ∀ k : GL (Fin 3) F, (k : Matrix (Fin 3) (Fin 3) F) *
      ((k⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) = 1 := fun k => by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  obtain ⟨N, hN⟩ := hS y hy
  obtain ⟨N', hN'⟩ := hS y' hy'
  obtain ⟨i1, i2, i3⟩ := inv_conj (iv g) hg
  rw [i1, i2, i3] at hN'
  set s := S y.trace (c2 y) y.det with hs
  obtain ⟨j1, j2, j3⟩ := inv_conj (iv N) hN
  have ds : InDual w e b s := by
    have h1 := hy.conj hw hw1 he hb (iv N) (mul_eq_one_comm.1 (iv N)) N.2
    rwa [Matrix.mul_assoc, ← hN, ← Matrix.mul_assoc, mul_eq_one_comm.1 (iv N), Matrix.one_mul] at h1
  have dt : InDual w e b (D * sᵀ * Di) := by
    intro X hX
    have h1 := ds _ (hDL X hX)
    have h2 : ((D * sᵀ * Di - b) * X).trace = ((s - b) * (D * Xᵀ * Di)).trace := by
      have h3 : D * sᵀ * Di - b = D * (s - b)ᵀ * Di := by
        rw [transpose_sub, Matrix.mul_sub, Matrix.sub_mul, hDb]
      rw [h3, ← Matrix.trace_transpose]
      simp only [transpose_mul, transpose_transpose, hDs, hDis]
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rwa [h2]
  obtain ⟨R, hR⟩ := hS _ dt
  obtain ⟨k1, k2, k3⟩ := inv_theta (s := s) hD
  rw [k1, k2, k3, ← j1, ← j2, ← j3] at hR
  exact ⟨s, N, N', R, hN, hN', hR, hc y hy⟩

/-- Case B normal form, in the shape required by `NF_gen`. -/
theorem hS_B {n : ℤ} (hn : 1 ≤ n) {x h : F} (hx : valuation F x = valuation F w ^ (0 : ℤ))
    (hh : valuation F h = valuation F w ^ (-(n + 1))) (y : Matrix (Fin 3) (Fin 3) F)
    (hy : InDual w (eB n) !![0, 0, 0; 0, 0, h; x, 0, 0] y) :
    ∃ N : grp hw hw1 (eB n) (eB_adm hn),
      ((N : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * sB x h y.trace (c2 y) y.det =
        y * ((N : GL (Fin 3) F) : Matrix _ _ F) := by
  have hw0 : w ≠ 0 := fun h0 => hw (by rw [h0, map_zero])
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hh0 : h ≠ 0 := by
    rintro rfl; rw [map_zero] at hh; exact zpow_ne_zero _ hw hh.symm
  obtain ⟨N, hN⟩ := lat_GL hw hw1 (eB_adm hn)
    (NB_lat hw hw1.le hn hx hh (fun i j => hy.entry hw0 i j))
  exact ⟨N, by rw [hN]; exact NB_mul x h hx0 hh0 y⟩

end
end OMA326287

namespace OMA326287
open ValuativeRel Matrix

section
variable {F : Type*} [Field F] [ValuativeRel F] {w : F}

/-- `Pair` for case B: `Ψ` is a character of `1 + L`. -/
lemma pair_B (hw : valuation F w ≠ 0) (hw1 : valuation F w ≤ 1) {n : ℤ} (hn : 1 ≤ n) {x h : F}
    (hx : valuation F x = valuation F w ^ (0 : ℤ))
    (hh : valuation F h = valuation F w ^ (-(n + 1))) :
    Pair w (eB n) !![0, 0, 0; 0, 0, h; x, 0, 0] := by
  intro X Y hX hY
  have mul : ∀ {k l m : ℤ} {a b : F}, I (valuation F) w k a → I (valuation F) w l b → m ≤ k + l →
      I (valuation F) w m (a * b) := fun ha hb hm => (ha.mul hw hb).mono hw hw1 hm
  have a02 : I (valuation F) w 0 ((X * Y) 0 2) := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    exact ((mul (hX 0 0) (hY 0 2) (by simp [eB])).add (mul (hX 0 1) (hY 1 2) (by simp [eB]))).add
      (mul (hX 0 2) (hY 2 2) (by simp [eB]))
  have a21 : I (valuation F) w (n + 1) ((X * Y) 2 1) := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    exact ((mul (hX 2 0) (hY 0 1) (by simp [eB])).add
      (mul (hX 2 1) (hY 1 1) (by simp [eB]))).add (mul (hX 2 2) (hY 2 1) (by simp [eB]))
  have e1 : (!![0, 0, 0; 0, 0, h; x, 0, 0] * (X * Y)).trace =
      h * (X * Y) 2 1 + x * (X * Y) 0 2 := by
    generalize X * Y = Z
    simp [Matrix.trace_fin_three, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  rw [e1]
  have r : I (valuation F) w 0 (h * (X * Y) 2 1 + x * (X * Y) 0 2) :=
    (mul (I.of_eq hh) a21 (by omega)).add (mul (I.of_eq hx) a02 (by omega))
  unfold I at r
  rwa [zpow_zero] at r

end
end OMA326287

namespace OMA326287

section fourier
variable {G V k : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [Field k] [Fintype k]
  [DecidableEq k] (ρ : Representation ℂ G V) {K : Subgroup G}

/-- `τ : K → k × k` is a homomorphism with section `s`. -/
structure Sec (τ : K → k × k) (s : k × k → K) : Prop where
  mul : ∀ a b, τ (a * b) = τ a + τ b
  sec : ∀ q, τ (s q) = q

variable {τ : K → k × k} {s : k × k → K} (hs : Sec τ s) (ψ : AddChar k ℂ)

lemma Sec.one (hs : Sec τ s) : τ 1 = 0 := by
  have := hs.mul 1 1
  rw [mul_one] at this
  exact left_eq_add.1 this

lemma Sec.dep (hs : Sec τ s) {v : V} (hv : ∀ g : K, τ g = 0 → ρ g v = v) {a b : K} (h : τ a = τ b) :
    ρ a v = ρ b v := by
  have h1 : τ (a⁻¹ * b) = 0 := by
    have e1 := hs.mul a a⁻¹
    rw [mul_inv_cancel, hs.one] at e1
    rw [hs.mul, ← h, add_comm]; exact e1.symm
  have h2 := hv _ h1
  have : (b : G) = a * ((a⁻¹ * b : K) : G) := by push_cast; group
  rw [this, map_mul, Module.End.mul_apply, h2]

/-- The component of `v` for the character `x`. -/
noncomputable def PP (s : k × k → K) (ψ : AddChar k ℂ) (x : k × k) : V →ₗ[ℂ] V :=
  ∑ q : k × k, ψ (-(x.1 * q.1 + x.2 * q.2)) • ρ (s q : G)

lemma PP_apply (x : k × k) (v : V) :
    PP ρ s ψ x v = ∑ q : k × k, ψ (-(x.1 * q.1 + x.2 * q.2)) • ρ (s q : G) v := by
  simp [PP, LinearMap.sum_apply]

include hs in
lemma PP_eig {v : V} (hv : ∀ g : K, τ g = 0 → ρ g v = v) (x : k × k) (g : K) :
    ρ g (PP ρ s ψ x v) = ψ (x.1 * (τ g).1 + x.2 * (τ g).2) • PP ρ s ψ x v := by
  rw [PP_apply, map_sum, Finset.smul_sum, ← Equiv.sum_comp (Equiv.addRight (τ g))
    (fun q => ψ (x.1 * (τ g).1 + x.2 * (τ g).2) • ψ (-(x.1 * q.1 + x.2 * q.2)) • ρ (s q : G) v)]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e1 : ρ (g : G) (ρ (s q : G) v) = ρ (s (q + τ g) : G) v := by
    rw [← Module.End.mul_apply, ← map_mul, ← Subgroup.coe_mul]
    exact hs.dep ρ hv (by rw [hs.mul, hs.sec, hs.sec, add_comm])
  rw [map_smul, e1, smul_smul, ← ψ.map_add_eq_mul]
  congr 2
  simp only [Equiv.coe_addRight, Prod.fst_add, Prod.snd_add]; ring

include hs in
lemma PP_sum (hψ : ψ ≠ 1) {v : V} (hv : ∀ g : K, τ g = 0 → ρ g v = v) :
    ∑ x : k × k, PP ρ s ψ x v = ((Fintype.card k : ℂ) ^ 2) • v := by
  have hp : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ
  simp only [PP_apply]
  rw [Finset.sum_comm]
  have e : ∀ q : k × k, ∑ x : k × k, ψ (-(x.1 * q.1 + x.2 * q.2)) • ρ (s q : G) v =
      if q = 0 then ((Fintype.card k : ℂ) ^ 2) • v else 0 := by
    intro q
    rw [← Finset.sum_smul, Fintype.sum_prod_type]
    have e2 : ∀ x y : k, ψ (-(x * q.1 + y * q.2)) = ψ (x * (-q.1)) * ψ (y * (-q.2)) := by
      intro x y; rw [← ψ.map_add_eq_mul]; congr 1; ring
    simp only [e2, ← Finset.mul_sum, ← Finset.sum_mul, AddChar.sum_mulShift _ hp]
    by_cases h1 : q.1 = 0 <;> by_cases h2 : q.2 = 0
    · have : q = 0 := Prod.ext h1 h2
      have h3 : ρ (s q : G) v = v := hv _ (by rw [hs.sec, this])
      rw [h3]; simp [h1, h2, this, pow_two]
    · have : q ≠ 0 := fun h => h2 (by rw [h]; rfl)
      simp [h1, h2, this]
    · have : q ≠ 0 := fun h => h1 (by rw [h]; rfl)
      simp [h1, h2, this]
    · have : q ≠ 0 := fun h => h1 (by rw [h]; rfl)
      simp [h1, h2, this]
  simp only [e]
  simp

include hs in
lemma PP_zero_left {v : V} (hv : ∀ g : K, τ g = 0 → ρ g v = v)
    (h0 : ∑ a : k, ρ (s (a, 0) : G) v = 0) (y : k) : PP ρ s ψ (0, y) v = 0 := by
  rw [PP_apply, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  have e1 : ∀ a : k, ρ (s (a, b) : G) v = ρ (s (0, b) : G) (ρ (s (a, 0) : G) v) := by
    intro a
    rw [← Module.End.mul_apply, ← map_mul, ← Subgroup.coe_mul]
    exact hs.dep ρ hv (by rw [hs.mul, hs.sec, hs.sec, hs.sec]; simp)
  simp only [e1, zero_mul, zero_add]
  rw [← Finset.smul_sum, ← map_sum, h0, map_zero, smul_zero]

include hs in
lemma PP_zero_right {v : V} (hv : ∀ g : K, τ g = 0 → ρ g v = v)
    (h0 : ∑ b : k, ρ (s (0, b) : G) v = 0) (x : k) : PP ρ s ψ (x, 0) v = 0 := by
  rw [PP_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun a _ => ?_
  have e1 : ∀ b : k, ρ (s (a, b) : G) v = ρ (s (a, 0) : G) (ρ (s (0, b) : G) v) := by
    intro b
    rw [← Module.End.mul_apply, ← map_mul, ← Subgroup.coe_mul]
    exact hs.dep ρ hv (by rw [hs.mul, hs.sec, hs.sec, hs.sec]; simp)
  simp only [e1, zero_mul, add_zero]
  rw [← Finset.smul_sum, ← map_sum, h0, map_zero, smul_zero]

/-- `t` normalises `K` and acts on `τ` through `(c₁, c₂)`. -/
def Tor (τ : K → k × k) (t : G) (c : k × k) : Prop :=
  ∀ g : K, ∃ g' : K, t * g = g' * t ∧ τ g' = (c.1 * (τ g).1, c.2 * (τ g).2)

include hs in
lemma tor_apply {v : V} (hv : ∀ g : K, τ g = 0 → ρ g v = v) {t : G} {c : k × k}
    (ht : Tor τ t c) (htv : ρ t v = v) (q : k × k) :
    ρ t (ρ (s q : G) v) = ρ (s (c.1 * q.1, c.2 * q.2) : G) v := by
  obtain ⟨g', h1, h2⟩ := ht (s q)
  rw [← Module.End.mul_apply, ← map_mul, h1, map_mul, Module.End.mul_apply, htv]
  exact hs.dep ρ hv (by rw [h2, hs.sec, hs.sec])

include hs in
lemma PP_tor {v : V} (hv : ∀ g : K, τ g = 0 → ρ g v = v) {t : G} {c : k × k}
    (hc1 : c.1 ≠ 0) (hc2 : c.2 ≠ 0) (ht : Tor τ t c) (htv : ρ t v = v) (x : k × k) :
    ρ t (PP ρ s ψ (x.1 * c.1, x.2 * c.2) v) = PP ρ s ψ x v := by
  rw [PP_apply, PP_apply, map_sum]
  rw [← Equiv.sum_comp ((Equiv.mulLeft₀ c.1 hc1).prodCongr (Equiv.mulLeft₀ c.2 hc2))
    (fun q => ψ (-(x.1 * q.1 + x.2 * q.2)) • ρ (s q : G) v)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_smul, tor_apply ρ hs hv ht htv]
  congr 2
  simp only [Equiv.prodCongr_apply, Prod.map, Equiv.mulLeft₀_apply]; ring_nf

include hs in
/-- A vector is zero once all its nondegenerate components are. -/
theorem fourier_zero (hψ : ψ ≠ 1) {v : V} (hv : ∀ g : K, τ g = 0 → ρ g v = v)
    (h1 : ∑ a : k, ρ (s (a, 0) : G) v = 0) (h2 : ∑ b : k, ρ (s (0, b) : G) v = 0)
    (hP : ∀ x : k × k, x.1 ≠ 0 → x.2 ≠ 0 → PP ρ s ψ x v = 0) : v = 0 := by
  have h := PP_sum ρ hs ψ hψ hv
  rw [Finset.sum_eq_zero] at h
  · have : ((Fintype.card k : ℂ) ^ 2) ≠ 0 := by simp
    exact (smul_eq_zero.1 h.symm).resolve_left this
  · rintro ⟨x, y⟩ -
    by_cases hx : x = 0
    · rw [hx]; exact PP_zero_left ρ hs ψ hv h1 y
    · by_cases hy : y = 0
      · rw [hy]; exact PP_zero_right ρ hs ψ hv h2 x
      · exact hP _ hx hy

include hs in
/-- The partial sums are fixed by `{β = 0}` and by the torus. -/
lemma sum_left_fix {v : V} (hv : ∀ g : K, τ g = 0 → ρ g v = v) (g : K) (hg : (τ g).2 = 0) :
    ρ g (∑ a : k, ρ (s (a, 0) : G) v) = ∑ a : k, ρ (s (a, 0) : G) v := by
  rw [map_sum, ← Equiv.sum_comp (Equiv.addRight (τ g).1) (fun a => ρ (s (a, 0) : G) v)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Module.End.mul_apply, ← map_mul, ← Subgroup.coe_mul]
  exact hs.dep ρ hv (by rw [hs.mul, hs.sec, hs.sec]; ext <;> simp [hg, add_comm])

include hs in
lemma sum_right_fix {v : V} (hv : ∀ g : K, τ g = 0 → ρ g v = v) (g : K) (hg : (τ g).1 = 0) :
    ρ g (∑ b : k, ρ (s (0, b) : G) v) = ∑ b : k, ρ (s (0, b) : G) v := by
  rw [map_sum, ← Equiv.sum_comp (Equiv.addRight (τ g).2) (fun b => ρ (s (0, b) : G) v)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Module.End.mul_apply, ← map_mul, ← Subgroup.coe_mul]
  exact hs.dep ρ hv (by rw [hs.mul, hs.sec, hs.sec]; ext <;> simp [hg, add_comm])

include hs in
lemma sum_left_tor {v : V} (hv : ∀ g : K, τ g = 0 → ρ g v = v) {t : G} {c : k × k}
    (hc1 : c.1 ≠ 0) (ht : Tor τ t c) (htv : ρ t v = v) :
    ρ t (∑ a : k, ρ (s (a, 0) : G) v) = ∑ a : k, ρ (s (a, 0) : G) v := by
  rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ c.1 hc1) (fun a => ρ (s (a, 0) : G) v)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tor_apply ρ hs hv ht htv]; simp

include hs in
lemma sum_right_tor {v : V} (hv : ∀ g : K, τ g = 0 → ρ g v = v) {t : G} {c : k × k}
    (hc2 : c.2 ≠ 0) (ht : Tor τ t c) (htv : ρ t v = v) :
    ρ t (∑ b : k, ρ (s (0, b) : G) v) = ∑ b : k, ρ (s (0, b) : G) v := by
  rw [map_sum, ← Equiv.sum_comp (Equiv.mulLeft₀ c.2 hc2) (fun b => ρ (s (0, b) : G) v)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [tor_apply ρ hs hv ht htv]; simp

end fourier
end OMA326287

namespace OMA326287
open ValuativeRel Matrix Topology

section topo
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

lemma ball_mem {γ : ValueGroupWithZero F} (hγ : γ ≠ 0) : {x : F | valuation F x ≤ γ} ∈ 𝓝 (0 : F) := by
  rw [(IsValuativeTopology.hasBasis_nhds_zero' F).mem_iff]
  exact ⟨γ, hγ, fun x hx => le_of_lt (α := ValueGroupWithZero F) (Set.mem_ofPred_eq ▸ hx)⟩

instance t2F : T2Space F := by
  refine IsTopologicalAddGroup.t2Space_of_zero_sep fun x hx => ?_
  refine ⟨{y | valuation F y < valuation F x}, ?_, fun h => lt_irrefl (valuation F x) h⟩
  rw [(IsValuativeTopology.hasBasis_nhds_zero' F).mem_iff]
  exact ⟨_, (map_ne_zero _).2 hx, fun y hy => hy⟩

instance t2M : T2Space (Matrix (Fin 3) (Fin 3) F) := inferInstanceAs (T2Space (Fin 3 → Fin 3 → F))

variable (F) in
/-- A uniformizer. -/
lemma exists_unif : ∃ w : F, valuation F w ≠ 0 ∧ valuation F w < 1 ∧
    ∀ x : F, x ≠ 0 → ∃ k : ℤ, valuation F x = valuation F w ^ k := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have h0 : (ϖ : F) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have hu : ∀ u : (𝒪[F])ˣ, valuation F ((u : 𝒪[F]) : F) = 1 := fun u => by
    have a : valuation F ((u : 𝒪[F]) : F) ≤ 1 := (u : 𝒪[F]).2
    have b : valuation F (((u⁻¹ : (𝒪[F])ˣ) : 𝒪[F]) : F) ≤ 1 := ((u⁻¹ : (𝒪[F])ˣ) : 𝒪[F]).2
    have c : ((u : 𝒪[F]) : F) * (((u⁻¹ : (𝒪[F])ˣ) : 𝒪[F]) : F) = 1 := by
      have := congrArg (Subtype.val) (u.mul_inv); exact this
    have d := congrArg (valuation F) c
    rw [map_mul, map_one] at d
    refine le_antisymm a ?_
    calc (1 : ValueGroupWithZero F) = _ := d.symm
      _ ≤ valuation F ((u : 𝒪[F]) : F) * 1 := mul_le_mul_right b _
      _ = _ := mul_one _
  have pos : ∀ x : F, x ≠ 0 → valuation F x ≤ 1 → ∃ k : ℕ, valuation F x = valuation F (ϖ : F) ^ k := by
    intro x hx h
    obtain ⟨n, u, hn⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
      (x := (⟨x, h⟩ : 𝒪[F])) (fun h0 => hx (congrArg Subtype.val h0)) hϖ
    refine ⟨n, ?_⟩
    have : x = ((u : 𝒪[F]) : F) * (ϖ : F) ^ n := by
      have := congrArg Subtype.val hn; simpa using this
    rw [this, map_mul, hu, one_mul, map_pow]
  refine ⟨ϖ, (map_ne_zero _).2 h0, lt_of_le_of_ne ϖ.2 fun h1 => hϖ.not_isUnit ?_, fun x hx => ?_⟩
  · refine IsUnit.of_mul_eq_one (⟨(ϖ : F)⁻¹, ?_⟩ : 𝒪[F]) (Subtype.ext ?_)
    · change valuation F (ϖ : F)⁻¹ ≤ 1
      rw [map_inv₀, h1, inv_one]
    · exact mul_inv_cancel₀ h0
  · rcases le_total (valuation F x) 1 with h | h
    · obtain ⟨k, hk⟩ := pos x hx h
      exact ⟨k, by rw [hk, zpow_natCast]⟩
    · obtain ⟨k, hk⟩ := pos x⁻¹ (inv_ne_zero hx) (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)
      refine ⟨-k, ?_⟩
      rw [_root_.zpow_neg, zpow_natCast, ← hk, map_inv₀, inv_inv]

instance sigF : SigmaCompactSpace F := by
  obtain ⟨w, hw, hw1, h⟩ := exists_unif F
  refine ⟨⟨fun n => {x | valuation F x ≤ valuation F w ^ (-(n : ℤ))},
    fun n => IsNonarchimedeanLocalField.isCompact_closedBall F _, ?_⟩⟩
  refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.2 ?_
  by_cases hx : x = 0
  · exact ⟨0, by simp [hx]⟩
  · obtain ⟨k, hk⟩ := h x hx
    refine ⟨k.natAbs, ?_⟩
    change valuation F x ≤ _
    rw [hk]
    exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 hw) hw1.le (by omega)

instance sigGL : SigmaCompactSpace (GL (Fin 3) F) := by
  have : SigmaCompactSpace (Matrix (Fin 3) (Fin 3) F) :=
    inferInstanceAs (SigmaCompactSpace (Fin 3 → Fin 3 → F))
  have : SigmaCompactSpace (Matrix (Fin 3) (Fin 3) F)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
  exact (Units.isClosedEmbedding_embedProduct (α := Matrix (Fin 3) (Fin 3) F)).sigmaCompactSpace

lemma lat_compact (w : F) (e : Fin 3 → Fin 3 → ℤ) :
    IsCompact {X : Matrix (Fin 3) (Fin 3) F | Lat (valuation F) w e X} := by
  have := isCompact_univ_pi fun i : Fin 3 => isCompact_univ_pi fun j : Fin 3 =>
    IsNonarchimedeanLocalField.isCompact_closedBall F (valuation F w ^ e i j)
  change @IsCompact (Fin 3 → Fin 3 → F) _ {X | Lat (valuation F) w e X}
  convert this using 1
  ext X
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  rfl

variable {w : F} (hw : valuation F w ≠ 0) (hw1 : valuation F w < 1) {e : Fin 3 → Fin 3 → ℤ}
  (he : Adm e)

lemma grp_compact : IsCompact (grp hw hw1 e he : Set (GL (Fin 3) F)) := by
  set C := (fun X : Matrix (Fin 3) (Fin 3) F => X + 1) '' {X | Lat (valuation F) w e X} with hC
  have c1 : IsCompact C := (lat_compact w e).image (continuous_id.add continuous_const)
  have mC : ∀ X, X ∈ C ↔ Lat (valuation F) w e (X - 1) := by
    intro X
    constructor
    · rintro ⟨Y, hY, rfl⟩; simpa using hY
    · intro h; exact ⟨X - 1, h, by simp⟩
  have c2 : IsCompact (C ×ˢ (MulOpposite.unop ⁻¹' C)) :=
    c1.prod (MulOpposite.opHomeomorph.symm.isClosedEmbedding.isCompact_preimage c1)
  convert (Units.isClosedEmbedding_embedProduct (α := Matrix (Fin 3) (Fin 3) F)).isCompact_preimage c2
    using 1
  ext g
  simp only [SetLike.mem_coe, Set.mem_preimage, Units.embedProduct_apply, Set.mem_prod, mC,
    MulOpposite.unop_op]
  exact ⟨fun h => ⟨h, (grp hw hw1 e he).inv_mem h⟩, fun h => h.1⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin 3) F) V}

/-- Smooth vectors are `Good` for every locally constant character of `1 + L`. -/
lemma good_smooth (hsm : ∀ v : V, {g : GL (Fin 3) F | ρ g v = v} ∈ 𝓝 1)
    (χ : grp hw hw1 e he →* ℂˣ) (hχ : {k | χ k = 1} ∈ 𝓝 1) (v : V) :
    ∃ U, Good (MonoidHom.comp ρ (grp hw hw1 e he).subtype :
      Representation ℂ (grp hw hw1 e he) V) χ U v := by
  have : CompactSpace (grp hw hw1 e he) := isCompact_iff_compactSpace.1 (grp_compact hw hw1 he)
  let S : Subgroup (grp hw hw1 e he) :=
    { carrier := {k | ρ k v = v}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change ρ (a * b : GL (Fin 3) F) v = v
        rw [map_mul, Module.End.mul_apply, show ρ b v = v from hb]; exact ha
      inv_mem' := by
        intro a ha
        change ρ ((a : GL (Fin 3) F)⁻¹) v = v
        conv_lhs => rw [← show ρ a v = v from ha]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl }
  let U₀ : Subgroup (grp hw hw1 e he) := S ⊓ χ.ker
  have h1 : (U₀ : Set (grp hw hw1 e he)) ∈ 𝓝 1 := by
    have a : {k : grp hw hw1 e he | ρ k v = v} ∈ 𝓝 1 :=
      (continuous_subtype_val.tendsto (1 : grp hw hw1 e he)) (hsm v)
    filter_upwards [a, hχ] with k h2 h3 using ⟨h2, h3⟩
  have hU : IsOpen (U₀ : Set (grp hw hw1 e he)) := Subgroup.isOpen_of_mem_nhds U₀ h1
  have : Finite (grp hw hw1 e he ⧸ U₀) := Subgroup.quotient_finite_of_isOpen U₀ hU
  have : U₀.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨U₀.normalCore, inferInstance, inferInstance,
    fun u hu => (U₀.normalCore_le hu).1, fun u hu => (U₀.normalCore_le hu).2⟩

lemma chi_nhds {b : Matrix (Fin 3) (Fin 3) F} (hb : Pair w e b) (ψ : AddChar F ℂ)
    (h1 : ∀ x ∈ 𝒪[F], ψ x = 1) : {k | chi hw hw1 he hb ψ h1 k = 1} ∈ 𝓝 1 := by
  have hc : Continuous fun k : grp hw hw1 e he =>
      (b * (((k : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1)).trace := by
    have : Continuous fun k : grp hw hw1 e he =>
        ((k : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) :=
      Units.continuous_val.comp continuous_subtype_val
    exact (continuous_const.mul (this.sub continuous_const)).matrix_trace
  have h2 := hc.tendsto 1
  have e0 : (b * ((((1 : grp hw hw1 e he) : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1)).trace = 0 := by
    simp
  simp only [e0] at h2
  filter_upwards [h2 (ball_mem (F := F) one_ne_zero)] with k hk
  apply Units.ext
  rw [chi_apply, h1 _ hk]; rfl

/-- A smooth irreducible representation has countable dimension. -/
lemma countable_span (hsm : ∀ v : V, {g : GL (Fin 3) F | ρ g v = v} ∈ 𝓝 1)
    (hirr : ∀ W : Submodule ℂ V, (∀ g : GL (Fin 3) F, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (v : V) (hv : v ≠ 0) : ∃ S : Set V, S.Countable ∧ Submodule.span ℂ S = ⊤ := by
  refine ⟨Set.range fun g => ρ g v, ?_, ?_⟩
  · let f : GL (Fin 3) F → V := fun g => ρ g v
    have lc : IsLocallyConstant f := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro g
      have h1 : Filter.Tendsto (fun x => g⁻¹ * x) (𝓝 g) (𝓝 1) := by
        have : Continuous fun x : GL (Fin 3) F => g⁻¹ * x := continuous_const.mul continuous_id
        simpa using this.tendsto g
      filter_upwards [h1 (hsm v)] with x hx
      have hx' : ρ (g⁻¹ * x) v = v := hx
      change ρ x v = ρ g v
      conv_rhs => rw [← hx', ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    let _ : TopologicalSpace V := ⊥
    have : DiscreteTopology V := ⟨rfl⟩
    have hf : Continuous f := lc.continuous
    have e1 : Set.range f = ⋃ n, f '' compactCovering (GL (Fin 3) F) n := by
      rw [← Set.image_iUnion, iUnion_compactCovering, Set.image_univ]
    change (Set.range f).Countable
    rw [e1]
    exact Set.countable_iUnion fun n =>
      ((isCompact_compactCovering _ n).image hf).finite_of_discrete.countable
  · refine (hirr _ fun g u hu => ?_).resolve_left fun h => hv ?_
    · induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨g', rfl⟩ := hu
        exact Submodule.subset_span ⟨g * g', by simp [map_mul]⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
    · have h1 : v ∈ Submodule.span ℂ (Set.range fun g => ρ g v) :=
        Submodule.subset_span ⟨1, by simp⟩
      rw [h] at h1; exact (Submodule.mem_bot ℂ).1 h1

end topo
end OMA326287

namespace OMA326287
open ValuativeRel Matrix Topology

section line
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Multiplicity one for `(1 + L, Ψ)` from a normal form. -/
theorem line_gen {w : F} (hw : valuation F w ≠ 0)
    (hw1 : valuation F w < 1) {e : Fin 3 → Fin 3 → ℤ} (he : Adm e)
    {b : Matrix (Fin 3) (Fin 3) F} (hb : Pair w e b) (ψ : AddChar F ℂ) (h1 : ∀ x ∈ 𝒪[F], ψ x = 1)
    (hψ : ∀ x : F, (∀ c ∈ 𝒪[F], ψ (c * x) = 1) → x ∈ 𝒪[F])
    (D Di : Matrix (Fin 3) (Fin 3) F) (hD : D * Di = 1) (hDs : Dᵀ = D) (hDis : Diᵀ = Di)
    (hDb : D * bᵀ * Di = b)
    (hDL : ∀ X, Lat (valuation F) w e X → Lat (valuation F) w e (D * Xᵀ * Di))
    (S : F → F → F → Matrix (Fin 3) (Fin 3) F)
    (hS : ∀ y, InDual w e b y → ∃ N : grp hw hw1 e he,
      ((N : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * S y.trace (c2 y) y.det =
        y * ((N : GL (Fin 3) F) : Matrix _ _ F))
    (hc : ∀ y, InDual w e b y → ∀ z, z * S y.trace (c2 y) y.det = S y.trace (c2 y) y.det * z →
      ∃ p : Polynomial F, z = Polynomial.aeval (S y.trace (c2 y) y.det) p)
    (ρ : Representation ℂ (GL (Fin 3) F) V)
    (hsm : ∀ v : V, {g : GL (Fin 3) F | ρ g v = v} ∈ 𝓝 1)
    (hirr : ∀ W : Submodule ℂ V, (∀ g : GL (Fin 3) F, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (x y : V) (hx : ∀ k : grp hw hw1 e he, ρ k x = (chi hw hw1 he hb ψ h1 k).val • x)
    (hy : ∀ k : grp hw hw1 e he, ρ k y = (chi hw hw1 he hb ψ h1 k).val • y)
    (hx0 : x ≠ 0) : ∃ c : ℂ, y = c • x := by
  have hw0 : w ≠ 0 := fun h0 => hw (by rw [h0, map_zero])
  have hD' : Di * D = 1 := mul_eq_one_comm.1 hD
  have hdet : ∀ g : GL (Fin 3) F, (D * (g : Matrix (Fin 3) (Fin 3) F)ᵀ * Di).det ≠ 0 := fun g => by
    rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hD, Matrix.det_one,
      one_mul, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).1 g.isUnit |>.ne_zero
  let θ : GL (Fin 3) F → GL (Fin 3) F := fun g => Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hdet g)
  have hθ : ∀ g, (θ g : Matrix (Fin 3) (Fin 3) F) = D * (g : Matrix (Fin 3) (Fin 3) F)ᵀ * Di :=
    fun g => rfl
  have θs : ∀ k : GL (Fin 3) F, (θ k : Matrix (Fin 3) (Fin 3) F) - 1 =
      D * ((k : Matrix (Fin 3) (Fin 3) F) - 1)ᵀ * Di := fun k => by
    rw [hθ, transpose_sub, transpose_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hD]
  have θK : ∀ k ∈ grp hw hw1 e he, θ k ∈ grp hw hw1 e he := fun k hk => by
    change Lat _ _ _ _
    rw [θs]; exact hDL _ hk
  have hbt : bᵀ = Di * b * D := by
    calc bᵀ = (Di * D) * bᵀ * (Di * D) := by rw [hD', Matrix.one_mul, Matrix.mul_one]
      _ = Di * (D * bᵀ * Di) * D := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hDb]
  have θχ : ∀ k : grp hw hw1 e he,
      chi hw hw1 he hb ψ h1 ⟨θ k, θK k k.2⟩ = chi hw hw1 he hb ψ h1 k := fun k => by
    apply Units.ext
    rw [chi_apply, chi_apply]
    congr 1
    change (b * ((θ k : Matrix (Fin 3) (Fin 3) F) - 1)).trace = _
    rw [θs]
    generalize ((k : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1 = X
    calc (b * (D * Xᵀ * Di)).trace = (Di * (b * D * Xᵀ)).trace := by
          rw [Matrix.trace_mul_comm Di]; simp only [Matrix.mul_assoc]
      _ = (bᵀ * Xᵀ).trace := by rw [hbt]; simp only [Matrix.mul_assoc]
      _ = (b * X).trace := by rw [← transpose_mul, trace_transpose, Matrix.trace_mul_comm]
  obtain ⟨T, hT, hTs⟩ := countable_span hsm hirr x hx0
  refine mult_one ρ hirr T hT hTs (grp hw hw1 e he) (chi hw hw1 he hb ψ h1)
    (good_smooth hw hw1 he hsm _ (chi_nhds hw hw1 he hb ψ h1)) θ ?_ ?_ θK θχ
    (dich_gen hw0 hw hw1 he hb ψ h1 hψ D Di hD hD' hDb hDL θ hθ
      (NF_gen hw hw1 he hb D Di hD hDs hDis hDb hDL S hS hc)) x y hx hy hx0
  · intro a b
    apply Units.ext
    rw [Units.val_mul, hθ, hθ, hθ, Units.val_mul, transpose_mul]
    calc _ = D * (b : Matrix (Fin 3) (Fin 3) F)ᵀ * (Di * D) * (a : Matrix (Fin 3) (Fin 3) F)ᵀ * Di := by
          rw [hD', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  · intro g
    apply Units.ext
    rw [hθ, hθ, transpose_mul, transpose_mul, transpose_transpose, hDs, hDis]
    calc _ = (D * Di) * (g : Matrix (Fin 3) (Fin 3) F) * (D * Di) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hD, Matrix.one_mul, Matrix.mul_one]

end line
end OMA326287

namespace OMA326287
open ValuativeRel Matrix Topology

section line
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type} [AddCommGroup V] [Module ℂ V]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma DB_conj {c d : F} (h : d * c = 1) (X : Matrix (Fin 3) (Fin 3) F) :
    !![0, d, 0; d, 0, 0; 0, 0, 1] * Xᵀ * !![0, c, 0; c, 0, 0; 0, 0, 1] =
      !![X 1 1, X 0 1, d * X 2 1; X 1 0, X 0 0, d * X 2 0; X 1 2 * c, X 0 2 * c, X 2 2] := by
  have e : ∀ a : F, d * a * c = a := fun a => by linear_combination a * h
  have e' : ∀ a : F, d * (a * c) = a := fun a => by linear_combination a * h
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply] <;> simp [e, e']

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma DB_lat {w : F} (hw : valuation F w ≠ 0) (hw1 : valuation F w < 1) {n : ℤ} {c d : F}
    (d1 : I (valuation F) w (-(n + 1)) d) (d2 : I (valuation F) w (n + 1) c)
    {X : Matrix (Fin 3) (Fin 3) F} (H : Lat (valuation F) w (eB n) X) :
    Lat (valuation F) w (eB n)
      !![X 1 1, X 0 1, d * X 2 1; X 1 0, X 0 0, d * X 2 0; X 1 2 * c, X 0 2 * c, X 2 2] := by
  have mul : ∀ {k l m : ℤ} {a b : F}, I (valuation F) w k a → I (valuation F) w l b → m ≤ k + l →
      I (valuation F) w m (a * b) := fun ha hb hm => (ha.mul hw hb).mono hw hw1.le hm
  have a21 : I (valuation F) w n (X 2 1) := H 2 1
  have a20 : I (valuation F) w (n + 1) (X 2 0) := H 2 0
  have a12 : I (valuation F) w 0 (X 1 2) := H 1 2
  have a02 : I (valuation F) w (-1) (X 0 2) := H 0 2
  intro i j
  fin_cases i <;> fin_cases j
  · exact H 1 1
  · exact H 0 1
  · exact mul d1 a21 (m := -1) (by omega)
  · exact H 1 0
  · exact H 0 0
  · exact mul d1 a20 (m := 0) (by omega)
  · exact mul a12 d2 (m := n + 1) (by omega)
  · exact mul a02 d2 (m := n) (by omega)
  · exact H 2 2

/-- Case B: multiplicity one. -/
theorem line_B {w : F} (hw : valuation F w ≠ 0) (hw1 : valuation F w < 1) {n : ℤ} (hn : 1 ≤ n)
    {x h : F} (hx : valuation F x = valuation F w ^ (0 : ℤ))
    (hh : valuation F h = valuation F w ^ (-(n + 1)))
    (ψ : AddChar F ℂ) (h1 : ∀ x ∈ 𝒪[F], ψ x = 1)
    (hψ : ∀ x : F, (∀ c ∈ 𝒪[F], ψ (c * x) = 1) → x ∈ 𝒪[F])
    (ρ : Representation ℂ (GL (Fin 3) F) V)
    (hsm : ∀ v : V, {g : GL (Fin 3) F | ρ g v = v} ∈ 𝓝 1)
    (hirr : ∀ W : Submodule ℂ V, (∀ g : GL (Fin 3) F, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (a b : V)
    (ha : ∀ k : grp hw hw1 (eB n) (eB_adm hn),
      ρ k a = (chi hw hw1 (eB_adm hn) (pair_B hw hw1.le hn hx hh) ψ h1 k).val • a)
    (hb : ∀ k : grp hw hw1 (eB n) (eB_adm hn),
      ρ k b = (chi hw hw1 (eB_adm hn) (pair_B hw hw1.le hn hx hh) ψ h1 k).val • b)
    (ha0 : a ≠ 0) : ∃ c : ℂ, b = c • a := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hh0 : h ≠ 0 := by
    rintro rfl; rw [map_zero] at hh; exact zpow_ne_zero _ hw hh.symm
  have vd : valuation F (h / x) = valuation F w ^ (-(n + 1)) := by
    rw [map_div₀, hh, hx, zpow_zero, div_one]
  have vd' : valuation F (x / h) = valuation F w ^ (n + 1) := by
    rw [map_div₀, hh, hx, zpow_zero, _root_.zpow_neg, one_div, inv_inv]
  refine line_gen hw hw1 (eB_adm hn) (pair_B hw hw1.le hn hx hh) ψ h1 hψ
    !![0, h / x, 0; h / x, 0, 0; 0, 0, 1] !![0, x / h, 0; x / h, 0, 0; 0, 0, 1] ?_ ?_ ?_ ?_ ?_
    (sB x h) (hS_B hw hw1 hn hx hh) (fun y _ z hz => sB_cyclic x h _ _ _ hx0 hh0 z hz)
    ρ hsm hirr a b ha hb ha0
  · have := DB_conj (d := h / x) (c := x / h) (by field_simp) 1
    rw [Matrix.transpose_one, Matrix.mul_one] at this
    rw [this]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [DB_conj (by field_simp)]; ext i j; fin_cases i <;> fin_cases j <;> simp [hx0] <;> field_simp
  · intro X hX
    rw [DB_conj (by field_simp)]
    exact DB_lat hw hw1 (I.of_eq vd) (I.of_eq vd') hX

end line
end OMA326287

namespace OMA326287
open ValuativeRel Matrix Topology

section res
variable {F : Type*} [Field F] [ValuativeRel F]

open Classical in
/-- Reduction modulo the maximal ideal, extended by zero to `F`. -/
noncomputable def rs (x : F) : 𝓀[F] :=
  if h : valuation F x ≤ 1 then IsLocalRing.residue 𝒪[F] ⟨x, h⟩ else 0

lemma rs_of {x : F} (h : valuation F x ≤ 1) : rs x = IsLocalRing.residue 𝒪[F] ⟨x, h⟩ := dif_pos h

lemma rs_add {x y : F} (hx : valuation F x ≤ 1) (hy : valuation F y ≤ 1) :
    rs (x + y) = rs x + rs y := by
  rw [rs_of hx, rs_of hy, rs_of (x := x + y) (𝒪[F].add_mem hx hy), ← map_add]; rfl

lemma rs_mul {x y : F} (hx : valuation F x ≤ 1) (hy : valuation F y ≤ 1) :
    rs (x * y) = rs x * rs y := by
  rw [rs_of hx, rs_of hy, rs_of (x := x * y) (𝒪[F].mul_mem hx hy), ← map_mul]; rfl

lemma rs_one : rs (1 : F) = 1 := by
  rw [rs_of (by simp)]; exact map_one (IsLocalRing.residue 𝒪[F])

lemma rs_zero_iff {x : F} (hx : valuation F x ≤ 1) : rs x = 0 ↔ valuation F x < 1 := by
  rw [rs_of hx, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    (Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one]
  exact ⟨fun h => lt_of_le_of_ne hx h, fun h => ne_of_lt h⟩

lemma rs_surj (a : 𝓀[F]) : ∃ x : F, valuation F x ≤ 1 ∧ rs x = a := by
  obtain ⟨x, hx⟩ := IsLocalRing.residue_surjective a
  exact ⟨x, x.2, by rw [rs_of x.2]; exact hx⟩

/-- `w` is a uniformizer. -/
def Unif (w : F) : Prop := valuation F w ≠ 0 ∧ valuation F w < 1 ∧
    ∀ x : F, x ≠ 0 → ∃ k : ℤ, valuation F x = valuation F w ^ k

lemma Unif.lt_iff {w : F} (hw : Unif w) {x : F} {m : ℤ} :
    valuation F x < valuation F w ^ m ↔ I (valuation F) w (m + 1) x := by
  obtain ⟨h0, h1, h⟩ := hw
  have hp := zero_lt_iff.2 h0
  constructor
  · intro hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact I.zero
    · obtain ⟨k, hk⟩ := h x hx0
      unfold I
      rw [hk] at hx ⊢
      exact zpow_le_zpow_right_of_le_one₀ hp h1.le ((zpow_lt_zpow_iff_right_of_lt_one₀ hp h1).1 hx)
  · intro hx
    exact lt_of_le_of_lt hx ((zpow_lt_zpow_iff_right_of_lt_one₀ hp h1).2 (by omega))

lemma Unif.rs_zero {w : F} (hw : Unif w) {x : F} (hx : valuation F x ≤ 1) :
    rs x = 0 ↔ I (valuation F) w 1 x := by
  rw [rs_zero_iff hx, ← zpow_zero (valuation F w), hw.lt_iff, zero_add]

/-- The character of the residue field induced by `ψ` on `P⁻¹ / O`. -/
lemma exists_psibar {w : F} (hw : Unif w) (ψ : AddChar F ℂ) (h1 : ∀ x ∈ 𝒪[F], ψ x = 1)
    (hψ : ∀ x : F, (∀ c ∈ 𝒪[F], ψ (c * x) = 1) → x ∈ 𝒪[F]) :
    ∃ ψ' : AddChar 𝓀[F] ℂ, ψ' ≠ 1 ∧ ∀ c : F, valuation F c ≤ 1 → ψ' (rs c) = ψ (c / w) := by
  have hw0 : w ≠ 0 := fun h => hw.1 (by rw [h, map_zero])
  have key : ∀ c d : F, valuation F c ≤ 1 → valuation F d ≤ 1 → rs c = rs d →
      ψ (c / w) = ψ (d / w) := by
    intro c d hc hd h
    have hcd : valuation F (c - d) ≤ 1 := (Valuation.map_sub _ _ _).trans (max_le hc hd)
    have e1 : rs (c - d) = 0 := by
      have := rs_add hcd hd
      rw [sub_add_cancel, h] at this
      exact right_eq_add.1 this
    rw [hw.rs_zero hcd] at e1
    have e2 : ψ ((c - d) / w) = 1 := by
      refine h1 _ ?_
      change valuation F _ ≤ 1
      have := e1.div hw.1 (l := 1) (b := w) (by rw [zpow_one])
      unfold I at this; simpa using this
    have e3 : c / w = (c - d) / w + d / w := by field_simp; ring
    rw [e3, ψ.map_add_eq_mul, e2, one_mul]
  choose l hl hl' using rs_surj (F := F)
  refine ⟨⟨fun a => ψ (l a / w), ?_, fun a b => ?_⟩, ?_, fun c hc => ?_⟩
  · have := key (l 0) 0 (hl 0) (by simp) (by rw [hl', (rs_zero_iff (by simp)).2 (by simp)])
    rw [this]; simp
  · rw [← ψ.map_add_eq_mul, ← add_div]
    exact key _ _ (hl _) (𝒪[F].add_mem (hl _) (hl _)) (by rw [hl', rs_add (hl _) (hl _), hl', hl'])
  · intro h
    have h2 : w⁻¹ ∈ 𝒪[F] := hψ _ fun c hc => by
      have e := DFunLike.congr_fun h (rs c)
      have e' : ψ (l (rs c) / w) = 1 := e
      rw [key _ c (hl _) hc (hl' _)] at e'
      rwa [← div_eq_mul_inv]
    have h3 : valuation F w⁻¹ ≤ 1 := h2
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 hw.1)] at h3
    exact absurd hw.2.1 (not_lt.2 h3)
  · exact key _ _ (hl _) hc (hl' _)

end res
end OMA326287

namespace OMA326287
open ValuativeRel Matrix Topology

section gen
variable {F : Type*} [Field F] [ValuativeRel F]

/-- A diagonal matrix with unit entries. -/
def IsT (t : GL (Fin 3) F) : Prop :=
  ∃ d : Fin 3 → F, (∀ i, valuation F (d i) = 1) ∧ (t : Matrix (Fin 3) (Fin 3) F) = Matrix.diagonal d

/-- Units on the diagonal, `P^(e i j)` off the diagonal. -/
def Bx (w : F) (e : Fin 3 → Fin 3 → ℤ) (g : GL (Fin 3) F) : Prop :=
  (∀ i, valuation F ((g : Matrix (Fin 3) (Fin 3) F) i i) = 1) ∧
    ∀ i j, i ≠ j → I (valuation F) w (e i j) ((g : Matrix (Fin 3) (Fin 3) F) i j)

lemma I_unit {w x y : F} {m : ℤ} (hy : valuation F y = 1) (hx : I (valuation F) w m x) :
    I (valuation F) w m (x * y) := by
  unfold I at *; rwa [map_mul, hy, mul_one]

lemma isT_mk (d : Fin 3 → F) (hd : ∀ i, valuation F (d i) = 1) :
    ∃ t : GL (Fin 3) F, (t : Matrix (Fin 3) (Fin 3) F) = Matrix.diagonal d := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal d) ?_, rfl⟩
  rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  intro i _ h
  have := hd i
  rw [h, map_zero] at this; exact zero_ne_one this

variable {w : F} (hw : Unif w) {e : Fin 3 → Fin 3 → ℤ} (he : Adm e)

/-- `Bx = T · (1 + L)`. -/
lemma Bx.split {e' : Fin 3 → Fin 3 → ℤ} {g : GL (Fin 3) F} (hg : Bx w e' g) :
    ∃ t k : GL (Fin 3) F, IsT t ∧ Lat (valuation F) w e' ((k : Matrix (Fin 3) (Fin 3) F) - 1) ∧
      g = t * k := by
  obtain ⟨h1, h2⟩ := hg
  obtain ⟨t, ht⟩ := isT_mk (fun i => (g : Matrix (Fin 3) (Fin 3) F) i i) h1
  obtain ⟨t', ht'⟩ := isT_mk (fun i => ((g : Matrix (Fin 3) (Fin 3) F) i i)⁻¹)
    (fun i => by rw [map_inv₀, h1, inv_one])
  have h0 : ∀ i, (g : Matrix (Fin 3) (Fin 3) F) i i ≠ 0 := fun i h => by
    have := h1 i
    rw [h, map_zero] at this; exact zero_ne_one this
  have htt : t * t' = 1 := by
    apply Units.ext
    rw [Units.val_mul, ht, ht', Matrix.diagonal_mul_diagonal, Units.val_one, ← Matrix.diagonal_one]
    congr 1; ext i; exact mul_inv_cancel₀ (h0 i)
  refine ⟨t, t' * g, ⟨_, h1, ht⟩, fun i j => ?_, by rw [← mul_assoc, htt, one_mul]⟩
  rw [Matrix.sub_apply, Units.val_mul, ht', Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst hij
    rw [inv_mul_cancel₀ (h0 i), Matrix.one_apply_eq, sub_self]; exact I.zero
  · rw [Matrix.one_apply_ne hij, sub_zero, mul_comm]
    exact I_unit (by rw [map_inv₀, h1, inv_one]) (h2 i j hij)

/-- The two coordinates `(1,3)` and `(i,j)` of `1 + L` modulo the smaller lattice. -/
noncomputable def tau (hw : Unif w) (he : Adm e) (i j : Fin 3) (g : grp hw.1 hw.2.1 e he) :
    𝓀[F] × 𝓀[F] :=
  (rs (w * (((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) 0 2),
    rs (w ^ (-(e i j)) * (((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) i j))

/-- Conditions on the pair of positions. -/
structure Pos (w : F) (e : Fin 3 → Fin 3 → ℤ) (i j : Fin 3) : Prop where
  e02 : e 0 2 = -1
  ne' : ¬(i = 0 ∧ j = 2)
  q1 : ∀ X Y, Lat (valuation F) w e X → Lat (valuation F) w e Y → I (valuation F) w 0 ((X * Y) 0 2)
  q2 : ∀ X Y, Lat (valuation F) w e X → Lat (valuation F) w e Y →
    I (valuation F) w (e i j + 1) ((X * Y) i j)

include hw in
lemma I_scale {m : ℤ} {x : F} : I (valuation F) w 0 (w ^ (-m) * x) ↔ I (valuation F) w m x := by
  have h0 : 0 < valuation F w ^ m := zero_lt_iff.2 (zpow_ne_zero _ hw.1)
  unfold I
  rw [map_mul, map_zpow₀, _root_.zpow_neg, zpow_zero, inv_mul_le_iff₀ h0, mul_one]

include hw in
lemma I_scale1 {m : ℤ} {x : F} : I (valuation F) w 1 (w ^ (-m) * x) ↔ I (valuation F) w (m + 1) x := by
  have h0 : 0 < valuation F w ^ m := zero_lt_iff.2 (zpow_ne_zero _ hw.1)
  unfold I
  rw [map_mul, map_zpow₀, _root_.zpow_neg, inv_mul_le_iff₀ h0, ← zpow_add₀ hw.1]

lemma I_zero {x : F} : I (valuation F) w 0 x ↔ valuation F x ≤ 1 := by unfold I; rw [zpow_zero]

variable {i j : Fin 3}

include hw in
lemma tau_int1 (hP : Pos w e i j) {X : Matrix (Fin 3) (Fin 3) F} (hX : Lat (valuation F) w e X) :
    valuation F (w * X 0 2) ≤ 1 := by
  have h := hX 0 2
  rw [hP.e02] at h
  have := (I_scale hw (m := -1)).2 h
  rwa [neg_neg, zpow_one, I_zero] at this

include hw in
lemma tau_int2 {X : Matrix (Fin 3) (Fin 3) F} (hX : Lat (valuation F) w e X) :
    valuation F (w ^ (-(e i j)) * X i j) ≤ 1 := I_zero.1 ((I_scale hw).2 (hX i j))

lemma tau_fst (hP : Pos w e i j) (g : grp hw.1 hw.2.1 e he) : (tau hw he i j g).1 = 0 ↔
    I (valuation F) w 0 ((((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) 0 2) := by
  unfold tau
  rw [hw.rs_zero (tau_int1 hw hP g.2)]
  have := I_scale1 hw (m := -1) (x := (((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) 0 2)
  rwa [neg_neg, zpow_one] at this

lemma tau_snd (g : grp hw.1 hw.2.1 e he) : (tau hw he i j g).2 = 0 ↔
    I (valuation F) w (e i j + 1) ((((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) i j) := by
  unfold tau
  rw [hw.rs_zero (tau_int2 hw g.2), I_scale1 hw]

lemma tau_mul (hP : Pos w e i j) (g h : grp hw.1 hw.2.1 e he) :
    tau hw he i j (g * h) = tau hw he i j g + tau hw he i j h := by
  have e1 : (((g * h : grp hw.1 hw.2.1 e he) : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1 =
      (((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) +
      (((h : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) +
      (((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) *
      (((h : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) := by
    rw [Subgroup.coe_mul, Units.val_mul]; noncomm_ring
  have hg := g.2
  have hh := h.2
  change Lat _ _ _ _ at hg hh
  unfold tau
  rw [e1]
  set X := ((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1
  set Y := ((h : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1
  have key : ∀ a b c : F, valuation F a ≤ 1 → valuation F b ≤ 1 → I (valuation F) w 1 c →
      rs (a + b + c) = rs a + rs b := by
    intro a b c ha hb hc
    have hc1 : valuation F c ≤ 1 := I_zero.1 (hc.mono hw.1 hw.2.1.le (by norm_num))
    rw [rs_add (𝒪[F].add_mem ha hb) hc1, rs_add ha hb, (hw.rs_zero hc1).2 hc, add_zero]
  refine Prod.ext ?_ ?_
  · change rs (w * (X + Y + X * Y) 0 2) = rs (w * X 0 2) + rs (w * Y 0 2)
    rw [Matrix.add_apply, Matrix.add_apply, mul_add, mul_add]
    refine key _ _ _ (tau_int1 hw hP hg) (tau_int1 hw hP hh) ?_
    have := (I_scale1 hw (m := -1) (x := (X * Y) 0 2)).2 (hP.q1 X Y hg hh)
    rwa [neg_neg, zpow_one] at this
  · change rs (w ^ _ * (X + Y + X * Y) i j) = rs (w ^ _ * X i j) + rs (w ^ _ * Y i j)
    rw [Matrix.add_apply, Matrix.add_apply, mul_add, mul_add]
    exact key _ _ _ (tau_int2 hw hg) (tau_int2 hw hh) ((I_scale1 hw).2 (hP.q2 X Y hg hh))

lemma tau_sec (hP : Pos w e i j) : ∃ s, Sec (tau hw he i j) s := by
  have hw0 : w ≠ 0 := fun h => hw.1 (by rw [h, map_zero])
  have : ∀ q, ∃ k, tau hw he i j k = q := by
    rintro ⟨a, b⟩
    obtain ⟨x, hx, rfl⟩ := rs_surj a
    obtain ⟨y, hy, rfl⟩ := rs_surj b
    let X : Matrix (Fin 3) (Fin 3) F := Matrix.single 0 2 (x / w) + Matrix.single i j (w ^ e i j * y)
    have x02 : X 0 2 = x / w := by
      have : ¬(i = 0 ∧ j = 2) := hP.ne'
      simp [X, Matrix.single_apply, this]
    have xij : X i j = w ^ e i j * y := by
      have : ¬(0 = i ∧ 2 = j) := fun h => hP.ne' ⟨h.1.symm, h.2.symm⟩
      simp [X, Matrix.single_apply, this]
    have hX : Lat (valuation F) w e X := by
      refine Lat.add (fun k l => ?_) (fun k l => ?_)
      · rw [Matrix.single_apply]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          rw [hP.e02, ← I_scale hw, neg_neg, zpow_one, mul_div_cancel₀ _ hw0, I_zero]; exact hx
        · exact I.zero
      · rw [Matrix.single_apply]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          rw [← I_scale hw, ← mul_assoc, ← zpow_add₀ hw0, neg_add_cancel, zpow_zero, one_mul, I_zero]
          exact hy
        · exact I.zero
    obtain ⟨k, hk⟩ := lat_GL hw.1 hw.2.1 he (A := 1 + X) (by rwa [add_sub_cancel_left])
    refine ⟨k, ?_⟩
    unfold tau
    rw [hk, add_sub_cancel_left, x02, xij, mul_div_cancel₀ _ hw0, ← mul_assoc, ← zpow_add₀ hw0,
      neg_add_cancel, zpow_zero, one_mul]
  choose s hs using this
  exact ⟨s, tau_mul hw he hP, hs⟩

/-- Units act on the two coordinates. -/
lemma tau_tor (hP : Pos w e i j) {t : GL (Fin 3) F} {d : Fin 3 → F} (hd : ∀ i, valuation F (d i) = 1)
    (ht : (t : Matrix (Fin 3) (Fin 3) F) = Matrix.diagonal d) :
    Tor (tau hw he i j) t (rs (d 0 / d 2), rs (d i / d j)) := by
  intro g
  have h0 : ∀ i, d i ≠ 0 := fun i h => by
    have := hd i
    rw [h, map_zero] at this; exact zero_ne_one this
  have hg : Lat _ _ _ _ := g.2
  have hq : ∀ k l, valuation F (d k / d l) = 1 := fun k l => by rw [map_div₀, hd, hd, div_one]
  have ent : ∀ k l, (((t * g * t⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) k l =
      (((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) k l * (d k / d l) := by
    intro k l
    obtain ⟨t', ht'⟩ := isT_mk (fun i => (d i)⁻¹) (fun i => by rw [map_inv₀, hd, inv_one])
    have e1 : t⁻¹ = t' := by
      rw [inv_eq_iff_mul_eq_one]
      apply Units.ext
      rw [Units.val_mul, ht, ht', Matrix.diagonal_mul_diagonal, Units.val_one, ← Matrix.diagonal_one]
      congr 1; ext i; exact mul_inv_cancel₀ (h0 i)
    rw [e1, Matrix.sub_apply, Units.val_mul, Units.val_mul, ht, ht', Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.sub_apply]
    by_cases hkl : k = l
    · subst hkl
      have := h0 k
      rw [Matrix.one_apply_eq]; field_simp
    · rw [Matrix.one_apply_ne hkl]; ring
  have hm : t * g * t⁻¹ ∈ grp hw.1 hw.2.1 e he := by
    change Lat _ _ _ _
    intro k l
    rw [ent]; exact I_unit (hq k l) (hg k l)
  refine ⟨⟨_, hm⟩, by group, ?_⟩
  unfold tau
  refine Prod.ext ?_ ?_
  · change rs (w * _) = rs _ * rs (w * _)
    rw [ent, mul_comm (rs _), ← rs_mul (tau_int1 hw hP hg) (hq 0 2).le, mul_assoc]
  · change rs (w ^ _ * _) = rs _ * rs (w ^ _ * _)
    rw [ent, mul_comm (rs _), ← rs_mul (tau_int2 hw hg) (hq i j).le, mul_assoc]

end gen
end OMA326287

namespace OMA326287
open ValuativeRel Matrix Topology

section emb
variable {F : Type*} [Field F] [ValuativeRel F]

lemma rs_unit {x : F} (hx : valuation F x = 1) : rs x ≠ 0 := fun h => by
  rw [rs_zero_iff hx.le, hx] at h; exact lt_irrefl _ h

lemma rs_lift {a : 𝓀[F]} (ha : a ≠ 0) : ∃ x : F, valuation F x = 1 ∧ rs x = a := by
  obtain ⟨x, hx, rfl⟩ := rs_surj a
  refine ⟨x, le_antisymm hx (not_lt.1 fun h => ha ((rs_zero_iff hx).2 h)), rfl⟩

variable {w : F} (hw : Unif w) {e : Fin 3 → Fin 3 → ℤ} (he : Adm e) {i j : Fin 3}
  {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GL (Fin 3) F) V)

lemma rho_inj (t : GL (Fin 3) F) {v : V} (h : ρ t v = 0) : v = 0 := by
  have : ρ (t⁻¹ * t) v = 0 := by rw [map_mul, Module.End.mul_apply, h, map_zero]
  rwa [inv_mul_cancel, map_one] at this

variable [Fintype 𝓀[F]] [DecidableEq 𝓀[F]]

/-- Torus invariant vectors of `V^{H'}` are detected by the components `(1, c)`. -/
theorem fourier_gen (hP : Pos w e i j) {s : 𝓀[F] × 𝓀[F] → grp hw.1 hw.2.1 e he}
    (hs : Sec (tau hw he i j) s) {ψ' : AddChar 𝓀[F] ℂ} (hψ : ψ' ≠ 1) {v : V}
    (hT : ∀ t, IsT t → ρ t v = v) (hv : ∀ g, tau hw he i j g = 0 → ρ g v = v)
    (z1 : ∀ u : V, (∀ t, IsT t → ρ t u = u) → (∀ g, (tau hw he i j g).2 = 0 → ρ g u = u) → u = 0)
    (z2 : ∀ u : V, (∀ t, IsT t → ρ t u = u) → (∀ g, (tau hw he i j g).1 = 0 → ρ g u = u) → u = 0)
    (h1 : ∀ c : 𝓀[F], c ≠ 0 → PP ρ s ψ' (1, c) v = 0) : v = 0 := by
  have hq : ∀ {a b : F}, valuation F a = 1 → valuation F b = 1 → rs (a / b) ≠ 0 := fun ha hb =>
    rs_unit (by rw [map_div₀, ha, hb, div_one])
  refine fourier_zero ρ hs ψ' hψ hv (z1 _ ?_ ?_) (z2 _ ?_ ?_) ?_
  · intro t ht
    obtain ⟨d, hd, htd⟩ := id ht
    exact sum_left_tor ρ hs hv (hq (hd _) (hd _)) (tau_tor hw he hP hd htd) (hT t ht)
  · exact fun g hg => sum_left_fix ρ hs hv g hg
  · intro t ht
    obtain ⟨d, hd, htd⟩ := id ht
    exact sum_right_tor ρ hs hv (hq (hd _) (hd _)) (tau_tor hw he hP hd htd) (hT t ht)
  · exact fun g hg => sum_right_fix ρ hs hv g hg
  · rintro ⟨x, y⟩ hx hy
    obtain ⟨a, ha, rfl⟩ := rs_lift hx
    have hd : ∀ i, valuation F ((![a, 1, 1] : Fin 3 → F) i) = 1 := by
      intro i; fin_cases i <;> simp [ha]
    obtain ⟨t, ht⟩ := isT_mk _ hd
    have h2 := hq (hd i) (hd j)
    have h3 := PP_tor ρ hs ψ' hv (hq (hd 0) (hd 2)) h2 (tau_tor hw he hP hd ht)
      (hT t ⟨_, hd, ht⟩) (1, y / rs ((![a, 1, 1] : Fin 3 → F) i / (![a, 1, 1] : Fin 3 → F) j))
    rw [h1 _ (div_ne_zero hy h2)] at h3
    have h4 := rho_inj ρ t h3
    simp only [one_mul, div_mul_cancel₀ _ h2] at h4
    have e1 : (![a, 1, 1] : Fin 3 → F) 0 / (![a, 1, 1] : Fin 3 → F) 2 = a := by simp
    rwa [e1] at h4

/-- The component `(1, c)` is an eigenvector. -/
theorem PP_char (hP : Pos w e i j) {s : 𝓀[F] × 𝓀[F] → grp hw.1 hw.2.1 e he}
    (hs : Sec (tau hw he i j) s) {ψ' : AddChar 𝓀[F] ℂ} {ψ : AddChar F ℂ}
    (hψ : ∀ c : F, valuation F c ≤ 1 → ψ' (rs c) = ψ (c / w)) {v : V}
    (hv : ∀ g, tau hw he i j g = 0 → ρ g v = v) {c : F} (hc : valuation F c ≤ 1)
    (g : grp hw.1 hw.2.1 e he) :
    ρ g (PP ρ s ψ' (1, rs c) v) =
      ψ ((((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) 0 2 + c * w ^ (-(e i j + 1)) *
        (((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) i j) • PP ρ s ψ' (1, rs c) v := by
  have hw0 : w ≠ 0 := fun h => hw.1 (by rw [h, map_zero])
  rw [PP_eig ρ hs ψ' hv]
  congr 1
  unfold tau
  have a1 := tau_int1 hw hP g.2
  have a2 := tau_int2 hw (i := i) (j := j) g.2
  have a3 : valuation F (c * (w ^ (-(e i j)) *
      (((g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1) i j)) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' hc a2
  change ψ' (1 * rs _ + rs c * rs _) = _
  rw [one_mul, ← rs_mul hc a2, ← rs_add a1 a3, hψ _ (𝒪[F].add_mem a1 a3)]
  congr 1
  rw [neg_add, zpow_add₀ hw0, _root_.zpow_neg_one]; field_simp

omit [Fintype 𝓀[F]] [DecidableEq 𝓀[F]] in
/-- `T` and `1 + L'` generate `Bx`. -/
lemma fix_Bx {e' : Fin 3 → Fin 3 → ℤ} {u : V} (hT : ∀ t, IsT t → ρ t u = u)
    (hL : ∀ k : GL (Fin 3) F, Lat (valuation F) w e' ((k : Matrix (Fin 3) (Fin 3) F) - 1) → ρ k u = u)
    (g : GL (Fin 3) F) (hg : Bx w e' g) : ρ g u = u := by
  obtain ⟨t, k, ht, hk, rfl⟩ := hg.split
  rw [map_mul, Module.End.mul_apply, hL k hk, hT t ht]

omit [Fintype 𝓀[F]] [DecidableEq 𝓀[F]] in
lemma isT_Bx {e' : Fin 3 → Fin 3 → ℤ} {t : GL (Fin 3) F} (ht : IsT t) : Bx w e' t := by
  obtain ⟨d, hd, h⟩ := ht
  refine ⟨fun i => by rw [h, Matrix.diagonal_apply_eq]; exact hd i, fun i j hij => ?_⟩
  rw [h, Matrix.diagonal_apply_ne _ hij]; exact I.zero

include hw in
omit [Fintype 𝓀[F]] [DecidableEq 𝓀[F]] in
lemma lat_Bx {e' : Fin 3 → Fin 3 → ℤ} (h1 : ∀ i, e' i i = 1) {k : GL (Fin 3) F}
    (hk : Lat (valuation F) w e' ((k : Matrix (Fin 3) (Fin 3) F) - 1)) : Bx w e' k := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have h := hk i i
    rw [h1, Matrix.sub_apply, Matrix.one_apply_eq] at h
    have h2 : valuation F ((k : Matrix (Fin 3) (Fin 3) F) i i - 1) < valuation F 1 := by
      rw [map_one, ← zpow_zero (valuation F w), hw.lt_iff]; exact h
    have h3 := (valuation F).map_add_eq_of_lt_left h2
    rwa [add_sub_cancel, map_one] at h3
  · have h := hk i j
    rwa [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero] at h

/-- Exponent patterns: `e₁₃ = a`, `e₃₁ = b`, `e₃₂ = c`. -/
def eL (a b c : ℤ) : Fin 3 → Fin 3 → ℤ := ![![1, 0, a], ![1, 1, 0], ![b, c, 1]]

lemma eL_diag (a b c : ℤ) (i : Fin 3) : eL a b c i i = 1 := by fin_cases i <;> rfl

lemma eB_eq (n : ℤ) : eB n = eL (-1) (n + 1) n := rfl
lemma eA_eq (n : ℤ) : eA n = eL (-1) (n + 1) (n + 1) := rfl

omit [Fintype 𝓀[F]] [DecidableEq 𝓀[F]] in
/-- Improve the three variable entries of a lattice element. -/
lemma lat_eL {a b c a' b' c' : ℤ} {X : Matrix (Fin 3) (Fin 3) F} (hX : Lat (valuation F) w (eL a b c) X)
    (h1 : I (valuation F) w a' (X 0 2)) (h2 : I (valuation F) w b' (X 2 0))
    (h3 : I (valuation F) w c' (X 2 1)) : Lat (valuation F) w (eL a' b' c') X := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact hX 0 0
  · exact hX 0 1
  · exact h1
  · exact hX 1 0
  · exact hX 1 1
  · exact hX 1 2
  · exact h2
  · exact h3
  · exact hX 2 2

omit [Fintype 𝓀[F]] [DecidableEq 𝓀[F]] in
include hw in
lemma pos_B {n : ℤ} (hn : 1 ≤ n) : Pos w (eB n) 2 1 := by
  have mul : ∀ {k l m : ℤ} {a b : F}, I (valuation F) w k a → I (valuation F) w l b → m ≤ k + l →
      I (valuation F) w m (a * b) := fun ha hb hm => (ha.mul hw.1 hb).mono hw.1 hw.2.1.le hm
  refine ⟨rfl, by decide, fun X Y hX hY => ?_, fun X Y hX hY => ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_three]
    exact ((mul (hX 0 0) (hY 0 2) (by simp [eB])).add (mul (hX 0 1) (hY 1 2) (by simp [eB]))).add
      (mul (hX 0 2) (hY 2 2) (by simp [eB]))
  · rw [Matrix.mul_apply, Fin.sum_univ_three]
    exact ((mul (hX 2 0) (hY 0 1) (by simp [eB])).add
      (mul (hX 2 1) (hY 1 1) (by simp [eB]))).add (mul (hX 2 2) (hY 2 1) (by simp [eB]))

end emb

section caseB
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Case B of (2): the space of `H_{2n}`-fixed vectors is at most a line. -/
theorem dim_B {w : F} (hw : Unif w) {n : ℤ} (hn : 1 ≤ n)
    (ψ : AddChar F ℂ) (h1 : ∀ x ∈ 𝒪[F], ψ x = 1)
    (hψ : ∀ x : F, (∀ c ∈ 𝒪[F], ψ (c * x) = 1) → x ∈ 𝒪[F])
    (ρ : Representation ℂ (GL (Fin 3) F) V)
    (hsm : ∀ v : V, {g : GL (Fin 3) F | ρ g v = v} ∈ 𝓝 1)
    (hirr : ∀ W : Submodule ℂ V, (∀ g : GL (Fin 3) F, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (z1 : ∀ u : V, (∀ g, Bx w (eL (-1) (n + 1) (n + 1)) g → ρ g u = u) → u = 0)
    (z2 : ∀ u : V, (∀ g, Bx w (eL 0 (n + 1) n) g → ρ g u = u) → u = 0)
    (x y : V) (hx : ∀ g, Bx w (eL 0 (n + 1) (n + 1)) g → ρ g x = x)
    (hy : ∀ g, Bx w (eL 0 (n + 1) (n + 1)) g → ρ g y = y) (hx0 : x ≠ 0) : ∃ c : ℂ, y = c • x := by
  classical
  have := Fintype.ofFinite 𝓀[F]
  have hw0 : w ≠ 0 := fun h => hw.1 (by rw [h, map_zero])
  have hP := pos_B hw hn
  have he := eB_adm hn
  obtain ⟨s, hs⟩ := tau_sec hw he hP
  obtain ⟨ψ', hψ', hψψ⟩ := exists_psibar hw ψ h1 hψ
  have hT : ∀ v : V, (∀ g, Bx w (eL 0 (n + 1) (n + 1)) g → ρ g v = v) → ∀ t, IsT t → ρ t v = v :=
    fun v hv t ht => hv t (isT_Bx ht)
  have hv0 : ∀ v : V, (∀ g, Bx w (eL 0 (n + 1) (n + 1)) g → ρ g v = v) →
      ∀ g, tau hw he 2 1 g = 0 → ρ g v = v := by
    intro v hv g hg
    refine hv g (lat_Bx hw (eL_diag _ _ _) (lat_eL (a := -1) (b := n + 1) (c := n) g.2 ?_ (g.2 2 0) ?_))
    · exact (tau_fst hw he hP g).1 (by rw [hg]; rfl)
    · exact (tau_snd hw he g).1 (by rw [hg]; rfl)
  -- the `(1,1)` component is injective
  have inj : ∀ v : V, (∀ g, Bx w (eL 0 (n + 1) (n + 1)) g → ρ g v = v) →
      PP ρ s ψ' (1, rs 1) v = 0 → v = 0 := by
    intro v hv h0
    refine fourier_gen hw he ρ hP hs hψ' (hT v hv) (hv0 v hv) ?_ ?_ ?_
    · intro u hu1 hu2
      refine z1 u (fix_Bx ρ hu1 fun k hk => ?_)
      have hk' : Lat (valuation F) w (eB n) ((k : Matrix (Fin 3) (Fin 3) F) - 1) :=
        lat_eL hk (hk 0 2) (hk 2 0) ((hk 2 1).mono hw.1 hw.2.1.le (by simp [eL]))
      exact hu2 ⟨k, hk'⟩ ((tau_snd hw he _).2 (hk 2 1))
    · intro u hu1 hu2
      refine z2 u (fix_Bx ρ hu1 fun k hk => ?_)
      have hk' : Lat (valuation F) w (eB n) ((k : Matrix (Fin 3) (Fin 3) F) - 1) :=
        lat_eL hk ((hk 0 2).mono hw.1 hw.2.1.le (by simp [eL])) (hk 2 0) (hk 2 1)
      exact hu2 ⟨k, hk'⟩ ((tau_fst hw he hP _).2 (hk 0 2))
    · intro c hc
      obtain ⟨a, ha, rfl⟩ := rs_lift hc
      have hd : ∀ i, valuation F ((![1, a⁻¹, 1] : Fin 3 → F) i) = 1 := by
        intro i; fin_cases i <;> simp [ha]
      obtain ⟨t, ht⟩ := isT_mk _ hd
      have e1 : (![1, a⁻¹, 1] : Fin 3 → F) 0 / (![1, a⁻¹, 1] : Fin 3 → F) 2 = 1 := by simp
      have e2 : (![1, a⁻¹, 1] : Fin 3 → F) 2 / (![1, a⁻¹, 1] : Fin 3 → F) 1 = a := by simp
      have h2 := tau_tor hw he hP hd ht
      rw [e1, e2] at h2
      have h3 := PP_tor ρ hs ψ' (hv0 v hv) (c := (rs 1, rs a)) (rs_unit (by simp)) (rs_unit ha) h2
        (hT v hv t ⟨_, hd, ht⟩) (1, 1)
      rw [rs_one] at h3 h0
      rw [h0] at h3
      simpa using rho_inj ρ t h3
  have hh : valuation F (w ^ (-(n + 1))) = valuation F w ^ (-(n + 1)) := map_zpow₀ _ _ _
  have h11 : valuation F (1 : F) = valuation F w ^ (0 : ℤ) := by simp
  have eig : ∀ v : V, (∀ g, Bx w (eL 0 (n + 1) (n + 1)) g → ρ g v = v) →
      ∀ k : grp hw.1 hw.2.1 (eB n) (eB_adm hn), ρ k (PP ρ s ψ' (1, rs 1) v) =
        (chi hw.1 hw.2.1 (eB_adm hn) (pair_B hw.1 hw.2.1.le hn h11 hh) ψ h1 k).val •
          PP ρ s ψ' (1, rs 1) v := by
    intro v hv k
    rw [PP_char hw he ρ hP hs hψψ (hv0 v hv) (by simp) k, chi_apply]
    congr 2
    generalize ((k : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1 = Z
    have : eB n 2 1 = n := rfl
    rw [this]
    simp [Matrix.trace_fin_three, Matrix.vecMul, dotProduct, Fin.sum_univ_three, add_comm]
  obtain ⟨c, hc⟩ := line_B hw.1 hw.2.1 hn h11 hh ψ h1 hψ ρ hsm hirr _ _ (eig x hx) (eig y hy)
    fun h => hx0 (inj x hx h)
  refine ⟨c, sub_eq_zero.1 (inj (y - c • x) (fun g hg => ?_) ?_)⟩
  · rw [map_sub, map_smul, hx g hg, hy g hg]
  · rw [map_sub, map_smul, hc, sub_self]

end caseB
end OMA326287

namespace OMA326287
open ValuativeRel Matrix Topology

section fix
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Contractions of the ring of integers have a fixed point. -/
lemma fix_point {w : F} (hw : Unif w) (Φ : F → F) (hc : Continuous Φ)
    (h0 : ∀ z, I (valuation F) w 0 z → I (valuation F) w 0 (Φ z))
    (h1 : ∀ a b (k : ℕ), I (valuation F) w 0 a → I (valuation F) w 0 b → I (valuation F) w k (a - b) →
      I (valuation F) w (k + 1 : ℤ) (Φ a - Φ b)) : ∃ z, I (valuation F) w 0 z ∧ Φ z = z := by
  let t : ℕ → Set F := fun k => {z | I (valuation F) w 0 z} ∩ {z | I (valuation F) w k (Φ z - z)}
  have cl : ∀ k : ℤ, IsClosed {z : F | I (valuation F) w k z} := fun k =>
    (IsNonarchimedeanLocalField.isCompact_closedBall F _).isClosed
  have cl3 : ∀ k : ℤ, IsClosed {z : F | I (valuation F) w k (Φ z - z)} := fun k =>
    (cl k).preimage (hc.sub continuous_id)
  have cl2 : ∀ k : ℕ, IsClosed (t k) := fun k =>
    (cl 0).inter (cl3 k)
  have it : ∀ k : ℕ, I (valuation F) w 0 (Φ^[k] 0) ∧
      I (valuation F) w k (Φ (Φ^[k] 0) - Φ^[k] 0) := by
    intro k
    induction k with
    | zero => exact ⟨I.zero, by simpa using h0 0 I.zero⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨h0 _ ih.1, by push_cast; exact h1 _ _ k (h0 _ ih.1) ih.1 ih.2⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun k z hz => ⟨hz.1, hz.2.mono hw.1 hw.2.1.le (by push_cast; omega)⟩)
    (fun k => ⟨_, it k⟩)
    ((IsNonarchimedeanLocalField.isCompact_closedBall F _).inter_right (cl3 0)) cl2
  rw [Set.mem_iInter] at hz
  refine ⟨z, (hz 0).1, sub_eq_zero.1 ?_⟩
  by_contra hne
  obtain ⟨k, hk⟩ := hw.2.2 _ hne
  have h2 : valuation F (Φ z - z) ≤ valuation F w ^ ((k.natAbs + 1 : ℕ) : ℤ) := (hz (k.natAbs + 1)).2
  rw [hk, zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 hw.1) hw.2.1] at h2
  omega

/-- A small root of the characteristic polynomial. -/
lemma small_root {w : F} (hw : Unif w) {n : ℤ} (hn : 1 ≤ n) {t c d : F}
    (ht : I (valuation F) w (-1) t) (hc : valuation F c = valuation F w ^ (-(n + 2)))
    (hd : I (valuation F) w (-(n + 3)) d) :
    ∃ l, I (valuation F) w (-1) l ∧ l ^ 3 - t * l ^ 2 + c * l - d = 0 := by
  have hw0 : w ≠ 0 := fun h => hw.1 (by rw [h, map_zero])
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hc; exact zpow_ne_zero _ hw.1 hc.symm
  have mul : ∀ {k l m : ℤ} {a b : F}, I (valuation F) w k a → I (valuation F) w l b → m ≤ k + l →
      I (valuation F) w m (a * b) := fun ha hb hm => (ha.mul hw.1 hb).mono hw.1 hw.2.1.le hm
  have div : ∀ {k l m : ℤ} {a b : F}, I (valuation F) w k a → valuation F b = valuation F w ^ l →
      m ≤ k - l → I (valuation F) w m (a / b) :=
    fun ha hb hm => (ha.div hw.1 hb).mono hw.1 hw.2.1.le hm
  have w1 : valuation F w = valuation F w ^ (1 : ℤ) := (zpow_one _).symm
  have w2 : valuation F (w ^ 2) = valuation F w ^ (2 : ℤ) := by rw [map_pow]; norm_cast
  have A0 : ∀ z, I (valuation F) w 0 z → I (valuation F) w 0 ((d * w - z ^ 3 / w ^ 2 + t * z ^ 2 / w) / c) := by
    intro z hz
    have z2 : I (valuation F) w 0 (z ^ 2) := by rw [pow_two]; exact mul hz hz (by norm_num)
    have z3 : I (valuation F) w 0 (z ^ 3) := by rw [pow_succ]; exact mul z2 hz (by norm_num)
    refine div (k := -(n + 2)) ?_ hc (by omega)
    exact ((mul hd (I.of_eq w1) (by omega)).sub (div z3 w2 (by omega))).add
      (div (mul ht z2 (m := -1) (by omega)) w1 (by omega))
  have A1 : ∀ a b (k : ℕ), I (valuation F) w 0 a → I (valuation F) w 0 b → I (valuation F) w k (a - b) →
      I (valuation F) w (k + 1 : ℤ) ((d * w - a ^ 3 / w ^ 2 + t * a ^ 2 / w) / c - (d * w - b ^ 3 / w ^ 2 + t * b ^ 2 / w) / c) := by
    intro a b k ha hb hab
    have e : (d * w - a ^ 3 / w ^ 2 + t * a ^ 2 / w) / c - (d * w - b ^ 3 / w ^ 2 + t * b ^ 2 / w) / c =
        (a - b) * (t * (a + b) / w - (a * a + a * b + b * b) / w ^ 2) / c := by field_simp; ring
    change I (valuation F) w _ ((d * w - a ^ 3 / w ^ 2 + t * a ^ 2 / w) / c -
      (d * w - b ^ 3 / w ^ 2 + t * b ^ 2 / w) / c)
    rw [e]
    refine div (k := k - 2) (mul hab (l := -2) ?_ (by omega)) hc (by omega)
    exact (div (mul ht (ha.add hb) (m := -1) (by omega)) w1 (by omega)).sub
      (div (((mul ha ha (m := 0) (by omega)).add (mul ha hb (by omega))).add (mul hb hb (by omega)))
        w2 (by omega))
  obtain ⟨z, hz, hΦ⟩ := fix_point hw (fun z => (d * w - z ^ 3 / w ^ 2 + t * z ^ 2 / w) / c)
    (by fun_prop) A0 A1
  refine ⟨z / w, div hz w1 (by norm_num), ?_⟩
  have e : d * w - z ^ 3 / w ^ 2 + t * z ^ 2 / w = z * c := (div_eq_iff hc0).1 hΦ
  have e2 : d = (z * c + z ^ 3 / w ^ 2 - t * z ^ 2 / w) / w := by
    rw [eq_div_iff hw0]; linear_combination e
  rw [e2]; field_simp; ring

end fix

section nf
variable {F : Type*} [Field F] [ValuativeRel F] {w : F} {n : ℤ} {x h : F}

/-- Entries of `y ∈ β + L*` in case A. -/
structure EntA (w : F) (n : ℤ) (x h : F) (y : Matrix (Fin 3) (Fin 3) F) : Prop where
  y00 : I (valuation F) w (-1) (y 0 0)
  y01 : I (valuation F) w (-1) (y 0 1)
  y02 : I (valuation F) w (-(n + 1)) (y 0 2 - h)
  y10 : I (valuation F) w 0 (y 1 0)
  y11 : I (valuation F) w (-1) (y 1 1)
  y12 : I (valuation F) w (-(n + 1)) (y 1 2)
  y20 : I (valuation F) w 1 (y 2 0 - x)
  y21 : I (valuation F) w 0 (y 2 1)
  y22 : I (valuation F) w (-1) (y 2 2)

lemma EntA.of {y : Matrix (Fin 3) (Fin 3) F} (hy : DualA (valuation F) w n x h y) : EntA w n x h y where
  y00 := by simpa [eA] using hy 0 0
  y01 := by simpa [eA] using hy 0 1
  y02 := by simpa [eA] using hy 0 2
  y10 := by simpa [eA] using hy 1 0
  y11 := by simpa [eA] using hy 1 1
  y12 := by simpa [eA] using hy 1 2
  y20 := by simpa [eA] using hy 2 0
  y21 := by simpa [eA] using hy 2 1
  y22 := by simpa [eA] using hy 2 2

lemma EntA.dual {y : Matrix (Fin 3) (Fin 3) F} (hy : EntA w n x h y) : DualA (valuation F) w n x h y := by
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [eA] using hy.y00
  · simpa [eA] using hy.y01
  · simpa [eA] using hy.y02
  · simpa [eA] using hy.y10
  · simpa [eA] using hy.y11
  · simpa [eA] using hy.y12
  · simpa [eA] using hy.y20
  · simpa [eA] using hy.y21
  · simpa [eA] using hy.y22

lemma EntA.shift {y : Matrix (Fin 3) (Fin 3) F} (hy : EntA w n x h y) {l : F}
    (hl : I (valuation F) w (-1) l) : EntA w n x h (y - l • (1 : Matrix (Fin 3) (Fin 3) F)) where
  y00 := by simpa using hy.y00.sub hl
  y01 := by simpa using hy.y01
  y02 := by simpa using hy.y02
  y10 := by simpa using hy.y10
  y11 := by simpa using hy.y11.sub hl
  y12 := by simpa using hy.y12
  y20 := by simpa using hy.y20
  y21 := by simpa using hy.y21
  y22 := by simpa using hy.y22.sub hl

variable (hw : valuation F w ≠ 0) (hw1 : valuation F w < 1) (hn : 1 ≤ n)
  (hx : valuation F x = valuation F w ^ (0 : ℤ)) (hh : valuation F h = valuation F w ^ (-(n + 2)))
include hw hw1 hn hx hh

lemma EntA.minor {y : Matrix (Fin 3) (Fin 3) F} (hy : EntA w n x h y) :
    I (valuation F) w (-(n + 1)) (y 0 0 * y 2 2 - y 0 2 * y 2 0 + h * x) := by
  have mul : ∀ {k l m : ℤ} {a b : F}, I (valuation F) w k a → I (valuation F) w l b → m ≤ k + l →
      I (valuation F) w m (a * b) := fun ha hb hm => (ha.mul hw hb).mono hw hw1.le hm
  have y20' : I (valuation F) w 0 (y 2 0) := I.of_sub hw hw1.le hy.y20 (I.of_eq hx) (by norm_num)
  have e : y 0 0 * y 2 2 - y 0 2 * y 2 0 + h * x =
      y 0 0 * y 2 2 - ((y 0 2 - h) * y 2 0 + h * (y 2 0 - x)) := by ring
  rw [e]
  exact (mul hy.y00 hy.y22 (by omega)).sub
    ((mul hy.y02 y20' (by omega)).add (mul (I.of_eq hh) hy.y20 (by omega)))

lemma EntA.c2 {y : Matrix (Fin 3) (Fin 3) F} (hy : EntA w n x h y) :
    I (valuation F) w (-(n + 1)) (c2 y + h * x) := by
  have mul : ∀ {k l m : ℤ} {a b : F}, I (valuation F) w k a → I (valuation F) w l b → m ≤ k + l →
      I (valuation F) w m (a * b) := fun ha hb hm => (ha.mul hw hb).mono hw hw1.le hm
  have e : OMA326287.c2 y + h * x = (y 0 0 * y 1 1 - y 0 1 * y 1 0 + (y 1 1 * y 2 2 - y 1 2 * y 2 1)) +
      (y 0 0 * y 2 2 - y 0 2 * y 2 0 + h * x) := by unfold OMA326287.c2; ring
  rw [e]
  exact (((mul hy.y00 hy.y11 (by omega)).sub (mul hy.y01 hy.y10 (by omega))).add
    ((mul hy.y11 hy.y22 (by omega)).sub (mul hy.y12 hy.y21 (by omega)))).add
    (hy.minor hw hw1 hn hx hh)

/-- An element of `-h x + P^{-(n+1)}` has the valuation of `h x`. -/
lemma val_near {a : F} (ha : I (valuation F) w (-(n + 1)) (a + h * x)) :
    valuation F a = valuation F w ^ (-(n + 2)) := by
  have hhx : valuation F (-(h * x)) = valuation F w ^ (-(n + 2)) := by
    rw [Valuation.map_neg, map_mul, hh, hx, zpow_zero, mul_one]
  have h1 : valuation F (a + h * x) < valuation F (-(h * x)) := by
    rw [hhx]
    exact lt_of_le_of_lt ha ((zpow_lt_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 hw) hw1).2 (by omega))
  have h2 := (valuation F).map_add_eq_of_lt_left h1
  rwa [neg_add_cancel_comm_assoc, hhx] at h2

lemma EntA.det {y : Matrix (Fin 3) (Fin 3) F} (hy : EntA w n x h y) :
    I (valuation F) w (-(n + 3)) y.det := by
  have mul : ∀ {k l m : ℤ} {a b : F}, I (valuation F) w k a → I (valuation F) w l b → m ≤ k + l →
      I (valuation F) w m (a * b) := fun ha hb hm => (ha.mul hw hb).mono hw hw1.le hm
  have y20' : I (valuation F) w 0 (y 2 0) := I.of_sub hw hw1.le hy.y20 (I.of_eq hx) (by norm_num)
  have y02' : I (valuation F) w (-(n + 2)) (y 0 2) := I.of_sub hw hw1.le hy.y02 (I.of_eq hh) (by omega)
  rw [Matrix.det_fin_three]
  exact (((((mul (mul hy.y00 hy.y11 le_rfl) hy.y22 (by omega)).sub
    (mul (mul hy.y00 hy.y12 le_rfl) hy.y21 (by omega))).sub
    (mul (mul hy.y01 hy.y10 le_rfl) hy.y22 (by omega))).add
    (mul (mul hy.y01 hy.y12 le_rfl) y20' (by omega))).add
    (mul (mul y02' hy.y10 le_rfl) hy.y21 (by omega))).sub
    (mul (mul y02' hy.y11 le_rfl) y20' (by omega))

/-- The kernel vector of a singular element of `β + L*`. -/
lemma EntA.ker {y : Matrix (Fin 3) (Fin 3) F} (hy : EntA w n x h y) (hd : y.det = 0) :
    ∃ u : Fin 3 → F, I (valuation F) w 0 (u 0) ∧ I (valuation F) w (n + 1) (u 2) ∧
      y 0 0 * u 0 + y 0 1 + y 0 2 * u 2 = 0 ∧ y 1 0 * u 0 + y 1 1 + y 1 2 * u 2 = 0 ∧
      y 2 0 * u 0 + y 2 1 + y 2 2 * u 2 = 0 := by
  have mul : ∀ {k l m : ℤ} {a b : F}, I (valuation F) w k a → I (valuation F) w l b → m ≤ k + l →
      I (valuation F) w m (a * b) := fun ha hb hm => (ha.mul hw hb).mono hw hw1.le hm
  have div : ∀ {k l m : ℤ} {a b : F}, I (valuation F) w k a → valuation F b = valuation F w ^ l →
      m ≤ k - l → I (valuation F) w m (a / b) :=
    fun ha hb hm => (ha.div hw hb).mono hw hw1.le hm
  have y20' : I (valuation F) w 0 (y 2 0) := I.of_sub hw hw1.le hy.y20 (I.of_eq hx) (by norm_num)
  have y02' : I (valuation F) w (-(n + 2)) (y 0 2) := I.of_sub hw hw1.le hy.y02 (I.of_eq hh) (by omega)
  set Δ := y 0 0 * y 2 2 - y 0 2 * y 2 0 with hΔ
  have vΔ : valuation F Δ = valuation F w ^ (-(n + 2)) :=
    val_near hw hw1 hn hx hh (hy.minor hw hw1 hn hx hh)
  have hΔ0 : Δ ≠ 0 := by
    intro h0; rw [h0, map_zero] at vΔ; exact zpow_ne_zero _ hw vΔ.symm
  refine ⟨![(y 0 2 * y 2 1 - y 0 1 * y 2 2) / Δ, 1, (y 2 0 * y 0 1 - y 0 0 * y 2 1) / Δ], ?_, ?_, ?_⟩
  · exact div (k := -(n + 2)) ((mul y02' hy.y21 (by omega)).sub (mul hy.y01 hy.y22 (by omega))) vΔ
      (by omega)
  · exact div (k := -1) ((mul y20' hy.y01 (by omega)).sub (mul hy.y00 hy.y21 (by omega))) vΔ
      (by omega)
  · rw [Matrix.det_fin_three] at hd
    simp only [Matrix.cons_val_zero, Matrix.cons_val]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
    · rw [hΔ]; ring
    · rw [hΔ]; linear_combination hd
    · rw [hΔ]; ring

end nf
end OMA326287

namespace OMA326287
open ValuativeRel Matrix Topology

section lineA
variable {F : Type*} [Field F] [ValuativeRel F] {w : F} {n : ℤ} {x h : F}

open Classical in
/-- Normal form of case A as a function of the characteristic polynomial. -/
noncomputable def SA (w x h t c d : F) : Matrix (Fin 3) (Fin 3) F :=
  if H : ∃ l, I (valuation F) w (-1) l ∧ l ^ 3 - t * l ^ 2 + c * l - d = 0 then
    H.choose • (1 : Matrix (Fin 3) (Fin 3) F) +
      sA x h (t - 3 * H.choose) (c - 2 * H.choose * t + 3 * H.choose ^ 2) else 0

omit [ValuativeRel F] in
lemma shift_inv (y : Matrix (Fin 3) (Fin 3) F) (l : F) :
    (y - l • (1 : Matrix (Fin 3) (Fin 3) F)).trace = y.trace - 3 * l ∧
    c2 (y - l • (1 : Matrix (Fin 3) (Fin 3) F)) = c2 y - 2 * l * y.trace + 3 * l ^ 2 ∧
    (y - l • (1 : Matrix (Fin 3) (Fin 3) F)).det =
      -(l ^ 3 - y.trace * l ^ 2 + c2 y * l - y.det) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Matrix.trace_fin_three]; ring
  · simp [Matrix.trace_fin_three, c2]; ring
  · simp [Matrix.trace_fin_three, c2, Matrix.det_fin_three]; ring

lemma entA_of_dual (hw : Unif w) {y : Matrix (Fin 3) (Fin 3) F}
    (hy : InDual w (eA n) !![0, 0, h; 0, 0, 0; x, 0, 0] y) : EntA w n x h y :=
  EntA.of fun i j => hy.entry (fun h0 => hw.1 (by rw [h0, map_zero])) i j

/-- `Pair` for case A. -/
lemma pair_A (hw : Unif w) (hn : 1 ≤ n)
    (hx : valuation F x = valuation F w ^ (0 : ℤ)) (hh : valuation F h = valuation F w ^ (-(n + 2))) :
    Pair w (eA n) !![0, 0, h; 0, 0, 0; x, 0, 0] := by
  intro X Y hX hY
  have mul : ∀ {k l m : ℤ} {a b : F}, I (valuation F) w k a → I (valuation F) w l b → m ≤ k + l →
      I (valuation F) w m (a * b) := fun ha hb hm => (ha.mul hw.1 hb).mono hw.1 hw.2.1.le hm
  have a02 : I (valuation F) w 0 ((X * Y) 0 2) := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    exact ((mul (hX 0 0) (hY 0 2) (by simp [eA])).add (mul (hX 0 1) (hY 1 2) (by simp [eA]))).add
      (mul (hX 0 2) (hY 2 2) (by simp [eA]))
  have a20 : I (valuation F) w (n + 2) ((X * Y) 2 0) := by
    have x20 : I (valuation F) w (n + 1) (X 2 0) := hX 2 0
    have x21 : I (valuation F) w (n + 1) (X 2 1) := hX 2 1
    have x22 : I (valuation F) w 1 (X 2 2) := hX 2 2
    have y00 : I (valuation F) w 1 (Y 0 0) := hY 0 0
    have y10 : I (valuation F) w 1 (Y 1 0) := hY 1 0
    have y20 : I (valuation F) w (n + 1) (Y 2 0) := hY 2 0
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    exact ((mul x20 y00 (by omega)).add (mul x21 y10 (by omega))).add (mul x22 y20 (by omega))
  have e1 : (!![0, 0, h; 0, 0, 0; x, 0, 0] * (X * Y)).trace =
      h * (X * Y) 2 0 + x * (X * Y) 0 2 := by
    generalize X * Y = Z
    simp [Matrix.trace_fin_three, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  rw [e1]
  have r : I (valuation F) w 0 (h * (X * Y) 2 0 + x * (X * Y) 0 2) :=
    (mul (I.of_eq hh) a20 (by omega)).add (mul (I.of_eq hx) a02 (by omega))
  unfold I at r
  rwa [zpow_zero] at r

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F] (hw : Unif w) (hn : 1 ≤ n)
  (hx : valuation F x = valuation F w ^ (0 : ℤ)) (hh : valuation F h = valuation F w ^ (-(n + 2)))
include hw hn hx hh

/-- Unfolding `SA` at an element of `β + L*`. -/
lemma SA_spec {y : Matrix (Fin 3) (Fin 3) F} (hy : EntA w n x h y) :
    ∃ l, I (valuation F) w (-1) l ∧ (y - l • (1 : Matrix (Fin 3) (Fin 3) F)).det = 0 ∧
      SA w x h y.trace (c2 y) y.det = l • (1 : Matrix (Fin 3) (Fin 3) F) +
        sA x h (y - l • (1 : Matrix (Fin 3) (Fin 3) F)).trace
          (c2 (y - l • (1 : Matrix (Fin 3) (Fin 3) F))) := by
  have H := small_root hw hn (t := y.trace) (c := c2 y) (d := y.det)
    (by rw [Matrix.trace_fin_three]; exact (hy.y00.add hy.y11).add hy.y22)
    (val_near hw.1 hw.2.1 hn hx hh (hy.c2 hw.1 hw.2.1 hn hx hh)) (hy.det hw.1 hw.2.1 hn hx hh)
  obtain ⟨a, b, c⟩ := shift_inv y H.choose
  refine ⟨H.choose, H.choose_spec.1, by rw [c, H.choose_spec.2, neg_zero], ?_⟩
  rw [SA, dif_pos H, a, b]

theorem hS_A (y : Matrix (Fin 3) (Fin 3) F)
    (hy : InDual w (eA n) !![0, 0, h; 0, 0, 0; x, 0, 0] y) :
    ∃ N : grp hw.1 hw.2.1 (eA n) (eA_adm hn),
      ((N : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * SA w x h y.trace (c2 y) y.det =
        y * ((N : GL (Fin 3) F) : Matrix _ _ F) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hh0 : h ≠ 0 := by
    rintro rfl; rw [map_zero] at hh; exact zpow_ne_zero _ hw.1 hh.symm
  have hE := entA_of_dual hw hy
  obtain ⟨l, hl, hd, hS⟩ := SA_spec hw hn hx hh hE
  have hE' := hE.shift hl
  obtain ⟨u, u0, u2, k0, k1, k2⟩ := hE'.ker hw.1 hw.2.1 hn hx hh hd
  obtain ⟨N, hN⟩ := lat_GL hw.1 hw.2.1 (eA_adm hn)
    (NA_lat hw.1 hw.2.1.le hn hx hh hE'.dual u0 u2)
  refine ⟨N, ?_⟩
  rw [hS, hN, Matrix.mul_add, NA_mul x h hx0 hh0 _ u k0 k1 k2, Matrix.sub_mul]
  simp

theorem hc_A (y : Matrix (Fin 3) (Fin 3) F)
    (hy : InDual w (eA n) !![0, 0, h; 0, 0, 0; x, 0, 0] y) (z : Matrix (Fin 3) (Fin 3) F)
    (hz : z * SA w x h y.trace (c2 y) y.det = SA w x h y.trace (c2 y) y.det * z) :
    ∃ p : Polynomial F, z = Polynomial.aeval (SA w x h y.trace (c2 y) y.det) p := by
  have hh0 : h ≠ 0 := by
    rintro rfl; rw [map_zero] at hh; exact zpow_ne_zero _ hw.1 hh.symm
  have hE := entA_of_dual hw hy
  obtain ⟨l, hl, hd, hS⟩ := SA_spec hw hn hx hh hE
  have hE' := hE.shift hl
  have v2 := val_near hw.1 hw.2.1 hn hx hh (hE'.c2 hw.1 hw.2.1 hn hx hh)
  have h20 : c2 (y - l • (1 : Matrix (Fin 3) (Fin 3) F)) ≠ 0 := by
    intro h0; rw [h0, map_zero] at v2; exact zpow_ne_zero _ hw.1 v2.symm
  rw [hS] at hz ⊢
  obtain ⟨p, hp⟩ := sA_cyclic x h (y - l • (1 : Matrix (Fin 3) (Fin 3) F)).trace _ hh0 h20 z (by
    rw [Matrix.mul_add, Matrix.add_mul] at hz
    simpa using hz)
  refine ⟨p.comp (Polynomial.X - Polynomial.C l), ?_⟩
  rw [Polynomial.aeval_comp, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_eq_smul_one, add_sub_cancel_left]
  exact hp

end lineA
end OMA326287

namespace OMA326287
open ValuativeRel Matrix Topology

section lineA2
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Case A: multiplicity one. -/
theorem line_A {w : F} (hw : Unif w) {n : ℤ} (hn : 1 ≤ n)
    {x h : F} (hx : valuation F x = valuation F w ^ (0 : ℤ))
    (hh : valuation F h = valuation F w ^ (-(n + 2)))
    (ψ : AddChar F ℂ) (h1 : ∀ x ∈ 𝒪[F], ψ x = 1)
    (hψ : ∀ x : F, (∀ c ∈ 𝒪[F], ψ (c * x) = 1) → x ∈ 𝒪[F])
    (ρ : Representation ℂ (GL (Fin 3) F) V)
    (hsm : ∀ v : V, {g : GL (Fin 3) F | ρ g v = v} ∈ 𝓝 1)
    (hirr : ∀ W : Submodule ℂ V, (∀ g : GL (Fin 3) F, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (a b : V)
    (ha : ∀ k : grp hw.1 hw.2.1 (eA n) (eA_adm hn),
      ρ k a = (chi hw.1 hw.2.1 (eA_adm hn) (pair_A hw hn hx hh) ψ h1 k).val • a)
    (hb : ∀ k : grp hw.1 hw.2.1 (eA n) (eA_adm hn),
      ρ k b = (chi hw.1 hw.2.1 (eA_adm hn) (pair_A hw hn hx hh) ψ h1 k).val • b)
    (ha0 : a ≠ 0) : ∃ c : ℂ, b = c • a := by
  have hw0 : w ≠ 0 := fun h => hw.1 (by rw [h, map_zero])
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hh0 : h ≠ 0 := by
    rintro rfl; rw [map_zero] at hh; exact zpow_ne_zero _ hw.1 hh.symm
  have mul : ∀ {k l m : ℤ} {a b : F}, I (valuation F) w k a → I (valuation F) w l b → m ≤ k + l →
      I (valuation F) w m (a * b) := fun ha hb hm => (ha.mul hw.1 hb).mono hw.1 hw.2.1.le hm
  have vd : I (valuation F) w (-(n + 2)) (h / x) := by
    unfold I; rw [map_div₀, hh, hx, zpow_zero, div_one]
  have vd' : I (valuation F) w (n + 2) (x / h) := by
    unfold I; rw [map_div₀, hh, hx, zpow_zero, _root_.zpow_neg, one_div, inv_inv]
  have vw : I (valuation F) w 1 w := by unfold I; rw [zpow_one]
  have vw' : I (valuation F) w (-1) w⁻¹ := by unfold I; rw [map_inv₀, _root_.zpow_neg_one]
  have conj : ∀ X : Matrix (Fin 3) (Fin 3) F,
      Matrix.diagonal ![h / x, h / x * w, 1] * Xᵀ * Matrix.diagonal ![x / h, x / h * w⁻¹, 1] =
      !![X 0 0, w⁻¹ * X 1 0, h / x * X 2 0; w * X 0 1, X 1 1, h / x * w * X 2 1;
        x / h * X 0 2, x / h * w⁻¹ * X 1 2, X 2 2] := by
    intro X
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> simp <;> field_simp
  refine line_gen hw.1 hw.2.1 (eA_adm hn) (pair_A hw hn hx hh) ψ h1 hψ
    (Matrix.diagonal ![h / x, h / x * w, 1]) (Matrix.diagonal ![x / h, x / h * w⁻¹, 1]) ?_
    (Matrix.diagonal_transpose _) (Matrix.diagonal_transpose _) ?_ ?_
    (SA w x h) (hS_A hw hn hx hh) (hc_A hw hn hx hh) ρ hsm hirr a b ha hb ha0
  · rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> simp <;> field_simp
  · rw [conj]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp
  · intro X H
    rw [conj]
    have a01 : I (valuation F) w 0 (X 0 1) := H 0 1
    have a02 : I (valuation F) w (-1) (X 0 2) := H 0 2
    have a10 : I (valuation F) w 1 (X 1 0) := H 1 0
    have a12 : I (valuation F) w 0 (X 1 2) := H 1 2
    have a20 : I (valuation F) w (n + 1) (X 2 0) := H 2 0
    have a21 : I (valuation F) w (n + 1) (X 2 1) := H 2 1
    intro i j
    fin_cases i <;> fin_cases j
    · exact H 0 0
    · exact mul vw' a10 (m := 0) (by omega)
    · exact mul vd a20 (m := -1) (by omega)
    · exact mul vw a01 (m := 1) (by omega)
    · exact H 1 1
    · exact mul (mul vd vw le_rfl) a21 (m := 0) (by omega)
    · exact mul vd' a02 (m := n + 1) (by omega)
    · exact mul (mul vd' vw' le_rfl) a12 (m := n + 1) (by omega)
    · exact H 2 2

end lineA2
end OMA326287

namespace OMA326287
open ValuativeRel Matrix

section two
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Two characters: if the character `X ↦ ψ (tr (β X))` of `L` is intertwined by `g`, then `g` conjugates an
element of `β + L*` to an element of `β + L*`. -/
theorem intertwine_dual2 (ψ : AddChar F ℂ) (hψ : ∀ x : F, (∀ c ∈ 𝒪[F], ψ (c * x) = 1) → x ∈ 𝒪[F])
    {w : F} (hw : w ≠ 0) (e : Fin 3 → Fin 3 → ℤ) (g gi b b' : Matrix (Fin 3) (Fin 3) F)
    (h : g * gi = 1) (h' : gi * g = 1)
    (H : ∀ X, Lat (valuation F) w e X → Lat (valuation F) w e (gi * X * g) →
      ψ ((b' * X).trace) = ψ ((b * (gi * X * g)).trace)) :
    ∃ y y' : Matrix (Fin 3) (Fin 3) F, g * y = y' * g ∧
      (∀ X, Lat (valuation F) w e X → ((y - b) * X).trace ∈ 𝒪[F]) ∧
      (∀ X, Lat (valuation F) w e X → ((y' - b') * X).trace ∈ 𝒪[F]) := by
  classical
  set B := scB w hw e
  set M := Submodule.span 𝒪[F] (Set.range B) with hM
  set N := Submodule.span 𝒪[F] (Set.range (B.map (cj g gi h h'))) with hN
  have fM : Full F M := ⟨_, inferInstance, inferInstance, B, rfl⟩
  have fN : Full F N := ⟨_, inferInstance, inferInstance, B.map (cj g gi h h'), rfl⟩
  have hNm : N = M.map ((cj g gi h h').toLinearMap.restrictScalars 𝒪[F]) := by
    rw [hN, hM, Submodule.map_span, ← Set.range_comp]; rfl
  have mM : ∀ X, X ∈ M ↔ Lat (valuation F) w e X := mem_scB w hw e
  have mN : ∀ X, X ∈ N → Lat (valuation F) w e (gi * X * g) := by
    intro X hX
    rw [hNm] at hX
    obtain ⟨Y, hY, rfl⟩ := hX
    rw [← mM]
    have : gi * (g * Y * gi) * g = Y := (cj g gi h h').left_inv Y
    change gi * (g * Y * gi) * g ∈ M
    rw [this]; exact hY
  have tr1 : ∀ X, (b * (gi * X * g)).trace = (g * b * gi * X).trace := by
    intro X
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  have hD : b' - g * b * gi ∈ (trB F).dualSubmodule (M ⊓ N) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro X hX
    have : (trB F) (b' - g * b * gi) X ∈ 𝒪[F] := by
      refine hψ _ fun c hc => ?_
      have hcX : (⟨c, hc⟩ : 𝒪[F]) • X ∈ M ⊓ N := Submodule.smul_mem _ _ hX
      have h1 := H _ ((mM _).1 hcX.1) (mN _ hcX.2)
      have e2 : c * (trB F) (b' - g * b * gi) X =
          (b' * ((⟨c, hc⟩ : 𝒪[F]) • X)).trace - (g * b * gi * ((⟨c, hc⟩ : 𝒪[F]) • X)).trace := by
        have e3 : ((⟨c, hc⟩ : 𝒪[F]) • X) = c • X := rfl
        rw [e3, trB_apply, Matrix.sub_mul, trace_sub, Matrix.mul_smul, Matrix.mul_smul, trace_smul,
          trace_smul, smul_eq_mul, smul_eq_mul, mul_sub]
      rw [e2, AddChar.map_sub_eq_div, h1, tr1]
      refine div_self fun h0 => ?_
      have h3 := ψ.map_add_eq_mul (g * b * gi * ((⟨c, hc⟩ : 𝒪[F]) • X)).trace
        (-(g * b * gi * ((⟨c, hc⟩ : 𝒪[F]) • X)).trace)
      rw [add_neg_cancel, ψ.map_zero_eq_one, h0, zero_mul] at h3
      exact one_ne_zero h3
    exact Submodule.mem_one.2 ⟨⟨_, this⟩, rfl⟩
  rw [dual_inf trB_nondeg trB_symm fM fN] at hD
  obtain ⟨Y1, h1, Y2, h2, h12⟩ := Submodule.mem_sup.1 hD
  have int : ∀ x : F, x ∈ (1 : Submodule 𝒪[F] F) → x ∈ 𝒪[F] := by
    intro x hx
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hx
    exact y.2
  refine ⟨b + gi * Y2 * g, b' - Y1, ?_, ?_, ?_⟩
  · have e1 : b' - Y1 = g * b * gi + Y2 := by
      calc b' - Y1 = (b' - g * b * gi) - Y1 + g * b * gi := by abel
        _ = _ := by rw [← h12]; abel
    rw [e1, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_assoc, h', Matrix.mul_one]
    rw [← Matrix.mul_assoc g gi, h, Matrix.one_mul]
  · intro X hX
    rw [add_sub_cancel_left]
    have hX' : g * X * gi ∈ N := by
      rw [hNm]; exact ⟨X, (mM X).2 hX, rfl⟩
    have := int _ (h2 _ hX')
    rw [trB_apply] at this
    have e1 : (gi * Y2 * g * X).trace = (Y2 * (g * X * gi)).trace := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    rwa [e1]
  · intro X hX
    have := int _ (h1 _ ((mM X).2 hX))
    rw [trB_apply] at this
    have e1 : ((b' - Y1 - b') * X).trace = -(Y1 * X).trace := by
      rw [show b' - Y1 - b' = -Y1 by abel, Matrix.neg_mul, trace_neg]
    rw [e1]; exact neg_mem this

end two

/-- In an irreducible representation, two eigenspaces for `K` are intertwined by some `g`. -/
theorem exists_intertwine {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V)
    (hirr : ∀ W : Submodule ℂ V, (∀ g : G, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (K : Subgroup G) (χ χ' : K →* ℂˣ)
    (hg : ∀ v, ∃ U, Good (MonoidHom.comp ρ K.subtype : Representation ℂ K V) χ' U v)
    (u u' : V) (hu : ∀ k : K, ρ k u = (χ k).val • u) (hu' : ∀ k : K, ρ k u' = (χ' k).val • u')
    (h0 : u ≠ 0) (h0' : u' ≠ 0) :
    ∃ g : G, ∀ k k' : K, (k' : G) * g = g * k → χ' k' = χ k := by
  set σ : Representation ℂ K V := (MonoidHom.comp ρ K.subtype : Representation ℂ K V) with hσ
  have σρ : ∀ (k : K) v, σ k v = ρ k v := fun k v => rfl
  obtain ⟨E, hE⟩ := exists_proj hg
  have hmul : ∀ a b v, ρ (a * b) v = ρ a (ρ b v) := fun a b v => by rw [map_mul]; rfl
  have Efix : E u' = u' := by
    obtain ⟨U, hU⟩ := hg u'
    have := hU.2.1
    rw [hE u' U hU, avg_fix hu']
  have Etr : ∀ v (k : K), E (ρ k v) = (χ' k).val • E v := by
    intro v k
    obtain ⟨U, hU⟩ := hg v
    have hU' : Good σ χ' U (σ k v) := by
      refine ⟨hU.1, hU.2.1, fun u hu => ?_, hU.2.2.2⟩
      have h1 := hU.2.2.1 (k⁻¹ * u * k) (by simpa using hU.1.conj_mem u hu k⁻¹)
      calc σ u (σ k v) = σ k (σ (k⁻¹ * u * k) v) := by
            rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
            congr 2; group
        _ = _ := by rw [h1]
    rw [← σρ, hE _ U hU', hE v U hU]; exact avg_translate hU k
  by_contra H
  push Not at H
  have van : ∀ g, E (ρ g u) = 0 := by
    intro g
    obtain ⟨k, k', h, hne⟩ := H g
    have h1 := Etr (ρ g u) k'
    rw [← hmul, h, hmul, hu, map_smul, map_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero,
      sub_eq_zero] at h1
    exact h1.resolve_left fun h => hne (Units.ext h).symm
  let W : Submodule ℂ V := ⨅ g : G, LinearMap.ker (E ∘ₗ ρ g)
  have mW : ∀ v, v ∈ W ↔ ∀ g, E (ρ g v) = 0 := fun v => by simp [W, Submodule.mem_iInf]
  rcases hirr W (fun g v hv => (mW _).2 fun g' => by rw [← hmul]; exact (mW v).1 hv _) with h | h
  · have : u ∈ W := (mW u).2 van
    rw [h] at this; exact h0 ((Submodule.mem_bot ℂ).1 this)
  · have h2 : u' ∈ W := by rw [h]; exact Submodule.mem_top
    have h3 := (mW u').1 h2 1
    rw [map_one, Module.End.one_apply, Efix] at h3
    exact h0' h3

end OMA326287

namespace OMA326287
open ValuativeRel Matrix Topology

section caseA
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type} [AddCommGroup V] [Module ℂ V]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma pos_A {w : F} (hw : Unif w) {n : ℤ} (hn : 1 ≤ n) : Pos w (eA n) 2 0 := by
  have mul : ∀ {k l m : ℤ} {a b : F}, I (valuation F) w k a → I (valuation F) w l b → m ≤ k + l →
      I (valuation F) w m (a * b) := fun ha hb hm => (ha.mul hw.1 hb).mono hw.1 hw.2.1.le hm
  refine ⟨rfl, by decide, fun X Y hX hY => ?_, fun X Y hX hY => ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_three]
    exact ((mul (hX 0 0) (hY 0 2) (by simp [eA])).add (mul (hX 0 1) (hY 1 2) (by simp [eA]))).add
      (mul (hX 0 2) (hY 2 2) (by simp [eA]))
  · have x20 : I (valuation F) w (n + 1) (X 2 0) := hX 2 0
    have x21 : I (valuation F) w (n + 1) (X 2 1) := hX 2 1
    have x22 : I (valuation F) w 1 (X 2 2) := hX 2 2
    have y00 : I (valuation F) w 1 (Y 0 0) := hY 0 0
    have y10 : I (valuation F) w 1 (Y 1 0) := hY 1 0
    have y20 : I (valuation F) w (n + 1) (Y 2 0) := hY 2 0
    change I (valuation F) w (n + 1 + 1) _
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    exact ((mul x20 y00 (by omega)).add (mul x21 y10 (by omega))).add (mul x22 y20 (by omega))

/-- Characters `Ψ_c`, `Ψ_c'` of case A that both occur in `V` have `c ≡ c'`. -/
theorem A_unique {w : F} (hw : Unif w) {n : ℤ} (hn : 1 ≤ n)
    (ψ : AddChar F ℂ) (h1 : ∀ x ∈ 𝒪[F], ψ x = 1)
    (hψ : ∀ x : F, (∀ c ∈ 𝒪[F], ψ (c * x) = 1) → x ∈ 𝒪[F])
    (ρ : Representation ℂ (GL (Fin 3) F) V)
    (hsm : ∀ v : V, {g : GL (Fin 3) F | ρ g v = v} ∈ 𝓝 1)
    (hirr : ∀ W : Submodule ℂ V, (∀ g : GL (Fin 3) F, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    {h h' : F} (hx : valuation F (1 : F) = valuation F w ^ (0 : ℤ))
    (hh : valuation F h = valuation F w ^ (-(n + 2)))
    (hh' : valuation F h' = valuation F w ^ (-(n + 2))) (a b : V)
    (ha : ∀ k : grp hw.1 hw.2.1 (eA n) (eA_adm hn),
      ρ k a = (chi hw.1 hw.2.1 (eA_adm hn) (pair_A hw hn hx hh) ψ h1 k).val • a)
    (hb : ∀ k : grp hw.1 hw.2.1 (eA n) (eA_adm hn),
      ρ k b = (chi hw.1 hw.2.1 (eA_adm hn) (pair_A hw hn hx hh') ψ h1 k).val • b)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) : I (valuation F) w (-(n + 1)) (h - h') := by
  have hw0 : w ≠ 0 := fun h => hw.1 (by rw [h, map_zero])
  have he := eA_adm hn
  obtain ⟨g, hg⟩ := exists_intertwine ρ hirr (grp hw.1 hw.2.1 (eA n) he) _ _
    (good_smooth hw.1 hw.2.1 he hsm _ (chi_nhds hw.1 hw.2.1 he (pair_A hw hn hx hh') ψ h1))
    a b ha hb ha0 hb0
  have g1 : (g : Matrix (Fin 3) (Fin 3) F) * ((g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have g2 : ((g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * (g : Matrix (Fin 3) (Fin 3) F) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  obtain ⟨y, y', hgy, hy, hy'⟩ := intertwine_dual2 ψ hψ hw0 (eA n) (g : Matrix (Fin 3) (Fin 3) F)
    ((g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) !![0, 0, h; 0, 0, 0; 1, 0, 0]
    !![0, 0, h'; 0, 0, 0; 1, 0, 0] g1 g2 (by
      intro X hX hX'
      obtain ⟨u, hu⟩ := lat_GL hw.1 hw.2.1 he (A := 1 + X) (by rwa [add_sub_cancel_left])
      have e1 : ((u : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1 = X := by
        rw [hu, add_sub_cancel_left]
      have e2 : ((g⁻¹ * u * g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1 =
          ((g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) * X * g := by
        rw [Units.val_mul, Units.val_mul, hu, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, g2,
          add_sub_cancel_left]
      have m2 : g⁻¹ * u * g ∈ grp hw.1 hw.2.1 (eA n) he := by
        change Lat _ _ _ _; rw [e2]; exact hX'
      have := congrArg Units.val (hg ⟨_, m2⟩ u (by change (u : GL (Fin 3) F) * g = g * (g⁻¹ * u * g); group))
      rw [chi_apply, chi_apply, e1] at this
      change _ = ψ (_ * (((g⁻¹ * u * g : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1)).trace at this
      rwa [e2] at this)
  have c1 := (entA_of_dual hw hy).c2 hw.1 hw.2.1 hn hx hh
  have c2' := (entA_of_dual hw hy').c2 hw.1 hw.2.1 hn hx hh'
  rw [(inv_conj g1 hgy).2.1] at c2'
  have := c1.sub c2'
  have e : c2 y + h * 1 - (c2 y + h' * 1) = h - h' := by ring
  rwa [e] at this

/-- Case A of (2): the space of `H_{2n+1}`-fixed vectors is at most a line. -/
theorem dim_A {w : F} (hw : Unif w) {n : ℤ} (hn : 1 ≤ n)
    (ψ : AddChar F ℂ) (h1 : ∀ x ∈ 𝒪[F], ψ x = 1)
    (hψ : ∀ x : F, (∀ c ∈ 𝒪[F], ψ (c * x) = 1) → x ∈ 𝒪[F])
    (ρ : Representation ℂ (GL (Fin 3) F) V)
    (hsm : ∀ v : V, {g : GL (Fin 3) F | ρ g v = v} ∈ 𝓝 1)
    (hirr : ∀ W : Submodule ℂ V, (∀ g : GL (Fin 3) F, ∀ w ∈ W, ρ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (z1 : ∀ u : V, (∀ g, Bx w (eL (-1) (n + 2) (n + 1)) g → ρ g u = u) → u = 0)
    (z2 : ∀ u : V, (∀ g, Bx w (eL 0 (n + 1) (n + 1)) g → ρ g u = u) → u = 0)
    (x y : V) (hx : ∀ g, Bx w (eL 0 (n + 2) (n + 1)) g → ρ g x = x)
    (hy : ∀ g, Bx w (eL 0 (n + 2) (n + 1)) g → ρ g y = y) (hx0 : x ≠ 0) : ∃ c : ℂ, y = c • x := by
  classical
  have := Fintype.ofFinite 𝓀[F]
  have hw0 : w ≠ 0 := fun h => hw.1 (by rw [h, map_zero])
  have hP := pos_A hw hn
  have he := eA_adm hn
  have hem : eA n 2 0 = n + 1 := rfl
  obtain ⟨s, hs⟩ := tau_sec hw he hP
  obtain ⟨ψ', hψ', hψψ⟩ := exists_psibar hw ψ h1 hψ
  have hT : ∀ v : V, (∀ g, Bx w (eL 0 (n + 2) (n + 1)) g → ρ g v = v) → ∀ t, IsT t → ρ t v = v :=
    fun v hv t ht => hv t (isT_Bx ht)
  have hv0 : ∀ v : V, (∀ g, Bx w (eL 0 (n + 2) (n + 1)) g → ρ g v = v) →
      ∀ g, tau hw he 2 0 g = 0 → ρ g v = v := by
    intro v hv g hg
    refine hv g (lat_Bx hw (eL_diag _ _ _)
      (lat_eL (a := -1) (b := n + 1) (c := n + 1) g.2 ?_ ?_ (g.2 2 1)))
    · exact (tau_fst hw he hP g).1 (by rw [hg]; rfl)
    · have := (tau_snd hw he g).1 (by rw [hg]; rfl)
      rw [hem] at this
      exact this.mono hw.1 hw.2.1.le (by omega)
  -- some component `(1, c)` of a nonzero vector is nonzero
  have ex : ∀ v : V, (∀ g, Bx w (eL 0 (n + 2) (n + 1)) g → ρ g v = v) →
      (∀ c : 𝓀[F], c ≠ 0 → PP ρ s ψ' (1, c) v = 0) → v = 0 := by
    intro v hv h0
    refine fourier_gen hw he ρ hP hs hψ' (hT v hv) (hv0 v hv) ?_ ?_ h0
    · intro u hu1 hu2
      refine z1 u (fix_Bx ρ hu1 fun k hk => ?_)
      have k20 : I (valuation F) w (n + 2) (((k : Matrix (Fin 3) (Fin 3) F) - 1) 2 0) := hk 2 0
      have hk' : Lat (valuation F) w (eA n) ((k : Matrix (Fin 3) (Fin 3) F) - 1) :=
        lat_eL hk (hk 0 2) (k20.mono hw.1 hw.2.1.le (by omega)) (hk 2 1)
      refine hu2 ⟨k, hk'⟩ ((tau_snd hw he _).2 ?_)
      rw [hem]; exact k20.mono hw.1 hw.2.1.le (by omega)
    · intro u hu1 hu2
      refine z2 u (fix_Bx ρ hu1 fun k hk => ?_)
      have hk' : Lat (valuation F) w (eA n) ((k : Matrix (Fin 3) (Fin 3) F) - 1) :=
        lat_eL hk ((hk 0 2).mono hw.1 hw.2.1.le (by simp [eL])) (hk 2 0) (hk 2 1)
      exact hu2 ⟨k, hk'⟩ ((tau_fst hw he hP _).2 (hk 0 2))
  have h11 : valuation F (1 : F) = valuation F w ^ (0 : ℤ) := by simp
  have hh : ∀ {c : F}, valuation F c = 1 →
      valuation F (c * w ^ (-(n + 2))) = valuation F w ^ (-(n + 2)) := fun hc => by
    rw [map_mul, hc, one_mul, map_zpow₀]
  have eig : ∀ v : V, (∀ g, Bx w (eL 0 (n + 2) (n + 1)) g → ρ g v = v) → ∀ {c : F}
      (hc : valuation F c = 1), ∀ k : grp hw.1 hw.2.1 (eA n) (eA_adm hn),
        ρ k (PP ρ s ψ' (1, rs c) v) =
        (chi hw.1 hw.2.1 (eA_adm hn) (pair_A hw hn h11 (hh hc)) ψ h1 k).val •
          PP ρ s ψ' (1, rs c) v := by
    intro v hv c hc k
    rw [PP_char hw he ρ hP hs hψψ (hv0 v hv) hc.le k, chi_apply]
    congr 2
    generalize ((k : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1 = Z
    rw [hem, show n + 1 + 1 = n + 2 by ring]
    simp [Matrix.trace_fin_three, Matrix.vecMul, dotProduct, Fin.sum_univ_three, add_comm]
  obtain ⟨c, hc0, hcx⟩ : ∃ c : 𝓀[F], c ≠ 0 ∧ PP ρ s ψ' (1, c) x ≠ 0 := by
    by_contra H
    push Not at H
    exact hx0 (ex x hx H)
  obtain ⟨c, hc, rfl⟩ := rs_lift hc0
  -- only this component can be nonzero
  have inj : ∀ v : V, (∀ g, Bx w (eL 0 (n + 2) (n + 1)) g → ρ g v = v) →
      PP ρ s ψ' (1, rs c) v = 0 → v = 0 := by
    intro v hv h0
    refine ex v hv fun c' hc' => ?_
    obtain ⟨c', hc1, rfl⟩ := rs_lift hc'
    by_contra hne
    have h2 := A_unique hw hn ψ h1 hψ ρ hsm hirr h11 (hh hc) (hh hc1) _ _ (eig x hx hc)
      (eig v hv hc1) hcx hne
    have h3 : valuation F (c - c') ≤ 1 :=
      (Valuation.map_sub _ _ _).trans (max_le hc.le hc1.le)
    have h4 : rs (c - c') = 0 := by
      rw [hw.rs_zero h3]
      have e : c * w ^ (-(n + 2)) - c' * w ^ (-(n + 2)) = w ^ (-(n + 2)) * (c - c') := by ring
      rw [e] at h2
      have h5 := (I.of_eq (map_zpow₀ (valuation F) w (n + 2))).mul hw.1 h2
      rw [← mul_assoc, ← zpow_add₀ hw0, add_neg_cancel, zpow_zero, one_mul] at h5
      exact h5.mono hw.1 hw.2.1.le (by omega)
    have h6 := rs_add h3 hc1.le
    rw [sub_add_cancel, h4, zero_add] at h6
    rw [← h6] at hne
    exact hne h0
  obtain ⟨a, ha⟩ := line_A hw hn h11 (hh hc) ψ h1 hψ ρ hsm hirr _ _ (eig x hx hc) (eig y hy hc) hcx
  refine ⟨a, sub_eq_zero.1 (inj (y - a • x) (fun g hg => ?_) ?_)⟩
  · rw [map_sub, map_smul, hx g hg, hy g hg]
  · rw [map_sub, map_smul, ha, sub_self]

end caseA
end OMA326287

namespace OMA326287
open ValuativeRel Matrix Topology

section glue
variable {F : Type*} [Field F] [ValuativeRel F]

/-- Rescale a character to conductor `O`. -/
lemma exists_cond {w : F} (hw : Unif w) (ψ : AddChar F ℂ) (h : ψ ≠ 1)
    (h0 : ∃ N : ℤ, ∀ x, I (valuation F) w N x → ψ x = 1) :
    ∃ a : F, a ≠ 0 ∧ (∀ x ∈ 𝒪[F], ψ (a * x) = 1) ∧
      ∀ x : F, (∀ c ∈ 𝒪[F], ψ (a * (c * x)) = 1) → x ∈ 𝒪[F] := by
  have hw0 : w ≠ 0 := fun h => hw.1 (by rw [h, map_zero])
  obtain ⟨x0, hx0⟩ : ∃ x, ψ x ≠ 1 := by
    by_contra H
    push Not at H
    exact h (DFunLike.ext _ _ H)
  have hx00 : x0 ≠ 0 := by rintro rfl; exact hx0 ψ.map_zero_eq_one
  obtain ⟨m, hm⟩ := hw.2.2 x0 hx00
  obtain ⟨k, hk, hk'⟩ := Int.exists_least_of_bdd (P := fun N => ∀ x, I (valuation F) w N x → ψ x = 1)
    ⟨m, fun z hz => by
      by_contra hlt
      exact hx0 (hz x0 ((I.of_eq hm).mono hw.1 hw.2.1.le (by omega)))⟩ h0
  have vk : valuation F (w ^ k) = valuation F w ^ k := map_zpow₀ _ _ _
  refine ⟨w ^ k, zpow_ne_zero _ hw0, fun x hx => hk _ ?_, fun x hx => ?_⟩
  · have := (I.of_eq vk).mul hw.1 (I_zero.2 hx)
    rwa [add_zero] at this
  · by_contra hxO
    have hxO' : 1 < valuation F x := not_le.1 hxO
    have hxn : x ≠ 0 := by rintro rfl; simp at hxO'
    obtain ⟨j, hj⟩ := hw.2.2 x hxn
    have hj0 : j < 0 := by
      rw [hj, ← zpow_zero (valuation F w)] at hxO'
      exact (zpow_lt_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 hw.1) hw.2.1).1 hxO'
    have := hk' (k + j) fun z hz => by
      have e : z = w ^ k * (z / (w ^ k * x) * x) := by
        have := zpow_ne_zero k hw0
        field_simp
      rw [e]
      refine hx _ ((I_zero (w := w)).1 ?_)
      have := hz.div hw.1 (l := k + j) (b := w ^ k * x) (by rw [map_mul, vk, hj, zpow_add₀ hw.1])
      rwa [sub_self] at this
    omega

/-- Conjugation by `η` : `H_m` has no fixed vectors, hence neither has its conjugate. -/
lemma eta_zero {w : F} (hw : Unif w) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL (Fin 3) F) V) {b c : ℤ}
    (z : ∀ u : V, (∀ g, Bx w (eL 0 b c) g → ρ g u = u) → u = 0) (u : V)
    (hu : ∀ g, Bx w (eL (-1) (c + 1) b) g → ρ g u = u) : u = 0 := by
  have hw0 : w ≠ 0 := fun h => hw.1 (by rw [h, map_zero])
  have w1 : I (valuation F) w 1 w := by unfold I; rw [zpow_one]
  have w2 : I (valuation F) w (-1) w⁻¹ := by unfold I; rw [map_inv₀, _root_.zpow_neg_one]
  have mul : ∀ {k l m : ℤ} {a b : F}, I (valuation F) w k a → I (valuation F) w l b → m ≤ k + l →
      I (valuation F) w m (a * b) := fun ha hb hm => (ha.mul hw.1 hb).mono hw.1 hw.2.1.le hm
  let ζ : GL (Fin 3) F := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, 1, 0; w, 0, 0; 0, 0, 1]
    (by simp [Matrix.det_fin_three, hw0])
  refine rho_inj ρ ζ (z _ fun g hg => ?_)
  let A : Matrix (Fin 3) (Fin 3) F := (g : Matrix (Fin 3) (Fin 3) F)
  have key : ((ζ⁻¹ * g * ζ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) =
      !![A 1 1, w⁻¹ * A 1 0, w⁻¹ * A 1 2; w * A 0 1, A 0 0, A 0 2; w * A 2 1, A 2 0, A 2 2] := by
    set B := !![A 1 1, w⁻¹ * A 1 0, w⁻¹ * A 1 2; w * A 0 1, A 0 0, A 0 2; w * A 2 1, A 2 0, A 2 2] with hB
    have e1 : (ζ : Matrix (Fin 3) (Fin 3) F) * B = (g : Matrix (Fin 3) (Fin 3) F) * ζ := by
      change !![0, 1, 0; w, 0, 0; 0, 0, 1] * B = A * !![0, 1, 0; w, 0, 0; 0, 0, 1]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_three] <;> simp [hB, hw0, mul_comm]
    rw [mul_assoc, Units.val_mul, Units.val_mul, ← e1, ← Matrix.mul_assoc, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, Matrix.one_mul]
  have hmem : Bx w (eL (-1) (c + 1) b) (ζ⁻¹ * g * ζ) := by
    obtain ⟨h1, h2⟩ := hg
    have a01 : I (valuation F) w 0 (A 0 1) := h2 0 1 (by decide)
    have a02 : I (valuation F) w 0 (A 0 2) := h2 0 2 (by decide)
    have a10 : I (valuation F) w 1 (A 1 0) := h2 1 0 (by decide)
    have a12 : I (valuation F) w 0 (A 1 2) := h2 1 2 (by decide)
    have a20 : I (valuation F) w b (A 2 0) := h2 2 0 (by decide)
    have a21 : I (valuation F) w c (A 2 1) := h2 2 1 (by decide)
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [key]; fin_cases i
      · exact h1 1
      · exact h1 0
      · exact h1 2
    · rw [key]
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact mul w2 a10 (m := 0) (by omega)
      · exact mul w2 a12 (m := -1) (by omega)
      · exact mul w1 a01 (m := 1) (by omega)
      · exact absurd rfl hij
      · exact a02
      · exact mul w1 a21 (m := c + 1) (by omega)
      · exact a20
      · exact absurd rfl hij
  have h3 := hu _ hmem
  have e2 : ρ g (ρ ζ u) = ρ ζ (ρ (ζ⁻¹ * g * ζ) u) := by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul]
    congr 2; group
  rw [e2, h3]

end glue

section smooth
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Preimage in `GL₃` of a compact set of matrices, together with inverses. -/
lemma GL_compact {C : Set (Matrix (Fin 3) (Fin 3) F)} (hC : IsCompact C) :
    IsCompact {g : GL (Fin 3) F | (g : Matrix (Fin 3) (Fin 3) F) ∈ C ∧
      ((g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) ∈ C} := by
  have c2 : IsCompact (C ×ˢ (MulOpposite.unop ⁻¹' C)) :=
    hC.prod (MulOpposite.opHomeomorph.symm.isClosedEmbedding.isCompact_preimage hC)
  exact (Units.isClosedEmbedding_embedProduct (α := Matrix (Fin 3) (Fin 3) F)).isCompact_preimage c2

/-- A smooth vector is fixed by a principal congruence subgroup. -/
lemma smooth_nhd {w : F} (hw : Unif w) {ρ : Representation ℂ (GL (Fin 3) F) V}
    (hsm : ∀ v : V, {g : GL (Fin 3) F | ρ g v = v} ∈ 𝓝 1) (v : V) :
    ∃ M : ℤ, 1 ≤ M ∧ ∀ g : GL (Fin 3) F,
      Lat (valuation F) w (fun _ _ => M) ((g : Matrix (Fin 3) (Fin 3) F) - 1) → ρ g v = v := by
  let C : ℕ → Set (Matrix (Fin 3) (Fin 3) F) := fun n =>
    (fun X => X + 1) '' {X | Lat (valuation F) w (fun _ _ => (n : ℤ) + 1) X}
  have mC : ∀ n X, X ∈ C n ↔ Lat (valuation F) w (fun _ _ => (n : ℤ) + 1) (X - 1) := by
    intro n X
    constructor
    · rintro ⟨Y, hY, rfl⟩; simpa using hY
    · intro h; exact ⟨X - 1, h, by simp⟩
  let B : ℕ → Set (GL (Fin 3) F) := fun n => {g | (g : Matrix (Fin 3) (Fin 3) F) ∈ C n ∧
      ((g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) ∈ C n}
  have cB : ∀ n, IsCompact (B n) := fun n =>
    GL_compact ((lat_compact w _).image (continuous_id.add continuous_const))
  have anti : ∀ {a b : ℕ}, a ≤ b → B b ⊆ B a := by
    intro a b hab g hg
    have : ∀ X, X ∈ C b → X ∈ C a := fun X hX => (mC _ _).2 fun i j =>
      ((mC _ _).1 hX i j).mono hw.1 hw.2.1.le (by beta_reduce; omega)
    exact ⟨this _ hg.1, this _ hg.2⟩
  obtain ⟨n, hn⟩ := exists_subset_nhds_of_isCompact' (V := B)
    (fun a b => ⟨max a b, anti (le_max_left _ _), anti (le_max_right _ _)⟩) cB
    (fun n => (cB n).isClosed) (U := {g : GL (Fin 3) F | ρ g v = v}) (by
      intro g hg
      have : g = 1 := by
        apply Units.ext
        ext i j
        rw [Units.val_one, ← sub_eq_zero, ← Matrix.sub_apply]
        by_contra hne
        obtain ⟨k, hk⟩ := hw.2.2 _ hne
        have h1 := (mC _ _).1 (Set.mem_iInter.1 hg k.natAbs).1 i j
        unfold I at h1
        rw [hk, zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 hw.1) hw.2.1] at h1
        beta_reduce at h1; omega
      rw [this]; exact hsm v)
  refine ⟨n + 1, by omega, fun g hg => hn ⟨(mC _ _).2 hg, (mC _ _).2 ?_⟩⟩
  -- the inverse is congruent to `1` as well
  have he : Adm (fun _ _ : Fin 3 => (1 : ℤ)) := ⟨fun _ => rfl, fun _ _ _ _ _ => by norm_num⟩
  have g1 : (g : Matrix (Fin 3) (Fin 3) F) * ((g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h1 := lat_inv hw.1 hw.2.1 he g1 fun i j => (hg i j).mono hw.1 hw.2.1.le (by beta_reduce; omega)
  have h2 : ((g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1 =
      -(((g : Matrix (Fin 3) (Fin 3) F) - 1) +
        ((g : Matrix (Fin 3) (Fin 3) F) - 1) * (((g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) - 1)) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, g1]; simp
  rw [h2]
  exact (hg.add (Lat.mul hw.1 hw.2.1.le (fun i j k => by beta_reduce; omega) hg h1)).neg

end smooth
end OMA326287

namespace OMA326287
open ValuativeRel Matrix Topology

/-- Averaging against a character, tested on linear forms. -/
theorem proj_func {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (K : Subgroup G) (χ : K →* ℂˣ)
    (hg : ∀ v, ∃ U, Good (MonoidHom.comp ρ K.subtype : Representation ℂ K V) χ U v) (v : V) :
    ∃ v' : V, (∀ k : K, ρ k v' = (χ k).val • v') ∧
      (∀ f : V →ₗ[ℂ] ℂ, (∀ k : K, f (ρ k v) = (χ k).val * f v) → f v' = f v) ∧
      (χ = 1 → ∀ f : V →ₗ[ℂ] ℂ, (∀ k : K, f (ρ k v) = 0 ∨ f (ρ k v) = 1) → f v = 1 → f v' ≠ 0) := by
  classical
  set σ : Representation ℂ K V := (MonoidHom.comp ρ K.subtype : Representation ℂ K V) with hσ
  obtain ⟨U, hU⟩ := hg v
  have hf := hU.2.1
  have hnor := hU.1
  have : Finite (K ⧸ U) := inferInstance
  have := Fintype.ofFinite (K ⧸ U)
  have hi : (U.index : ℂ) ≠ 0 := by exact_mod_cast Subgroup.FiniteIndex.index_ne_zero
  have hc : (Fintype.card (K ⧸ U) : ℂ) = U.index := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index]
  have ex : ∀ f : V →ₗ[ℂ] ℂ, f (avg σ χ U v) =
      (U.index : ℂ)⁻¹ * ∑ q : K ⧸ U, ((χ q.out)⁻¹ : ℂˣ).val * f (ρ (q.out : K) v) := by
    intro f
    rw [avg, finsum_eq_sum_of_fintype, map_smul, map_sum, smul_eq_mul]
    simp only [map_smul, smul_eq_mul]
    rfl
  refine ⟨avg σ χ U v, fun k => avg_mem hU k, fun f h => ?_, fun h1 f h hv => ?_⟩
  · rw [ex]
    simp only [h, ← mul_assoc, Units.inv_mul, one_mul]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, ← mul_assoc, inv_mul_cancel₀ hi, one_mul]
  · rw [ex]
    refine mul_ne_zero (inv_ne_zero hi) ?_
    have h2 : ∀ q : K ⧸ U, ∃ n : ℕ, f (ρ (q.out : K) v) = n := fun q => by
      rcases h q.out with h | h
      · exact ⟨0, by rw [h]; simp⟩
      · exact ⟨1, by rw [h]; simp⟩
    choose n hn using h2
    simp only [h1, MonoidHom.one_apply, inv_one, Units.val_one, one_mul, hn]
    have n1 : n ((1 : K) : K ⧸ U) = 1 := by
      have h3 := hn ((1 : K) : K ⧸ U)
      have h4 : (((1 : K) : K ⧸ U)).out ∈ U := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.out_eq']; rfl
      have h5 : ρ ((((1 : K) : K ⧸ U)).out : K) v = v := hU.2.2.1 _ h4
      rw [h5, hv] at h3
      exact_mod_cast h3.symm
    rw [← Nat.cast_sum]
    have : 0 < ∑ q, n q := Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨((1 : K) : K ⧸ U), Finset.mem_univ _, by rw [n1]; norm_num⟩
    exact_mod_cast this.ne'

section cpt
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin 3) F) V}

/-- Smooth vectors are `Good` for a compact subgroup. -/
lemma good_cpt {K : Subgroup (GL (Fin 3) F)} (hK : IsCompact (K : Set (GL (Fin 3) F)))
    (hsm : ∀ v : V, {g : GL (Fin 3) F | ρ g v = v} ∈ 𝓝 1)
    (χ : K →* ℂˣ) (hχ : {k | χ k = 1} ∈ 𝓝 1) (v : V) :
    ∃ U, Good (MonoidHom.comp ρ K.subtype : Representation ℂ K V) χ U v := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let S : Subgroup K :=
    { carrier := {k | ρ k v = v}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change ρ (a * b : GL (Fin 3) F) v = v
        rw [map_mul, Module.End.mul_apply, show ρ b v = v from hb]; exact ha
      inv_mem' := by
        intro a ha
        change ρ ((a : GL (Fin 3) F)⁻¹) v = v
        conv_lhs => rw [← show ρ a v = v from ha]
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl }
  let U₀ : Subgroup K := S ⊓ χ.ker
  have h1 : (U₀ : Set K) ∈ 𝓝 1 := by
    have a : {k : K | ρ k v = v} ∈ 𝓝 1 :=
      (continuous_subtype_val.tendsto (1 : K)) (hsm v)
    filter_upwards [a, hχ] with k h2 h3 using ⟨h2, h3⟩
  have hU : IsOpen (U₀ : Set K) := Subgroup.isOpen_of_mem_nhds U₀ h1
  have : Finite (K ⧸ U₀) := Subgroup.quotient_finite_of_isOpen U₀ hU
  have : U₀.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨U₀.normalCore, inferInstance, inferInstance,
    fun u hu => (U₀.normalCore_le hu).1, fun u hu => (U₀.normalCore_le hu).2⟩

/-- Projection to the `ψ (k i j)`-eigenspace of a compact group. -/
theorem proj_unip (hsm : ∀ v : V, {g : GL (Fin 3) F | ρ g v = v} ∈ 𝓝 1)
    (K : Subgroup (GL (Fin 3) F)) (hK : IsCompact (K : Set (GL (Fin 3) F))) (i j : Fin 3)
    (hadd : ∀ a ∈ K, ∀ b ∈ K, ((a * b : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) i j =
      (a : Matrix (Fin 3) (Fin 3) F) i j + (b : Matrix (Fin 3) (Fin 3) F) i j)
    (ψ : AddChar F ℂ) (h1 : ∀ x ∈ 𝒪[F], ψ x = 1) (v : V) :
    ∃ v' : V, (∀ k ∈ K, ρ k v' = ψ ((k : Matrix (Fin 3) (Fin 3) F) i j) • v') ∧
      ∀ f : V →ₗ[ℂ] ℂ, (∀ k ∈ K, f (ρ k v) = ψ ((k : Matrix (Fin 3) (Fin 3) F) i j) * f v) →
        f v' = f v := by
  have h0 : ((1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) i j = 0 := by
    have := hadd 1 K.one_mem 1 K.one_mem
    rw [mul_one] at this
    exact left_eq_add.1 this
  let χ : K →* ℂˣ := MonoidHom.toHomUnits
    { toFun := fun k => ψ (((k : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) i j)
      map_one' := by
        change ψ (((1 : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) i j) = 1
        rw [h0, ψ.map_zero_eq_one]
      map_mul' := fun a b => by
        rw [← ψ.map_add_eq_mul, ← hadd a a.2 b b.2]; rfl }
  have hχ : ∀ k : K, (χ k).val = ψ (((k : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) i j) := fun k => rfl
  have hn : {k | χ k = 1} ∈ 𝓝 1 := by
    have hc : Continuous fun k : K => ((k : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) i j :=
      (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j
    have h2 := hc.tendsto 1
    have e0 : (((1 : K) : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) i j = 0 := h0
    rw [e0] at h2
    filter_upwards [h2 (ball_mem (F := F) one_ne_zero)] with k hk
    apply Units.ext
    rw [hχ, h1 _ hk]; rfl
  obtain ⟨v', a, b, -⟩ := proj_func ρ K χ (good_cpt hK hsm χ hn) v
  exact ⟨v', fun k hk => a ⟨k, hk⟩, fun f hf => b f fun k => hf k k.2⟩

/-- Average over a compact group. -/
theorem proj_triv (hsm : ∀ v : V, {g : GL (Fin 3) F | ρ g v = v} ∈ 𝓝 1)
    (K : Subgroup (GL (Fin 3) F)) (hK : IsCompact (K : Set (GL (Fin 3) F))) (v : V)
    (f : V →ₗ[ℂ] ℂ) (hf : ∀ k ∈ K, f (ρ k v) = 0 ∨ f (ρ k v) = 1) (hv : f v = 1) :
    ∃ v' : V, v' ≠ 0 ∧ ∀ k ∈ K, ρ k v' = v' := by
  obtain ⟨v', a, -, c⟩ := proj_func ρ K 1 (good_cpt hK hsm 1 (by simp)) v
  refine ⟨v', fun h => c rfl f (fun k => hf k k.2) hv (by rw [h, map_zero]), fun k hk => ?_⟩
  simpa using a ⟨k, hk⟩

/-- Unipotent matrices. -/
def UU (a b c : F) : Matrix (Fin 3) (Fin 3) F := !![1, a, b; 0, 1, c; 0, 0, 1]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma UU_mul (a b c a' b' c' : F) :
    UU a b c * UU a' b' c' = UU (a + a') (b + b' + a * c') (c + c') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [UU, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma UU_zero : UU (0 : F) 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [UU]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma UU_inv {g : GL (Fin 3) F} {a b c : F} (hg : (g : Matrix (Fin 3) (Fin 3) F) = UU a b c) :
    ((g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) = UU (-a) (-b + a * c) (-c) := by
  have h : (g : Matrix (Fin 3) (Fin 3) F) * UU (-a) (-b + a * c) (-c) = 1 := by
    rw [hg, UU_mul, ← UU_zero]; congr 1 <;> ring
  calc _ = ((g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) *
        ((g : Matrix (Fin 3) (Fin 3) F) * UU (-a) (-b + a * c) (-c)) := by rw [h, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
lemma UU_cont : Continuous fun p : F × F × F => UU p.1 p.2.1 p.2.2 := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [UU] <;> fun_prop

/-- `{n(y)}`, `y ∈ P^m`. -/
def K1 (w : F) (m : ℤ) : Subgroup (GL (Fin 3) F) where
  carrier := {g | ∃ y, I (valuation F) w m y ∧ (g : Matrix (Fin 3) (Fin 3) F) = UU y 0 0}
  one_mem' := ⟨0, I.zero, by rw [UU_zero]; rfl⟩
  mul_mem' := by
    rintro a b ⟨y, hy, h⟩ ⟨y', hy', h'⟩
    exact ⟨y + y', hy.add hy', by rw [Units.val_mul, h, h', UU_mul]; simp⟩
  inv_mem' := by
    rintro a ⟨y, hy, h⟩
    exact ⟨-y, hy.neg, by rw [UU_inv h]; simp⟩

/-- `{u(x)}`, `x ∈ (P^m)²`. -/
def K2 (w : F) (m : ℤ) : Subgroup (GL (Fin 3) F) where
  carrier := {g | ∃ x y, I (valuation F) w m x ∧ I (valuation F) w m y ∧
    (g : Matrix (Fin 3) (Fin 3) F) = UU 0 x y}
  one_mem' := ⟨0, 0, I.zero, I.zero, by rw [UU_zero]; rfl⟩
  mul_mem' := by
    rintro a b ⟨x, y, hx, hy, h⟩ ⟨x', y', hx', hy', h'⟩
    exact ⟨x + x', y + y', hx.add hx', hy.add hy', by rw [Units.val_mul, h, h', UU_mul]; simp⟩
  inv_mem' := by
    rintro a ⟨x, y, hx, hy, h⟩
    exact ⟨-x, -y, hx.neg, hy.neg, by rw [UU_inv h]; simp⟩

lemma K1_compact (w : F) (m : ℤ) : IsCompact (K1 w m : Set (GL (Fin 3) F)) := by
  have c := (IsNonarchimedeanLocalField.isCompact_closedBall F (valuation F w ^ m)).image
    (f := fun y : F => UU y 0 0) (UU_cont.comp (by fun_prop : Continuous fun y : F => (y, (0 : F), (0 : F))))
  convert GL_compact c using 1
  ext g
  constructor
  · intro hg
    obtain ⟨y, hy, h⟩ := id hg
    obtain ⟨y', hy', h'⟩ := (K1 w m).inv_mem hg
    exact ⟨⟨y, hy, h.symm⟩, ⟨y', hy', h'.symm⟩⟩
  · rintro ⟨⟨y, hy, h⟩, -⟩
    exact ⟨y, hy, h.symm⟩

lemma K2_compact (w : F) (m : ℤ) : IsCompact (K2 w m : Set (GL (Fin 3) F)) := by
  have b := IsNonarchimedeanLocalField.isCompact_closedBall F (valuation F w ^ m)
  have c := (b.prod b).image
    (f := fun p : F × F => UU 0 p.1 p.2) (UU_cont.comp (by fun_prop : Continuous fun p : F × F => ((0 : F), p)))
  convert GL_compact c using 1
  ext g
  constructor
  · intro hg
    obtain ⟨x, y, hx, hy, h⟩ := id hg
    obtain ⟨x', y', hx', hy', h'⟩ := (K2 w m).inv_mem hg
    exact ⟨⟨(x, y), ⟨hx, hy⟩, h.symm⟩, ⟨(x', y'), ⟨hx', hy'⟩, h'.symm⟩⟩
  · rintro ⟨⟨p, hp, h⟩, -⟩
    exact ⟨p.1, p.2, hp.1, hp.2, h.symm⟩

/-- Exponents of `H_N` with integral diagonal. -/
def eZ (N : ℤ) : Fin 3 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![N, N, 0]]

/-- The group `H` with last row in `P^N`. -/
def HS {w : F} (hw : Unif w) {N : ℤ} (hN : 1 ≤ N) : Subgroup (GL (Fin 3) F) where
  carrier := {g | Lat (valuation F) w (eZ N) (g : Matrix (Fin 3) (Fin 3) F) ∧
    Lat (valuation F) w (eZ N) ((g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)}
  one_mem' := by
    have : Lat (valuation F) w (eZ N) (1 : Matrix (Fin 3) (Fin 3) F) := by
      intro i j
      by_cases h : i = j
      · subst h
        have : eZ N i i = 0 := by fin_cases i <;> rfl
        rw [this, Matrix.one_apply_eq]; unfold I; simp
      · rw [Matrix.one_apply_ne h]; exact I.zero
    exact ⟨by simpa using this, by simpa using this⟩
  mul_mem' := by
    have m : ∀ i j k, eZ N i k ≤ eZ N i j + eZ N j k := by
      intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [eZ] <;> omega
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]; exact Lat.mul hw.1 hw.2.1.le m h1 h3
    · rw [_root_.mul_inv_rev, Units.val_mul]; exact Lat.mul hw.1 hw.2.1.le m h4 h2
  inv_mem' := by
    rintro a ⟨h1, h2⟩
    exact ⟨h2, by rwa [inv_inv]⟩

lemma HS_compact {w : F} (hw : Unif w) {N : ℤ} (hN : 1 ≤ N) :
    IsCompact (HS hw hN : Set (GL (Fin 3) F)) := GL_compact (lat_compact w (eZ N))

lemma HS_Bx {w : F} (hw : Unif w) {N : ℤ} (hN : 1 ≤ N) (g : GL (Fin 3) F) :
    g ∈ HS hw hN ↔ Bx w (eL 0 N N) g := by
  have mul : ∀ {k l m : ℤ} {a b : F}, I (valuation F) w k a → I (valuation F) w l b → m ≤ k + l →
      I (valuation F) w m (a * b) := fun ha hb hm => (ha.mul hw.1 hb).mono hw.1 hw.2.1.le hm
  have off : ∀ i j, i ≠ j → eZ N i j = eL 0 N N i j := by
    intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl h
  have dg : ∀ i, eZ N i i = 0 := fun i => by fin_cases i <;> rfl
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i j hij => by rw [← off i j hij]; exact h1 i j⟩
    set A := (g : Matrix (Fin 3) (Fin 3) F)
    set B := ((g⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F)
    have hAB : A * B = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have a1 : valuation F (A i i) ≤ 1 := by have := h1 i i; rwa [dg, I_zero] at this
    have b1 : valuation F (B i i) ≤ 1 := by have := h2 i i; rwa [dg, I_zero] at this
    have p : I (valuation F) w 1 (A i i * B i i - 1) := by
      have e := congrFun (congrFun hAB i) i
      rw [Matrix.one_apply_eq, Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at e
      have : A i i * B i i - 1 = -∑ k ∈ Finset.univ.erase i, A i k * B k i := by
        linear_combination e
      rw [this]
      refine (I.sum _ _ fun k hk => ?_).neg
      have hki : k ≠ i := (Finset.mem_erase.1 hk).1
      refine mul (h1 i k) (h2 k i) ?_
      fin_cases i <;> fin_cases k <;> simp [eZ] at hki ⊢ <;> omega
    have q : valuation F (A i i * B i i) = 1 := by
      have h3 : valuation F (A i i * B i i - 1) < valuation F 1 := by
        rw [map_one, ← zpow_zero (valuation F w), hw.lt_iff]; exact p
      have h4 := (valuation F).map_add_eq_of_lt_left h3
      rwa [add_sub_cancel, map_one] at h4
    rw [map_mul] at q
    refine le_antisymm a1 ?_
    calc (1 : ValueGroupWithZero F) = _ := q.symm
      _ ≤ valuation F (A i i) * 1 := mul_le_mul_right b1 _
      _ = _ := mul_one _
  · intro hg
    have fwd : ∀ g : GL (Fin 3) F, Bx w (eL 0 N N) g →
        Lat (valuation F) w (eZ N) (g : Matrix (Fin 3) (Fin 3) F) := by
      intro g hg i j
      by_cases h : i = j
      · subst h; rw [dg]; exact I_zero.2 (hg.1 i).le
      · rw [off i j h]; exact hg.2 i j h
    refine ⟨fwd g hg, ?_⟩
    obtain ⟨t, k, ⟨d, hd, ht⟩, hk, rfl⟩ := hg.split
    have h0 : ∀ i, d i ≠ 0 := fun i h => by
      have := hd i
      rw [h, map_zero] at this; exact zero_ne_one this
    obtain ⟨t', ht'⟩ := isT_mk (fun i => (d i)⁻¹) (fun i => by rw [map_inv₀, hd, inv_one])
    have e1 : t⁻¹ = t' := by
      rw [inv_eq_iff_mul_eq_one]
      apply Units.ext
      rw [Units.val_mul, ht, ht', Matrix.diagonal_mul_diagonal, Units.val_one, ← Matrix.diagonal_one]
      congr 1; ext i; exact mul_inv_cancel₀ (h0 i)
    have he : Adm (eL 0 N N) := by
      refine ⟨eL_diag _ _ _, fun i j k h1 h2 => ?_⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [eL] at h1 h2 ⊢ <;> omega
    have hki := lat_inv hw.1 hw.2.1 he (g := (k : Matrix (Fin 3) (Fin 3) F))
      (gi := ((k⁻¹ : GL (Fin 3) F) : Matrix (Fin 3) (Fin 3) F))
      (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) hk
    have h5 := fwd k⁻¹ (lat_Bx hw (eL_diag _ _ _) hki)
    intro i j
    rw [_root_.mul_inv_rev, e1, Units.val_mul, ht', Matrix.mul_diagonal]
    exact I_unit (by rw [map_inv₀, hd, inv_one]) (h5 i j)

end cpt
end OMA326287

namespace OMA326287
open ValuativeRel Matrix Topology

section part1
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin 3) F) V}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma exGL (A : Matrix (Fin 3) (Fin 3) F) (h : A.det ≠ 0) :
    ∃ g : GL (Fin 3) F, (g : Matrix (Fin 3) (Fin 3) F) = A :=
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A h, rfl⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma exUU (a b c : F) : ∃ g : GL (Fin 3) F, (g : Matrix (Fin 3) (Fin 3) F) = UU a b c :=
  exGL _ (by simp [UU, Matrix.det_fin_three])

/-- `ℓ` is a Whittaker functional for `ψ`. -/
def Whit (ρ : Representation ℂ (GL (Fin 3) F) V) (ψ : AddChar F ℂ) (ℓ : V →ₗ[ℂ] ℂ) : Prop :=
  ∀ (u : GL (Fin 3) F) (a b c : F), (u : Matrix (Fin 3) (Fin 3) F) = UU a b c →
    ∀ v, ℓ (ρ u v) = ψ (a + c) * ℓ v

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- If `ψ (e y) = 1` on `P^{-M}` then `e ∈ P^M`. -/
lemma cond_dual {w : F} (hw : Unif w) {ψ : AddChar F ℂ}
    (hψ : ∀ x : F, (∀ c ∈ 𝒪[F], ψ (c * x) = 1) → x ∈ 𝒪[F]) {M : ℤ} {e : F}
    (h : ∀ y, I (valuation F) w (-M) y → ψ (e * y) = 1) : I (valuation F) w M e := by
  have h1 : w ^ (-M) * e ∈ 𝒪[F] := hψ _ fun c hc => by
    have h2 : I (valuation F) w (-M) (c * w ^ (-M)) := by
      have := (I_zero (w := w)).2 hc |>.mul hw.1 (I.of_eq (map_zpow₀ (valuation F) w (-M)))
      rwa [zero_add] at this
    have := h _ h2
    rwa [show e * (c * w ^ (-M)) = c * (w ^ (-M) * e) by ring] at this
  exact (I_scale hw).1 (I_zero.2 h1)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `ψ (e y) = 1` for `e ∈ P^M`, `y ∈ P^{-M}`. -/
lemma cond_one {w : F} (hw : Unif w) {ψ : AddChar F ℂ} (h1 : ∀ x ∈ 𝒪[F], ψ x = 1) {M : ℤ} {e y : F}
    (he : I (valuation F) w M e) (hy : I (valuation F) w (-M) y) : ψ (e * y) = 1 := by
  have := he.mul hw.1 hy
  rw [add_neg_cancel, I_zero] at this
  exact h1 _ this

/-- Step 1: a vector whose Whittaker function on `diag (a, 1, 1)`, `a` a unit, is `0` or `1`. -/
theorem step1 {w : F} (hw : Unif w) (hsm : ∀ v : V, {g : GL (Fin 3) F | ρ g v = v} ∈ 𝓝 1)
    {ψ : AddChar F ℂ} (h1 : ∀ x ∈ 𝒪[F], ψ x = 1)
    (hψ : ∀ x : F, (∀ c ∈ 𝒪[F], ψ (c * x) = 1) → x ∈ 𝒪[F])
    {ℓ : V →ₗ[ℂ] ℂ} (hℓ : Whit ρ ψ ℓ) (h0 : ℓ ≠ 0) :
    ∃ u : V, ℓ u = 1 ∧ ∀ (a : F) (g : GL (Fin 3) F), valuation F a = 1 →
      (g : Matrix (Fin 3) (Fin 3) F) = !![a, 0, 0; 0, 1, 0; 0, 0, 1] →
      ℓ (ρ g u) = 0 ∨ ℓ (ρ g u) = 1 := by
  obtain ⟨u, hu⟩ : ∃ u, ℓ u = 1 := by
    obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
      by_contra H
      push Not at H
      exact h0 (LinearMap.ext H)
    exact ⟨(ℓ v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
  obtain ⟨M, hM, hMu⟩ := smooth_nhd hw hsm u
  obtain ⟨u1, hk, hf⟩ := proj_unip hsm (K1 w (-M)) (K1_compact w (-M)) 0 1 (by
    rintro a ⟨y, -, h⟩ b ⟨y', -, h'⟩
    rw [Units.val_mul, h, h', UU_mul]; simp [UU]) ψ h1 u
  -- `ℓ (g n(y) v) = ψ (a y) ℓ (g v)`
  have tr : ∀ (a : F) (g : GL (Fin 3) F),
      (g : Matrix (Fin 3) (Fin 3) F) = !![a, 0, 0; 0, 1, 0; 0, 0, 1] → ∀ (k : GL (Fin 3) F) (y : F),
      (k : Matrix (Fin 3) (Fin 3) F) = UU y 0 0 → ∀ v, ℓ (ρ g (ρ k v)) = ψ (a * y) * ℓ (ρ g v) := by
    intro a g hg k y hky v
    obtain ⟨n, hn⟩ := exUU (a * y) 0 0
    have e : g * k = n * g := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, hg, hky, hn]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [UU, Matrix.mul_apply, Fin.sum_univ_three]
    rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hℓ n _ _ _ hn, add_zero]
  refine ⟨u1, ?_, fun a g ha hg => ?_⟩
  · rw [← hu]
    refine hf ℓ ?_
    rintro k ⟨y, hy, hky⟩
    rw [hℓ k _ _ _ hky, hky]; simp [UU]
  · by_cases hin : I (valuation F) w M (a - 1)
    · right
      have h2 : ℓ (ρ g u1) = ℓ (ρ g u) := by
        refine hf (ℓ ∘ₗ ρ g) ?_
        rintro k ⟨y, hy, hky⟩
        change ℓ (ρ g (ρ k u)) = _ * ℓ (ρ g u)
        rw [tr a g hg k y hky, hky]
        congr 1
        have : a * y = (a - 1) * y + y := by ring
        rw [this, ψ.map_add_eq_mul, cond_one hw h1 hin hy, one_mul]; simp [UU]
      rw [h2, hMu g, hu]
      intro i j
      rw [hg]
      fin_cases i <;> fin_cases j <;> simp <;> first | exact hin | exact I.zero
    · left
      by_contra hne
      refine hin (cond_dual hw hψ fun y hy => ?_)
      obtain ⟨k, hky⟩ := exUU y 0 0
      have e1 := tr a g hg k y hky u1
      rw [hk k ⟨y, hy, hky⟩, map_smul, map_smul, smul_eq_mul, hky] at e1
      have e2 := mul_right_cancel₀ hne e1
      have e3 : ψ y = ψ (a * y) := by simpa [UU] using e2
      have e4 : (a - 1) * y = a * y - y := by ring
      have hy0 : ψ y ≠ 0 := fun h => by
        have := ψ.map_add_eq_mul y (-y)
        rw [add_neg_cancel, ψ.map_zero_eq_one, h, zero_mul] at this
        exact one_ne_zero this
      rw [e4, AddChar.map_sub_eq_div, ← e3, div_self hy0]

/-- Step 2: the same on the Iwahori subgroup of `GL₂`. -/
theorem step2 {w : F} (hw : Unif w) (hsm : ∀ v : V, {g : GL (Fin 3) F | ρ g v = v} ∈ 𝓝 1)
    {ψ : AddChar F ℂ} (h1 : ∀ x ∈ 𝒪[F], ψ x = 1)
    (hψ : ∀ x : F, (∀ c ∈ 𝒪[F], ψ (c * x) = 1) → x ∈ 𝒪[F])
    {ℓ : V →ₗ[ℂ] ℂ} (hℓ : Whit ρ ψ ℓ) (h0 : ℓ ≠ 0) :
    ∃ u : V, ℓ u = 1 ∧ ∀ (a b c d : F) (g : GL (Fin 3) F), valuation F a = 1 →
      I (valuation F) w 0 b → I (valuation F) w 1 c → valuation F d = 1 →
      (g : Matrix (Fin 3) (Fin 3) F) = !![a, b, 0; c, d, 0; 0, 0, 1] →
      ℓ (ρ g u) = 0 ∨ ℓ (ρ g u) = 1 := by
  obtain ⟨u, hu, hu1⟩ := step1 hw hsm h1 hψ hℓ h0
  obtain ⟨M, hM, hMu⟩ := smooth_nhd hw hsm u
  obtain ⟨u1, hk, hf⟩ := proj_unip hsm (K2 w (-M)) (K2_compact w (-M)) 1 2 (by
    rintro a ⟨x, y, -, -, h⟩ b ⟨x', y', -, -, h'⟩
    rw [Units.val_mul, h, h', UU_mul]; simp [UU]) ψ h1 u
  have tr : ∀ (a b c d : F) (g : GL (Fin 3) F),
      (g : Matrix (Fin 3) (Fin 3) F) = !![a, b, 0; c, d, 0; 0, 0, 1] → ∀ (k : GL (Fin 3) F) (x y : F),
      (k : Matrix (Fin 3) (Fin 3) F) = UU 0 x y →
      ∀ v, ℓ (ρ g (ρ k v)) = ψ (c * x + d * y) * ℓ (ρ g v) := by
    intro a b c d g hg k x y hky v
    obtain ⟨n, hn⟩ := exUU 0 (a * x + b * y) (c * x + d * y)
    have e : g * k = n * g := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, hg, hky, hn]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [UU, Matrix.mul_apply, Fin.sum_univ_three]
    rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hℓ n _ _ _ hn, zero_add]
  have k12 : ∀ x y : F, UU 0 x y 1 2 = y := fun x y => by simp [UU]
  refine ⟨u1, ?_, fun a b c d g ha hb hc hd hg => ?_⟩
  · rw [← hu]
    refine hf ℓ ?_
    rintro k ⟨x, y, hx, hy, hky⟩
    rw [hℓ k _ _ _ hky, hky, k12, zero_add]
  · have hd0 : d ≠ 0 := by rintro rfl; simp at hd
    by_cases hin : I (valuation F) w M c ∧ I (valuation F) w M (d - 1)
    · have h2 : ℓ (ρ g u1) = ℓ (ρ g u) := by
        refine hf (ℓ ∘ₗ ρ g) ?_
        rintro k ⟨x, y, hx, hy, hky⟩
        change ℓ (ρ g (ρ k u)) = _ * ℓ (ρ g u)
        rw [tr a b c d g hg k x y hky, hky, k12]
        congr 1
        have : c * x + d * y = c * x + (d - 1) * y + y := by ring
        rw [this, ψ.map_add_eq_mul, ψ.map_add_eq_mul, cond_one hw h1 hin.1 hx,
          cond_one hw h1 hin.2 hy, one_mul, one_mul]
      rw [h2]
      have va : valuation F (a - b * c / d) = 1 := by
        have h3 : I (valuation F) w 1 (-(b * c / d)) := by
          have h4 := (hb.mul hw.1 hc).div hw.1 (l := 0) (b := d) (by rw [hd, zpow_zero])
          exact (by simpa using h4 : I (valuation F) w 1 (b * c / d)).neg
        have h5 : valuation F (-(b * c / d)) < valuation F a := by
          rw [ha, ← zpow_zero (valuation F w), hw.lt_iff]; exact h3
        have h6 := (valuation F).map_add_eq_of_lt_left h5
        rwa [← sub_eq_add_neg, ha] at h6
      have ha0 : a - b * c / d ≠ 0 := by intro h; rw [h] at va; simp at va
      obtain ⟨n, hn⟩ := exUU (b / d) 0 0
      obtain ⟨t, ht⟩ := exGL !![a - b * c / d, 0, 0; 0, 1, 0; 0, 0, 1]
        (by simpa [Matrix.det_fin_three] using ha0)
      obtain ⟨l, hl⟩ := exGL !![1, 0, 0; c, d, 0; 0, 0, 1] (by simp [Matrix.det_fin_three, hd0])
      have e : g = n * (t * l) := by
        apply Units.ext
        rw [Units.val_mul, Units.val_mul, hg, hn, ht, hl]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [UU, Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring
      have hlu : ρ l u = u := by
        refine hMu l fun i j => ?_
        rw [hl]
        fin_cases i <;> fin_cases j <;> simp <;> first | exact hin.1 | exact hin.2 | exact I.zero
      have hbd : ψ (b / d + 0) = 1 := by
        refine h1 _ ?_
        change valuation F _ ≤ 1
        rw [add_zero, map_div₀, hd, div_one]; exact I_zero.1 hb
      rw [e, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hlu, hℓ n _ _ _ hn, hbd,
        one_mul]
      exact hu1 _ t va ht
    · left
      by_contra hne
      have key : ∀ x y, I (valuation F) w (-M) x → I (valuation F) w (-M) y →
          ψ (c * x + d * y) = ψ y := by
        intro x y hx hy
        obtain ⟨k, hky⟩ := exUU 0 x y
        have e1 := tr a b c d g hg k x y hky u1
        rw [hk k ⟨x, y, hx, hy, hky⟩, map_smul, map_smul, smul_eq_mul, hky, k12] at e1
        exact (mul_right_cancel₀ hne e1).symm
      refine hin ⟨cond_dual hw hψ fun x hx => ?_, cond_dual hw hψ fun y hy => ?_⟩
      · have := key x 0 hx I.zero
        rwa [mul_zero, add_zero, ψ.map_zero_eq_one] at this
      · have h3 := key 0 y I.zero hy
        rw [mul_zero, zero_add] at h3
        have e4 : (d - 1) * y = d * y - y := by ring
        have hy0 : ψ y ≠ 0 := fun h => by
          have := ψ.map_add_eq_mul y (-y)
          rw [add_neg_cancel, ψ.map_zero_eq_one, h, zero_mul] at this
          exact one_ne_zero this
        rw [e4, AddChar.map_sub_eq_div, h3, div_self hy0]

/-- Part (1): `H_N` has nonzero fixed vectors for `N` large. -/
theorem part_one {w : F} (hw : Unif w) (hsm : ∀ v : V, {g : GL (Fin 3) F | ρ g v = v} ∈ 𝓝 1)
    (hcen : ∀ (g : GL (Fin 3) F) (d : F), (g : Matrix (Fin 3) (Fin 3) F) = Matrix.diagonal (fun _ => d) →
      ρ g = 1)
    {ψ : AddChar F ℂ} (h1 : ∀ x ∈ 𝒪[F], ψ x = 1)
    (hψ : ∀ x : F, (∀ c ∈ 𝒪[F], ψ (c * x) = 1) → x ∈ 𝒪[F])
    {ℓ : V →ₗ[ℂ] ℂ} (hℓ : Whit ρ ψ ℓ) (h0 : ℓ ≠ 0) :
    ∃ M : ℤ, ∀ N, M ≤ N → ∃ v : V, v ≠ 0 ∧ ∀ g, Bx w (eL 0 N N) g → ρ g v = v := by
  obtain ⟨u, hu, hu2⟩ := step2 hw hsm h1 hψ hℓ h0
  obtain ⟨M, hM, hMu⟩ := smooth_nhd hw hsm u
  refine ⟨M, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := hM.trans hN
  have mul : ∀ {k l m : ℤ} {a b : F}, I (valuation F) w k a → I (valuation F) w l b → m ≤ k + l →
      I (valuation F) w m (a * b) := fun ha hb hm => (ha.mul hw.1 hb).mono hw.1 hw.2.1.le hm
  have claim : ∀ h ∈ HS hw hN1, ℓ (ρ h u) = 0 ∨ ℓ (ρ h u) = 1 := by
    intro h hh
    obtain ⟨dg, off⟩ := (HS_Bx hw hN1 h).1 hh
    obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin 3) (Fin 3) F, (h : Matrix (Fin 3) (Fin 3) F) = A := ⟨_, rfl⟩
    rw [hA] at dg off
    have a01 : I (valuation F) w 0 (A 0 1) := off 0 1 (by decide)
    have a02 : I (valuation F) w 0 (A 0 2) := off 0 2 (by decide)
    have a10 : I (valuation F) w 1 (A 1 0) := off 1 0 (by decide)
    have a12 : I (valuation F) w 0 (A 1 2) := off 1 2 (by decide)
    have a20 : I (valuation F) w N (A 2 0) := off 2 0 (by decide)
    have a21 : I (valuation F) w N (A 2 1) := off 2 1 (by decide)
    have hd := dg 2
    obtain ⟨d, hdd⟩ : ∃ d, A 2 2 = d := ⟨_, rfl⟩
    rw [hdd] at hd
    have hd0 : d ≠ 0 := by rintro rfl; simp at hd
    have hdi : valuation F d⁻¹ = 1 := by rw [map_inv₀, hd, inv_one]
    have dv : ∀ {m : ℤ} {x : F}, I (valuation F) w m x → I (valuation F) w m (x * d⁻¹) :=
      fun hx => I_unit hdi hx
    have unit : ∀ {x y : F}, valuation F x = 1 → I (valuation F) w 1 y → valuation F (x - y) = 1 := by
      intro x y hx hy
      have h5 : valuation F (-y) < valuation F x := by
        rw [hx, ← zpow_zero (valuation F w), hw.lt_iff]; exact hy.neg
      have h6 := (valuation F).map_add_eq_of_lt_left h5
      rwa [← sub_eq_add_neg, hx] at h6
    -- the four factors
    set a' := (A 0 0 - A 0 2 * (A 2 0 * d⁻¹)) * d⁻¹ with ha'
    set b' := (A 0 1 - A 0 2 * (A 2 1 * d⁻¹)) * d⁻¹ with hb'
    set c' := (A 1 0 - A 1 2 * (A 2 0 * d⁻¹)) * d⁻¹ with hc'
    set d' := (A 1 1 - A 1 2 * (A 2 1 * d⁻¹)) * d⁻¹ with hd'
    have va : valuation F a' = 1 := by
      rw [ha', map_mul, hdi, mul_one]; exact unit (dg 0) (mul a02 (dv a20) (by omega))
    have vd : valuation F d' = 1 := by
      rw [hd', map_mul, hdi, mul_one]; exact unit (dg 1) (mul a12 (dv a21) (by omega))
    have vb : I (valuation F) w 0 b' := dv (a01.sub (mul a02 (dv a21) (by omega)))
    have vc : I (valuation F) w 1 c' := dv (a10.sub (mul a12 (dv a20) (by omega)))
    have hdet : a' * d' - b' * c' ≠ 0 := by
      intro h3
      have := unit (x := a' * d') (y := b' * c') (by rw [map_mul, va, vd, mul_one])
        (mul vb vc (by omega))
      rw [h3] at this; simp at this
    obtain ⟨z, hz⟩ := exGL (Matrix.diagonal fun _ => d) (by simp [Matrix.det_diagonal, hd0])
    obtain ⟨n, hn⟩ := exUU 0 (A 0 2 * d⁻¹) (A 1 2 * d⁻¹)
    obtain ⟨k, hk⟩ := exGL !![a', b', 0; c', d', 0; 0, 0, 1]
      (by simpa [Matrix.det_fin_three] using hdet)
    obtain ⟨l, hl⟩ := exGL !![1, 0, 0; 0, 1, 0; A 2 0 * d⁻¹, A 2 1 * d⁻¹, 1]
      (by simp [Matrix.det_fin_three])
    have e : h = z * (n * (k * l)) := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, Units.val_mul, hz, hn, hk, hl, hA]
      ext i j
      rw [Matrix.diagonal_mul]
      fin_cases i <;> fin_cases j <;>
        simp [UU, Matrix.mul_apply, Fin.sum_univ_three, ha', hb', hc', hd', hdd] <;> field_simp <;> ring
    have hlu : ρ l u = u := by
      refine hMu l fun i j => ?_
      rw [hl]
      fin_cases i <;> fin_cases j <;> simp <;>
        first | exact I.zero | exact (dv a20).mono hw.1 hw.2.1.le hN | exact (dv a21).mono hw.1 hw.2.1.le hN
    have hbd : ψ (0 + A 1 2 * d⁻¹) = 1 := by
      rw [zero_add]; exact h1 _ (I_zero.1 (dv a12))
    rw [e, map_mul, hcen z d hz, one_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      hlu, hℓ n _ _ _ hn, hbd, one_mul]
    exact hu2 _ _ _ _ k va vb vc vd hk
  obtain ⟨v, hv0, hv⟩ := proj_triv hsm (HS hw hN1) (HS_compact hw hN1) u ℓ claim hu
  exact ⟨v, hv0, fun g hg => hv g ((HS_Bx hw hN1 g).2 hg)⟩

end part1
end OMA326287

namespace OMA326287
open ValuativeRel Matrix Topology OMA.S_mo_326287

section final
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma isIntUnit_iff {x : F} : IsIntUnit F x ↔ valuation F x = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ((Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one).1 u.isUnit
  · intro h
    obtain ⟨u, hu⟩ := ((Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one
      (x := (⟨x, h.le⟩ : 𝒪[F]))).2 h
    exact ⟨u, by rw [hu]⟩

lemma inIdealPow_iff {w : F} (hw : Unif w) (k : ℕ) (x : F) :
    InIdealPow F k x ↔ I (valuation F) w k x := by
  have hw0 : w ≠ 0 := fun h => hw.1 (by rw [h, map_zero])
  have hm : 𝓂[F] = Ideal.span {(⟨w, hw.2.1.le⟩ : 𝒪[F])} := by
    ext y
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      (Valuation.integer.integers (valuation F)).isUnit_iff_valuation_eq_one,
      Ideal.mem_span_singleton]
    change ¬ valuation F (y : F) = 1 ↔ _
    have hy : valuation F (y : F) ≤ 1 := y.2
    constructor
    · intro h
      have h1 : I (valuation F) w 1 (y : F) := by
        have := hw.lt_iff (x := (y : F)) (m := 0)
        rw [zpow_zero, zero_add] at this
        exact this.1 (lt_of_le_of_ne hy h)
      refine ⟨⟨(y : F) / w, ?_⟩, Subtype.ext ?_⟩
      · have := h1.div hw.1 (l := 1) (b := w) (by rw [zpow_one])
        rw [sub_self] at this; exact I_zero.1 this
      · change (y : F) = w * (y / w)
        field_simp
    · rintro ⟨z, rfl⟩ h
      have hz : valuation F (z : F) ≤ 1 := z.2
      change valuation F (w * z) = 1 at h
      rw [map_mul] at h
      have : valuation F w * valuation F (z : F) ≤ valuation F w * 1 := mul_le_mul_right hz _
      rw [h, mul_one] at this
      exact absurd hw.2.1 (not_lt.2 this)
  unfold InIdealPow
  rw [hm, Ideal.span_singleton_pow]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.1 hy
    have hz : valuation F (z : F) ≤ 1 := z.2
    change valuation F (w ^ k * z) ≤ _
    rw [map_mul, map_pow, zpow_natCast]
    exact (mul_le_mul_right hz _).trans_eq (mul_one _)
  · intro h
    have h2 : valuation F (x / w ^ k) ≤ 1 := by
      have := h.div hw.1 (l := k) (b := w ^ k) (by rw [map_pow, zpow_natCast])
      rw [sub_self] at this; exact I_zero.1 this
    refine ⟨⟨w, hw.2.1.le⟩ ^ k * ⟨x / w ^ k, h2⟩, Ideal.mem_span_singleton.2 ⟨_, rfl⟩, ?_⟩
    change w ^ k * (x / w ^ k) = x
    field_simp

/-- `boxSet` in terms of the valuation. -/
lemma box_iff {w : F} (hw : Unif w) (a b : ℕ) (g : GL (Fin 3) F) :
    g ∈ boxSet F a b ↔ Bx w (eL 0 a b) g := by
  have io : ∀ x : F, x ∈ 𝒪[F] ↔ I (valuation F) w 0 x := fun x => (I_zero (w := w)).symm
  change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ↔ _
  simp only [isIntUnit_iff, inIdealPow_iff hw, io]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨fun i => by fin_cases i <;> assumption, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact h2
    · exact h3
    · exact h4
    · exact absurd rfl hij
    · exact h6
    · exact h7
    · exact h8
    · exact absurd rfl hij
  · rintro ⟨h, h'⟩
    exact ⟨h 0, h' 0 1 (by decide), h' 0 2 (by decide), h' 1 0 (by decide), h 1, h' 1 2 (by decide),
      h' 2 0 (by decide), h' 2 1 (by decide), h 2⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
lemma mem_fixedSub (ρ : Representation ℂ (GL (Fin 3) F) V) (S : Set (GL (Fin 3) F)) (v : V) :
    v ∈ fixedSub ρ S ↔ ∀ g ∈ S, ρ g v = v := by
  simp [fixedSub, Submodule.mem_iInf, sub_eq_zero]

/-- A Whittaker functional for some character gives one for a character of conductor `𝒪`. -/
lemma exists_whit {w : F} (hw : Unif w) (ρ : Representation ℂ (GL (Fin 3) F) V)
    (hsm : ∀ v : V, {g : GL (Fin 3) F | ρ g v = v} ∈ 𝓝 1) (hgen : IsGeneric ρ) :
    ∃ (ψ : AddChar F ℂ) (ℓ : V →ₗ[ℂ] ℂ), (∀ x ∈ 𝒪[F], ψ x = 1) ∧
      (∀ x : F, (∀ c ∈ 𝒪[F], ψ (c * x) = 1) → x ∈ 𝒪[F]) ∧ Whit ρ ψ ℓ ∧ ℓ ≠ 0 := by
  obtain ⟨ψ, hψ, ℓ, h0, hℓ⟩ := hgen
  have hW : Whit ρ ψ ℓ := by
    intro u a b c hu v
    have h := hℓ u ⟨fun i => by rw [hu]; fin_cases i <;> simp [UU], fun i j hij => by
      rw [hu]; fin_cases i <;> fin_cases j <;> simp [UU] at hij ⊢⟩ v
    rw [h, hu]; simp [UU]
  obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
    by_contra H
    push Not at H
    exact h0 (LinearMap.ext H)
  obtain ⟨M, hM, hMv⟩ := smooth_nhd hw hsm v
  obtain ⟨a, ha, h1, h2⟩ := exists_cond hw ψ hψ ⟨M, fun x hx => by
    obtain ⟨n, hn⟩ := exUU x 0 0
    have h3 := hW n _ _ _ hn v
    rw [hMv n (fun i j => by
      rw [hn]; fin_cases i <;> fin_cases j <;> simp [UU] <;> first | exact hx | exact I.zero), add_zero] at h3
    exact (mul_eq_right₀ hv).1 h3.symm⟩
  obtain ⟨t, ht⟩ := exGL !![a ^ 2, 0, 0; 0, a, 0; 0, 0, 1] (by simp [Matrix.det_fin_three, ha])
  refine ⟨ψ.mulShift a, ℓ ∘ₗ ρ t, fun x hx => ?_, fun x hx => h2 x fun c hc => ?_, ?_, fun h => ?_⟩
  · rw [AddChar.mulShift_apply]; exact h1 x hx
  · have := hx c hc
    rwa [AddChar.mulShift_apply] at this
  · intro u p q r hu x
    obtain ⟨n, hn⟩ := exUU (a * p) (a ^ 2 * q) (a * r)
    have e : t * u = n * t := by
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, ht, hu, hn]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [UU, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    change ℓ (ρ t (ρ u x)) = _ * ℓ (ρ t x)
    rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hW n _ _ _ hn,
      AddChar.mulShift_apply, mul_add]
  · have h3 := LinearMap.congr_fun h (ρ t⁻¹ v)
    change ℓ (ρ t (ρ t⁻¹ v)) = 0 at h3
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at h3
    exact hv h3

/-- A nonzero subspace contained in a line has dimension one. -/
lemma finrank_one {W : Submodule ℂ V} (hW : W ≠ ⊥)
    (h : ∀ x ∈ W, ∀ y ∈ W, x ≠ 0 → ∃ c : ℂ, y = c • x) : Module.finrank ℂ W = 1 := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff W).1 hW
  refine finrank_eq_one (⟨x, hx⟩ : W) (fun h => hx0 (congrArg Subtype.val h)) fun y => ?_
  obtain ⟨c, hc⟩ := h x hx y y.2 hx0
  exact ⟨c, Subtype.ext hc.symm⟩

end final
end OMA326287

open OMA326287 OMA.S_mo_326287 ValuativeRel in
theorem OMA.solution : type_of% @OMA.S_mo_326287.main := by
  intro F _ _ _ _ V _ _ ρ hsm hcen hirr hgen _
  obtain ⟨w, hw⟩ : ∃ w : F, Unif w := exists_unif F
  obtain ⟨ψ, ℓ, h1, hψ, hℓ, h0⟩ := exists_whit hw ρ hsm hgen
  have hfix : ∀ (n : ℕ) (v : V), v ∈ fixedSub ρ (Hsub F n) ↔
      ∀ g, Bx w (eL 0 ((n / 2 + 1 + n % 2 : ℕ) : ℤ) ((n / 2 + 1 : ℕ) : ℤ)) g → ρ g v = v := by
    intro n v
    rw [mem_fixedSub]
    exact forall_congr' fun g => by rw [Hsub, box_iff hw]
  refine ⟨?_, fun m hm hz hnz => finrank_one hnz fun x hx y hy hx0 => ?_⟩
  · obtain ⟨M, hM⟩ := part_one hw hsm (fun g d hg => hcen g (by
      rw [Subgroup.mem_center_iff]
      intro k
      apply Units.ext
      rw [Units.val_mul, Units.val_mul, hg]
      ext i j
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])) h1 hψ hℓ h0
    let k : ℕ := M.toNat + 1
    obtain ⟨v, hv0, hv⟩ := hM ((k + 1 : ℕ) : ℤ) (by omega)
    refine ⟨2 * k, by omega, fun h => hv0 ?_⟩
    have h2 : v ∈ fixedSub ρ (Hsub F (2 * k)) := by
      rw [hfix, show 2 * k / 2 + 1 + 2 * k % 2 = k + 1 by omega, show 2 * k / 2 + 1 = k + 1 by omega]
      exact hv
    rw [h] at h2; exact (Submodule.mem_bot ℂ).1 h2
  · have z : ∀ u : V, (∀ g, Bx w (eL 0 ((m / 2 + 1 + m % 2 : ℕ) : ℤ) ((m / 2 + 1 : ℕ) : ℤ)) g →
        ρ g u = u) → u = 0 := fun u hu => by
      have := (hfix m u).2 hu
      rw [hz] at this; exact (Submodule.mem_bot ℂ).1 this
    rw [hfix] at hx hy
    rcases Nat.even_or_odd' m with ⟨n, rfl | rfl⟩
    · -- `m = 2 n`, case A
      have e1 : ((2 * n / 2 + 1 + 2 * n % 2 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      have e2 : ((2 * n / 2 + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      have e3 : (((2 * n + 1) / 2 + 1 + (2 * n + 1) % 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by omega
      have e4 : (((2 * n + 1) / 2 + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      rw [e1, e2] at z
      rw [e3, e4] at hx hy
      refine dim_A hw (n := n) (by omega) ψ h1 hψ ρ hsm hirr.2 (fun u hu => ?_) z x y hx hy hx0
      refine eta_zero hw ρ z u ?_
      rwa [show (n : ℤ) + 1 + 1 = n + 2 by ring]
    · -- `m = 2 n + 1`, case B
      have e1 : (((2 * n + 1) / 2 + 1 + (2 * n + 1) % 2 : ℕ) : ℤ) = ((n : ℤ) + 1) + 1 := by omega
      have e2 : (((2 * n + 1) / 2 + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      have e3 : (((2 * n + 1 + 1) / 2 + 1 + (2 * n + 1 + 1) % 2 : ℕ) : ℤ) = ((n : ℤ) + 1) + 1 := by omega
      have e4 : (((2 * n + 1 + 1) / 2 + 1 : ℕ) : ℤ) = ((n : ℤ) + 1) + 1 := by omega
      rw [e1, e2] at z
      rw [e3, e4] at hx hy
      exact dim_B hw (n := (n : ℤ) + 1) (by omega) ψ h1 hψ ρ hsm hirr.2
        (fun u hu => eta_zero hw ρ z u hu) z x y hx hy hx0
