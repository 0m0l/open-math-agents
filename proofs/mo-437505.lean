import OMAStatements.S_mo_437505
import Mathlib

namespace OMA_H_O
open OMA.S_mo_437505 Filter Topology

theorem r1 {R : Type*} [Ring R] (a b : R) : a * b - 1 = a * (b - 1) + (a - 1) := by noncomm_ring
theorem r2 {R : Type*} [Ring R] (a b : R) (h : b * a = 1) : b - 1 = (-b) * (a - 1) := by
  rw [mul_sub, neg_mul, h]; noncomm_ring
theorem r3 {R : Type*} [Ring R] (w c a b s t u v : R) (h : w - c = a * u + b * v) :
    w - (c + (s * u + t * v)) = (a - s) * u + (b - t) * v := by
  rw [← sub_sub, h, sub_mul, sub_mul]; abel
theorem r4 {R : Type*} [Ring R] (I : Ideal R) (n : ℕ) : I ^ (n + 1) = I ^ n * I := Submodule.pow_succ _
theorem r5 {R S : Type*} [Ring R] [Ring S] (I : Ideal R) (f : R →+* S)
    (h : ∀ a ∈ I, ∀ b ∈ I, f a * f b = 0) : I ^ 2 ≤ RingHom.ker f := by
  rw [r4, Submodule.pow_one, Ideal.mul_le]
  intro a ha b hb
  rw [RingHom.mem_ker, map_mul]; exact h a ha b hb

section A
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]

noncomputable def dn (p : ℕ) : Multiplicative (ZMod p) →* DualNumber (ZMod p) where
  toFun a := TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (Multiplicative.toAdd a)
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [add_comm]

theorem chi_sep (χ : G →* Multiplicative (ZMod p)) (hχ : IsOpen (χ.ker : Set G)) {m : ℕ} (hm : 2 ≤ m)
    {g h : G} (hgh : delta p g - delta p h ∈ (I p G) ^ m) : χ g = χ h := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  haveI : Finite (Multiplicative (ZMod p)) := inferInstanceAs (Finite (ZMod p))
  let i : QIndex G := ⟨χ.ker, inferInstance, hχ, Subgroup.finiteIndex_ker χ⟩
  let q : G ⧸ i.N →* DualNumber (ZMod p) := QuotientGroup.lift i.N ((dn p).comp χ) (by
    intro x hx
    have : χ x = 1 := hx
    simp [this])
  let φ : MonoidAlgebra (ZMod p) (G ⧸ i.N) →ₐ[ZMod p] DualNumber (ZMod p) :=
    MonoidAlgebra.lift (ZMod p) (DualNumber (ZMod p)) (G ⧸ i.N) q
  let S : Subalgebra (ZMod p) (BoxAlg p G) := AlgHom.equalizer
    (((TrivSqZeroExt.fstHom (ZMod p) (ZMod p) (ZMod p)).comp φ).comp
      ((Pi.evalAlgHom (ZMod p) (fun i : QIndex G => MonoidAlgebra (ZMod p) (G ⧸ i.N)) i).comp
        (AlgHom.snd (ZMod p) (ZMod p) _))) (AlgHom.fst (ZMod p) (ZMod p) _)
  have hS : IsClosed (S : Set (BoxAlg p G)) := by
    have : (S : Set (BoxAlg p G)) = {x | TrivSqZeroExt.fst (φ (x.2 i)) = x.1} := rfl
    rw [this]
    refine isClosed_eq ?_ continuous_fst
    have h1 : Continuous (fun y : MonoidAlgebra (ZMod p) (G ⧸ i.N) => TrivSqZeroExt.fst (φ y)) :=
      continuous_of_discreteTopology
    exact h1.comp ((continuous_apply i).comp continuous_snd)
  have hφ : ∀ g : G, φ ((diagG p G g).2 i) = dn p (χ g) := by
    intro g
    change φ (MonoidAlgebra.of (ZMod p) (G ⧸ i.N) (QuotientGroup.mk' i.N g)) = _
    simp only [φ, MonoidAlgebra.lift_of]
    rfl
  have hle : completed p G ≤ S := by
    refine Subalgebra.topologicalClosure_minimal ?_ hS
    refine Algebra.adjoin_le ?_
    rintro _ ⟨g, rfl⟩
    change TrivSqZeroExt.fst (φ ((diagG p G g).2 i)) = 1
    rw [hφ]; simp [dn]
  let ψ : Ω p G →ₐ[ZMod p] DualNumber (ZMod p) :=
    φ.comp (((Pi.evalAlgHom (ZMod p) (fun i : QIndex G => MonoidAlgebra (ZMod p) (G ⧸ i.N)) i).comp
        (AlgHom.snd (ZMod p) (ZMod p) _)).comp (completed p G).val)
  have hI : ∀ x ∈ I p G, (ψ x).fst = 0 := by
    intro x hx
    have h1 : TrivSqZeroExt.fst (φ (x.1.2 i)) = x.1.1 := hle x.2
    have h2 : x.1.1 = 0 := hx
    exact h1.trans h2
  have h2 : I p G ^ 2 ≤ RingHom.ker (ψ : Ω p G →+* DualNumber (ZMod p)) := by
    refine r5 _ _ ?_
    intro a ha b hb
    have e1 := hI a ha
    have e2 := hI b hb
    change ψ a * ψ b = 0
    ext <;> simp [e1, e2]
  have h3 : ψ (delta p g - delta p h) = 0 := h2 (Ideal.pow_le_pow_right hm hgh)
  have h4 : ψ (delta p g) = ψ (delta p h) := by rwa [map_sub, sub_eq_zero] at h3
  have h5 : dn p (χ g) = dn p (χ h) := by rw [← hφ, ← hφ]; exact h4
  have h6 := congrArg TrivSqZeroExt.snd h5
  simpa [dn] using h6

theorem growth_top [Infinite G]
    (hsep : ∀ g h : G, (∀ χ : G →* Multiplicative (ZMod p), IsOpen (χ.ker : Set G) → χ g = χ h) → g = h) :
    growth p G = ⊤ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have key : ∀ m : ℕ, 2 ≤ m → cDim p G m = ⊤ := by
    intro m hm
    unfold cDim
    by_contra hne
    have h1 : Cardinal.toENat (Module.rank (ZMod p) (QQ p G m)) ≠ ⊤ := by
      intro h; apply hne; rw [h]; rfl
    have h2 : Module.rank (ZMod p) (QQ p G m) < Cardinal.aleph0 := by
      by_contra h; exact h1 (Cardinal.toENat_eq_top.2 (not_lt.1 h))
    haveI : Module.Free (ZMod p) (QQ p G m) := Module.Free.of_divisionRing _ _
    haveI := Module.rank_lt_aleph0_iff.1 h2
    haveI : Finite (QQ p G m) := Module.finite_of_finite (ZMod p)
    let f : G → QQ p G m := fun g => Submodule.Quotient.mk (delta p g)
    have hf : Function.Injective f := by
      intro g h hgh
      refine hsep g h fun χ hχ => chi_sep χ hχ hm ?_
      exact (Submodule.Quotient.eq _).1 hgh
    exact not_finite_iff_infinite.2 ‹Infinite G› (Finite.of_injective f hf)
  unfold growth
  have : (fun n : ℕ => cDim p G n ^ ((n : ℝ)⁻¹)) =ᶠ[atTop] fun _ => ⊤ := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [key n hn]
    exact ENNReal.top_rpow_of_pos (by positivity)
  rw [limsup_congr this]
  simp

end A

section B
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem delta_cont : Continuous (delta p : G → Ω p G) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_const.prodMk (continuous_pi fun i => ?_)
  have : DiscreteTopology (G ⧸ i.N) := QuotientGroup.discreteTopology i.op
  exact (continuous_of_discreteTopology
    (f := fun y : G ⧸ i.N => MonoidAlgebra.of (ZMod p) (G ⧸ i.N) y)).comp QuotientGroup.continuous_mk

theorem comp_Om : CompactSpace (Ω p G) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  haveI : ∀ i : QIndex G, Finite (MonoidAlgebra (ZMod p) (G ⧸ i.N)) := fun i =>
    Module.finite_of_finite (ZMod p)
  exact isCompact_iff_compactSpace.1 (Subalgebra.isClosed_topologicalClosure _).isCompact

instance : ContinuousSub (Ω p G) := by
  refine ⟨Continuous.subtype_mk (f := fun z : Ω p G × Ω p G => z.1.1 - z.2.1) ?_ _⟩
  have h1 : Continuous fun z : Ω p G × Ω p G => z.1.1 := continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun z : Ω p G × Ω p G => z.2.1 := continuous_subtype_val.comp continuous_snd
  refine Continuous.prodMk (h1.fst.sub h2.fst) (continuous_pi fun i => ?_)
  have h3 : Continuous fun z : MonoidAlgebra (ZMod p) (G ⧸ i.N) × MonoidAlgebra (ZMod p) (G ⧸ i.N) =>
    z.1 - z.2 := continuous_of_discreteTopology
  exact h3.comp (((continuous_apply i).comp h1.snd).prodMk ((continuous_apply i).comp h2.snd))

theorem gen (x y : G) (hd : (Subgroup.closure {x, y}).topologicalClosure = ⊤) (w : Ω p G) :
    ∃ a b : Ω p G, w - algebraMap (ZMod p) _ (aug w) = a * (delta p x - 1) + b * (delta p y - 1) := by
  haveI := comp_Om (p := p) (G := G)
  let J : Submodule (Ω p G) (Ω p G) := Submodule.span _ {delta p x - 1, delta p y - 1}
  have hJ : ∀ w, w ∈ J ↔ ∃ a b, a * (delta p x - 1) + b * (delta p y - 1) = w := by
    intro w; exact Submodule.mem_span_pair
  have hJc : IsClosed (J : Set (Ω p G)) := by
    have : (J : Set (Ω p G)) = Set.range (fun c : Ω p G × Ω p G =>
        c.1 * (delta p x - 1) + c.2 * (delta p y - 1)) := by
      ext w; simp only [SetLike.mem_coe, hJ, Set.mem_range, Prod.exists]
    rw [this]
    exact (isCompact_range (by fun_prop)).isClosed
  have hg : ∀ g : G, delta p g - 1 ∈ J := by
    let K : Subgroup G :=
      { carrier := {g | delta p g - 1 ∈ J}
        one_mem' := by simp
        mul_mem' := by
          intro a b ha hb
          have : delta p (a * b) - 1 = delta p a * (delta p b - 1) + (delta p a - 1) := by
            rw [map_mul]; exact r1 _ _
          change delta p (a * b) - 1 ∈ J
          rw [this]
          exact J.add_mem (J.smul_mem _ hb) ha
        inv_mem' := by
          intro a ha
          have h1 : delta p a⁻¹ * delta p a = 1 := by rw [← map_mul]; simp
          have : delta p a⁻¹ - 1 = (-delta p a⁻¹) * (delta p a - 1) := by
            exact r2 _ _ h1
          change delta p a⁻¹ - 1 ∈ J
          rw [this]
          exact J.smul_mem _ ha }
    have hK : IsClosed (K : Set G) := hJc.preimage (delta_cont.sub continuous_const)
    have h1 : Subgroup.closure {x, y} ≤ K := by
      rw [Subgroup.closure_le]
      rintro z (rfl | rfl)
      · exact Submodule.subset_span (by simp)
      · exact Submodule.subset_span (by simp)
    have h2 := Subgroup.topologicalClosure_minimal _ h1 hK
    rw [hd] at h2
    intro g; exact h2 (Subgroup.mem_top g)
  have haug : Continuous (fun w : Ω p G => algebraMap (ZMod p) (Ω p G) (aug w)) :=
    (continuous_of_discreteTopology (f := fun c : ZMod p => algebraMap (ZMod p) (Ω p G) c)).comp
      (continuous_fst.comp continuous_subtype_val)
  let T : Submodule (ZMod p) (Ω p G) :=
    (J.restrictScalars (ZMod p)).comap
      (LinearMap.id - (Algebra.linearMap (ZMod p) (Ω p G)).comp (aug (p := p) (G := G)).toLinearMap)
  have hTm : ∀ w, w ∈ T ↔ w - algebraMap (ZMod p) _ (aug w) ∈ J := fun w => Iff.rfl
  have hTc : IsClosed (T : Set (Ω p G)) := hJc.preimage (continuous_id.sub haug)
  have hspan : ∀ z ∈ Algebra.adjoin (ZMod p) (Set.range (diagG p G)),
      ∃ hz : z ∈ completed p G, (⟨z, hz⟩ : Ω p G) ∈ T := by
    intro z hz
    have hz' : z ∈ Submodule.span (ZMod p) (Set.range (diagG p G)) := by
      have := Algebra.adjoin_eq_span (ZMod p) (Set.range (diagG p G))
      have h2 : z ∈ Subalgebra.toSubmodule (Algebra.adjoin (ZMod p) (Set.range (diagG p G))) := hz
      rw [this] at h2
      have h3 : (Submonoid.closure (Set.range (diagG p G)) : Set (BoxAlg p G)) = Set.range (diagG p G) := by
        rw [← MonoidHom.coe_mrange, Submonoid.closure_eq]
      rwa [h3] at h2
    clear hz
    induction hz' using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨g, rfl⟩ := hz
      refine ⟨(delta p g).2, ?_⟩
      rw [hTm]
      have : aug (p := p) (delta p g) = 1 := rfl
      change delta p g - algebraMap (ZMod p) _ (aug (p := p) (delta p g)) ∈ J
      rw [this, map_one]; exact hg g
    | zero => exact ⟨zero_mem _, T.zero_mem⟩
    | add a b _ _ ha hb =>
      obtain ⟨h1, h2⟩ := ha
      obtain ⟨h3, h4⟩ := hb
      exact ⟨add_mem h1 h3, T.add_mem h2 h4⟩
    | smul c a _ ha =>
      obtain ⟨h1, h2⟩ := ha
      exact ⟨Subalgebra.smul_mem _ h1 c, T.smul_mem c h2⟩
  have hw : w ∈ T := by
    have h1 : w ∈ closure {v : Ω p G | v.1 ∈ Algebra.adjoin (ZMod p) (Set.range (diagG p G))} := by
      rw [closure_subtype]
      have h2 : w.1 ∈ closure (Algebra.adjoin (ZMod p) (Set.range (diagG p G)) : Set (BoxAlg p G)) := w.2
      refine closure_mono ?_ h2
      intro z hz
      exact ⟨⟨z, (hspan z hz).1⟩, hz, rfl⟩
    refine closure_minimal ?_ hTc h1
    intro v hv
    exact (hspan v.1 hv).2
  obtain ⟨a, b, h⟩ := (hJ _).1 ((hTm w).1 hw)
  exact ⟨a, b, h.symm⟩

theorem growth_fin (x y : G) (hd : (Subgroup.closure {x, y}).topologicalClosure = ⊤) :
    growth p G ≤ 3 := by
  classical
  have hu : ∀ g : G, delta p g - 1 ∈ I p G := by
    intro g
    change aug (p := p) (delta p g - 1) = 0
    have : aug (p := p) (delta p g) = 1 := rfl
    rw [map_sub, this, map_one, sub_self]
  have key : ∀ n : ℕ, ∃ W : Finset (Ω p G), W.card ≤ 3 ^ n ∧
      ∀ w : Ω p G, ∃ s ∈ Submodule.span (ZMod p) (W : Set (Ω p G)), w - s ∈ I p G ^ n := by
    intro n
    induction n with
    | zero => exact ⟨∅, by simp, fun w => ⟨0, zero_mem _, by
        rw [Submodule.pow_zero, Ideal.one_eq_top]; trivial⟩⟩
    | succ n ih =>
      obtain ⟨W, hW, h⟩ := ih
      refine ⟨{1} ∪ (W.image (· * (delta p x - 1)) ∪ W.image (· * (delta p y - 1))), ?_, ?_⟩
      · have h1 := Finset.card_union_le {1} (W.image (· * (delta p x - 1)) ∪ W.image (· * (delta p y - 1)))
        have h2 := Finset.card_union_le (W.image (· * (delta p x - 1))) (W.image (· * (delta p y - 1)))
        have h3 := Finset.card_image_le (s := W) (f := (· * (delta p x - 1)))
        have h4 := Finset.card_image_le (s := W) (f := (· * (delta p y - 1)))
        have h5 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
        rw [Finset.card_singleton] at h1
        rw [pow_succ]; omega
      · intro w
        obtain ⟨a, b, hab⟩ := gen x y hd w
        obtain ⟨s, hs, hs'⟩ := h a
        obtain ⟨t, ht, ht'⟩ := h b
        have mulr : ∀ (u s : Ω p G), s ∈ Submodule.span (ZMod p) (W : Set (Ω p G)) →
            s * u ∈ Submodule.span (ZMod p) ((W.image (· * u) : Finset (Ω p G)) : Set (Ω p G)) := by
          intro u s hs
          have := Submodule.mem_map_of_mem (f := LinearMap.mulRight (ZMod p) u) hs
          rw [Submodule.map_span] at this
          rw [Finset.coe_image]
          exact this
        refine ⟨algebraMap (ZMod p) _ (aug w) + (s * (delta p x - 1) + t * (delta p y - 1)), ?_, ?_⟩
        · refine add_mem ?_ (add_mem ?_ ?_)
          · rw [Algebra.algebraMap_eq_smul_one]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
          · refine Submodule.span_mono ?_ (mulr _ _ hs)
            intro z hz; simp only [Finset.coe_union]; exact Or.inr (Or.inl hz)
          · refine Submodule.span_mono ?_ (mulr _ _ ht)
            intro z hz; simp only [Finset.coe_union]; exact Or.inr (Or.inr hz)
        · have : w - (algebraMap (ZMod p) _ (aug w) + (s * (delta p x - 1) + t * (delta p y - 1)))
              = (a - s) * (delta p x - 1) + (b - t) * (delta p y - 1) := by
            exact r3 _ _ _ _ _ _ _ _ hab
          rw [this, r4]
          exact add_mem (Ideal.mul_mem_mul hs' (hu x)) (Ideal.mul_mem_mul ht' (hu y))
  have hdim : ∀ n, cDim p G n ≤ (3 : ENNReal) ^ n := by
    intro n
    obtain ⟨W, hW, h⟩ := key n
    let π := Submodule.mkQ ((I p G ^ n).restrictScalars (ZMod p))
    have htop : Submodule.span (ZMod p) ((W.image π : Finset (QQ p G n)) : Set (QQ p G n)) = ⊤ := by
      rw [eq_top_iff]
      rintro z -
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ z
      obtain ⟨s, hs, hs'⟩ := h w
      have e : π w = π s := (Submodule.Quotient.eq _).2 hs'
      change π w ∈ _
      rw [e, Finset.coe_image, ← Submodule.map_span]
      exact Submodule.mem_map_of_mem hs
    have hr : Module.rank (ZMod p) (QQ p G n) ≤ ((3 ^ n : ℕ) : Cardinal) := by
      rw [← rank_top, ← htop]
      refine (rank_span_finset_le _).trans ?_
      exact_mod_cast Finset.card_image_le.trans hW
    have hr2 : Cardinal.toENat (Module.rank (ZMod p) (QQ p G n)) ≤ ((3 ^ n : ℕ) : ℕ∞) := by
      have := Cardinal.toENat.monotone' hr
      simpa using this
    unfold cDim
    calc ((Cardinal.toENat (Module.rank (ZMod p) (QQ p G n)) : ℕ∞) : ENNReal)
        ≤ (((3 ^ n : ℕ) : ℕ∞) : ENNReal) := by exact_mod_cast hr2
      _ = 3 ^ n := by push_cast; rfl
  unfold growth
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  calc cDim p G n ^ ((n : ℝ)⁻¹) ≤ ((3 : ENNReal) ^ n) ^ ((n : ℝ)⁻¹) :=
        ENNReal.rpow_le_rpow (hdim n) (by positivity)
    _ = 3 := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_inv_cancel₀ (by positivity), ENNReal.rpow_one]
end B

section C
theorem dens0 {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (X Y : P)
    (hX : X ∈ (Subgroup.closure {X, Y}).topologicalClosure)
    (hY : Y ∈ (Subgroup.closure {X, Y}).topologicalClosure) :
    (Subgroup.closure {(⟨X, hX⟩ : (Subgroup.closure {X, Y}).topologicalClosure), ⟨Y, hY⟩}).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  rintro w -
  rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, closure_subtype]
  have h2 : w.1 ∈ closure ((Subgroup.closure {X, Y} : Subgroup P) : Set P) := w.2
  refine closure_mono ?_ h2
  have : (Subgroup.closure {(⟨X, hX⟩ : (Subgroup.closure {X, Y}).topologicalClosure), ⟨Y, hY⟩}).map
      (Subgroup.subtype _) = Subgroup.closure {X, Y} := by
    rw [MonoidHom.map_closure, Set.image_pair]; rfl
  intro z hz
  rw [← this] at hz
  obtain ⟨z, hz, rfl⟩ := hz
  exact ⟨z, hz, rfl⟩

abbrev Z2 := Multiplicative (ZMod 2)
abbrev Cy (n : ℕ) := Multiplicative (ZMod (2 ^ n))
abbrev D (n : ℕ) := RegularWreathProduct Z2 (Cy n)

instance (n : ℕ) : NeZero (2 ^ n) := ⟨by positivity⟩
instance (n : ℕ) : Finite (Cy n) := inferInstanceAs (Finite (ZMod (2 ^ n)))
instance : Finite Z2 := inferInstanceAs (Finite (ZMod 2))
instance (n : ℕ) : TopologicalSpace (D n) := ⊥
instance (n : ℕ) : DiscreteTopology (D n) := ⟨rfl⟩

theorem Dp (n : ℕ) : IsPGroup 2 (D n) := by
  refine IsPGroup.of_card (n := 2 ^ n + n) ?_
  rw [RegularWreathProduct.card]
  have h1 : Nat.card Z2 = 2 := Nat.card_zmod 2
  have h2 : Nat.card (Cy n) = 2 ^ n := Nat.card_zmod _
  rw [h1, h2, pow_add]

abbrev P := (n : ℕ) → D n

noncomputable def X : P := fun n => ⟨1, Multiplicative.ofAdd 1⟩
noncomputable def Y : P := fun n => by
  classical exact ⟨fun q => if q = 1 then Multiplicative.ofAdd 1 else 1, 1⟩

abbrev GG : Subgroup P := (Subgroup.closure {X, Y}).topologicalClosure

instance : CompactSpace GG :=
  isCompact_iff_compactSpace.1 (Subgroup.isClosed_topologicalClosure _).isCompact

theorem subX : X ∈ GG := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp))
theorem subY : Y ∈ GG := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (by simp))

theorem dens : (Subgroup.closure {(⟨X, subX⟩ : GG), ⟨Y, subY⟩}).topologicalClosure = ⊤ :=
  dens0 X Y subX subY

def ev (n : ℕ) : GG →* D n := (Pi.evalMonoidHom D n).comp GG.subtype

theorem ev_cont (n : ℕ) : Continuous (ev n) := (continuous_apply n).comp continuous_subtype_val

theorem hasP : HasP 2 GG := by
  intro g hg
  have : ∃ n, g.1 n ≠ 1 := by
    by_contra h
    push Not at h
    exact hg (Subtype.ext (funext h))
  obtain ⟨n, hn⟩ := this
  refine ⟨D n, inferInstance, inferInstance, Dp n, ev n, ?_, hn⟩
  exact (isOpen_discrete ({1} : Set (D n))).preimage (ev_cont n)

def HH : Subgroup GG := ⨅ n, ((RegularWreathProduct.rightHom).comp (ev n)).ker

theorem mem_HH (g : GG) : g ∈ HH ↔ ∀ n, (g.1 n).right = 1 := by
  simp only [HH, Subgroup.mem_iInf]; rfl

instance : HH.Normal := Subgroup.normal_iInf_normal fun n => inferInstance

theorem HH_closed : IsClosed (HH : Set GG) := by
  rw [HH, Subgroup.coe_iInf]
  refine isClosed_iInter fun n => ?_
  exact (isClosed_discrete ({d : D n | d.right = 1})).preimage (ev_cont n)

def chi (n : ℕ) (k : Cy n) : HH →* Z2 where
  toFun h := (h.1.1 n).left k
  map_one' := rfl
  map_mul' a b := by
    have ha := (mem_HH a.1).1 a.2 n
    change ((a.1.1 n) * (b.1.1 n)).left k = _
    simp [ha]

theorem chi_open (n : ℕ) (k : Cy n) : IsOpen ((chi n k).ker : Set HH) :=
  (isOpen_discrete ({d : D n | d.left k = 1})).preimage ((ev_cont n).comp continuous_subtype_val)

theorem powX (k n : ℕ) : (X ^ k) n = ⟨1, Multiplicative.ofAdd (k : ZMod (2 ^ n))⟩ := by
  have : (X ^ k) n = (RegularWreathProduct.inl (Multiplicative.ofAdd (1 : ZMod (2 ^ n))) : D n) ^ k := rfl
  rw [this, ← map_pow, ← ofAdd_nsmul]
  simp [RegularWreathProduct.inl]

noncomputable def hk (k : ℕ) : HH :=
  ⟨⟨X ^ k * Y * (X ^ k)⁻¹, mul_mem (mul_mem (pow_mem subX k) subY) (inv_mem (pow_mem subX k))⟩, by
    rw [mem_HH]; intro n
    change ((X ^ k) n * Y n * ((X ^ k) n)⁻¹).right = 1
    simp [Y]⟩

theorem hk_val (k n : ℕ) (q : Cy n) : chi n q (hk k) =
    if q = Multiplicative.ofAdd (k : ZMod (2 ^ n)) then Multiplicative.ofAdd 1 else 1 := by
  classical
  change ((X ^ k) n * Y n * ((X ^ k) n)⁻¹).left q = _
  rw [powX]
  have e : (1 = (Multiplicative.ofAdd (k : ZMod (2 ^ n)))⁻¹ * q) ↔ q = Multiplicative.ofAdd (k : ZMod (2 ^ n)) := by
    rw [eq_comm, inv_mul_eq_one, eq_comm]
  simp [Y, inv_mul_eq_one, eq_comm]
  simp only [e]

instance : Infinite HH := by
  refine Infinite.of_injective hk ?_
  intro k l h
  by_contra hne
  have h1 := congrArg (chi (k + l) (Multiplicative.ofAdd (k : ZMod (2 ^ (k + l))))) h
  rw [hk_val, hk_val, if_pos rfl, if_neg] at h1
  · exact absurd h1 (by decide)
  · intro h2
    have h3 : (k : ZMod (2 ^ (k + l))) = l := Multiplicative.ofAdd.injective h2
    rw [ZMod.natCast_eq_natCast_iff'] at h3
    have h4 : k + l < 2 ^ (k + l) := Nat.lt_two_pow_self
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
    exact hne h3

theorem gH : growth 2 HH = ⊤ := by
  refine growth_top ?_
  intro g h hχ
  apply Subtype.ext; apply Subtype.ext; funext n
  apply RegularWreathProduct.ext
  · funext k; exact hχ (chi n k) (chi_open n k)
  · rw [(mem_HH g.1).1 g.2 n, (mem_HH h.1).1 h.2 n]
end C
end OMA_H_O

open OMA_H_O in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437505.main) := by
  intro h
  have h1 := ((h 2 GG hasP HH).2 HH_closed).1
  rw [gH] at h1
  have h2 := h1.trans (growth_fin (p := 2) _ _ dens)
  exact absurd h2 (by simp)
