-- sprint: S122
-- model: gpt-6.2-sol
-- The free-module descent and initial lifting lemmas use code from
-- factory attempt af57aa89cd044707b5e78f80113a1694.
import OMAStatements.S_mo_377149
universe u

open TensorProduct TensorProduct.AlgebraTensorModule

namespace OMA.Mo377149

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- Flat base change identifies the tensor product of an ideal with its extension. -/
noncomputable def idealExtensionTensor (I : Ideal R) [Module.Flat R S] :
    S ⊗[R] I ≃ₗ[S] I.map (algebraMap R S) := by
  let f := LinearMap.liftBaseChange S (Algebra.idealMap S I)
  have f_apply (s : S) (x : I) : (f (s ⊗ₜ[R] x) : S) =
      s * algebraMap R S x := rfl
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · have hinj := Module.Flat.lTensor_preserves_injective_linearMap (M := S)
      I.subtype Subtype.val_injective
    have H : (I.map (algebraMap R S)).subtype ∘ₗ f =
        (AlgebraTensorModule.rid R S S).toLinearMap ∘ₗ lTensor S S I.subtype := by
      apply AlgebraTensorModule.ext
      intro s x
      simp only [LinearMap.comp_apply, f_apply, lTensor_tmul, LinearEquiv.coe_coe,
        AlgebraTensorModule.rid_tmul, Submodule.coe_subtype, Algebra.smul_def, mul_comm]
    have hcomp : Function.Injective ((I.map (algebraMap R S)).subtype ∘ₗ f) := by
      rw [H]
      exact (AlgebraTensorModule.rid R S S).injective.comp hinj
    intro x y heq
    apply hcomp
    exact congrArg (fun z : I.map (algebraMap R S) => (z : S)) heq
  · intro y
    have hy : (y : S) ∈ Ideal.span (algebraMap R S '' (I : Set R)) := y.property
    suffices h : (y : S) ∈ ((LinearMap.range f).map (I.map (algebraMap R S)).subtype) by
      obtain ⟨u, ⟨v, rfl⟩, huv⟩ := h
      exact ⟨v, Subtype.ext huv⟩
    apply Ideal.span_le.mpr _ hy
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨f (1 ⊗ₜ[R] (⟨r, hr⟩ : I)), ⟨_, rfl⟩, ?_⟩
    exact (f_apply 1 ⟨r, hr⟩).trans (one_mul _)

end OMA.Mo377149

namespace OMA.Mo377149

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

@[simp]
theorem idealExtensionTensor_tmul (I : Ideal R) [Module.Flat R S] (s : S) (x : I) :
    (idealExtensionTensor (S := S) I (s ⊗ₜ[R] x) : S) = s * algebraMap R S (x : R) :=
  rfl

/-- The square-zero hypothesis lets the ideal carry the quotient action. -/
theorem squareZeroTorsion (I : Ideal R) (hI : I ^ 2 = ⊥) :
    Module.IsTorsionBySet R I I := by
  intro x r
  apply Subtype.ext
  change (r : R) * (x : R) = 0
  have hm := Ideal.mul_mem_mul r.property x.property
  rwa [← pow_two, hI, Ideal.mem_bot] at hm

end OMA.Mo377149


open scoped TensorProduct

theorem eq_zero_of_one_tmul_eq_zero
    {R S M : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.FaithfullyFlat R S]
    (x : M) (h : (1 : S) ⊗ₜ[R] x = 0) : x = 0 := by
  let f := LinearMap.toSpanSingleton R M x
  have hs (s : S) : s ⊗ₜ[R] x = 0 := by
    calc
      s ⊗ₜ[R] x = s • ((1 : S) ⊗ₜ[R] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      _ = 0 := by rw [h, smul_zero]
  have hf : LinearMap.lTensor S f = 0 := by
    ext s
    change (LinearMap.lTensor S f) (s ⊗ₜ[R] (1 : R)) =
      (0 : S ⊗[R] R →ₗ[R] S ⊗[R] M) (s ⊗ₜ[R] (1 : R))
    simpa [LinearMap.lTensor_tmul, f] using hs s
  have hf' : f = 0 :=
    ((Module.FaithfullyFlat.iff_zero_iff_lTensor_zero R S).mp inferInstance).2 f |>.mp hf
  simpa [f] using DFunLike.congr_fun hf' 1

theorem mem_range_of_one_tmul_mem_range
    {R S M N : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.FaithfullyFlat R S] (f : M →ₗ[R] N) (y : N)
    (h : (1 : S) ⊗ₜ[R] y ∈ LinearMap.range (LinearMap.lTensor S f)) :
    y ∈ LinearMap.range f := by
  let q := f.range.mkQ
  have hq : q.comp f = 0 := by
    ext a
    exact (Submodule.Quotient.mk_eq_zero f.range).2 ⟨a, rfl⟩
  obtain ⟨v, hv⟩ := h
  have hz : (1 : S) ⊗ₜ[R] q y = 0 := by
    calc
      (1 : S) ⊗ₜ[R] q y = LinearMap.lTensor S q ((1 : S) ⊗ₜ[R] y) :=
        (LinearMap.lTensor_tmul S q 1 y).symm
      _ = LinearMap.lTensor S (q.comp f) v := by
        rw [← hv, LinearMap.lTensor_comp]
        rfl
      _ = 0 := by rw [hq]; simp
  exact (Submodule.Quotient.mk_eq_zero f.range).mp (eq_zero_of_one_tmul_eq_zero _ hz)

theorem finite_linear_system_descends
    {R S M ι κ : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.FaithfullyFlat R S] [Fintype ι] [Fintype κ]
    (coeff : κ → ι → R) (rhs : κ → M)
    (h : ∃ v : ι → S ⊗[R] M, ∀ j, (∑ i, coeff j i • v i) = (1 : S) ⊗ₜ[R] rhs j) :
    ∃ v : ι → M, ∀ j, (∑ i, coeff j i • v i) = rhs j := by
  classical
  let f : (ι → M) →ₗ[R] (κ → M) := LinearMap.pi fun j =>
    ∑ i, coeff j i • (LinearMap.proj i : (ι → M) →ₗ[R] M)
  let eι := TensorProduct.piRight R S S (fun _ : ι => M)
  let eκ := TensorProduct.piRight R S S (fun _ : κ => M)
  have he {τ : Type u} [Fintype τ] [DecidableEq τ] (s : S) (v : τ → M) (j : τ) :
      TensorProduct.piRight R S S (fun _ : τ => M) (s ⊗ₜ[R] v) j = s ⊗ₜ[R] v j := by
    rw [TensorProduct.piRight_apply]
    rfl
  have hf (w : ι → M) (j : κ) : f w j = ∑ i, coeff j i • w i := by
    simp [f]
  have htensor (w : S ⊗[R] (ι → M)) (j : κ) :
      eκ (LinearMap.lTensor S f w) j = ∑ i, coeff j i • eι w i := by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul s w =>
      simp only [LinearMap.lTensor_tmul, eκ, eι, he, hf, TensorProduct.tmul_sum,
        TensorProduct.tmul_smul]
    | add x y hx hy =>
      simp only [map_add, Pi.add_apply, hx, hy, smul_add, Finset.sum_add_distrib]
  obtain ⟨v, hv⟩ := h
  have ht : (1 : S) ⊗ₜ[R] rhs ∈ LinearMap.range (LinearMap.lTensor S f) := by
    refine ⟨eι.symm v, eκ.injective ?_⟩
    funext j
    rw [htensor, LinearEquiv.apply_symm_apply, hv]
    exact (he 1 rhs j).symm
  obtain ⟨v', hv'⟩ := mem_range_of_one_tmul_mem_range f rhs ht
  exact ⟨v', fun j => (hf v' j).symm.trans (congrFun hv' j)⟩

theorem finite_finsupp_evaluation_descends
    {R S K ι : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup K] [Module R K] [Module.FaithfullyFlat R S]
    (C : Finset ((ι →₀ R) × K))
    (h : ∃ v : ι → S ⊗[R] K, ∀ c ∈ C,
      Finsupp.linearCombination R v c.1 = (1 : S) ⊗ₜ[R] c.2) :
    ∃ v : ι → K, ∀ c ∈ C, Finsupp.linearCombination R v c.1 = c.2 := by
  classical
  let U := C.biUnion fun c => c.1.support
  have hU (c : C) : c.1.1.support ⊆ U := by
    intro t ht
    exact Finset.mem_biUnion.mpr ⟨c.1, c.2, ht⟩
  have heval {V : Type u} [AddCommGroup V] [Module R V]
      (v : ι → V) (c : C) :
      Finsupp.linearCombination R v c.1.1 = ∑ t : U, c.1.1 t • v t := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (hU c)]
    · exact (Finset.sum_attach U (fun t => c.1.1 t • v t)).symm
    · simp
  obtain ⟨vS, hvS⟩ := h
  obtain ⟨vR, hvR⟩ := finite_linear_system_descends
    (R := R) (S := S) (M := K) (ι := U) (κ := C)
    (fun c t => c.1.1 t) (fun c => c.1.2)
    ⟨fun t => vS t, fun c => (heval vS c).symm.trans (hvS c.1 c.2)⟩
  let v : ι → K := fun t => if ht : t ∈ U then vR ⟨t, ht⟩ else 0
  refine ⟨v, ?_⟩
  intro c hc
  rw [heval v (⟨c, hc⟩ : C)]
  simpa only [v, Subtype.coe_eta, Subtype.prop, dite_true] using hvR (⟨c, hc⟩ : C)

open TensorProduct.AlgebraTensorModule

theorem finite_dependencies_for_retraction
    {R S K ι : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup K] [Module R K]
    (i : K →ₗ[R] (ι →₀ R))
    (p : S ⊗[R] (ι →₀ R) →ₗ[S] S ⊗[R] K)
    (hp : p.comp (lTensor S S i) = LinearMap.id) :
    ∃ deps : ι → Finset K,
      ∀ v : ι → S ⊗[R] K,
        ∃ w : ι → S ⊗[R] K,
          (∀ k, Finsupp.linearCombination R w (i k) = (1 : S) ⊗ₜ[R] k) ∧
          ∀ t, (∀ k ∈ deps t, Finsupp.linearCombination R v (i k) = (1 : S) ⊗ₜ[R] k) →
            w t = v t := by
  classical
  let F := ι →₀ R
  let η : F →ₗ[R] S ⊗[R] F := TensorProduct.mk R S F 1
  have hsupport (x : S ⊗[R] K) :
      ∃ D : Finset K, ∀ a : S ⊗[R] K →ₗ[S] S ⊗[R] K,
        (∀ k ∈ D, a ((1 : S) ⊗ₜ[R] k) = (1 : S) ⊗ₜ[R] k) → a x = x := by
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨∅, fun a _ => map_zero a⟩
    | tmul s k =>
      refine ⟨{k}, fun a ha => ?_⟩
      have hk := ha k (Finset.mem_singleton_self _)
      have hs : s ⊗ₜ[R] k = s • ((1 : S) ⊗ₜ[R] k) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hs, map_smul, hk]
    | add x y hx hy =>
      obtain ⟨Dx, hDx⟩ := hx
      obtain ⟨Dy, hDy⟩ := hy
      refine ⟨Dx ∪ Dy, fun a ha => ?_⟩
      rw [map_add, hDx a fun k hk => ha k (Finset.mem_union.mpr (Or.inl hk)),
        hDy a fun k hk => ha k (Finset.mem_union.mpr (Or.inr hk))]
  choose deps hdeps using fun t : ι => hsupport (p (η (Finsupp.single t (1 : R))))
  refine ⟨deps, fun v => ?_⟩
  let g : F →ₗ[R] S ⊗[R] K := Finsupp.linearCombination R v
  let G : S ⊗[R] F →ₗ[S] S ⊗[R] K :=
    lift (LinearMap.toSpanSingleton S (F →ₗ[R] S ⊗[R] K) g)
  have hG (x : F) : G (η x) = g x := by
    simp [G, η]
  let a := G.comp (lTensor S S i)
  have ha (k : K) : a ((1 : S) ⊗ₜ[R] k) = g (i k) :=
    (congrArg G (lTensor_tmul i (1 : S) k)).trans (hG (i k))
  have hp' (k : K) : p (η (i k)) = (1 : S) ⊗ₜ[R] k := by
    have hh := DFunLike.congr_fun hp ((1 : S) ⊗ₜ[R] k)
    change p ((1 : S) ⊗ₜ[R] i k) = _
    simpa only [LinearMap.comp_apply, lTensor_tmul, LinearMap.id_apply] using hh
  let H : F →ₗ[R] S ⊗[R] K := g + ((LinearMap.id - a).comp p).restrictScalars R ∘ₗ η
  let w (t : ι) := H (Finsupp.single t 1)
  have hH : Finsupp.linearCombination R w = H := by
    ext t
    simp [w, Finsupp.linearCombination_single]
  refine ⟨w, ?_, ?_⟩
  · intro k
    rw [hH]
    change g (i k) + (p (η (i k)) - a (p (η (i k)))) = _
    rw [hp', ha, add_sub_cancel]
  · intro t ht
    let x := p (η (Finsupp.single t (1 : R)))
    have hh : a x = x := hdeps t a (fun k hk => (ha k).trans (ht k hk))
    change g (Finsupp.single t (1 : R)) + (x - a x) = v t
    rw [hh, sub_self, add_zero]
    change Finsupp.linearCombination R v (Finsupp.single t (1 : R)) = v t
    rw [Finsupp.linearCombination_single, one_smul]

theorem linearCombination_map
    {R ι M N : Type u} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) (v : ι → M) (l : ι →₀ R) :
    Finsupp.linearCombination R (fun t => f (v t)) l = f (Finsupp.linearCombination R v l) := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]

theorem finite_extension_of_retraction_data
    {R S K ι : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup K] [Module R K] [Module.FaithfullyFlat R S]
    (i : K →ₗ[R] (ι →₀ R)) (D : ι → Finset K)
    (correct : ∀ a : ι → S ⊗[R] K,
      ∃ b : ι → S ⊗[R] K,
        (∀ k, Finsupp.linearCombination R b (i k) = (1 : S) ⊗ₜ[R] k) ∧
        ∀ t, (∀ k ∈ D t, Finsupp.linearCombination R a (i k) = (1 : S) ⊗ₜ[R] k) →
          b t = a t)
    (U : Set ι) (V W : Finset ι) (v : ι → K)
    (hclosed : ∀ t ∈ U, ∀ k ∈ D t, ∀ q ∈ (i k).support, q ∈ U)
    (hholds : ∀ t ∈ U, ∀ k ∈ D t, Finsupp.linearCombination R v (i k) = k)
    (hvalid : ∃ a : ι → S ⊗[R] K,
      (∀ k, Finsupp.linearCombination R a (i k) = (1 : S) ⊗ₜ[R] k) ∧
      ∀ t, t ∈ U ∨ t ∈ V → a t = (1 : S) ⊗ₜ[R] v t) :
    ∃ v' : ι → K, (∀ t, t ∈ U ∨ t ∈ V → v' t = v t) ∧
      ∃ a : ι → S ⊗[R] K,
        (∀ k, Finsupp.linearCombination R a (i k) = (1 : S) ⊗ₜ[R] k) ∧
        ∀ t, t ∈ U ∨ t ∈ W → a t = (1 : S) ⊗ₜ[R] v' t := by
  classical
  let rows := W.biUnion fun t => (D t).image fun k => (i k, k)
  let used := rows.biUnion fun row => row.1.support
  let fixed := used.filter fun t => t ∈ U ∨ t ∈ V
  let equations := rows ∪ fixed.image fun t => (Finsupp.single t (1 : R), v t)
  obtain ⟨a, ha, hagree⟩ := hvalid
  have heq : ∀ row ∈ equations,
      Finsupp.linearCombination R a row.1 = (1 : S) ⊗ₜ[R] row.2 := by
    intro row hrow
    rcases Finset.mem_union.mp hrow with hrow | hrow
    · obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hrow
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
      exact ha k
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hrow
      simpa only [Finsupp.linearCombination_single, one_smul] using
        hagree t (Finset.mem_filter.mp ht).2
  obtain ⟨candidate, hcand⟩ := finite_finsupp_evaluation_descends equations ⟨a, heq⟩
  let v' (t : ι) := if t ∈ U ∨ t ∈ V then v t else candidate t
  have hfixed (t : ι) (ht : t ∈ U ∨ t ∈ V) : v' t = v t := if_pos ht
  have hused (t : ι) (ht : t ∈ used) : v' t = candidate t := by
    by_cases h : t ∈ U ∨ t ∈ V
    · have hp : (Finsupp.single t (1 : R), v t) ∈ equations :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ht, h⟩))
      simpa only [hfixed t h, Finsupp.linearCombination_single, one_smul] using (hcand _ hp).symm
    · exact if_neg h
  have hv (t : ι) (ht : t ∈ U ∨ t ∈ W) (k : K) (hk : k ∈ D t) :
      Finsupp.linearCombination R v' (i k) = k := by
    rcases ht with ht | ht
    · calc
        Finsupp.linearCombination R v' (i k) = Finsupp.linearCombination R v (i k) := by
          simp only [Finsupp.linearCombination_apply]
          exact Finsupp.sum_congr fun j hj => by rw [hfixed j (Or.inl (hclosed t ht k hk j hj))]
        _ = k := hholds t ht k hk
    · have hr : (i k, k) ∈ rows :=
        Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_image_of_mem _ hk⟩
      calc
        Finsupp.linearCombination R v' (i k) = Finsupp.linearCombination R candidate (i k) := by
          simp only [Finsupp.linearCombination_apply]
          exact Finsupp.sum_congr fun j hj => by
            rw [hused j (Finset.mem_biUnion.mpr ⟨(i k, k), hr, hj⟩)]
        _ = k := hcand _ (Finset.mem_union_left _ hr)
  let η : K →ₗ[R] S ⊗[R] K := TensorProduct.mk R S K 1
  obtain ⟨b, hb, hba⟩ := correct (fun t => η (v' t))
  refine ⟨v', hfixed, b, hb, fun t ht => hba t fun k hk => ?_⟩
  rw [linearCombination_map η, hv t ht k hk]
  rfl

theorem extend_retraction_data_to_closed_set
    {R S K ι : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup K] [Module R K] [Module.FaithfullyFlat R S]
    (i : K →ₗ[R] (ι →₀ R)) (D : ι → Finset K)
    (correct : ∀ a : ι → S ⊗[R] K,
      ∃ b : ι → S ⊗[R] K,
        (∀ k, Finsupp.linearCombination R b (i k) = (1 : S) ⊗ₜ[R] k) ∧
        ∀ t, (∀ k ∈ D t, Finsupp.linearCombination R a (i k) = (1 : S) ⊗ₜ[R] k) →
          b t = a t)
    (U : Set ι) (v : ι → K) (start : ι)
    (hclosed : ∀ t ∈ U, ∀ k ∈ D t, ∀ q ∈ (i k).support, q ∈ U)
    (hholds : ∀ t ∈ U, ∀ k ∈ D t, Finsupp.linearCombination R v (i k) = k) :
    ∃ V : Set ι, ∃ v' : ι → K, U ⊆ V ∧ start ∈ V ∧ (∀ t ∈ U, v' t = v t) ∧
      (∀ t ∈ V, ∀ k ∈ D t, ∀ q ∈ (i k).support, q ∈ V) ∧
      (∀ t ∈ V, ∀ k ∈ D t, Finsupp.linearCombination R v' (i k) = k) := by
  classical
  let η : K →ₗ[R] S ⊗[R] K := TensorProduct.mk R S K 1
  have ηinj : Function.Injective η := by
    intro x y he
    apply sub_eq_zero.mp
    apply eq_zero_of_one_tmul_eq_zero (R := R) (S := S)
    change η (x - y) = 0
    rw [map_sub, he, sub_self]
  let W : ℕ → Finset ι := Nat.rec ∅ fun _ w =>
    insert start (w ∪ w.biUnion (fun t => (D t).biUnion fun k => (i k).support))
  have hW (n : ℕ) : W n ⊆ W (n+1) := by
    intro t ht
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ht)
  have hmono : Monotone W := monotone_nat_of_le_succ (fun n => hW n)
  have hWdep (n : ℕ) (t : ι) (ht : t ∈ W n) (k : K) (hk : k ∈ D t)
      (j : ι) (hj : j ∈ (i k).support) : j ∈ W (n+1) :=
    Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_biUnion.mpr ⟨k, hk, hj⟩⟩))
  let Consistent (n : ℕ) (f : ι → K) := ∃ a : ι → S ⊗[R] K,
    (∀ k, Finsupp.linearCombination R a (i k) = (1 : S) ⊗ₜ[R] k) ∧
    ∀ t, t ∈ U ∨ t ∈ W n → a t = η (f t)
  let Stage (n : ℕ) := {f : ι → K // (∀ t ∈ U, f t = v t) ∧ Consistent n f}
  have hstart : Consistent 0 v := by
    obtain ⟨a, ha, hagree⟩ := correct (fun t => η (v t))
    refine ⟨a, ha, ?_⟩
    intro t ht
    have hu : t ∈ U := ht.resolve_right (Finset.notMem_empty t)
    exact hagree t (fun k hk => by
      rw [linearCombination_map η, hholds t hu k hk]
      rfl)
  have hsuccessor (n : ℕ) (f : Stage n) :
      ∃ g : Stage (n+1), ∀ t, t ∈ U ∨ t ∈ W n → g.1 t = f.1 t := by
    have hh : ∀ t ∈ U, ∀ k ∈ D t, Finsupp.linearCombination R f.1 (i k) = k := by
      intro t ht k hk
      calc
        Finsupp.linearCombination R f.1 (i k) = Finsupp.linearCombination R v (i k) := by
          simp only [Finsupp.linearCombination_apply]
          exact Finsupp.sum_congr fun j hj => by rw [f.2.1 j (hclosed t ht k hk j hj)]
        _ = k := hholds t ht k hk
    obtain ⟨g, hagree, hcons⟩ := finite_extension_of_retraction_data
      i D correct U (W n) (W (n+1)) f.1 hclosed hh f.2.2
    exact ⟨⟨g, fun t ht => (hagree t (Or.inl ht)).trans (f.2.1 t ht), hcons⟩, hagree⟩
  let f : ∀ n, Stage n := Nat.rec ⟨v, fun _ _ => rfl, hstart⟩
    (fun n a => Classical.choose (hsuccessor n a))
  have hnext (n : ℕ) (t : ι) (ht : t ∈ U ∨ t ∈ W n) : (f (n+1)).1 t = (f n).1 t :=
    Classical.choose_spec (hsuccessor n (f n)) t ht
  have hstable (m n : ℕ) (hmn : m ≤ n) (t : ι) (ht : t ∈ U ∨ t ∈ W m) :
      (f n).1 t = (f m).1 t := by
    induction n with
    | zero =>
      have hm : m = 0 := by omega
      subst m
      rfl
    | succ n ih =>
      by_cases he : m = n+1
      · subst m
        rfl
      · have hm : m ≤ n := by omega
        have htn : t ∈ U ∨ t ∈ W n := ht.imp_right (fun h => hmono hm h)
        exact (hnext n t htn).trans (ih hm)
  let V : Set ι := {t | ∃ n, t ∈ U ∨ t ∈ W n}
  let nfirst (t : ι) (h : ∃ n, t ∈ U ∨ t ∈ W n) :=
    @Nat.find (fun m => t ∈ U ∨ t ∈ W m) (Classical.decPred _) h
  let v' (t : ι) : K := @dite K (∃ n, t ∈ U ∨ t ∈ W n) (Classical.propDecidable _)
    (fun h => (f (nfirst t h)).1 t) (fun _ => 0)
  have hagree (n : ℕ) (t : ι) (ht : t ∈ U ∨ t ∈ W n) : v' t = (f n).1 t := by
    have hV : ∃ m, t ∈ U ∨ t ∈ W m := ⟨n, ht⟩
    simp only [v', dif_pos hV]
    let : DecidablePred (fun m => t ∈ U ∨ t ∈ W m) := Classical.decPred _
    have hmin : nfirst t hV ≤ n := Nat.find_min' hV ht
    have hprop : t ∈ U ∨ t ∈ W (nfirst t hV) := Nat.find_spec hV
    exact (hstable (nfirst t hV) n hmin t hprop).symm
  have hneeded (n : ℕ) (t : ι) (ht : t ∈ U ∨ t ∈ W n) (k : K) (hk : k ∈ D t)
      (j : ι) (hj : j ∈ (i k).support) : j ∈ U ∨ j ∈ W (n+1) :=
    ht.elim (fun h => Or.inl (hclosed t h k hk j hj))
      (fun h => Or.inr (hWdep n t h k hk j hj))
  refine ⟨V, v', (fun t ht => ⟨0, Or.inl ht⟩),
    ⟨1, Or.inr (Finset.mem_insert_self _ _)⟩, ?_, ?_, ?_⟩
  · intro t ht
    exact (hagree 0 t (Or.inl ht)).trans ((f 0).2.1 t ht)
  · intro t ht k hk j hj
    obtain ⟨n, hn⟩ := ht
    exact ⟨n+1, hneeded n t hn k hk j hj⟩
  · intro t ht k hk
    obtain ⟨n, hn⟩ := ht
    obtain ⟨a, ha, hlocal⟩ := (f (n+1)).2.2
    apply ηinj
    calc
      η (Finsupp.linearCombination R v' (i k)) =
          Finsupp.linearCombination R (fun j => η (v' j)) (i k) :=
        (linearCombination_map η v' (i k)).symm
      _ = Finsupp.linearCombination R a (i k) := by
        simp only [Finsupp.linearCombination_apply]
        exact Finsupp.sum_congr fun j hj => by
          have hd := hneeded n t hn k hk j hj
          rw [hagree (n+1) j hd, hlocal j hd]
      _ = η k := ha k

theorem split_injection_descends_into_free
    {R S K ι : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup K] [Module R K] [Module.FaithfullyFlat R S]
    (i : K →ₗ[R] (ι →₀ R))
    (p : S ⊗[R] (ι →₀ R) →ₗ[S] S ⊗[R] K)
    (hp : p.comp (lTensor S S i) = LinearMap.id) :
    ∃ q : (ι →₀ R) →ₗ[R] K, q.comp i = LinearMap.id := by
  classical
  obtain ⟨D, correct⟩ := finite_dependencies_for_retraction i p hp
  let Closed (U : Set ι) := ∀ t ∈ U, ∀ k ∈ D t, ∀ j ∈ (i k).support, j ∈ U
  let Holds (U : Set ι) (v : ι → K) :=
    ∀ t ∈ U, ∀ k ∈ D t, Finsupp.linearCombination R v (i k) = k
  let Graph (U : Set ι) (v : ι → K) : Set (ι × K) :=
    {q | q.1 ∈ U ∧ q.2 = v q.1}
  let Good : Set (Set (ι × K)) :=
    {g | ∃ U v, g = Graph U v ∧ Closed U ∧ Holds U v}
  have hmax : ∃ g, Maximal (· ∈ Good) g := by
    apply zorn_subset
    intro c hcg chain
    let g : Set (ι × K) := ⋃₀ c
    let U : Set ι := {t | ∃ a : K, (t, a) ∈ g}
    have huniq (t : ι) (a b : K) (ha : (t,a) ∈ g) (hb : (t,b) ∈ g) : a = b := by
      obtain ⟨ga, hga, haa⟩ := Set.mem_sUnion.mp ha
      obtain ⟨gb, hgb, hbb⟩ := Set.mem_sUnion.mp hb
      rcases chain.total hga hgb with hab | hba
      · obtain ⟨V, w, rfl, _, _⟩ := hcg hgb
        exact (hab haa).2.trans hbb.2.symm
      · obtain ⟨V, w, rfl, _, _⟩ := hcg hga
        exact haa.2.trans (hba hbb).2.symm
    let v (t : ι) := if h : t ∈ U then Classical.choose h else 0
    have hv (t : ι) (ht : t ∈ U) : (t, v t) ∈ g := by
      simpa only [v, dif_pos ht] using (Classical.choose_spec ht : (t, Classical.choose ht) ∈ g)
    have hgraph : g = Graph U v := by
      ext pair
      obtain ⟨t,a⟩ := pair
      constructor
      · intro ha
        have htu : t ∈ U := ⟨a, ha⟩
        exact ⟨htu, huniq t a (v t) ha (hv t htu)⟩
      · intro hx
        change t ∈ U ∧ a = v t at hx
        obtain ⟨ht, rfl⟩ := hx
        exact hv t ht
    have hlocal (t : ι) (ht : t ∈ U) :
        ∃ V w, t ∈ V ∧ V ⊆ U ∧ (∀ j ∈ V, v j = w j) ∧ Closed V ∧ Holds V w := by
      obtain ⟨g', hg', htg⟩ := Set.mem_sUnion.mp (hv t ht)
      obtain ⟨V, w, rfl, hVc, hVh⟩ := hcg hg'
      have hmem (j : ι) (hj : j ∈ V) : (j, w j) ∈ g :=
        Set.mem_sUnion.mpr ⟨Graph V w, hg', ⟨hj, rfl⟩⟩
      have hVU (j : ι) (hj : j ∈ V) : j ∈ U := ⟨w j, hmem j hj⟩
      exact ⟨V, w, htg.1, fun j hj => hVU j hj,
        fun j hj => huniq j _ _ (hv j (hVU j hj)) (hmem j hj), hVc, hVh⟩
    refine ⟨g, ⟨U, v, hgraph, ?_, ?_⟩, fun h hh => ?_⟩
    · intro t ht k hk j hj
      obtain ⟨V, w, hVt, hVU, _, hVc, _⟩ := hlocal t ht
      exact hVU (hVc t hVt k hk j hj)
    · intro t ht k hk
      obtain ⟨V, w, hVt, _, hVv, hVc, hVw⟩ := hlocal t ht
      calc
        Finsupp.linearCombination R v (i k) = Finsupp.linearCombination R w (i k) := by
          simp only [Finsupp.linearCombination_apply]
          exact Finsupp.sum_congr fun j hj => by rw [hVv j (hVc t hVt k hk j hj)]
        _ = k := hVw t hVt k hk
    · intro j hj
      exact Set.mem_sUnion.mpr ⟨h, hh, hj⟩
  obtain ⟨g, hg⟩ := hmax
  obtain ⟨U, v, hgraph, hclosed, hholds⟩ := hg.1
  have hfull (t : ι) : t ∈ U := by
    by_contra ht
    obtain ⟨V, v', hUV, hVt, hVv, hVc, hVh⟩ :=
      extend_retraction_data_to_closed_set i D correct U v t hclosed hholds
    have hgood : Graph V v' ∈ Good := ⟨V, v', rfl, hVc, hVh⟩
    have hsub : g ⊆ Graph V v' := by
      rw [hgraph]
      rintro ⟨j,a⟩ hx
      change j ∈ U ∧ a = v j at hx
      exact ⟨hUV hx.1, hx.2.trans (hVv j hx.1).symm⟩
    have hle : Graph V v' ⊆ g := hg.2 hgood hsub
    have hm : (t, v' t) ∈ g := hle ⟨hVt, rfl⟩
    rw [hgraph] at hm
    exact ht hm.1
  let η : K →ₗ[R] S ⊗[R] K := TensorProduct.mk R S K 1
  have ηinj : Function.Injective η := by
    intro x y he
    apply sub_eq_zero.mp
    apply eq_zero_of_one_tmul_eq_zero (R := R) (S := S)
    change η (x - y) = 0
    rw [map_sub, he, sub_self]
  obtain ⟨a, ha, hagree⟩ := correct (fun t => η (v t))
  have heqa : a = fun t => η (v t) := by
    funext t
    apply hagree t
    intro k hk
    rw [linearCombination_map η, hholds t (hfull t) k hk]
    rfl
  refine ⟨Finsupp.linearCombination R v, ?_⟩
  ext k
  apply ηinj
  rw [LinearMap.comp_apply, LinearMap.id_apply, ← linearCombination_map η, ← heqa]
  exact ha k

theorem split_injection_descends_into_free_module
    {R S K F : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F] [Module.Free R F]
    [Module.FaithfullyFlat R S]
    (i : K →ₗ[R] F)
    (p : S ⊗[R] F →ₗ[S] S ⊗[R] K)
    (hp : p.comp (lTensor S S i) = LinearMap.id) :
    ∃ q : F →ₗ[R] K, q.comp i = LinearMap.id := by
  let e := (Module.Free.chooseBasis R F).repr
  let i' := e.toLinearMap.comp i
  let p' := p.comp (lTensor S S e.symm.toLinearMap)
  have hp' : p'.comp (lTensor S S i') = LinearMap.id := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro s k
    have hh := DFunLike.congr_fun hp (s ⊗ₜ[R] k)
    simpa only [p', i', lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.id_apply] using hh
  obtain ⟨q, hq⟩ := split_injection_descends_into_free i' p' hp'
  refine ⟨q.comp e.toLinearMap, ?_⟩
  ext k
  exact DFunLike.congr_fun hq k



open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme

namespace OMA.Mo377149

/-- Two sections in the kernel of a square-zero closed immersion multiply to zero on any open. -/
theorem squareZero_ker_app {T T₀ : Scheme} (j : T₀ ⟶ T) [IsClosedImmersion j]
    (hj : j.ker ^ 2 = ⊥) (U : T.Opens) :
    (RingHom.ker (j.app U).hom) ^ 2 = ⊥ := by
  rw [eq_bot_iff, pow_two, Ideal.mul_le]
  intro a ha b hb
  change a * b = 0
  apply T.IsSheaf.section_ext
  intro t ht
  obtain ⟨_, ⟨V, hV, rfl⟩, htV, hVU⟩ :=
    T.isBasis_affineOpens.exists_subset_of_mem_open ht U.isOpen
  refine ⟨V, hVU, htV, ?_⟩
  let r := T.presheaf.map (homOfLE (show V ≤ U from hVU)).op
  have restrict_mem (s : Γ(T, U)) (hs : s ∈ RingHom.ker (j.app U).hom) :
      r s ∈ j.ker.ideal ⟨V, hV⟩ := by
    rw [j.ker_apply]
    change (j.app V) (r s) = 0
    rw [← CommRingCat.comp_apply]
    dsimp only [r]
    rw [j.naturality, CommRingCat.comp_apply, show j.app U s = 0 from hs, map_zero]
  have h := Ideal.mul_mem_mul (restrict_mem a ha) (restrict_mem b hb)
  have he : (j.ker.ideal ⟨V, hV⟩) * (j.ker.ideal ⟨V, hV⟩) = ⊥ := by
    rw [← pow_two]
    exact congrArg (fun I : T.IdealSheafData => I.ideal ⟨V, hV⟩) hj
  rw [he, Ideal.mem_bot] at h
  change r (a * b) = r 0
  rw [map_mul, map_zero, h]

/-- A map whose restriction along a square-zero immersion factors through a closed
subscheme factors through its first infinitesimal neighborhood. -/
theorem factorsFirstNeighborhood {T T₀ X Z : Scheme} (i : Z ⟶ X) [IsClosedImmersion i]
    (j : T₀ ⟶ T) [IsClosedImmersion j] (hj : j.ker ^ 2 = ⊥)
    (a : T ⟶ X) (b : T₀ ⟶ Z) (h : j ≫ a = b ≫ i) :
    ∃ c : T ⟶ (i.ker ^ 2).subscheme, c ≫ (i.ker ^ 2).subschemeι = a := by
  have hle : i.ker ≤ (j ≫ a).ker := by
    rw [h]
    exact b.le_ker_comp i
  have hsq : i.ker ^ 2 ≤ a.ker := by
    apply IdealSheafData.le_ofIdeals_iff.mpr
    intro U
    change (i.ker.ideal U) ^ 2 ≤ RingHom.ker (a.app U).hom
    rw [pow_two, Ideal.mul_le]
    have hmem {s : Γ(X, U)} (hs : s ∈ i.ker.ideal U) :
        a.app U s ∈ RingHom.ker (j.app (a ⁻¹ᵁ U)).hom := by
      have hh := (j ≫ a).ideal_ker_le U (hle U hs)
      rw [Scheme.Hom.comp_app] at hh
      change j.app (a ⁻¹ᵁ U) (a.app U s) = 0 at hh
      exact hh
    intro x hx y hy
    change a.app U (x * y) = 0
    rw [map_mul]
    have hp := Ideal.mul_mem_mul (hmem hx) (hmem hy)
    rwa [← pow_two, squareZero_ker_app j hj, Ideal.mem_bot] at hp
  have hι : (i.ker ^ 2).subschemeι.ker ≤ a.ker := by simpa using hsq
  exact ⟨IsClosedImmersion.lift _ a hι, IsClosedImmersion.lift_fac _ _ _⟩

end OMA.Mo377149

namespace OMA.Mo377149

/-- The first infinitesimal neighborhood of a closed subscheme has the same
underlying set, and the immersion into that neighborhood is square zero. -/
theorem firstNeighborhood_squareZero {X Z : Scheme} (i : Z ⟶ X) [IsClosedImmersion i] :
    ∃ n : Z ⟶ (i.ker ^ 2).subscheme, n ≫ (i.ker ^ 2).subschemeι = i ∧
      IsClosedImmersion n ∧ Surjective n ∧ n.ker ^ 2 = ⊥ := by
  let I := i.ker
  let d := (I ^ 2).subschemeι
  have hle : d.ker ≤ i.ker := by
    rw [IdealSheafData.ker_subschemeι]
    intro U
    change (I.ideal U) ^ 2 ≤ I.ideal U
    exact Ideal.pow_le_self (by decide)
  let n := IsClosedImmersion.lift d i hle
  have hn : n ≫ d = i := IsClosedImmersion.lift_fac d i hle
  letI : IsClosedImmersion (n ≫ d) := hn.symm ▸ inferInstanceAs (IsClosedImmersion i)
  letI : IsClosedImmersion n := IsClosedImmersion.of_comp n d
  refine ⟨n, hn, inferInstance, ⟨?_⟩, ?_⟩
  · intro p
    have hr : Set.range d = Set.range i := by
      calc
        Set.range d = ((I ^ 2).support : Set X) := IdealSheafData.range_subschemeι _
        _ = (I.support : Set X) :=
          congrArg (fun S : TopologicalSpace.Closeds X => (S : Set X))
            (IdealSheafData.support_pow I 2 (by decide))
        _ = closure (Set.range i) := Scheme.Hom.support_ker i
        _ = Set.range i := i.isClosedEmbedding.isClosed_range.closure_eq
    have hp : d p ∈ Set.range d := ⟨p, rfl⟩
    rw [hr] at hp
    obtain ⟨z, hz⟩ := hp
    refine ⟨z, d.isEmbedding.injective ?_⟩
    rwa [← Scheme.Hom.comp_apply, hn]
  · let U (V : X.affineOpens) : (I ^ 2).subscheme.affineOpens :=
      ⟨d ⁻¹ᵁ V.1, V.2.preimage d⟩
    apply IdealSheafData.ext_of_iSup_eq_top U
      (d.iSup_preimage_eq_top (iSup_affineOpens_eq_top X))
    intro V
    have hd : Function.Surjective (d.app V.1).hom := (I ^ 2).subschemeι_app_surjective V
    have hk : (n.ker.map d).ideal V = (n.ker.ideal (U V)).comap (d.app V.1).hom :=
      IdealSheafData.ideal_map_of_isAffineHom n.ker d V
    rw [IdealSheafData.map_ker, hn] at hk
    have hnV : n.ker.ideal (U V) = (I.ideal V).map (d.app V.1).hom := by
      rw [hk, Ideal.map_comap_of_surjective _ hd]
    change (n.ker.ideal (U V)) ^ 2 = ⊥
    rw [hnV, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    exact (I ^ 2).ker_subschemeι_app V ▸ le_refl _

end OMA.Mo377149

namespace OMA.Mo377149

/-- After surjectivity on global sections, affineness lifts across a square-zero thickening. -/
theorem affine_of_squareZero_section_surjective {X Z : Scheme} [IsAffine Z]
    (j : Z ⟶ X) [IsClosedImmersion j] [Surjective j] (hj : j.ker ^ 2 = ⊥)
    (hs : Function.Surjective j.appTop.hom) : IsAffine X := by
  let s : Set Γ(X, ⊤) := {a | IsAffineOpen (X.basicOpen a)}
  have hcover (z : Z) : ∃ a : Γ(X, ⊤), a ∈ s ∧ z ∈ Z.basicOpen (j.appTop a) := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (j z)) isOpen_univ
    have hzV' : z ∈ j ⁻¹ᵁ V := hzV
    obtain ⟨_, ⟨b, rfl⟩, hz, hb⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp (isBasis_basicOpen Z) hzV'
    obtain ⟨a, ha⟩ := hs b
    have hl : j ⁻¹ᵁ X.basicOpen a = Z.basicOpen b := by
      rw [Scheme.preimage_basicOpen]
      exact congrArg Z.basicOpen ha
    have hV' : X.basicOpen a ≤ V := by
      intro x hx
      obtain ⟨w, hw⟩ := Surjective.surj (f := j) x
      have hw' : w ∈ j ⁻¹ᵁ X.basicOpen a := by
        change j w ∈ X.basicOpen a
        rwa [hw]
      rw [hl] at hw'
      have h := hb hw'
      change j w ∈ V at h
      rwa [hw] at h
    have haff : IsAffineOpen (X.basicOpen a) := by
      rw [← inf_eq_right.mpr hV', ← X.basicOpen_res _ (homOfLE le_top).op]
      exact hV.basicOpen _
    exact ⟨a, haff, by rwa [ha]⟩
  have htop : Ideal.span (j.appTop.hom '' s) = ⊤ := by
    apply (isAffineOpen_top Z).iSup_basicOpen_eq_self_iff.mp
    apply le_antisymm le_top
    intro z _
    apply TopologicalSpace.Opens.mem_iSup.mpr
    obtain ⟨a, ha, hz⟩ := hcover z
    exact ⟨⟨j.appTop a, ⟨a, ha, rfl⟩⟩, hz⟩
  apply isAffine_of_isAffineOpen_basicOpen s _ (fun _ h => h)
  have hmap : (Ideal.span s).map j.appTop.hom = ⊤ := (Ideal.map_span _ _).trans htop
  obtain ⟨r, hr, hval⟩ :=
    (Ideal.mem_map_iff_of_surjective j.appTop.hom hs).mp (show (1 : Γ(Z, ⊤)) ∈
      (Ideal.span s).map j.appTop.hom by rw [hmap]; exact Submodule.mem_top)
  have hker : 1 - r ∈ RingHom.ker j.appTop.hom := by
    change j.appTop (1 - r) = 0
    rw [map_sub, map_one, hval, sub_self]
  have hnil := Ideal.mul_mem_mul hker hker
  have hnilTop : (RingHom.ker j.appTop.hom) ^ 2 = ⊥ := squareZero_ker_app j hj ⊤
  rw [← pow_two, hnilTop, Ideal.mem_bot] at hnil
  have hrunit : IsUnit r := by
    refine ⟨⟨r, 2 - r, ?_, ?_⟩, rfl⟩
    · linear_combination -hnil
    · linear_combination -hnil
  exact Ideal.eq_top_of_isUnit_mem _ hr hrunit

end OMA.Mo377149

open TensorProduct TensorProduct.AlgebraTensorModule
namespace OMA.Mo377149
/-- Rearrange the base change along two extensions of the same ring. -/
noncomputable def tensorRearrange (R B S M : Type u) [CommRing R] [CommRing B] [CommRing S]
    [Algebra R B] [Algebra R S] [AddCommGroup M] [Module R M] [Module B M]
    [IsScalarTower R B M] :
    (B ⊗[R] S) ⊗[B] M ≃ₗ[B] M ⊗[R] S :=
  TensorProduct.comm B (B ⊗[R] S) M ≪≫ₗ
    AlgebraTensorModule.cancelBaseChange R B B M S

@[simp]
theorem tensorRearrange_one {R B S M : Type u} [CommRing R] [CommRing B] [CommRing S]
    [Algebra R B] [Algebra R S] [AddCommGroup M] [Module R M] [Module B M]
    [IsScalarTower R B M] (x : M) :
    tensorRearrange R B S M (1 ⊗ₜ[B] x) = x ⊗ₜ[R] (1 : S) := by
  change tensorRearrange R B S M (((1 : B) ⊗ₜ[R] (1 : S)) ⊗ₜ[B] x) = _
  simp [tensorRearrange]


end OMA.Mo377149

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OMA.S_mo_377149


theorem mo377149_etaleLocal_pullback {X Y Y' : Scheme} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (h : EtaleLocalSquareZeroLifting f) :
    EtaleLocalSquareZeroLifting (pullback.snd f g) := by
  intro R I hI i y x hx
  have hc : (x ≫ pullback.fst f g) ≫ f = i ≫ (y ≫ g) := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hx, Category.assoc]
  obtain ⟨T, e, he, hs, z, hz, hzx⟩ :=
    h R I hI (y ≫ g) (x ≫ pullback.fst f g) hc
  refine ⟨T, e, he, hs, pullback.lift z (e ≫ y) ?_, pullback.lift_snd _ _ _, ?_⟩
  · simpa only [Category.assoc] using hz
  · apply pullback.hom_ext
    · simpa only [Category.assoc, pullback.lift_fst] using hzx
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, hx,
        ← Category.assoc, pullback.condition, Category.assoc]


theorem mo377149_quotient_surjective (R : CommRingCat) (I : Ideal R)
    (hI : I ^ 2 = ⊥) : Surjective (quotientImmersion R I) := by
  have hn : I ≤ nilradical R := by
    intro a ha
    change ∃ n : ℕ, a ^ n ∈ (⊥ : Ideal R)
    refine ⟨2, ?_⟩
    rw [← hI, pow_two, pow_two]
    exact Ideal.mul_mem_mul ha ha
  exact ⟨(PrimeSpectrum.comap_quotientMk_bijective_of_le_nilradical hn).2⟩

theorem mo377149_etaleLocal_open {U X Y : Scheme} {j : U ⟶ X}
    [IsOpenImmersion j] {f : X ⟶ Y} (h : EtaleLocalSquareZeroLifting f) :
    EtaleLocalSquareZeroLifting (j ≫ f) := by
  intro R I hI i y x hx
  obtain ⟨T, e, he, hs, z, hz, hzx⟩ :=
    h R I hI y (x ≫ j) ((Category.assoc _ _ _).trans hx)
  have : Surjective i := mo377149_quotient_surjective R I hI
  change pullback.fst e i ≫ z = pullback.snd e i ≫ (x ≫ j) at hzx
  have hr : Set.range z ⊆ Set.range j := by
    rintro a ⟨w, rfl⟩
    obtain ⟨p, hp⟩ := Surjective.surj (f := pullback.fst e i) w
    refine ⟨x (pullback.snd e i p), ?_⟩
    have hh := congrArg (fun k : pullback e i ⟶ X => k p) hzx
    simpa only [Scheme.Hom.comp_apply, hp] using hh.symm
  let z' := IsOpenImmersion.lift j z hr
  have hz' : z' ≫ j = z := IsOpenImmersion.lift_fac j z hr
  refine ⟨T, e, he, hs, z', ?_, ?_⟩
  · rwa [← Category.assoc, hz']
  · apply (cancel_mono j).mp
    rw [Category.assoc, hz', hzx, Category.assoc]


def mo377149_quotientMap {R S : Type u} [CommRing R] [CommRing S] (I : Ideal R)
    (e : R →+* S) : R ⧸ I →+* S ⧸ I.map e :=
  Ideal.Quotient.lift I ((Ideal.Quotient.mk (I.map e)).comp e) fun _ ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem e ha)



open Algebra

namespace OMA.Mo377149


variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]

/-- Every square-zero extension of R/I over R is a quotient of a trivial extension
of R by a free R/I-module, whose kernel over R/I is still square zero. -/
theorem squareZeroPresentation (I : Ideal R) (hI : I ^ 2 = ⊥) (q : B →+* R ⧸ I)
    (hq : q.comp (algebraMap R B) = Ideal.Quotient.mk I)
    (hJ : (RingHom.ker q) ^ 2 = ⊥) :
    ∃ (F : Type u) (_ : AddCommGroup F) (_ : Module (R ⧸ I) F)
      (_ : Module R F) (_ : Module Rᵐᵒᵖ F) (_ : IsCentralScalar R F)
      (_ : IsScalarTower R (R ⧸ I) F)
      (_ : Module.Free (R ⧸ I) F), let D := TrivSqZeroExt R F
      ∃ (p : D →+* B), p.comp (TrivSqZeroExt.inlHom R F) = algebraMap R B ∧
        Function.Surjective p ∧ (∀ d, q (p d) = Ideal.Quotient.mk I d.fst) ∧
        (RingHom.ker (q.comp p)) ^ 2 = ⊥ := by
  let J := RingHom.ker q
  let J₀ := J.restrictScalars R
  let F := J →₀ (R ⧸ I)
  have hc (r : R) : q (algebraMap R B r) = Ideal.Quotient.mk I r :=
    DFunLike.congr_fun hq r
  have squareJ (a b : J) : (a : B) * (b : B) = 0 := by
    have hh := Ideal.mul_mem_mul a.property b.property
    rwa [← pow_two, hJ, Ideal.mem_bot] at hh
  have htorsion : Module.IsTorsionBySet R J₀ I := by
    intro x r
    apply Subtype.ext
    change (r : R) • (x : B) = 0
    rw [Algebra.smul_def]
    have hr : algebraMap R B (r : R) ∈ J := by
      change q (algebraMap R B r) = 0
      rw [hc]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr r.property
    exact squareJ ⟨algebraMap R B r, hr⟩ x
  letI : Module (R ⧸ I) J₀ := htorsion.module
  letI : IsScalarTower R (R ⧸ I) J₀ := htorsion.isScalarTower
  let s : F →ₗ[R ⧸ I] J₀ := Finsupp.linearCombination _ id
  have hs : Function.Surjective s := Finsupp.linearCombination_surjective _ Function.surjective_id
  let s₀ : F →ₗ[R] J₀ := s.restrictScalars R
  let D := TrivSqZeroExt R F
  let i : R →+* D := TrivSqZeroExt.inlHom R F
  let p : D →+* B :=
    { toFun := fun d => algebraMap R B d.fst + (s₀ d.snd : B)
      map_zero' := by simp
      map_one' := by simp
      map_add' a b := by
        change algebraMap R B (a.fst + b.fst) + (s₀ (a.snd + b.snd) : B) =
          (algebraMap R B a.fst + (s₀ a.snd : B)) + (algebraMap R B b.fst + (s₀ b.snd : B))
        rw [map_add, map_add]
        change algebraMap R B a.fst + algebraMap R B b.fst +
            ((s₀ a.snd : B) + (s₀ b.snd : B)) = _
        ring
      map_mul' a b := by
        change algebraMap R B (a.fst * b.fst) +
            (s₀ (a.fst • b.snd + (MulOpposite.op b.fst) • a.snd) : B) =
          (algebraMap R B a.fst + (s₀ a.snd : B)) *
            (algebraMap R B b.fst + (s₀ b.snd : B))
        rw [op_smul_eq_smul, map_mul, map_add, map_smul, map_smul]
        change algebraMap R B a.fst * algebraMap R B b.fst +
            (a.fst • (s₀ b.snd : B) + b.fst • (s₀ a.snd : B)) = _
        rw [Algebra.smul_def, Algebra.smul_def]
        change algebraMap R B a.fst * algebraMap R B b.fst +
              (algebraMap R B a.fst * (s₀ b.snd : B) + algebraMap R B b.fst * (s₀ a.snd : B)) =
          (algebraMap R B a.fst + (s₀ a.snd : B)) *
            (algebraMap R B b.fst + (s₀ b.snd : B))
        linear_combination -(squareJ (s₀ a.snd) (s₀ b.snd)) }
  have hp (d : D) : q (p d) = Ideal.Quotient.mk I d.fst := by
    change q (algebraMap R B d.fst + (s₀ d.snd : B)) = _
    rw [map_add, hc, show q (s₀ d.snd : B) = 0 from (s₀ d.snd).property, add_zero]
  refine ⟨F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, p, ?_, ?_, hp, ?_⟩
  · ext r
    change algebraMap R B r + (s₀ 0 : B) = algebraMap R B r
    simp
  · intro b
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (q b)
    let w : J₀ := ⟨b - algebraMap R B r, by
      change q (b - algebraMap R B r) = 0
      rw [map_sub, hc, hr, sub_self]⟩
    obtain ⟨f, hf⟩ := hs w
    refine ⟨⟨r, f⟩, ?_⟩
    change algebraMap R B r + (s₀ f : B) = b
    rw [show s₀ f = w from hf]
    change algebraMap R B r + (b - algebraMap R B r) = b
    ring
  · rw [eq_bot_iff, pow_two, Ideal.mul_le]
    intro a ha b hb
    change q (p a) = 0 at ha
    change q (p b) = 0 at hb
    have haI : a.fst ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp ((hp a).symm.trans ha)
    have hbI : b.fst ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp ((hp b).symm.trans hb)
    change a * b = 0
    apply TrivSqZeroExt.ext
    · change a.fst * b.fst = 0
      have hh := Ideal.mul_mem_mul haI hbI
      rwa [← pow_two, hI, Ideal.mem_bot] at hh
    · rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
      have hzero (r : R) (hr : r ∈ I) (f : F) : r • f = 0 := by
        rw [← algebraMap_smul (R ⧸ I) r f]
        change (Ideal.Quotient.mk I r) • f = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, zero_smul]
      rw [hzero _ haI, hzero _ hbI, add_zero]
      rfl

end OMA.Mo377149


open Algebra

namespace OMA.Mo377149


variable {R B F : Type u} [CommRing R] [CommRing B] [Algebra R B]
  [AddCommGroup F] [Module R F] [Module Rᵐᵒᵖ F] [IsCentralScalar R F]

/-- A retraction of the projection of the presentation kernel into the free
summand gives a ring retraction over R/I. -/
theorem ringRetraction_of_kernelProjection (I : Ideal R) (hI : I ^ 2 = ⊥)
    (q : B →+* R ⧸ I) (p : TrivSqZeroExt R F →+* B)
    (hp : p.comp (TrivSqZeroExt.inlHom R F) = algebraMap R B)
    (hs : Function.Surjective p) (hqp : ∀ d, q (p d) = Ideal.Quotient.mk I d.fst)
    (ρ : F →ₗ[R] (RingHom.ker p).restrictScalars R)
    (hρ : ∀ k : (RingHom.ker p).restrictScalars R, ρ k.val.snd = k) :
    ∃ t : B →+* R, t.comp (algebraMap R B) = RingHom.id R ∧
      (Ideal.Quotient.mk I).comp t = q := by
  let D := TrivSqZeroExt R F
  let K := (RingHom.ker p).restrictScalars R
  let π := (TrivSqZeroExt.fstHom R R F).toLinearMap
  let θ := -(π ∘ₗ K.subtype ∘ₗ ρ)
  have hK (k : K) : k.val.fst ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh := hqp k.val
    rw [show p k.val = 0 from k.property, map_zero] at hh
    exact hh.symm
  have hθ (f : F) : θ f ∈ I := I.neg_mem (hK (ρ f))
  have hθ₂ (f g : F) : θ f * θ g = 0 := by
    have hh := Ideal.mul_mem_mul (hθ f) (hθ g)
    rwa [← pow_two, hI, Ideal.mem_bot] at hh
  let τ : D →ₐ[R] R := TrivSqZeroExt.liftEquivOfComm ⟨θ, hθ₂⟩
  have hτ (d : D) : τ d = d.fst - (ρ d.snd).val.fst := by
    change d.fst + -(ρ d.snd).val.fst = _
    rw [sub_eq_add_neg]
  have hkill (d : D) (hd : d ∈ RingHom.ker p) : τ d = 0 := by
    have hsplit := hρ (⟨d, hd⟩ : K)
    change ρ d.snd = (⟨d, hd⟩ : K) at hsplit
    rw [hτ, hsplit, sub_self]
  let e := p.quotientKerEquivOfSurjective hs
  let t := (Ideal.Quotient.lift (RingHom.ker p) τ.toRingHom hkill).comp e.symm.toRingHom
  have ht (d : D) : t (p d) = τ d := by
    change (Ideal.Quotient.lift (RingHom.ker p) τ.toRingHom hkill) (e.symm (p d)) = _
    rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
    rfl
  refine ⟨t, ?_, ?_⟩
  · ext r
    have hh := DFunLike.congr_fun hp r
    change p (TrivSqZeroExt.inl r) = algebraMap R B r at hh
    change t (algebraMap R B r) = r
    rw [← hh, ht, hτ]
    simp
  · ext b
    obtain ⟨d, rfl⟩ := hs b
    change Ideal.Quotient.mk I (t (p d)) = q (p d)
    rw [ht, hτ, hqp, map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr (hK (ρ d.snd)), sub_zero]

end OMA.Mo377149


open Algebra TensorProduct TensorProduct.AlgebraTensorModule

namespace OMA.Mo377149


variable {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]

/-- A faithfully flat lift of the quotient map splits the projection of
its kernel into the free module of a square-zero presentation. -/
theorem kernelProjection_splits (I : Ideal R)
    {F : Type u} [AddCommGroup F] [Module (R ⧸ I) F] [Module R F]
    [Module Rᵐᵒᵖ F] [IsCentralScalar R F] [IsScalarTower R (R ⧸ I) F] [Module.Free (R ⧸ I) F]
    (p : TrivSqZeroExt R F →+* B) (q : B →+* R ⧸ I)
    (hp : p.comp (TrivSqZeroExt.inlHom R F) = algebraMap R B)
    (hqp : ∀ d, q (p d) = Ideal.Quotient.mk I d.fst)
    (hL : (RingHom.ker (q.comp p)) ^ 2 = ⊥)
    (S : Type u) [CommRing S] [Algebra (TrivSqZeroExt R F) S]
    [Module.FaithfullyFlat (TrivSqZeroExt R F) S]
    (ℓ : B →+* S)
    (hℓ : ℓ.comp (algebraMap R B) =
      (algebraMap (TrivSqZeroExt R F) S).comp (TrivSqZeroExt.inlHom R F))
    (hclose : ∀ d, algebraMap (TrivSqZeroExt R F) S d - ℓ (p d) ∈
      (RingHom.ker p).map (algebraMap (TrivSqZeroExt R F) S)) :
    ∃ r : F →ₗ[R] (RingHom.ker p).restrictScalars R,
      ∀ k : (RingHom.ker p).restrictScalars R, r k.val.snd = k := by
  let D := TrivSqZeroExt R F
  let A := R ⧸ I
  let qD : D →+* A := q.comp p
  letI : Algebra D A := qD.toAlgebra
  letI : IsScalarTower R D A := IsScalarTower.of_algebraMap_eq fun r => by
    change Ideal.Quotient.mk I r = q (p (TrivSqZeroExt.inl r))
    rw [hqp]
    rfl
  letI : Algebra R S := Algebra.compHom S (algebraMap R D)
  letI : IsScalarTower R D S := IsScalarTower.of_algebraMap_eq' rfl
  let L := RingHom.ker qD
  let K := RingHom.ker p
  let KR := K.restrictScalars R
  let KS := K.map (algebraMap D S)
  have hKL : K ≤ L := by
    intro x hx
    change q (p x) = 0
    rw [show p x = 0 from hx, map_zero]
  have hL₂ (x y : D) (hx : x ∈ L) (hy : y ∈ L) : x * y = 0 := by
    have hh := Ideal.mul_mem_mul hx hy
    rwa [← pow_two, show L ^ 2 = ⊥ from hL, Ideal.mem_bot] at hh
  have torsion : Module.IsTorsionBySet R KR I := by
    intro k r
    apply Subtype.ext
    change (r : R) • (k.val : D) = 0
    rw [Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl]
    apply hL₂ _ _ _ (hKL k.property)
    change q (p (TrivSqZeroExt.inl (r : R))) = 0
    rw [hqp]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr r.property
  letI : Module A KR := torsion.module
  letI : IsScalarTower R A KR := torsion.isScalarTower
  letI : Module D KR := inferInstanceAs (Module D K)
  letI : IsScalarTower D A KR := IsScalarTower.of_algebraMap_smul fun d k => by
    change q (p d) • k = d • k
    rw [hqp, Module.IsTorsionBySet.mk_smul torsion]
    apply Subtype.ext
    change d.fst • (k.val : D) = d * k.val
    rw [Algebra.smul_def, TrivSqZeroExt.algebraMap_eq_inl]
    have hd : d - TrivSqZeroExt.inl d.fst ∈ L := by
      change q (p (d - TrivSqZeroExt.inl d.fst)) = 0
      rw [map_sub, map_sub, hqp, hqp]
      exact sub_self _
    have hh := hL₂ _ _ hd (hKL k.property)
    rwa [sub_mul, sub_eq_zero, eq_comm] at hh
  let T := A ⊗[D] S
  letI : IsScalarTower R D (T ⊗[A] KR) := IsScalarTower.of_algebraMap_smul fun d b => by
    rw [← algebraMap_smul A (algebraMap R D d) b, ← algebraMap_smul A d b,
      ← IsScalarTower.algebraMap_apply R D A]
  let ED : (T ⊗[A] KR) ≃ₗ[D] KS :=
    (tensorRearrange D A S KR).restrictScalars D ≪≫ₗ
      TensorProduct.comm D KR S ≪≫ₗ (idealExtensionTensor (R := D) (S := S) K).restrictScalars D
  let E : (T ⊗[A] KR) ≃ₗ[R] KS.restrictScalars R := ED.restrictScalars R
  have he (k : KR) : (E (1 ⊗ₜ[A] k) : S) = algebraMap D S k.val := by
    change (idealExtensionTensor (R := D) (S := S) K
      (TensorProduct.comm D KR S (tensorRearrange D A S KR (1 ⊗ₜ[A] k))) : S) = _
    rw [tensorRearrange_one (R := D) (B := A) (S := S) k, TensorProduct.comm_tmul]
    exact (idealExtensionTensor_tmul K (1 : S) (show ↥K from k)).trans (one_mul _)
  have hover (r : R) :
      ℓ (p (TrivSqZeroExt.inl r)) = algebraMap D S (TrivSqZeroExt.inl r) := by
    have h₁ := DFunLike.congr_fun hp r
    have h₂ := DFunLike.congr_fun hℓ r
    change p (TrivSqZeroExt.inl r) = algebraMap R B r at h₁
    change ℓ (algebraMap R B r) = algebraMap D S (TrivSqZeroExt.inl r) at h₂
    exact (congrArg ℓ h₁).trans h₂
  let δ : F →ₗ[R] KS.restrictScalars R :=
    { toFun := fun f => ⟨algebraMap D S (TrivSqZeroExt.inr f) - ℓ (p (TrivSqZeroExt.inr f)), hclose _⟩
      map_add' f g := by
        apply Subtype.ext
        change algebraMap D S (TrivSqZeroExt.inr (f + g)) - ℓ (p (TrivSqZeroExt.inr (f + g))) =
          (algebraMap D S (TrivSqZeroExt.inr f) - ℓ (p (TrivSqZeroExt.inr f))) +
          (algebraMap D S (TrivSqZeroExt.inr g) - ℓ (p (TrivSqZeroExt.inr g)))
        rw [TrivSqZeroExt.inr_add, map_add, map_add, map_add]
        abel
      map_smul' := fun r f => Subtype.ext (by
        change algebraMap D S (TrivSqZeroExt.inr (r • f)) - ℓ (p (TrivSqZeroExt.inr (r • f))) =
          r • (algebraMap D S (TrivSqZeroExt.inr f) - ℓ (p (TrivSqZeroExt.inr f)))
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R D S,
          TrivSqZeroExt.algebraMap_eq_inl, ← TrivSqZeroExt.inl_mul_inr,
          map_mul, map_mul, map_mul, hover, mul_sub]) }
  have hA : Function.Surjective (algebraMap R A) := Ideal.Quotient.mk_surjective
  let iR : KR →ₗ[R] F := (TrivSqZeroExt.sndHom R F).comp KR.subtype
  let iA := iR.extendScalarsOfSurjective hA
  let rA := (E.symm.toLinearMap.comp δ).extendScalarsOfSurjective hA
  have hrA (k : KR) : rA (iA k) = 1 ⊗ₜ[A] k := by
    apply E.injective
    change E (E.symm (δ k.val.snd)) = E (1 ⊗ₜ[A] k)
    rw [LinearEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [he]
    change algebraMap D S (TrivSqZeroExt.inr k.val.snd) -
      ℓ (p (TrivSqZeroExt.inr k.val.snd)) = algebraMap D S k.val
    have hk : p k.val = 0 := k.property
    have hdecomp : TrivSqZeroExt.inl k.val.fst + TrivSqZeroExt.inr k.val.snd = k.val :=
      TrivSqZeroExt.ext (by simp) (by simp)
    have hzero := hover k.val.fst
    have hδ : algebraMap D S k.val - ℓ (p k.val) =
        (algebraMap D S (TrivSqZeroExt.inl k.val.fst) - ℓ (p (TrivSqZeroExt.inl k.val.fst))) +
        (algebraMap D S (TrivSqZeroExt.inr k.val.snd) - ℓ (p (TrivSqZeroExt.inr k.val.snd))) := by
      conv_lhs => rw [← hdecomp, map_add, map_add, map_add]
      abel
    rw [hk, map_zero, sub_zero, hzero, sub_self, zero_add] at hδ
    exact hδ.symm
  let rT := LinearMap.liftBaseChange T rA
  have hsplit : rT.comp (lTensor T T iA) = LinearMap.id := by
    apply AlgebraTensorModule.ext
    intro t k
    simp only [rT, LinearMap.comp_apply, lTensor_tmul, LinearMap.liftBaseChange_tmul,
      hrA, smul_tmul', smul_eq_mul, mul_one, LinearMap.id_apply]
  obtain ⟨r, hr⟩ := split_injection_descends_into_free_module iA rT hsplit
  exact ⟨r.restrictScalars R, fun k => DFunLike.congr_fun hr k⟩

end OMA.Mo377149


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_377149

namespace OMA.Mo377149


/-- The outstanding descent step for a first infinitesimal neighborhood. -/
def AffineNeighborhoodRetraction : Prop :=
  ∀ (R : CommRingCat.{u}) (I : Ideal R) (_ : I ^ 2 = ⊥)
    (U : Scheme.{u}) (p : U ⟶ Spec R), EtaleLocalSquareZeroLifting p →
    ∀ (N : Scheme.{u}) [IsAffine N] (d : N ⟶ U) [IsClosedImmersion d]
      (n : Spec (CommRingCat.of (R ⧸ I)) ⟶ N) [IsClosedImmersion n] [Surjective n],
        n.ker ^ 2 = ⊥ → n ≫ (d ≫ p) = quotientImmersion R I →
        (∀ (T T₀ : Scheme.{u}) (j : T₀ ⟶ T) [IsClosedImmersion j], j.ker ^ 2 = ⊥ →
          ∀ (a : T ⟶ U) (b : T₀ ⟶ Spec (CommRingCat.of (R ⧸ I))),
            j ≫ a = b ≫ (n ≫ d) → ∃ c : T ⟶ N, c ≫ d = a) →
        ∃ z : Spec R ⟶ N, z ≫ (d ≫ p) = 𝟙 _ ∧ quotientImmersion R I ≫ z = n

theorem global_of_affineNeighborhoodRetraction
    (H : AffineNeighborhoodRetraction.{u}) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (h : EtaleLocalSquareZeroLifting f) : GlobalSquareZeroLifting f := by
  intro R I hI y x hx
  let i := quotientImmersion R I
  have hi : IsClosedImmersion i := IsClosedImmersion.spec_of_quotient_mk I
  let k := pullback.lift x i hx
  let g := pullback.snd f y
  have hk : k ≫ g = i := pullback.lift_snd _ _ _
  letI : IsImmersion (k ≫ g) := hk.symm ▸ (inferInstance : IsImmersion i)
  letI : IsImmersion k := IsImmersion.of_comp k g
  let U := k.coborderRange
  let s := k.liftCoborder
  let p := U.ι ≫ g
  have hsp : s ≫ p = i := by
    rw [← Category.assoc, Scheme.Hom.liftCoborder_ι]
    exact hk
  let N := (s.ker ^ 2).subscheme
  let d := (s.ker ^ 2).subschemeι
  obtain ⟨n, hn, hnclosed, hnsurj, hnsq⟩ := firstNeighborhood_squareZero s
  letI : IsClosedImmersion n := hnclosed
  letI : Surjective n := hnsurj
  have hndp : n ≫ (d ≫ p) = i := by rwa [← Category.assoc, hn]
  have hsurj : Function.Surjective n.appTop.hom := by
    intro w
    have Hsurj : Function.Surjective i.appTop.hom :=
      Scheme.Hom.app_surjective i ⊤ (isAffineOpen_top (Spec R))
    obtain ⟨a, ha⟩ := Hsurj w
    refine ⟨(d ≫ p).appTop a, ?_⟩
    rw [← hndp, Scheme.Hom.comp_appTop] at ha
    exact ha
  haveI : IsAffine N := affine_of_squareZero_section_surjective n hnsq hsurj
  have hlocal : EtaleLocalSquareZeroLifting p :=
    mo377149_etaleLocal_open (j := U.ι) (mo377149_etaleLocal_pullback (g := y) h)
  obtain ⟨z, hz, hzn⟩ := H R I hI U p hlocal N d n hnsq hndp (by
    intro T T₀ j hj hjsq a b hab
    rw [hn] at hab
    exact factorsFirstNeighborhood s j hjsq a b hab)
  let w := z ≫ d ≫ U.ι
  have hw : w ≫ g = 𝟙 _ := by
    simpa only [w, p, Category.assoc] using hz
  have hiw : i ≫ w = k := by
    dsimp only [w]
    rw [← Category.assoc, ← Category.assoc, hzn, hn, Scheme.Hom.liftCoborder_ι]
  refine ⟨w ≫ pullback.fst f y, ?_, ?_⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hw, Category.id_comp]
  · rw [← Category.assoc, hiw, pullback.lift_fst]

theorem exact_of_affineNeighborhoodRetraction (H : AffineNeighborhoodRetraction.{u}) :
    type_of% @OMA.S_mo_377149.main.{u} := by
  intro X Y _ _ _ _ f
  refine ⟨?_, global_of_affineNeighborhoodRetraction H⟩
  intro h R I hI i y x hx
  obtain ⟨z, hz, hzx⟩ := h R I hI y x hx
  refine ⟨R, 𝟙 _, inferInstance, inferInstance, z, ?_, ?_⟩
  · simpa using hz
  · have hp : pullback.fst (𝟙 (Spec R)) (quotientImmersion R I) =
        pullback.snd (𝟙 (Spec R)) (quotientImmersion R I) ≫ quotientImmersion R I := by
      simpa only [Category.comp_id] using
        (pullback.condition (f := 𝟙 (Spec R)) (g := quotientImmersion R I))
    rw [hp, Category.assoc, hzx]

end OMA.Mo377149


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_377149

namespace OMA.Mo377149


theorem quotientImmersion_ker_sq (R : CommRingCat.{u}) (I : Ideal R) (hI : I ^ 2 = ⊥) :
    (quotientImmersion R I).ker ^ 2 = ⊥ := by
  let j := quotientImmersion R I
  letI : IsClosedImmersion j := IsClosedImmersion.spec_of_quotient_mk I
  apply Scheme.IdealSheafData.ext_of_isAffine
  change (j.ker.ideal ⟨⊤, isAffineOpen_top (Spec R)⟩) ^ 2 = ⊥
  rw [Scheme.Hom.ker_apply]
  let e := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  let e' := (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).commRingCatIsoToRingEquiv
  have he (x : Γ(Spec R, ⊤)) : e' (j.appTop x) = Ideal.Quotient.mk I (e x) :=
    congrArg (fun f : Γ(Spec R, ⊤) ⟶ CommRingCat.of (R ⧸ I) => f x)
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (Ideal.Quotient.mk I)))
  rw [eq_bot_iff, pow_two, Ideal.mul_le]
  intro a ha b hb
  have ha' : e a ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [← he, show j.appTop a = 0 from ha, map_zero])
  have hb' : e b ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [← he, show j.appTop b = 0 from hb, map_zero])
  have hab := Ideal.mul_mem_mul ha' hb'
  rw [← pow_two, hI, Ideal.mem_bot] at hab
  apply e.injective
  change e (a * b) = e 0
  rwa [map_mul, map_zero]

theorem lift_affineNeighborhood_test
    (R B D : CommRingCat.{u}) {U : Scheme.{u}}
    (I : Ideal R) (g : R ⟶ B) (q : B ⟶ CommRingCat.of (R ⧸ I))
    (p : U ⟶ Spec R) (d : Spec B ⟶ U) [IsClosedImmersion d]
    (hdp : d ≫ p = Spec.map g)
    (h : EtaleLocalSquareZeroLifting p)
    (hfactor : ∀ (T T₀ : Scheme.{u}) (j : T₀ ⟶ T) [IsClosedImmersion j], j.ker ^ 2 = ⊥ →
      ∀ (a : T ⟶ U) (b : T₀ ⟶ Spec (CommRingCat.of (R ⧸ I))),
        j ≫ a = b ≫ (Spec.map q ≫ d) → ∃ c : T ⟶ Spec B, c ≫ d = a)
    (i : R ⟶ D) (s : D ⟶ B) (his : i ≫ s = g)
    (hS : Function.Surjective s.hom) (hQ : Function.Surjective q.hom)
    (hL : (RingHom.ker (q.hom.comp s.hom)) ^ 2 = ⊥) :
    ∃ (S : CommRingCat.{u}) (e : D ⟶ S) (l : B ⟶ S),
      e.hom.Etale ∧ Function.Surjective (PrimeSpectrum.comap e.hom) ∧
        g ≫ l = i ≫ e ∧
        ∀ x : D, e.hom x - l.hom (s.hom x) ∈ (RingHom.ker s.hom).map e.hom := by
  let K := RingHom.ker s.hom
  let L := RingHom.ker (q.hom.comp s.hom)
  have hKL : K ≤ L := by
    intro x hx
    change q.hom (s.hom x) = 0
    rw [show s.hom x = 0 from hx, map_zero]
  have hK : K ^ 2 = ⊥ := bot_unique ((pow_le_pow_left' hKL 2).trans hL.le)
  let v : D ⧸ K ≃+* B := s.hom.quotientKerEquivOfSurjective hS
  let b : B ⟶ CommRingCat.of (D ⧸ K) := CommRingCat.ofHom v.symm.toRingHom
  let qK : D ⟶ CommRingCat.of (D ⧸ K) := CommRingCat.ofHom (Ideal.Quotient.mk K)
  have hb : s ≫ b = qK := by
    ext x
    exact RingHom.quotientKerEquivOfSurjective_symm_apply hS x
  have htest : (Spec.map b ≫ d) ≫ p = quotientImmersion D K ≫ Spec.map i := by
    rw [Category.assoc, hdp, ← Spec.map_comp, show quotientImmersion D K = Spec.map qK from rfl,
      ← Spec.map_comp, ← his, Category.assoc, hb]
  obtain ⟨S, es, he, hs, zs, hy, hx⟩ := h D K hK (Spec.map i) (Spec.map b ≫ d) htest
  let e := Spec.preimage es
  have hem : Spec.map e = es := Spec.map_preimage _
  have he' : e.hom.Etale := HasRingHomProperty.Spec_iff.mp (hem.symm ▸ he)
  have hs' : Function.Surjective (PrimeSpectrum.comap e.hom) :=
    (show Surjective (Spec.map e) from hem.symm ▸ hs).surj
  let extMap (J : Ideal S) (hJ : K.map e.hom ≤ J) : D ⧸ K →+* S ⧸ J :=
    Ideal.Quotient.lift K ((Ideal.Quotient.mk J).comp e.hom) fun x hx =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (hJ (Ideal.mem_map_of_mem e.hom hx))
  have control (J : Ideal S) (hJ : K.map e.hom ≤ J) :
      quotientImmersion S J ≫ zs =
        Spec.map (CommRingCat.ofHom (extMap J hJ)) ≫ (Spec.map b ≫ d) := by
    let j := quotientImmersion S J
    let r := CommRingCat.ofHom (extMap J hJ)
    have hcomp : j ≫ es = Spec.map r ≫ quotientImmersion D K := by
      rw [← hem]
      change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) ≫ Spec.map e =
        Spec.map r ≫ Spec.map qK
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
    let z := pullback.lift j (Spec.map r) hcomp
    simpa only [Category.assoc, z, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using
      congrArg (fun a => z ≫ a) hx
  let J := L.map e.hom
  have hJ : J ^ 2 = ⊥ := by
    change (L.map e.hom) ^ 2 = ⊥
    rw [← Ideal.map_pow, show L ^ 2 = ⊥ from hL, Ideal.map_bot]
  let j := quotientImmersion S J
  letI : IsClosedImmersion j := IsClosedImmersion.spec_of_quotient_mk J
  let w : D ⧸ L ≃+* (R ⧸ I) :=
    (q.hom.comp s.hom).quotientKerEquivOfSurjective (hQ.comp hS)
  let t : CommRingCat.of (R ⧸ I) ⟶ CommRingCat.of (S ⧸ J) :=
    CommRingCat.ofHom ((mo377149_quotientMap L e.hom).comp w.symm.toRingHom)
  have ht (x : D) : t.hom (q.hom (s.hom x)) = Ideal.Quotient.mk J (e.hom x) := by
    change mo377149_quotientMap L e.hom (w.symm ((q.hom.comp s.hom) x)) = _
    rw [RingHom.quotientKerEquivOfSurjective_symm_apply]
    rfl
  have hcomp : b ≫ CommRingCat.ofHom (extMap J (Ideal.map_mono hKL)) = q ≫ t := by
    ext x
    obtain ⟨r, rfl⟩ := hS x
    change extMap J (Ideal.map_mono hKL) (v.symm (s.hom r)) = t.hom (q.hom (s.hom r))
    rw [RingHom.quotientKerEquivOfSurjective_symm_apply, ht]
    rfl
  have hzj : j ≫ zs = Spec.map t ≫ (Spec.map q ≫ d) := by
    rw [control J (Ideal.map_mono hKL), ← Category.assoc, ← Spec.map_comp,
      hcomp, Spec.map_comp, Category.assoc]
  obtain ⟨z, hz⟩ := hfactor _ _ j (quotientImmersion_ker_sq S J hJ) zs (Spec.map t) hzj
  let l := Spec.preimage z
  refine ⟨S, e, l, he', hs', ?_, ?_⟩
  · apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, hem, ← hdp, ← Category.assoc, hz]
    exact hy
  · let J' := K.map e.hom
    let u : S ⟶ CommRingCat.of (S ⧸ J') := CommRingCat.ofHom (Ideal.Quotient.mk J')
    let r := CommRingCat.ofHom (extMap J' le_rfl)
    have hcr : Spec.map u ≫ z = Spec.map r ≫ Spec.map b := by
      apply (cancel_mono d).mp
      rw [Category.assoc, hz, Category.assoc]
      exact control J' le_rfl
    have hl : l ≫ u = b ≫ r := by
      apply Spec.map_injective
      simpa only [Spec.map_comp, l, Spec.map_preimage] using hcr
    intro x
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, sub_eq_zero]
    have heq := congrArg (fun k : B ⟶ CommRingCat.of (S ⧸ J') => k.hom (s.hom x)) hl
    change Ideal.Quotient.mk J' (l.hom (s.hom x)) = extMap J' le_rfl (v.symm (s.hom x)) at heq
    rw [RingHom.quotientKerEquivOfSurjective_symm_apply] at heq
    exact heq.symm

end OMA.Mo377149


open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_377149

namespace OMA.Mo377149


theorem affineNeighborhoodRetraction : AffineNeighborhoodRetraction.{u} := by
  intro R I hI U p h N _ d _ n _ _ hN hn hfactor
  let A := CommRingCat.of (R ⧸ I)
  let B := Γ(N, ⊤)
  let a := N.isoSpec
  let t := d ≫ p
  let g : R ⟶ B := (Scheme.ΓSpecIso R).inv ≫ t.appTop
  let q : B ⟶ A := n.appTop ≫ (Scheme.ΓSpecIso A).hom
  have hg : Spec.map g = a.inv ≫ t := by
    change Spec.map ((Scheme.ΓSpecIso R).inv ≫ t.appTop) = _
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, Scheme.isoSpec_inv_naturality]
  have hq : Spec.map q = n ≫ a.hom := by
    change Spec.map (n.appTop ≫ (Scheme.ΓSpecIso A).hom) = _
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_hom, Scheme.isoSpec_hom_naturality]
  have hqg : g ≫ q = CommRingCat.ofHom (Ideal.Quotient.mk I) := by
    apply Spec.map_injective
    rw [Spec.map_comp, hq, hg, Category.assoc, Iso.hom_inv_id_assoc]
    exact hn
  letI : Algebra R B := g.hom.toAlgebra
  have hqgc : q.hom.comp (algebraMap R B) = Ideal.Quotient.mk I :=
    congrArg CommRingCat.Hom.hom hqg
  have hQ : Function.Surjective q.hom :=
    (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.surjective.comp
      (Scheme.Hom.app_surjective n ⊤ (isAffineOpen_top N))
  have hqker : (RingHom.ker q.hom) ^ 2 = ⊥ := by
    change (RingHom.ker
      ((Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv.toRingHom.comp n.appTop.hom)) ^ 2 = ⊥
    rw [RingHom.ker_equiv_comp _ (Scheme.ΓSpecIso A).commRingCatIsoToRingEquiv]
    exact squareZero_ker_app n hN ⊤
  obtain ⟨F, add, modA, modR, modOp, central, tower, free, s', hs', hS, hqs, hL⟩ :=
    squareZeroPresentation I hI q.hom hqgc hqker
  letI := add
  letI := modA
  letI := modR
  letI := modOp
  letI := central
  letI := tower
  letI := free
  let D := CommRingCat.of (TrivSqZeroExt R F)
  let i : R ⟶ D := CommRingCat.ofHom (TrivSqZeroExt.inlHom R F)
  let s : D ⟶ B := CommRingCat.ofHom s'
  let d' : Spec B ⟶ U := a.inv ≫ d
  letI : IsClosedImmersion d' := inferInstanceAs (IsClosedImmersion (a.inv ≫ d))
  have hdp : d' ≫ p = Spec.map g := by simpa only [d', t, Category.assoc] using hg.symm
  have his : i ≫ s = g := by
    ext x
    exact DFunLike.congr_fun hs' x
  have hfactor' (T T₀ : Scheme.{u}) (j : T₀ ⟶ T) [IsClosedImmersion j]
      (hj : j.ker ^ 2 = ⊥) (u : T ⟶ U) (v : T₀ ⟶ Spec A)
      (huv : j ≫ u = v ≫ (Spec.map q ≫ d')) :
      ∃ c : T ⟶ Spec B, c ≫ d' = u := by
    dsimp only [d'] at huv
    rw [hq, Category.assoc, Iso.hom_inv_id_assoc] at huv
    obtain ⟨c, hc⟩ := hfactor T T₀ j hj u v huv
    exact ⟨c ≫ a.hom, by simp [d', hc]⟩
  obtain ⟨S, e, l, he, heS, hl, hclose⟩ :=
    lift_affineNeighborhood_test R B D I g q p d' hdp h hfactor' i s his hS hQ hL
  letI : Algebra D S := e.hom.toAlgebra
  have : Algebra.Etale D S := he
  have : Module.FaithfullyFlat D S := Module.FaithfullyFlat.of_comap_surjective heS
  have hl' : l.hom.comp (algebraMap R B) =
      (algebraMap D S).comp (TrivSqZeroExt.inlHom R F) := congrArg CommRingCat.Hom.hom hl
  obtain ⟨ρ, hρ⟩ := kernelProjection_splits I s' q.hom hs' hqs hL S l.hom hl' hclose
  obtain ⟨v, hvg, hvq⟩ := ringRetraction_of_kernelProjection I hI q.hom s' hs' hS hqs ρ hρ
  let v' : B ⟶ R := CommRingCat.ofHom v
  have hcomp : g ≫ v' = 𝟙 R := by
    ext x
    exact DFunLike.congr_fun hvg x
  have hcomp' : v' ≫ CommRingCat.ofHom (Ideal.Quotient.mk I) = q := by
    ext x
    exact DFunLike.congr_fun hvq x
  refine ⟨Spec.map v' ≫ a.inv, ?_, ?_⟩
  · rw [Category.assoc, ← hg, ← Spec.map_comp, hcomp, Spec.map_id]
  · change Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ (Spec.map v' ≫ a.inv) = n
    rw [← Category.assoc, ← Spec.map_comp, hcomp', hq, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

end OMA.Mo377149

theorem OMA.solution : type_of% @OMA.S_mo_377149.main :=
  OMA.Mo377149.exact_of_affineNeighborhoodRetraction OMA.Mo377149.affineNeighborhoodRetraction

