import OMAStatements.S_mo_340069
import Mathlib

/-!
Proof of mo-340069 (the little-group method for A ⋊ S with A abelian and S finite).

Write m u v for the generator [(1, u) ⊗ v] of the induced module. The induced module is spanned
by the m u v; the element (b, 1) acts on m u v by the scalar χ (φ u b), the element (1, r) sends
m u v to m (u r⁻¹) v, and m (t⁻¹ u) v = m u (σ t v) for t in S_χ.

Part 1. Let U be a nonzero invariant subspace and x = sum over u of m u (f u) a nonzero element.
By the lemma cut (a product of operators ((b, 1) - c) over the finitely many other characters)
the part of x belonging to one character of A lies in U; one such part is nonzero, and it has
the form m u0 v. Moving it by (1, u0) gives m 1 v in U. The v with m 1 v in U form a nonzero
subrepresentation of σ, hence all of V, and then U contains every m u v.
Nonzero: a linear map from the induced module to V sending m 1 v to v.

Part 2. In a finite-dimensional space a nonzero invariant subspace contains a minimal one
(exists_min_inv). A minimal nonzero A-invariant subspace is a common eigenspace (exists_char),
which gives χ. The χ-eigenspace is stable under S_χ and contains a minimal nonzero
S_χ-invariant subspace N, an irreducible σ. The map [g ⊗ v] ↦ ρ g⁻¹ v from the induced module
of χ ⊗ σ is a nonzero intertwiner between irreducible representations, hence bijective.
-/

universe u v w

namespace OMA.P340069

open OMA.S_mo_340069 SemidirectProduct Representation

section general

variable {k G H : Type*} [CommRing k] [Group G] [Group H] (φ : G →* H) {V : Type*}
  [AddCommGroup V] [Module k V] (τ : Representation k G V)

theorem exists_lift {X : Type*} [AddCommGroup X] [Module k X] (F : H → V →ₗ[k] X)
    (hF : ∀ (g : G) (x : H) (v : V), F (φ g * x) (τ g v) = F x v) :
    ∃ L : IndV φ τ →ₗ[k] X, ∀ x v, L (IndV.mk φ τ x v) = F x v := by
  refine ⟨Coinvariants.lift _ (TensorProduct.lift ((Finsupp.lift _ _ _ F) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)) ?_, ?_⟩
  · intro g
    ext x v
    simp only [LinearMap.coe_comp, Function.comp_apply, MonoidAlgebra.lsingle_apply]
    simp [ofMulAction_single, hF]
  · intro x v
    simp

theorem mk_inv_mul (g : G) (x : H) (v : V) :
    IndV.mk φ τ (φ g⁻¹ * x) v = IndV.mk φ τ x (τ g v) := by
  have := Coinvariants.mk_inv_tmul ((leftRegular k H).comp φ) τ (MonoidAlgebra.single x 1) v g
  simpa [ofMulAction_single] using this

end general


section helpers

variable {G V : Type*} [Monoid G] [AddCommGroup V] [Module ℂ V]

theorem exists_ne_zero_of_irr (ρ : Representation ℂ G V) (h : ρ.IsIrreducible) :
    ∃ v : V, v ≠ 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨p, q, hpq⟩ := h.exists_pair_ne
  apply hpq
  apply Subrepresentation.toSubmodule_injective
  ext x
  rw [hne x]
  simp

theorem eq_top_of_irr (ρ : Representation ℂ G V) (h : ρ.IsIrreducible) (U : Submodule ℂ V)
    (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) (v : V) (hv : v ∈ U) (hv0 : v ≠ 0) : U = ⊤ := by
  rcases h.eq_bot_or_eq_top ⟨U, fun g x hx => hU g x hx⟩ with h1 | h1
  · exfalso
    have h2 : U = ⊥ := congrArg Subrepresentation.toSubmodule h1
    rw [h2] at hv
    exact hv0 ((Submodule.mem_bot ℂ).1 hv)
  · exact congrArg Subrepresentation.toSubmodule h1

theorem irr_of (ρ : Representation ℂ G V) (hne : ∃ v : V, v ≠ 0)
    (h : ∀ U : Submodule ℂ V, (∀ g, ∀ x ∈ U, ρ g x ∈ U) → (∃ x ∈ U, x ≠ 0) → U = ⊤) :
    ρ.IsIrreducible := by
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro hbt
    obtain ⟨v, hv⟩ := hne
    have h2 : (⊥ : Submodule ℂ V) = ⊤ := congrArg Subrepresentation.toSubmodule hbt
    have h3 : v ∈ (⊥ : Submodule ℂ V) := by rw [h2]; exact Submodule.mem_top
    exact hv ((Submodule.mem_bot ℂ).1 h3)
  · intro p
    by_cases hp : ∃ x ∈ p.toSubmodule, x ≠ 0
    · right
      apply Subrepresentation.toSubmodule_injective
      exact h p.toSubmodule (fun g x hx => p.apply_mem_toSubmodule g hx) hp
    · left
      push Not at hp
      apply Subrepresentation.toSubmodule_injective
      exact (Submodule.eq_bot_iff _).2 hp

/-- An invariant subspace contains the isotypic parts of its elements. -/
theorem cut {ι B M : Type*} [AddCommGroup M] [Module ℂ M] (T : Finset ι) (ev : ι → B → ℂ)
    (op : B → M →ₗ[ℂ] M) (W' : Submodule ℂ M) (hW : ∀ a, ∀ x ∈ W', op a x ∈ W') (y : ι → M)
    (hy : ∀ i a, op a (y i) = ev i a • y i) (i0 : ι) (hsum : ∑ i ∈ T, y i ∈ W')
    [DecidablePred fun i => ev i = ev i0] :
    ∑ i ∈ T with ev i = ev i0, y i ∈ W' := by
  classical
  have key : ∀ Bad : Finset ι, (∀ t ∈ Bad, ev t ≠ ev i0) →
      ∃ c : ι → ℂ, (∀ i, ev i = ev i0 → c i = 1) ∧ (∀ t ∈ Bad, c t = 0) ∧
        ∑ i ∈ T, c i • y i ∈ W' := by
    intro Bad
    induction Bad using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => 1, fun _ _ => rfl, by simp, by simpa using hsum⟩
    | insert t Bad ht ih =>
      intro hB
      obtain ⟨c, hc1, hc2, hc3⟩ := ih (fun t' ht' => hB t' (Finset.mem_insert_of_mem ht'))
      have hne : ev t ≠ ev i0 := hB t (Finset.mem_insert_self _ _)
      obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
      have hd : ev i0 a - ev t a ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
      refine ⟨fun i => c i * ((ev i a - ev t a) / (ev i0 a - ev t a)), ?_, ?_, ?_⟩
      · intro i hi
        beta_reduce
        rw [hc1 i hi, hi, div_self hd, mul_one]
      · intro t' ht'
        rcases Finset.mem_insert.1 ht' with rfl | h'
        · simp
        · simp [hc2 t' h']
      · have h1 : ∑ i ∈ T, (c i * ((ev i a - ev t a) / (ev i0 a - ev t a))) • y i =
            (ev i0 a - ev t a)⁻¹ • (op a (∑ i ∈ T, c i • y i) - ev t a • ∑ i ∈ T, c i • y i) := by
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, hy]
          module
        rw [h1]
        exact W'.smul_mem _ (W'.sub_mem (hW a _ hc3) (W'.smul_mem _ hc3))
  obtain ⟨c, hc1, hc2, hc3⟩ := key (T.filter fun i => ev i ≠ ev i0)
    (fun t ht => (Finset.mem_filter.1 ht).2)
  have h2 : ∑ i ∈ T with ev i = ev i0, y i = ∑ i ∈ T, c i • y i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases h : ev i = ev i0
    · rw [if_pos h, hc1 i h, one_smul]
    · rw [if_neg h, hc2 i (Finset.mem_filter.2 ⟨hi, h⟩), zero_smul]
  rw [h2]
  exact hc3

end helpers

section specific

variable {A : Type u} {S : Type v} [CommGroup A] [Group S] {φ : S →* MulAut A} {χ : A →* ℂ}
  {V : Type w} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (stab φ χ) V)

/-- The generator `[(1, u) ⊗ v]` of the induced module. -/
noncomputable def m (u : S) : V →ₗ[ℂ] IndV (bigStab φ χ).subtype (chiTensor φ χ σ) :=
  IndV.mk (bigStab φ χ).subtype (chiTensor φ χ σ) (inr u)

theorem chi_mul_inv (χ : A →* ℂ) (a : A) : χ a * χ a⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem inl_mem (a : A) : (inl a : A ⋊[φ] S) ∈ bigStab φ χ := (stab φ χ).one_mem

theorem inr_mem (t : stab φ χ) : (inr t.1 : A ⋊[φ] S) ∈ bigStab φ χ := t.2

theorem chiTensor_apply (h : bigStab φ χ) (v : V) :
    chiTensor φ χ σ h v = χ h.1.left • σ ⟨h.1.right, h.2⟩ v := rfl

theorem chiTensor_inl (a : A) (v : V) :
    chiTensor φ χ σ ⟨inl a, inl_mem a⟩ v = χ a • v := by
  rw [chiTensor_apply]
  have h1 : (⟨(inl a : A ⋊[φ] S).right, inl_mem (χ := χ) a⟩ : stab φ χ) = 1 := rfl
  rw [h1]
  simp

theorem chiTensor_inr (t : stab φ χ) (v : V) :
    chiTensor φ χ σ ⟨inr t.1, inr_mem t⟩ v = σ t v := by
  rw [chiTensor_apply]
  have h1 : (⟨(inr t.1 : A ⋊[φ] S).right, inr_mem t⟩ : stab φ χ) = t := rfl
  rw [h1]
  simp

theorem mk_eq (g : A ⋊[φ] S) (v : V) :
    IndV.mk (bigStab φ χ).subtype (chiTensor φ χ σ) g v = χ g.left⁻¹ • m σ g.right v := by
  have h1 := mk_inv_mul (bigStab φ χ).subtype (chiTensor φ χ σ) ⟨inl g.left⁻¹, inl_mem _⟩
    (inr g.right) v
  have hg : (bigStab φ χ).subtype (⟨inl g.left⁻¹, inl_mem _⟩ : bigStab φ χ)⁻¹ * inr g.right
      = g := by
    ext <;> simp
  rw [hg, chiTensor_inl, map_smul] at h1
  exact h1

theorem m_inv_mul (t : stab φ χ) (u : S) (v : V) :
    m σ (t.1⁻¹ * u) v = m σ u (σ t v) := by
  have h1 := mk_inv_mul (bigStab φ χ).subtype (chiTensor φ χ σ) ⟨inr t.1, inr_mem t⟩ (inr u) v
  have hg : (bigStab φ χ).subtype (⟨inr t.1, inr_mem t⟩ : bigStab φ χ)⁻¹ * inr u
      = inr (t.1⁻¹ * u) := by
    ext <;> simp
  rw [hg, chiTensor_inr] at h1
  exact h1

theorem ind_inr (r u : S) (v : V) :
    ind (bigStab φ χ).subtype (chiTensor φ χ σ) (inr r) (m σ u v) = m σ (u * r⁻¹) v := by
  unfold m
  rw [ind_mk, ← map_inv, ← map_mul]

theorem ind_inl (b : A) (u : S) (v : V) :
    ind (bigStab φ χ).subtype (chiTensor φ χ σ) (inl b) (m σ u v) = χ (φ u b) • m σ u v := by
  unfold m
  rw [ind_mk, mk_eq]
  have h1 : ((inr u : A ⋊[φ] S) * (inl b)⁻¹).left = (φ u b)⁻¹ := by simp
  have h2 : ((inr u : A ⋊[φ] S) * (inl b)⁻¹).right = u := by simp
  rw [h1, h2, inv_inv]
  rfl

theorem exists_sum [Fintype S] (x : IndV (bigStab φ χ).subtype (chiTensor φ χ σ)) :
    ∃ f : S → V, x = ∑ u, m σ u (f u) := by
  classical
  let Ψ : (S → V) →ₗ[ℂ] IndV (bigStab φ χ).subtype (chiTensor φ χ σ) :=
    ∑ u, (m σ u) ∘ₗ LinearMap.proj u
  have hΨ : ∀ f, Ψ f = ∑ u, m σ u (f u) := by
    intro f
    simp [Ψ, LinearMap.sum_apply]
  have h0 : (LinearMap.range Ψ).mkQ = 0 := by
    apply IndV.hom_ext
    intro g
    ext v
    change (LinearMap.range Ψ).mkQ (IndV.mk (bigStab φ χ).subtype (chiTensor φ χ σ) g v) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mk_eq]
    refine Submodule.smul_mem _ _ ⟨Pi.single g.right v, ?_⟩
    rw [hΨ, Finset.sum_eq_single g.right]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · simp
  have h1 : LinearMap.range Ψ = ⊤ := by
    rw [← Submodule.ker_mkQ (LinearMap.range Ψ), h0, LinearMap.ker_zero]
  have h2 : x ∈ LinearMap.range Ψ := by rw [h1]; exact Submodule.mem_top
  obtain ⟨f, hf⟩ := h2
  exact ⟨f, by rw [← hf, hΨ]⟩

theorem m_one_ne_zero (v : V) (hv : v ≠ 0) : m σ 1 v ≠ 0 := by
  classical
  obtain ⟨L, hL⟩ := exists_lift (bigStab φ χ).subtype (chiTensor φ χ σ)
    (fun g => if h : g ∈ bigStab φ χ then (chiTensor φ χ σ (⟨g, h⟩ : bigStab φ χ)⁻¹ : V →ₗ[ℂ] V)
      else 0) (by
    intro h x v
    by_cases hx : x ∈ bigStab φ χ
    · have hx' : (bigStab φ χ).subtype h * x ∈ bigStab φ χ := (bigStab φ χ).mul_mem h.2 hx
      rw [dif_pos hx, dif_pos hx']
      have h3 : (⟨(bigStab φ χ).subtype h * x, hx'⟩ : bigStab φ χ)⁻¹ = (⟨x, hx⟩ : bigStab φ χ)⁻¹ * h⁻¹ := by
        rw [← mul_inv_rev]
        rfl
      rw [h3, map_mul, Module.End.mul_apply, ← Module.End.mul_apply (chiTensor φ χ σ h⁻¹),
        ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    · have hx' : (bigStab φ χ).subtype h * x ∉ bigStab φ χ := by
        intro h4
        apply hx
        have := (bigStab φ χ).mul_mem ((bigStab φ χ).inv_mem h.2) h4
        simpa using this
      rw [dif_neg hx, dif_neg hx']
      rfl)
  intro h0
  have h1 := hL (inr 1) v
  have h2 : (inr 1 : A ⋊[φ] S) = 1 := map_one _
  have h3 : m σ 1 v = IndV.mk (bigStab φ χ).subtype (chiTensor φ χ σ) (inr 1) v := rfl
  rw [← h3, h0, map_zero, h2, dif_pos (bigStab φ χ).one_mem] at h1
  have h4 : (⟨1, (bigStab φ χ).one_mem⟩ : bigStab φ χ)⁻¹ = 1 := by
    rw [inv_eq_one]; rfl
  rw [h4, map_one, Module.End.one_apply] at h1
  exact hv h1.symm

theorem stab_of_ev_eq {u u0 : S} (h : (fun a => χ (φ u a)) = fun a => χ (φ u0 a)) :
    u0 * u⁻¹ ∈ stab φ χ := by
  intro a
  have h1 := congrFun h (φ u⁻¹ a)
  beta_reduce at h1
  rw [map_mul, MulAut.mul_apply, ← h1, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    MulAut.one_apply]

theorem irreducible_ind [Finite S] (hσ : σ.IsIrreducible) :
    (ind (bigStab φ χ).subtype (chiTensor φ χ σ)).IsIrreducible := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  apply irr_of
  · obtain ⟨v, hv⟩ := exists_ne_zero_of_irr σ hσ
    exact ⟨m σ 1 v, m_one_ne_zero σ v hv⟩
  · rintro U hU ⟨x, hxU, hx0⟩
    obtain ⟨f, rfl⟩ := exists_sum σ x
    -- the isotypic parts are in `U`
    have hG : ∀ u0 : S, ∑ u ∈ Finset.univ with
        (fun a => χ (φ u a)) = (fun a => χ (φ u0 a)), m σ u (f u) ∈ U := by
      intro u0
      exact cut Finset.univ (fun u a => χ (φ u a))
        (fun a => ind (bigStab φ χ).subtype (chiTensor φ χ σ) (inl a)) U
        (fun a x hx => hU _ x hx) (fun u => m σ u (f u)) (fun u a => ind_inl σ a u (f u)) u0 hxU
    -- some isotypic part is nonzero
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset S)) (t := Finset.univ.image fun u a => χ (φ u a))
      (g := fun u a => χ (φ u a)) (fun i hi => Finset.mem_image_of_mem _ hi)
      (fun u => m σ u (f u))
    rw [← hfib] at hx0
    obtain ⟨j, hj, hj0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx0
    obtain ⟨u0, -, rfl⟩ := Finset.mem_image.1 hj
    have hG0 := hG u0
    -- the part is of the form `m u0 v'`
    have hrange : ∑ u ∈ Finset.univ with
        (fun a => χ (φ u a)) = (fun a => χ (φ u0 a)), m σ u (f u) ∈ LinearMap.range (m σ u0) := by
      refine Submodule.sum_mem _ fun u hu => ?_
      have ht := stab_of_ev_eq (Finset.mem_filter.1 hu).2
      refine ⟨σ ⟨u0 * u⁻¹, ht⟩ (f u), ?_⟩
      rw [← m_inv_mul]
      simp
    obtain ⟨v', hv'⟩ := hrange
    rw [← hv'] at hG0 hj0
    have hv'0 : v' ≠ 0 := by
      rintro rfl
      exact hj0 (map_zero _)
    have h1 : m σ 1 v' ∈ U := by
      have := hU (inr u0) _ hG0
      rwa [ind_inr, mul_inv_cancel] at this
    have hUc : U.comap (m σ 1) = ⊤ := by
      apply eq_top_of_irr σ hσ _ _ v' h1 hv'0
      intro t v hv
      have h2 := hU (inr t.1) _ hv
      rw [ind_inr, one_mul] at h2
      have h3 := m_inv_mul σ t 1 v
      rw [mul_one] at h3
      rw [Submodule.mem_comap, ← h3]
      exact h2
    have hall : ∀ u v, m σ u v ∈ U := by
      intro u v
      have h2 : m σ 1 v ∈ U := by
        have : v ∈ U.comap (m σ 1) := by rw [hUc]; exact Submodule.mem_top
        exact this
      have h3 := hU (inr u⁻¹) _ h2
      rwa [ind_inr, one_mul, inv_inv] at h3
    rw [eq_top_iff]
    intro z _
    obtain ⟨f', rfl⟩ := exists_sum σ z
    exact Submodule.sum_mem _ fun u _ => hall u (f' u)

end specific

section part2

theorem exists_min_inv {W ι : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (op : ι → W →ₗ[ℂ] W) (N0 : Submodule ℂ W) (h0 : ∀ i, ∀ x ∈ N0, op i x ∈ N0)
    (hne : N0 ≠ ⊥) :
    ∃ N : Submodule ℂ W, N ≤ N0 ∧ N ≠ ⊥ ∧ (∀ i, ∀ x ∈ N, op i x ∈ N) ∧
      ∀ N' : Submodule ℂ W, N' ≤ N → N' ≠ ⊥ → (∀ i, ∀ x ∈ N', op i x ∈ N') → N' = N := by
  have wf : WellFounded ((· < ·) : Submodule ℂ W → Submodule ℂ W → Prop) := wellFounded_lt
  obtain ⟨N, hN, hmin⟩ := wf.has_min {N | N ≤ N0 ∧ N ≠ ⊥ ∧ ∀ i, ∀ x ∈ N, op i x ∈ N}
    ⟨N0, le_rfl, hne, h0⟩
  refine ⟨N, hN.1, hN.2.1, hN.2.2, ?_⟩
  intro N' h1 h2 h3
  by_contra h4
  exact hmin N' ⟨h1.trans hN.1, h2, h3⟩ (lt_of_le_of_ne h1 h4)

variable {A : Type u} {S : Type v} [CommGroup A] [Group S] {φ : S →* MulAut A}
  {W : Type w} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (ρ : Representation ℂ (A ⋊[φ] S) W)

/-- A common eigenvector of the abelian normal subgroup. -/
theorem exists_char (hne : ∃ w : W, w ≠ 0) :
    ∃ (χ : A →* ℂ) (w : W), w ≠ 0 ∧ ∀ a, ρ (inl a) w = χ a • w := by
  have htop : (⊤ : Submodule ℂ W) ≠ ⊥ := by
    obtain ⟨w, hw⟩ := hne
    intro h
    have h1 : w ∈ (⊤ : Submodule ℂ W) := Submodule.mem_top
    rw [h] at h1
    exact hw ((Submodule.mem_bot ℂ).1 h1)
  obtain ⟨N, -, hN0, hNinv, hNmin⟩ := exists_min_inv (fun a : A => ρ (inl a)) ⊤
    (fun _ _ _ => Submodule.mem_top) htop
  have hscal : ∀ a : A, ∃ μ : ℂ, ∀ x ∈ N, ρ (inl a) x = μ • x := by
    intro a
    have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.2 hN0
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue ((ρ (inl a)).restrict (hNinv a))
    obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
    have hx1 : (ρ (inl a)).restrict (hNinv a) x = μ • x := Module.End.mem_eigenspace_iff.1 hx.1
    have hx2 : ρ (inl a) x.1 = μ • x.1 := congrArg Subtype.val hx1
    refine ⟨μ, ?_⟩
    have hmem : ∀ y : W, y ∈ LinearMap.ker (ρ (inl a) - μ • LinearMap.id) ↔
        ρ (inl a) y = μ • y := by
      intro y
      simp [sub_eq_zero]
    have hN' : N ⊓ LinearMap.ker (ρ (inl a) - μ • LinearMap.id) = N := by
      apply hNmin _ inf_le_left
      · intro hb
        have h1 : x.1 ∈ N ⊓ LinearMap.ker (ρ (inl a) - μ • LinearMap.id) :=
          ⟨x.2, (hmem _).2 hx2⟩
        rw [hb] at h1
        exact hx.2 (Subtype.ext ((Submodule.mem_bot ℂ).1 h1))
      · intro b y hy
        refine ⟨hNinv b y hy.1, (hmem _).2 ?_⟩
        have hy2 : ρ (inl a) y = μ • y := (hmem _).1 hy.2
        have hcomm : ρ (inl a) (ρ (inl b) y) = ρ (inl b) (ρ (inl a) y) := by
          rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, ← map_mul,
            ← map_mul, mul_comm]
        change ρ (inl a) (ρ (inl b) y) = μ • ρ (inl b) y
        rw [hcomm, hy2, map_smul]
    intro y hy
    have h1 : y ∈ N ⊓ LinearMap.ker (ρ (inl a) - μ • LinearMap.id) := by rw [hN']; exact hy
    exact (hmem _).1 h1.2
  choose χ0 hχ0 using hscal
  obtain ⟨w, hwN, hw0⟩ := (Submodule.ne_bot_iff N).1 hN0
  refine ⟨{ toFun := χ0, map_one' := ?_, map_mul' := ?_ }, w, hw0, fun a => hχ0 a w hwN⟩
  · have h1 := hχ0 1 w hwN
    have h2 : ρ (inl (1 : A)) = 1 := by rw [map_one, map_one]
    rw [h2, Module.End.one_apply] at h1
    have h3 : (χ0 1 - 1) • w = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    rcases smul_eq_zero.1 h3 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hw0
  · intro a b
    have h1 := hχ0 (a * b) w hwN
    rw [map_mul, map_mul, Module.End.mul_apply, hχ0 b w hwN, map_smul, hχ0 a w hwN,
      smul_smul] at h1
    have h3 : (χ0 (a * b) - χ0 a * χ0 b) • w = 0 := by
      rw [sub_smul, ← h1, mul_comm, sub_self]
    rcases smul_eq_zero.1 h3 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hw0

theorem exists_ind [Finite S] (hρ : ρ.IsIrreducible) :
    ∃ (χ : A →* ℂ) (V : Type w) (_ : AddCommGroup V) (_ : Module ℂ V)
      (σ : Representation ℂ (stab φ χ) V), σ.IsIrreducible ∧
      Nonempty (ρ.Equiv (ind (bigStab φ χ).subtype (chiTensor φ χ σ))) := by
  obtain ⟨χ, w0, hw0, hw0χ⟩ := exists_char ρ (exists_ne_zero_of_irr ρ hρ)
  -- the eigenspace of the character
  let Wχ : Submodule ℂ W :=
    { carrier := {w | ∀ a, ρ (inl a) w = χ a • w}
      add_mem' := fun {x y} hx hy a => by rw [map_add, hx a, hy a, smul_add]
      zero_mem' := fun a => by simp
      smul_mem' := fun c x hx a => by rw [map_smul, hx a, smul_comm] }
  have hWχ0 : Wχ ≠ ⊥ := by
    intro h
    have h1 : w0 ∈ Wχ := hw0χ
    rw [h] at h1
    exact hw0 ((Submodule.mem_bot ℂ).1 h1)
  have hWχinv : ∀ t : stab φ χ, ∀ x ∈ Wχ, ρ (inr t.1) x ∈ Wχ := by
    intro t x hx a
    have h1 : (inl a : A ⋊[φ] S) * inr t.1 = inr t.1 * inl (φ t.1⁻¹ a) := by
      ext <;> simp
    have h2 : χ (φ t.1⁻¹ a) = χ a := (stab φ χ).inv_mem t.2 a
    have h3 : ρ (inl (φ t.1⁻¹ a)) x = χ (φ t.1⁻¹ a) • x := hx _
    rw [← Module.End.mul_apply, ← map_mul, h1, map_mul, Module.End.mul_apply, h3, map_smul, h2]
  obtain ⟨N, hNle, hN0, hNinv, hNmin⟩ :=
    exists_min_inv (fun t : stab φ χ => ρ (inr t.1)) Wχ hWχinv hWχ0
  let σ : Representation ℂ (stab φ χ) N :=
    { toFun := fun t => (ρ (inr t.1)).restrict (hNinv t)
      map_one' := by ext x; simp
      map_mul' := fun s t => by ext x; simp }
  have hσ : σ.IsIrreducible := by
    apply irr_of
    · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff N).1 hN0
      exact ⟨⟨x, hx⟩, fun h => hx0 (congrArg Subtype.val h)⟩
    · rintro U hU ⟨x, hxU, hx0⟩
      have hmap : U.map N.subtype = N := by
        apply hNmin
        · rintro _ ⟨y, -, rfl⟩
          exact y.2
        · intro hb
          have h1 : N.subtype x ∈ U.map N.subtype := Submodule.mem_map_of_mem hxU
          rw [hb] at h1
          exact hx0 (Subtype.ext ((Submodule.mem_bot ℂ).1 h1))
        · rintro t _ ⟨y, hy, rfl⟩
          exact ⟨σ t y, hU t y hy, rfl⟩
      rw [eq_top_iff]
      intro z _
      have hz : z.1 ∈ U.map N.subtype := by rw [hmap]; exact z.2
      obtain ⟨y, hy, hyz⟩ := hz
      have h1 : y = z := Subtype.ext hyz
      rwa [← h1]
  refine ⟨χ, N, inferInstance, inferInstance, σ, hσ, ?_⟩
  -- the intertwiner
  have hτ : ∀ (h : bigStab φ χ) (v : N), (chiTensor φ χ σ h v : W) = ρ h.1 v.1 := by
    intro h v
    have h1 : h.1 = inl h.1.left * inr h.1.right := by ext <;> simp
    have h2 : ρ (inr h.1.right) v.1 ∈ Wχ := hNle (hNinv ⟨h.1.right, h.2⟩ v.1 v.2)
    have h3 : ρ (inl h.1.left) (ρ (inr h.1.right) v.1) = χ h.1.left • ρ (inr h.1.right) v.1 :=
      h2 h.1.left
    rw [chiTensor_apply]
    conv_rhs => rw [h1, map_mul, Module.End.mul_apply, h3]
    rfl
  obtain ⟨Θ, hΘ⟩ := exists_lift (bigStab φ χ).subtype (chiTensor φ χ σ)
    (fun g => ρ g⁻¹ ∘ₗ N.subtype) (by
      intro h x v
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply]
      rw [hτ, ← Module.End.mul_apply, ← map_mul]
      congr 2
      simp [mul_inv_rev])
  let Θ' : IntertwiningMap (ind (bigStab φ χ).subtype (chiTensor φ χ σ)) ρ :=
    { toLinearMap := Θ
      isIntertwining' := fun g => by
        apply IndV.hom_ext
        intro x
        ext v
        change Θ (ind (bigStab φ χ).subtype (chiTensor φ χ σ) g
          (IndV.mk (bigStab φ χ).subtype (chiTensor φ χ σ) x v)) =
          ρ g (Θ (IndV.mk (bigStab φ χ).subtype (chiTensor φ χ σ) x v))
        rw [ind_mk, hΘ, hΘ]
        simp [mul_inv_rev] }
  have := irreducible_ind σ hσ
  have := hρ
  rcases IsIrreducible.bijective_or_eq_zero Θ' with hb | h0
  · exact ⟨(Θ'.ofBijective hb).symm⟩
  · exfalso
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff N).1 hN0
    have h1 := hΘ 1 ⟨x, hx⟩
    have h2 : Θ = 0 := congrArg IntertwiningMap.toLinearMap h0
    rw [h2] at h1
    simp at h1
    exact hx0 h1.symm

end part2

end OMA.P340069

theorem OMA.solution : type_of% @OMA.S_mo_340069.main := by
  intro A S _ _ _ φ
  exact ⟨fun χ V _ _ σ hσ => OMA.P340069.irreducible_ind σ hσ,
    fun W _ _ _ ρ hρ => OMA.P340069.exists_ind ρ hρ⟩
