import OMAStatements.S_mo_124660

open OMA.S_mo_124660
open scoped TensorProduct

namespace Helper124660

variable (k L : Type*) [Field k] [Field L] [Algebra k L]

noncomputable def Phi : L ⊗[k] L →ₐ[k] ((L ≃ₐ[k] L) → L) :=
  AlgHom.pi (fun g => graphMap k L g)

theorem graphMap_tmul (g : L ≃ₐ[k] L) (a b : L) : graphMap k L g (a ⊗ₜ b) = a * g b := by
  simp [graphMap]

theorem Phi_apply (x : L ⊗[k] L) (g : L ≃ₐ[k] L) : Phi k L x g = graphMap k L g x := rfl

theorem Phi_surjective [FiniteDimensional k L] [IsGalois k L] : Function.Surjective (Phi k L) := by
  classical
  set W : Submodule L ((L ≃ₐ[k] L) → L) :=
    Submodule.span L (Set.range fun b : L => fun g : L ≃ₐ[k] L => g b) with hW
  have hWtop : W = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
    apply hf0
    have key : ∀ b : L, ∑ g : L ≃ₐ[k] L, f (Pi.single g 1) * g b = 0 := by
      intro b
      have h1 : f (fun g : L ≃ₐ[k] L => g b) = 0 := by
        have : f (fun g : L ≃ₐ[k] L => g b) ∈ W.map f :=
          ⟨_, Submodule.subset_span ⟨b, rfl⟩, rfl⟩
        rw [hf] at this
        exact (Submodule.mem_bot L).mp this
      rw [← h1, LinearMap.pi_apply_eq_sum_univ f]
      refine Finset.sum_congr rfl fun g _ => ?_
      have : (fun j : L ≃ₐ[k] L => if g = j then (1 : L) else 0) = Pi.single g 1 := by
        ext j; simp [Pi.single_apply, eq_comm]
      rw [this, mul_comm]
      simp [smul_eq_mul]
    have hli : LinearIndependent L (fun g : L ≃ₐ[k] L => (g : L →ₐ[k] L).toLinearMap) :=
      (linearIndependent_toLinearMap k L L).comp (fun g : L ≃ₐ[k] L => (g : L →ₐ[k] L))
        (fun g h hgh => AlgEquiv.ext fun x => DFunLike.congr_fun hgh x)
    have hc : ∀ g : L ≃ₐ[k] L, f (Pi.single g 1) = 0 := by
      refine Fintype.linearIndependent_iff.mp hli (fun g => f (Pi.single g 1)) ?_
      ext b
      simpa using key b
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.pi_apply_eq_sum_univ f]
    have : ∀ x : L ≃ₐ[k] L, f (fun j : L ≃ₐ[k] L => if x = j then (1 : L) else 0) = 0 := by
      intro x
      have := hc x
      convert this using 2
      ext j; simp [Pi.single_apply, eq_comm]
    simp [this]
  intro v
  have hv : v ∈ W := by rw [hWtop]; trivial
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    exact ⟨1 ⊗ₜ b, by ext g; simp [Phi_apply, graphMap_tmul]⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩
  | smul a x _ hx =>
    obtain ⟨x', rfl⟩ := hx
    refine ⟨(a ⊗ₜ 1) * x', ?_⟩
    ext g
    simp [Phi_apply, graphMap_tmul]

theorem Phi_bijective [FiniteDimensional k L] [IsGalois k L] : Function.Bijective (Phi k L) := by
  classical
  refine ⟨?_, Phi_surjective k L⟩
  have hcard : Fintype.card (L ≃ₐ[k] L) = Module.finrank k L := by
    rw [← IsGalois.card_aut_eq_finrank k L, Nat.card_eq_fintype_card]
  have hdim : Module.finrank k (L ⊗[k] L) = Module.finrank k ((L ≃ₐ[k] L) → L) := by
    rw [Module.finrank_tensorProduct, Module.finrank_pi_fintype]
    simp [hcard]
  have h := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (Phi k L).toLinearMap)).mpr (Phi_surjective k L)
  exact h

theorem pt_bijective [FiniteDimensional k L] [IsGalois k L] :
    Function.Bijective (fun g : L ≃ₐ[k] L =>
      (⟨RingHom.ker (graphMap k L g).toRingHom, RingHom.ker_isPrime _⟩ :
        PrimeSpectrum (L ⊗[k] L))) := by
  classical
  let Φ : L ⊗[k] L ≃+* ((L ≃ₐ[k] L) → L) :=
    (AlgEquiv.ofBijective (Phi k L) (Phi_bijective k L)).toRingEquiv
  have hΦ : ∀ x g, Φ x g = graphMap k L g x := fun x g => rfl
  have h1 : Function.Bijective (fun p : PrimeSpectrum ((L ≃ₐ[k] L) → L) =>
      PrimeSpectrum.comap (Φ : L ⊗[k] L →+* ((L ≃ₐ[k] L) → L)) p) :=
    (PrimeSpectrum.comapEquiv Φ.symm).bijective
  have h2 := PrimeSpectrum.sigmaToPi_bijective (fun _ : L ≃ₐ[k] L => L)
  have h3 : Function.Bijective (fun g : L ≃ₐ[k] L =>
      (⟨g, default⟩ : Σ _ : L ≃ₐ[k] L, PrimeSpectrum L)) := by
    refine ⟨fun a b h => (Sigma.mk.inj_iff.mp h).1, ?_⟩
    rintro ⟨g, q⟩
    exact ⟨g, Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))⟩
  have h4 := h1.comp (h2.comp h3)
  convert h4 using 1
  ext g : 1
  refine PrimeSpectrum.ext ?_
  ext x
  have hd : ∀ y : L, y ∈ (default : PrimeSpectrum L).asIdeal ↔ y = 0 := by
    intro y
    constructor
    · intro hy
      by_contra h
      exact (default : PrimeSpectrum L).isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ hy (isUnit_iff_ne_zero.mpr h))
    · rintro rfl
      exact Ideal.zero_mem _
  simp [PrimeSpectrum.sigmaToPi, hΦ, RingHom.mem_ker, hd]

theorem closure_bijective (X : Type*) [TopologicalSpace X] [QuasiSober X] [T0Space X] :
    Function.Bijective (fun x : X =>
      (⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩ :
        TopologicalSpace.IrreducibleCloseds X)) := by
  constructor
  · intro x y h
    have h' : closure ({x} : Set X) = closure {y} :=
      congrArg (fun s : TopologicalSpace.IrreducibleCloseds X => (s : Set X)) h
    exact (inseparable_iff_closure_eq.mpr h').eq
  · intro s
    refine ⟨s.2.genericPoint, ?_⟩
    refine TopologicalSpace.IrreducibleCloseds.ext ?_
    simp only [TopologicalSpace.IrreducibleCloseds.coe_mk,
      IsIrreducible.genericPoint_closure_eq, closure_eq_iff_isClosed.mpr s.3]
    rfl

end Helper124660

theorem OMA.solution : type_of% @OMA.S_mo_124660.main := by
  intro k L _ _ _ _ _
  refine ⟨(Equiv.ofBijective _ (Helper124660.pt_bijective k L)).trans
    (Equiv.ofBijective _ (Helper124660.closure_bijective (PrimeSpectrum (L ⊗[k] L)))), ?_, ?_⟩
  · intro g
    change closure {(⟨RingHom.ker (graphMap k L g).toRingHom, RingHom.ker_isPrime _⟩ :
      PrimeSpectrum (L ⊗[k] L))} = _
    rw [PrimeSpectrum.closure_singleton]
    rfl
  · exact isReduced_of_injective (Helper124660.Phi k L).toRingHom
      (Helper124660.Phi_bijective k L).1
