import OMAStatements.S_mo_176634

open OMA.S_mo_176634 MvPolynomial

namespace OMA.S_mo_176634.Aux

variable {k : Type} [Field k] {m : ℕ}

/-- The degree `t` part of an ideal, as a `k`-subspace of the polynomial ring. -/
noncomputable def piece (I : Ideal (MvPolynomial (Fin m) k)) (t : ℕ) :
    Submodule k (MvPolynomial (Fin m) k) :=
  I.restrictScalars k ⊓ homogeneousSubmodule (Fin m) k t

instance finH (t : ℕ) : Module.Finite k (homogeneousSubmodule (Fin m) k t) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin m) k t)

lemma piece_le (I : Ideal (MvPolynomial (Fin m) k)) (t : ℕ) :
    piece I t ≤ homogeneousSubmodule (Fin m) k t := inf_le_right

instance finPiece (I : Ideal (MvPolynomial (Fin m) k)) (t : ℕ) :
    FiniteDimensional k (piece I t) :=
  Module.Finite.of_injective (Submodule.inclusion (piece_le I t)) (Submodule.inclusion_injective _)

lemma hilbertFn_add (I : Ideal (MvPolynomial (Fin m) k)) (t : ℕ) :
    hilbertFn I t + Module.finrank k (piece I t) =
      Module.finrank k (homogeneousSubmodule (Fin m) k t) := by
  unfold hilbertFn
  have h := Submodule.finrank_quotient_add_finrank
    ((I.restrictScalars k).comap (homogeneousSubmodule (Fin m) k t).subtype)
  have e : ((I.restrictScalars k).comap (homogeneousSubmodule (Fin m) k t).subtype).map
      (homogeneousSubmodule (Fin m) k t).subtype = piece I t := by
    rw [Submodule.map_comap_subtype]
    exact inf_comm _ _
  have e2 : Module.finrank k
      ↥((I.restrictScalars k).comap (homogeneousSubmodule (Fin m) k t).subtype) =
      Module.finrank k (piece I t) := by
    rw [← Submodule.finrank_map_subtype_eq, e]
  rw [e2] at h
  exact h

lemma piece_inf (I J : Ideal (MvPolynomial (Fin m) k)) (t : ℕ) :
    piece (I ⊓ J) t = piece I t ⊓ piece J t := by
  ext p
  simp only [piece, Submodule.mem_inf, Submodule.restrictScalars_mem]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨h1, h3⟩, ⟨h2, h3⟩⟩
  · rintro ⟨⟨h1, h3⟩, ⟨h2, _⟩⟩
    exact ⟨⟨h1, h2⟩, h3⟩

lemma piece_sup (I J : Ideal (MvPolynomial (Fin m) k)) (hI : IsHomogIdeal I) (hJ : IsHomogIdeal J)
    (t : ℕ) : piece (I ⊔ J) t = piece I t ⊔ piece J t := by
  apply le_antisymm
  · intro p hp
    obtain ⟨hp1, hp2⟩ := hp
    have hp1' : p ∈ I ⊔ J := hp1
    rw [Submodule.mem_sup] at hp1'
    obtain ⟨a, ha, b, hb, rfl⟩ := hp1'
    rw [Submodule.mem_sup]
    refine ⟨homogeneousComponent t a, ⟨hI a ha t, homogeneousComponent_isHomogeneous t a⟩,
      homogeneousComponent t b, ⟨hJ b hb t, homogeneousComponent_isHomogeneous t b⟩, ?_⟩
    rw [← map_add]
    exact homogeneousComponent_eq_self hp2
  · refine sup_le ?_ ?_
    · exact inf_le_inf_right _ (by
        intro x hx
        exact (Ideal.mem_sup_left hx : x ∈ I ⊔ J))
    · exact inf_le_inf_right _ (by
        intro x hx
        exact (Ideal.mem_sup_right hx : x ∈ I ⊔ J))

end OMA.S_mo_176634.Aux

open OMA.S_mo_176634.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_176634.main := by
  intro k _ n I J hI hJ
  have key : ∀ t, hilbertFn (I ⊓ J) t + hilbertFn (I ⊔ J) t = hilbertFn I t + hilbertFn J t := by
    intro t
    have h1 := hilbertFn_add (I ⊓ J) t
    have h2 := hilbertFn_add (I ⊔ J) t
    have h3 := hilbertFn_add I t
    have h4 := hilbertFn_add J t
    rw [piece_inf] at h1
    rw [piece_sup I J hI hJ] at h2
    have h5 := Submodule.finrank_sup_add_finrank_inf_eq (piece I t) (piece J t)
    omega
  refine ⟨key, ?_⟩
  intro P Q R S hP hQ hR hS
  have hall : ∀ᶠ t : ℕ in Filter.atTop, (P + Q - (R + S)).eval (t : ℚ) = 0 := by
    filter_upwards [hP, hQ, hR, hS] with t h1 h2 h3 h4
    have := key t
    have h6 : ((hilbertFn (I ⊓ J) t : ℕ) : ℚ) + (hilbertFn (I ⊔ J) t : ℕ) =
        (hilbertFn I t : ℕ) + (hilbertFn J t : ℕ) := by exact_mod_cast this
    simp only [Polynomial.eval_sub, Polynomial.eval_add, h1, h2, h3, h4]
    linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hall
  have hz : P + Q - (R + S) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem (f := fun t : ℕ => ((t + N : ℕ) : ℚ))
    · intro a b hab
      have := Nat.cast_injective hab
      omega
    · intro t
      exact hN (t + N) (by omega)
  exact sub_eq_zero.mp hz
