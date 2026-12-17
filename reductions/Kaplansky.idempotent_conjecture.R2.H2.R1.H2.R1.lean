import OMAReductions.R_Kaplansky_idempotent_conjecture_R2_H2_R1

/-!
Specialize the coefficients to a finite residue field. Inverting one nonidentity
coefficient before specialization keeps it nonzero. Complementation then removes
the trace-one case, leaving trace zero and nonbinary prime-field traces.
-/

namespace OMA.R_Kaplansky_idempotent_conjecture_R2_H2_R1_H2_R1

/-- Trace-zero rigidity over finite fields. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [Finite k] (G : Type) [Group G] [Group.FG G],
    Monoid.IsTorsionFree G → ¬ UniqueProds G →
    ∀ b : MonoidAlgebra k G, IsIdempotentElem b → b.coeff 1 = 0 → b = 0

/-- Exclude prime-field traces other than zero and one over finite fields. -/
def H2 : Prop :=
  ∀ (p : ℕ) (k : Type) [Field k] [Finite k] [CharP k p] (G : Type) [Group G] [Group.FG G],
    p.Prime → Monoid.IsTorsionFree G → ¬ UniqueProds G →
    ∀ b : MonoidAlgebra k G, IsIdempotentElem b →
      (b.coeff 1) ^ p = b.coeff 1 → b.coeff 1 ≠ 0 → b.coeff 1 = 1

theorem main : H1 → H2 → OMA.R_Kaplansky_idempotent_conjecture_R2_H2_R1.H2 := by
  classical
  intro h₁ h₂
  have vanish {p : ℕ} (hp : p.Prime)
      {k : Type} [Field k] [Finite k] [CharP k p] {G : Type} [Group G] [Group.FG G]
      (ht : Monoid.IsTorsionFree G) (hu : ¬ UniqueProds G)
      (b : MonoidAlgebra k G) (hb : IsIdempotentElem b)
      (hr : (b.coeff 1) ^ p = b.coeff 1) (g : G) (hg : g ≠ 1) :
      b.coeff g = 0 := by
    by_cases h : b.coeff 1 = 0
    · rw [h₁ k G ht hu b hb h]
      rfl
    have he := h₂ p k G hp ht hu b hb hr h
    have hz : (1 - b).coeff 1 = 0 := by
      simp [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, he]
    have eq := sub_eq_zero.mp (h₁ k G ht hu _ hb.one_sub hz)
    rw [← eq, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [Ne.symm hg]

  intro p K _ _ _ G _ _ hp ht _ hu _ a ha hr hs
  let : Fact p.Prime := ⟨hp⟩
  let := ZMod.algebra K p
  obtain ⟨g, hg, hne⟩ := Finset.exists_mem_ne hs (1 : G)
  have hn := Finsupp.mem_support_iff.mp hg
  let S : Set K := insert (a.coeff g)⁻¹ (a.coeff.frange : Set K)
  let A := Algebra.adjoin (ZMod p) S
  have : Algebra.FiniteType (ZMod p) A :=
    Algebra.FiniteType.adjoin_of_finite (a.coeff.frange.finite_toSet.insert _)
  let f : A →+* K := A.val.toRingHom
  have hf : Function.Injective f := Subtype.val_injective
  have liftable : a ∈ Set.range (MonoidAlgebra.map (M := G) f.toAddMonoidHom) := by
    rw [MonoidAlgebra.range_map]
    intro i
    by_cases h : a.coeff i = 0
    · exact ⟨0, by simp [h]⟩
    · have hi : a.coeff i ∈ S :=
        Set.mem_insert_of_mem _ (Finsupp.mem_frange.mpr ⟨h, i, rfl⟩)
      exact ⟨⟨_, Algebra.subset_adjoin hi⟩, rfl⟩
  obtain ⟨b, hb⟩ := liftable
  change MonoidAlgebra.mapRingHom G f b = a at hb
  have coeff (i : G) : f (b.coeff i) = a.coeff i := by
    rw [← MonoidAlgebra.coeff_mapRingHom, hb]
  have bi : IsIdempotentElem b := by
    change b * b = b
    apply (show Function.Injective (MonoidAlgebra.mapRingHom G f) from
      MonoidAlgebra.map_injective f.toAddMonoidHom hf)
    rw [map_mul, hb]
    exact ha
  have br : (b.coeff 1) ^ p = b.coeff 1 := hf (by rw [map_pow, coeff, hr])
  let u : A := ⟨(a.coeff g)⁻¹, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have unit : b.coeff g * u = 1 := by
    apply hf
    rw [map_mul, coeff, map_one]
    exact mul_inv_cancel₀ hn
  obtain ⟨I, hI⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field I
  have : Algebra.FiniteType (ZMod p) (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ (ZMod p) I)
      (Ideal.Quotient.mkₐ_surjective _ _)
  have : Module.Finite (ZMod p) (A ⧸ I) :=
    finite_of_finite_type_of_isJacobsonRing (ZMod p) (A ⧸ I)
  have : Finite (A ⧸ I) := Module.finite_of_finite (ZMod p)
  have : CharP (A ⧸ I) p :=
    charP_of_injective_ringHom (algebraMap (ZMod p) (A ⧸ I)).injective p
  let q := Ideal.Quotient.mk I
  let φ := MonoidAlgebra.mapRingHom G q
  have tr : ((φ b).coeff 1) ^ p = (φ b).coeff 1 := by
    rw [MonoidAlgebra.coeff_mapRingHom, ← map_pow, br]
  have hz := vanish hp ht hu (φ b) (bi.map φ) tr g hne
  rw [MonoidAlgebra.coeff_mapRingHom] at hz
  have bad := congrArg q unit
  rw [map_mul, hz, zero_mul, map_one] at bad
  exact (zero_ne_one bad).elim

end OMA.R_Kaplansky_idempotent_conjecture_R2_H2_R1_H2_R1
