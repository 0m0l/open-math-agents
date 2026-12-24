import OMAStatements.S_mo_330776
import Mathlib

/-!
Baire category gives an open singleton in any countable compact subgroup.
Translation makes it discrete, hence finite. Apply this twice using
the proposed isomorphism and the integer power map respectively.
-/

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_330776.main := by
  intro G _ _ _ _ K hK
  have obstruction (H : Subgroup G) (hc : IsCompact (H : Set G))
      (f : ℤ → H) (hf : Function.Bijective f) : False := by
    have : CompactSpace H := isCompact_iff_compactSpace.mp hc
    obtain ⟨i, y, hy⟩ := nonempty_interior_of_iUnion_of_closed
      (f := fun n => ({f n} : Set H)) (fun _ => isClosed_singleton)
      (eq_univ_of_forall fun x => by
        obtain ⟨n, rfl⟩ := hf.2 x
        exact mem_iUnion.mpr ⟨n, rfl⟩)
    have ho : IsOpen ({f i} : Set H) := by
      have he : y = f i := mem_singleton_iff.mp (interior_subset hy)
      subst y
      exact isOpen_iff_mem_nhds.mpr (by
        rintro z (rfl : z = f i)
        exact mem_interior_iff_mem_nhds.mp hy)
    have : DiscreteTopology H := discreteTopology_iff_isOpen_singleton_one.mpr (by
      have he : (fun z : H => f i * z) ⁻¹' {f i} = {1} := by
        ext z
        simp
      rw [← he]
      exact ho.preimage (continuous_const.mul continuous_id'))
    have : Finite H := finite_of_compact_of_discrete
    have : Finite ℤ := Finite.of_injective f hf.1
    exact (Infinite.not_finite (α := ℤ)) this
  constructor
  · exact ⟨fun e => obstruction K hK (fun n => e.symm (Multiplicative.ofAdd n))
      (e.symm.bijective.comp Multiplicative.ofAdd.bijective)⟩
  intro x hx hn
  refine ⟨subset_closure, fun h => ?_⟩
  have hc := hK.of_isClosed_subset (isClosed_of_closure_subset h)
    (show (Subgroup.zpowers x : Set G) ⊆ K from Subgroup.zpowers_le.mpr hx)
  apply obstruction (Subgroup.zpowers x) hc (fun n => ⟨x ^ n, n, rfl⟩)
  constructor
  · intro a b hab
    have he : x ^ a = x ^ b := congrArg Subtype.val hab
    exact sub_eq_zero.mp (hn (a - b) (by rw [zpow_sub, he, mul_inv_cancel]))
  · rintro ⟨z, n, rfl⟩
    exact ⟨n, rfl⟩
