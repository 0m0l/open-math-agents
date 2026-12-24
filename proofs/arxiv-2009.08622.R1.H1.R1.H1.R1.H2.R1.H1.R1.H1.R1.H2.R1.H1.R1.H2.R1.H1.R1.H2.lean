import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open Classical in
private lemma fg_decomp {G : Type} [CommGroup G] (K : Subgroup G) (hfg : K.FG) :
    ∃ R : Finset G, ∀ k ∈ K, ∃ r ∈ R, ∃ u ∈ K, k = r * u ^ 2 := by
  obtain ⟨S, hS⟩ := hfg
  refine ⟨S.powerset.image (fun T => ∏ s ∈ T, s), ?_⟩
  intro k hk
  rw [← hS] at hk
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hk
  · intro x hx
    refine ⟨x, Finset.mem_image.mpr ⟨{x}, Finset.mem_powerset.mpr (by simpa using hx), by simp⟩,
      1, K.one_mem, by simp⟩
  · refine ⟨1, Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩,
      1, K.one_mem, by simp⟩
  · rintro x y _ _ ⟨rx, hrx, ux, hux, rfl⟩ ⟨ry, hry, uy, huy, rfl⟩
    obtain ⟨Tx, hTx, rfl⟩ := Finset.mem_image.mp hrx
    obtain ⟨Ty, hTy, rfl⟩ := Finset.mem_image.mp hry
    have hTxS : Tx ⊆ S := Finset.mem_powerset.mp hTx
    have hTyS : Ty ⊆ S := Finset.mem_powerset.mp hTy
    let T := symmDiff Tx Ty
    have hTS : T ⊆ S := by
      intro z hz
      rcases Finset.mem_symmDiff.mp hz with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hTxS h1
      · exact hTyS h1
    let w := ∏ s ∈ Tx ∩ Ty, s
    have hwK : w ∈ K := by
      rw [← hS]
      refine Subgroup.prod_mem _ ?_
      intro s hs
      exact Subgroup.subset_closure (hTxS (Finset.mem_inter.mp hs).1)
    have hprod : (∏ s ∈ Tx, s) * (∏ s ∈ Ty, s) = (∏ s ∈ T, s) * w ^ 2 := by
      have h1 : ∏ s ∈ Tx, s = (∏ s ∈ Tx \ Ty, s) * (∏ s ∈ Tx ∩ Ty, s) := by
        rw [← Finset.prod_union (Finset.disjoint_sdiff_inter Tx Ty), Finset.sdiff_union_inter]
      have h2 : ∏ s ∈ Ty, s = (∏ s ∈ Ty \ Tx, s) * (∏ s ∈ Tx ∩ Ty, s) := by
        rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter Ty Tx),
          Finset.sdiff_union_inter]
      have hdisj : Disjoint (Tx \ Ty) (Ty \ Tx) :=
        Finset.disjoint_left.mpr fun z hz1 hz2 =>
          (Finset.mem_sdiff.mp hz1).2 (Finset.mem_sdiff.mp hz2).1
      have h3 : ∏ s ∈ T, s = (∏ s ∈ Tx \ Ty, s) * (∏ s ∈ Ty \ Tx, s) := by
        change ∏ s ∈ (Tx \ Ty) ∪ (Ty \ Tx), s = _
        exact Finset.prod_union hdisj
      rw [h1, h2, h3, sq]
      simp only [w]
      ac_rfl
    refine ⟨∏ s ∈ T, s, Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr hTS, rfl⟩,
      w * ux * uy, K.mul_mem (K.mul_mem hwK hux) huy, ?_⟩
    calc (∏ s ∈ Tx, s) * ux ^ 2 * ((∏ s ∈ Ty, s) * uy ^ 2)
        = ((∏ s ∈ Tx, s) * (∏ s ∈ Ty, s)) * (ux ^ 2 * uy ^ 2) := by ac_rfl
      _ = ((∏ s ∈ T, s) * w ^ 2) * (ux ^ 2 * uy ^ 2) := by rw [hprod]
      _ = (∏ s ∈ T, s) * (w * ux * uy) ^ 2 := by rw [mul_pow, mul_pow]; ac_rfl
  · rintro x hx ⟨r, hr, u, hu, hxeq⟩
    have hxK : x ∈ K := hS ▸ hx
    have hrK : r ∈ K := by
      have : r = x * (u ^ 2)⁻¹ := by rw [hxeq, mul_inv_cancel_right]
      rw [this]
      exact K.mul_mem hxK (K.inv_mem (K.pow_mem hu 2))
    refine ⟨r, hr, (r * u)⁻¹, K.inv_mem (K.mul_mem hrK hu), ?_⟩
    rw [hxeq]
    calc (r * u ^ 2)⁻¹
        = r⁻¹ * (u ^ 2)⁻¹ := by rw [mul_inv, mul_comm]
      _ = (r * r⁻¹) * r⁻¹ * (u ^ 2)⁻¹ := by rw [mul_inv_cancel, one_mul]
      _ = r * ((r * u)⁻¹) ^ 2 := by rw [inv_pow, mul_pow, mul_inv, sq r, mul_inv]; ac_rfl

theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro G H _ _ f hsurj hfg hfin
  obtain ⟨R, hR⟩ := fg_decomp f.ker hfg
  have hfiber : ∀ r : G, Set.Finite {g : G | g ^ 2 = r} := by
    intro r
    by_cases hne : Set.Nonempty {g : G | g ^ 2 = r}
    · obtain ⟨g0, hg0⟩ := hne
      have hsub : {g : G | g ^ 2 = r} ⊆ (fun t => t * g0) '' {t : G | t ^ 2 = 1} := by
        intro g hg
        refine ⟨g * g0⁻¹, ?_, by dsimp; rw [inv_mul_cancel_right]⟩
        show (g * g0⁻¹) ^ 2 = 1
        rw [mul_pow, inv_pow, hg, hg0, mul_inv_cancel]
      exact (hfin.image (fun t => t * g0)).subset hsub
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact Set.finite_empty
  have hunion : Set.Finite (⋃ r ∈ (R : Set G), {g : G | g ^ 2 = r}) :=
    R.finite_toSet.biUnion fun r _ => hfiber r
  have hsub : {h : H | h ^ 2 = 1} ⊆ f '' (⋃ r ∈ (R : Set G), {g : G | g ^ 2 = r}) := by
    intro h hh
    obtain ⟨g, rfl⟩ := hsurj h
    have hg2 : g ^ 2 ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_pow]
      exact hh
    obtain ⟨r, hr, u, hu, hgu⟩ := hR (g ^ 2) hg2
    refine ⟨g * u⁻¹, Set.mem_biUnion hr ?_, ?_⟩
    · show (g * u⁻¹) ^ 2 = r
      rw [mul_pow, inv_pow, hgu, mul_inv_cancel_right]
    · rw [map_mul, map_inv, MonoidHom.mem_ker.mp hu, inv_one, mul_one]
  exact (hunion.image f).subset hsub
