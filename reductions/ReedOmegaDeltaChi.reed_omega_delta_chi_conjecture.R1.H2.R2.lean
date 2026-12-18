import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1
import Mathlib.Combinatorics.SimpleGraph.Finsubgraph

/-! Finite subgraphs inherit the ambient clique and degree bounds. A single finite palette
therefore suffices for the whole graph by coloring compactness. -/
-- Credit: @kumagi

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2

open SimpleGraph

/-- The finite triangle-free coloring problem, for upper bounds on clique and degree. -/
def H1 : Prop := ∀ {V : Type} [Finite V] (G : SimpleGraph V) (w d : ℕ),
    w < d → G.ecliqueNum ≤ 2 → G.ecliqueNum ≤ w → G.emaxDegree ≤ d →
    G.Colorable ((w + d + 2) / 2)

/-- The corresponding finite coloring problem for graphs containing a triangle. -/
def H2 : Prop := ∀ {V : Type} [Finite V] (G : SimpleGraph V) (w d : ℕ),
    w < d → 2 < G.ecliqueNum → G.ecliqueNum ≤ w → G.emaxDegree ≤ d →
    G.Colorable ((w + d + 2) / 2)

lemma clique_le_ambient {V : Type} {G : SimpleGraph V} (S : G.Subgraph) :
    S.coe.ecliqueNum ≤ G.ecliqueNum := by
  classical
  apply iSup_le
  intro t
  apply iSup_le
  intro ht
  let e : S.verts ↪ V := Function.Embedding.subtype _
  have hc : G.IsClique (t.map e : Finset V) := by
    intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    exact S.adj_sub (ht ha hb (fun hab => hxy (congrArg e hab)))
  unfold SimpleGraph.ecliqueNum
  calc (t.card : ℕ∞) = ((t.map e).card : ℕ∞) := by rw [Finset.card_map]
    _ ≤ _ := by
      apply le_iSup_of_le (t.map e)
      apply le_iSup_of_le hc
      exact le_rfl

lemma degree_le_ambient {V : Type} {G : SimpleGraph V} (S : G.Subgraph) :
    S.coe.emaxDegree ≤ G.emaxDegree := by
  apply iSup_le
  intro v
  have h : Subtype.val '' (S.coe.neighborSet v) ⊆ G.neighborSet v.val := by
    rintro _ ⟨y, hy, rfl⟩
    exact S.adj_sub hy
  calc S.coe.edegree v = (Subtype.val '' (S.coe.neighborSet v)).encard :=
        (Subtype.val_injective.encard_image _).symm
    _ ≤ G.edegree v.val := Set.encard_le_encard h
    _ ≤ G.emaxDegree := le_iSup (fun x => G.edegree x) v.val

theorem main : H1 → H2 → OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1.H2 := by
  intro h₁ h₂ V G hgap
  rcases eq_top_or_lt_top G.emaxDegree with htop | hfin
  · simp [htop]
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  obtain ⟨w, hw⟩ := ENat.ne_top_iff_exists.mp (hgap.trans hfin).ne
  have hwd : w < d := by exact_mod_cast (hw ▸ hd ▸ hgap)
  have color : G.Colorable ((w + d + 2) / 2) := by
    apply SimpleGraph.nonempty_hom_of_forall_finite_subgraph_hom
    intro S hS
    letI : Fintype S.verts := hS.fintype
    have hω := (clique_le_ambient S).trans hw.ge
    have hΔ := (degree_le_ambient S).trans hd.ge
    apply Classical.choice
    rcases le_or_gt S.coe.ecliqueNum 2 with h | h
    · exact (h₁ S.coe w d hwd h hω hΔ)
    · exact (h₂ S.coe w d hwd h hω hΔ)
  rw [← hw, ← hd]
  calc 2 * G.chromaticNumber ≤ 2 * (((w + d + 2) / 2 : ℕ) : ℕ∞) := by
         gcongr
         exact color.chromaticNumber_le
    _ ≤ _ := by exact_mod_cast (show 2 * ((w + d + 2) / 2) ≤ w + d + 2 by omega)

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R2
