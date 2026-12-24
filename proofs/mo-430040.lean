import OMAStatements.S_mo_430040
import Mathlib

open CategoryTheory Limits TopologicalSpace Opposite

namespace OMA_H_S

def P (n : ℕ) : TopCat.LocalPredicate (X := TopCat.of ℝ) (fun _ => ℚ) where
  pred {U} f := (∀ x : U, ∃ V : Set ℝ, IsOpen V ∧ (x:ℝ) ∈ V ∧ ∀ y : U, (y:ℝ) ∈ V → f y = f x) ∧
    ∀ x : U, |(f x : ℝ) - (x:ℝ)| < 1/(n+1)
  res {U V} i f h := by
    refine ⟨fun x => ?_, fun x => h.2 ⟨x.1, leOfHom i x.2⟩⟩
    obtain ⟨W, hW, hx, hc⟩ := h.1 ⟨x.1, leOfHom i x.2⟩
    exact ⟨W, hW, hx, fun y hy => hc ⟨y.1, leOfHom i y.2⟩ hy⟩
  locality {U} f h := by
    constructor
    · intro x
      obtain ⟨V, hxV, i, hV⟩ := h x
      obtain ⟨W, hW, hx, hc⟩ := hV.1 ⟨x.1, hxV⟩
      refine ⟨W ∩ V, hW.inter V.isOpen, ⟨hx, hxV⟩, fun y hy => ?_⟩
      exact hc ⟨y.1, hy.2⟩ hy.1
    · intro x
      obtain ⟨V, hxV, i, hV⟩ := h x
      exact hV.2 ⟨x.1, hxV⟩

noncomputable def F (n : ℕ) : TopCat.Sheaf (Type 0) (TopCat.of ℝ) := TopCat.subsheafToTypes (P n)

lemma term (V : Opens (TopCat.of ℝ)) :
    Nonempty (Unique ((⊤_ TopCat.Sheaf (Type 0) (TopCat.of ℝ)).obj.obj (op V))) := by
  have h := IsTerminal.isTerminalObj (sheafToPresheaf (Opens.grothendieckTopology (TopCat.of ℝ)) (Type 0) ⋙ (evaluation _ _).obj (op V)) _
    (terminalIsTerminal (C := TopCat.Sheaf (Type 0) (TopCat.of ℝ)))
  exact ⟨(Types.isTerminalEquivUnique _) h⟩

lemma empt (U : Opens (TopCat.of ℝ)) (hU : (U : Set ℝ).Nonempty) : IsEmpty ((∏ᶜ F).obj.obj (op U)) := by
  refine ⟨fun s => ?_⟩
  obtain ⟨x, hx⟩ := hU
  obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.1 U.isOpen x hx
  have hy : x + e/2 ∈ Metric.ball x e := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]; linarith
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0:ℝ) < e/4 by positivity)
  let t : { f : U → ℚ // (P n).pred f } := (Pi.π F n).hom.app (op U) s
  obtain ⟨f, hf⟩ := t
  let g : Metric.ball x e → ℚ := fun z => f ⟨z.1, hsub z.2⟩
  have hg : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_exists_open]
    intro z
    obtain ⟨V, hV, hz, hc⟩ := hf.1 ⟨z.1, hsub z.2⟩
    exact ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, hz, fun w hw => hc ⟨w.1, hsub w.2⟩ hw⟩
  have : PreconnectedSpace (Metric.ball x e) :=
    Subtype.preconnectedSpace (convex_ball x e).isPreconnected
  have heq := hg.apply_eq_of_preconnectedSpace ⟨x, Metric.mem_ball_self he⟩ ⟨x+e/2, hy⟩
  have h1 := hf.2 ⟨x, hx⟩
  have h2 := hf.2 ⟨x+e/2, hsub hy⟩
  simp only [g] at heq
  rw [← heq] at h2
  rw [abs_lt] at h1 h2
  simp only at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_430040.main := by
  refine ⟨F, fun n => ?_, fun h => ?_, empt⟩
  · have : Sheaf.IsLocallySurjective (terminal.from (F n)) := by
      change TopCat.Presheaf.IsLocallySurjective (terminal.from (F n)).hom
      rw [TopCat.Presheaf.isLocallySurjective_iff]
      intro U t x hx
      obtain ⟨q, hq⟩ : ∃ q : ℚ, |(q:ℝ) - x| < 1/(2*(n+1)) := by
        obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (x:ℝ) - 1/(2*(n+1)) < x + 1/(2*(n+1)) by
          have : (0:ℝ) < 1/(2*(n+1)) := by positivity
          linarith)
        exact ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩⟩
      let V : Opens (TopCat.of ℝ) := U ⊓ ⟨Metric.ball (x:ℝ) (1/(2*(n+1))), Metric.isOpen_ball⟩
      have hxV : x ∈ V := ⟨hx, Metric.mem_ball_self (by positivity)⟩
      refine ⟨V, inf_le_left, ⟨?_, ?_⟩, hxV⟩
      · refine (⟨fun _ => q, fun z => ⟨Set.univ, isOpen_univ, trivial, fun _ _ => rfl⟩, fun z => ?_⟩ :
          { f : V → ℚ // (P n).pred f })
        have hz : dist (z.1 : ℝ) x < 1/(2*(n+1)) := z.2.2
        rw [Real.dist_eq, abs_sub_comm] at hz
        have := abs_sub_le (q:ℝ) x z.1
        have e : (1:ℝ)/(n+1) = 1/(2*(n+1)) + 1/(2*(n+1)) := by field_simp; ring
        linarith
      · obtain ⟨u⟩ := term V
        exact Subsingleton.elim _ _
    exact (Sheaf.isLocallySurjective_iff_epi' (A := Type 0) (terminal.from (F n))).1 this
  · have := (Sheaf.isLocallySurjective_iff_epi' (A := Type 0) (terminal.from (∏ᶜ F))).2 h
    change TopCat.Presheaf.IsLocallySurjective (terminal.from (∏ᶜ F)).hom at this
    rw [TopCat.Presheaf.isLocallySurjective_iff] at this
    obtain ⟨u⟩ := term ⊤
    obtain ⟨V, _, ⟨s, _⟩, h0⟩ := this ⊤ u.default (0:ℝ) trivial
    exact (empt V ⟨_, h0⟩).false s
