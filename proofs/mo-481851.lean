import OMAStatements.S_mo_481851
import Mathlib

-- Problem: mo-481851
-- Upstream: https://mathoverflow.net/questions/481851
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_481851 ContinuousMap

namespace OMA.Aux_mo_481851

universe u

variable {d : ℕ} {X Y Z : TopCat.{u}} {P : Principal d X}
  {Q : Principal d Y} {R : Principal d Z}

theorem self (A : Principal d X) : Pulls A A (ContinuousMap.id X) := by
  refine ⟨ContinuousMap.id A.total, fun _ => rfl, fun _ _ => rfl,
    fun _ _ _ e => e, ?_⟩
  exact fun _ _ b h => ⟨b, h, fun _ => rfl⟩

theorem chain {f : C(X, Y)} {g : C(Y, Z)} (hf : Pulls P Q f) (hg : Pulls Q R g) :
    Pulls P R (g.comp f) := by
  obtain ⟨F, fp, fa, fi, fl⟩ := hf
  obtain ⟨G, gp, ga, gi, gl⟩ := hg
  refine ⟨G.comp F, ?_, ?_, ?_, ?_⟩
  · intro p
    exact (gp (F p)).trans (congrArg g (fp p))
  · intro p a
    exact (congrArg G (fa p a)).trans (ga (F p) a)
  · intro p q e h
    exact fi p q e (gi _ _ (by rw [fp, fp, e]) h)
  · intro T a b h
    obtain ⟨c, hc, hc'⟩ := gl T (f.comp a) b h
    obtain ⟨s, hs, hs'⟩ := fl T a c hc
    exact ⟨s, hs, fun t => (congrArg G (hs' t)).trans (hc' t)⟩

theorem cancel {f : C(X, Y)} {g : C(Y, Z)} (h : Pulls P R (g.comp f))
    (hg : Pulls Q R g) : Pulls P Q f := by
  obtain ⟨H, hp, ha, hi, hl⟩ := h
  obtain ⟨G, gp, ga, gi, gl⟩ := hg
  obtain ⟨F, fp, fg⟩ := gl P.total (f.comp P.proj) H hp
  refine ⟨F, fp, ?_, ?_, ?_⟩
  · intro p a
    apply gi
    · rw [fp, Q.proj_act, fp, comp_apply, P.proj_act]
      rfl
    · rw [fg, ga, fg, ha]
  · intro p q e h
    exact hi p q e (by rw [← fg, ← fg q, h])
  · intro T a b h
    obtain ⟨c, hc, hc'⟩ := hl T a (G.comp b) (fun t =>
      (gp (b t)).trans (congrArg g (h t)))
    refine ⟨c, hc, fun t => gi _ _ ?_ ?_⟩
    · rw [fp, comp_apply, hc, h]
    · exact (fg _).trans (hc' t)

end OMA.Aux_mo_481851

open OMA.Aux_mo_481851

theorem OMA.solution : type_of% @OMA.S_mo_481851.main := by
  intro d B Gr E V pb tb pg tg he hv
  obtain ⟨f, hf⟩ := (hv B pb tb E).1
  obtain ⟨g, hg⟩ := (he Gr V).1
  have l := ((he B E).2 _ _ (chain hf hg)).mp (self E)
  have r := ((hv Gr pg tg V).2 _ _ (chain hg hf)).mp (self V)
  refine ⟨⟨f, g, l, r⟩, hf, hg, ?_, ?_⟩
  · intro X P
    obtain ⟨a, ha⟩ := (he X P).1
    refine ⟨⟨f.comp a, chain ha hf⟩, ?_⟩
    intro b c hb
    constructor
    · intro hc
      have h := ((he X P).2 _ _ (chain hb hg)).mp (chain hc hg)
      exact (r.comp (Homotopic.refl b)).symm.trans
        (((Homotopic.refl f).comp h).trans (r.comp (Homotopic.refl c)))
    · intro h
      have hc : Pulls P E (g.comp c) :=
        ((he X P).2 _ _ (chain hb hg)).mpr ((Homotopic.refl g).comp h)
      exact cancel hc hg
  · intro X P a
    refine ⟨fun h => chain h hf, fun h => ?_⟩
    exact ((he X P).2 _ _ (chain h hg)).mpr (l.comp (Homotopic.refl a))
