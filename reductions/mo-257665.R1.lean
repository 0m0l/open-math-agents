import OMAStatements.S_mo_257665
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_257665

namespace OMA.R_mo_257665_R1

def H1 : Prop :=
  WhiteheadProductsVanish (Sphere 3)

def H2 : Prop :=
  ∀ (Y : Type) [TopologicalSpace Y] (x₀ : Sphere 3) (g : C(Sphere 3, Y)),
    Subsingleton (HomotopyGroup.Pi 3 Y (g x₀)) →
      ∀ (p : GenLoop (Fin 4) (Sphere 3) x₀),
        GenLoop.Homotopic (mapLoop g p) GenLoop.const

def H3 : Prop :=
  ∃ x₀ : Sphere 3, Nontrivial (HomotopyGroup.Pi 4 (Sphere 3) x₀)

lemma mapLoop_pi_homotopic_const
    (h2 : H2)
    (K : ℕ → TopCat.{0})
    (hK : ∀ i, IsEM (i + 1) (K i))
    (f : C(Sphere 3, ∀ i, K i))
    (x₀ : Sphere 3)
    (p : GenLoop (Fin 4) (Sphere 3) x₀) :
    GenLoop.Homotopic (mapLoop f p) GenLoop.const := by
  have hcoord : ∀ i : ℕ,
      ContinuousMap.HomotopicRel
        ((mapLoop ((ContinuousMap.eval i).comp f) p).val)
        ((GenLoop.const : GenLoop (Fin 4) (K i) (f x₀ i)).val)
        (Cube.boundary (Fin 4)) := by
    intro i
    by_cases hi : i = 3
    · subst hi
      have hsub : Subsingleton (HomotopyGroup.Pi 3 (K 3) (f x₀ 3)) :=
        (hK 3).2 (f x₀ 3) 3 (by decide)
      exact h2 (K 3) x₀ ((ContinuousMap.eval 3).comp f) hsub p
    · have h4 : (4 : ℕ) ≠ i + 1 := by omega
      have hsub : Subsingleton (HomotopyGroup.Pi 4 (K i) (f x₀ i)) :=
        (hK i).2 (f x₀ i) 4 h4
      have hq :
          (Quotient.mk (GenLoop.Homotopic.setoid (Fin 4) (f x₀ i))
              (mapLoop ((ContinuousMap.eval i).comp f) p) :
            HomotopyGroup.Pi 4 (K i) (f x₀ i)) =
          (Quotient.mk (GenLoop.Homotopic.setoid (Fin 4) (f x₀ i)) GenLoop.const :
            HomotopyGroup.Pi 4 (K i) (f x₀ i)) :=
        @Subsingleton.elim (HomotopyGroup.Pi 4 (K i) (f x₀ i)) hsub _ _
      exact Quotient.exact hq
  obtain ⟨H⟩ := Classical.nonempty_pi.mpr hcoord
  have hpi :
      ContinuousMap.HomotopicRel
        (ContinuousMap.pi fun i => (mapLoop ((ContinuousMap.eval i).comp f) p).val)
        (ContinuousMap.pi fun i => (GenLoop.const : GenLoop (Fin 4) (K i) (f x₀ i)).val)
        (Cube.boundary (Fin 4)) :=
    ⟨ContinuousMap.HomotopyRel.pi H⟩
  have hfst :
      (ContinuousMap.pi fun i => (mapLoop ((ContinuousMap.eval i).comp f) p).val) =
        (mapLoop f p).val := by
    ext t i
    rfl
  have hsnd :
      (ContinuousMap.pi fun i => (GenLoop.const : GenLoop (Fin 4) (K i) (f x₀ i)).val) =
        (GenLoop.const : GenLoop (Fin 4) (∀ i, K i) (f x₀)).val := by
    ext t i
    rfl
  simpa only [GenLoop.Homotopic, hfst, hsnd] using hpi

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_257665.main := by
  intro h1 h2 h3
  refine ⟨h1, ?_⟩
  rintro ⟨K, hK, f, hf⟩
  obtain ⟨x₀, hx₀⟩ := h3
  obtain ⟨a, b, hab⟩ := hx₀
  induction a using Quotient.ind with
  | _ pa =>
    induction b using Quotient.ind with
    | _ pb =>
      obtain ⟨e, he⟩ := hf x₀ 4
      have ha :
          (Quotient.mk (GenLoop.Homotopic.setoid (Fin 4) (f x₀)) (mapLoop f pa) :
            HomotopyGroup.Pi 4 (∀ i, K i) (f x₀)) =
          Quotient.mk (GenLoop.Homotopic.setoid (Fin 4) (f x₀)) GenLoop.const :=
        Quotient.sound (mapLoop_pi_homotopic_const h2 K hK f x₀ pa)
      have hb :
          (Quotient.mk (GenLoop.Homotopic.setoid (Fin 4) (f x₀)) (mapLoop f pb) :
            HomotopyGroup.Pi 4 (∀ i, K i) (f x₀)) =
          Quotient.mk (GenLoop.Homotopic.setoid (Fin 4) (f x₀)) GenLoop.const :=
        Quotient.sound (mapLoop_pi_homotopic_const h2 K hK f x₀ pb)
      apply hab
      apply e.injective
      exact (he pa).trans (ha.trans (hb.symm.trans (he pb).symm))

end OMA.R_mo_257665_R1
