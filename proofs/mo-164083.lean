import OMAStatements.S_mo_164083
import Mathlib

open OMA.S_mo_164083

namespace OMA.S_mo_164083.Proof

private lemma lower_le {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) :
    lower F i t ≤ F i t :=
  Finset.inf'_le (fun j => F j t) (Finset.mem_Iic.mpr le_rfl)

private lemma le_upper {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) :
    F i t ≤ upper F i t :=
  Finset.le_sup' (fun j => F j t) (Finset.mem_Ici.mpr le_rfl)

private lemma upper_antitone {n : ℕ} (F : Rows n) (t : Fin (n + 1)) :
    Antitone (fun i => upper F i t) := by
  intro i₁ i₂ hle
  unfold upper
  refine Finset.sup'_le _ _ fun j hj => ?_
  have hj' : j ∈ Finset.Ici i₁ := Finset.mem_Ici.mpr (hle.trans (Finset.mem_Ici.mp hj))
  exact Finset.le_sup' (fun j => F j t) hj'

private lemma lower_antitone {n : ℕ} (F : Rows n) (t : Fin (n + 1)) :
    Antitone (fun i => lower F i t) := by
  intro i₁ i₂ hle
  unfold lower
  refine Finset.le_inf' _ _ fun j hj => ?_
  have hj' : j ∈ Finset.Iic i₂ := Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hj).trans hle)
  exact Finset.inf'_le (fun j => F j t) hj'

private lemma isKernel_project {n : ℕ} (F : Rows n) (hF : IsKernel F) :
    IsKernel (project F) := by
  rcases hF with ⟨hbnd, hmon, hlast⟩
  refine ⟨fun i t => ?_, fun i t₁ t₂ ht => ?_, fun i => ?_⟩
  · have hlo0 : 0 ≤ lower F i t :=
      Finset.le_inf' _ _ fun j _ => (hbnd j t).1
    have hup0 : 0 ≤ upper F i t := (hbnd i t).1.trans (le_upper F i t)
    have hup1 : upper F i t ≤ 1 :=
      Finset.sup'_le _ _ fun j _ => (hbnd j t).2
    have hlo1 : lower F i t ≤ 1 := (lower_le F i t).trans (hbnd i t).2
    unfold project
    constructor <;> linarith
  · have hup : upper F i t₁ ≤ upper F i t₂ := by
      unfold upper
      refine Finset.sup'_le _ _ fun j hj => ?_
      exact (hmon j ht).trans (Finset.le_sup' (fun j => F j t₂) hj)
    have hlo : lower F i t₁ ≤ lower F i t₂ := by
      unfold lower
      refine Finset.le_inf' _ _ fun j hj => ?_
      exact (Finset.inf'_le (fun j => F j t₁) hj).trans (hmon j ht)
    unfold project
    linarith
  · have hup : upper F i (Fin.last n) = 1 := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun j _ => le_of_eq (hlast j)
      · rw [← hlast i]; exact le_upper F i (Fin.last n)
    have hlo : lower F i (Fin.last n) = 1 := by
      apply le_antisymm
      · rw [← hlast i]; exact lower_le F i (Fin.last n)
      · exact Finset.le_inf' _ _ fun j _ => le_of_eq (hlast j).symm
    unfold project
    rw [hup, hlo]
    norm_num

private lemma stochMonotone_project {n : ℕ} (F : Rows n) :
    StochMonotone (project F) := by
  intro t i₁ i₂ hle
  unfold project
  have h1 := upper_antitone F t hle
  have h2 := lower_antitone F t hle
  linarith

private lemma gap_le_of_within {n : ℕ} (F G : Rows n) (ε : ℝ)
    (hG : StochMonotone G) (hW : Within F G ε) :
    ∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε := by
  intro i j t hij
  have h1 : F j t - G j t ≤ ε := (abs_le.mp (hW j t)).2
  have h2 : G i t - F i t ≤ ε := by linarith [(abs_le.mp (hW i t)).1]
  have h3 : G j t ≤ G i t := hG t hij
  linarith

end OMA.S_mo_164083.Proof

theorem OMA.solution : type_of% @OMA.S_mo_164083.main := by
  intro n F hF
  have hker := OMA.S_mo_164083.Proof.isKernel_project F hF
  have hsm := OMA.S_mo_164083.Proof.stochMonotone_project F
  refine ⟨hker, hsm, fun ε _ => ?_⟩
  have hiff : (∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε) ↔ Within F (project F) ε := by
    constructor
    · intro hgap i t
      obtain ⟨b, hb, hup⟩ := Finset.exists_mem_eq_sup'
        ⟨i, Finset.mem_Ici.mpr le_rfl⟩ (fun j => F j t)
      obtain ⟨a, ha, hlo⟩ := Finset.exists_mem_eq_inf'
        ⟨i, Finset.mem_Iic.mpr le_rfl⟩ (fun j => F j t)
      have hab : a ≤ b := (Finset.mem_Iic.mp ha).trans (Finset.mem_Ici.mp hb)
      have hdiff : upper F i t - lower F i t ≤ 2 * ε := by
        have hup' : upper F i t = F b t := hup
        have hlo' : lower F i t = F a t := hlo
        rw [hup', hlo']
        exact hgap a b t hab
      have h1 := OMA.S_mo_164083.Proof.lower_le F i t
      have h2 := OMA.S_mo_164083.Proof.le_upper F i t
      unfold project
      rw [abs_le]
      constructor <;> linarith
    · exact OMA.S_mo_164083.Proof.gap_le_of_within F (project F) ε hsm
  refine ⟨hiff, fun G _ hGsm hW => ?_⟩
  exact hiff.mp (OMA.S_mo_164083.Proof.gap_le_of_within F G ε hGsm hW)
