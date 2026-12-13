import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R1_H2_R1
import Mathlib

/-!
Proof of the common-translation selector `H1`: pigeonhole the translation parameter
with the mixed vertex/progression mass, taking a maximizer of the controlling linear
combination.
-/

namespace TransPigeon

open Finset

variable {X Y G : Type} [Fintype G] [AddCommGroup G] [DecidableEq G]

lemma card_translate_aux (x : X) (f : X → G) (M : Finset G) :
    (∑ z : G, (if f x + z ∈ M then (1 : ℕ) else 0)) = M.card := by
  rw [← Finset.sum_filter]
  rw [← Finset.card_eq_sum_ones]
  have h1 : Finset.univ.filter (fun z : G => f x + z ∈ M) = M.image (· - f x) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h
      exact ⟨f x + z, h, by abel⟩
    · rintro ⟨m, hm, rfl⟩
      have hm' : f x + (m - f x) = m := by abel
      rwa [hm']
  have hinj : Function.Injective fun a : G => a - f x := by
    intro a b hab
    have hab2 : a - f x = b - f x := hab
    calc a = a - f x + f x := by abel
      _ = b - f x + f x := by rw [hab2]
      _ = b := by abel
  have hcard : (M.image (· - f x)).card = M.card := Finset.card_image_of_injective M hinj
  rw [h1, hcard]

lemma sum_card_translate (S : Finset X) (M : Finset G) (f : X → G) :
    ∑ z : G, (S.filter fun x => f x + z ∈ M).card = S.card * M.card := by
  have hz : ∀ z ∈ (Finset.univ : Finset G), (S.filter fun x => f x + z ∈ M).card =
      ∑ x ∈ S, (if f x + z ∈ M then (1 : ℕ) else 0) := by
    intro z _
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_filter _ _
  rw [Finset.sum_congr rfl hz]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun x _ => card_translate_aux x f M)]
  rw [Finset.sum_const, smul_eq_mul]

theorem trans_pigeonhole
    (S : Finset X) (D : Finset Y) (M : Finset G) (f : X → G) (g : Y → G)
    (hM : M.Nonempty) (hS : S.Nonempty) :
    ∃ z : G, let A := S.filter (fun x => f x + z ∈ M)
             let C := D.filter (fun y => g y + z ∈ M)
             A.Nonempty ∧ (S.card : ℝ) * M.card ≤ 2 * Fintype.card G * (A.card : ℝ) ∧
             (S.card : ℝ) * C.card ≤ (2*(D.card : ℝ)+1) * A.card := by
  classical
  obtain ⟨m0, hm0⟩ := hM
  have hMnn : M.Nonempty := ⟨m0, hm0⟩
  have huniv : (Finset.univ : Finset G).Nonempty := ⟨m0, Finset.mem_univ m0⟩
  obtain ⟨z, -, zmax⟩ := Finset.exists_max_image Finset.univ
    (fun z : G => (2*(D.card : ℝ)+1) * ((S.filter fun x => f x + z ∈ M).card : ℝ) -
      (S.card : ℝ) * ((D.filter fun y => g y + z ∈ M).card : ℝ)) huniv
  set Fz : ℝ := (2*(D.card : ℝ)+1) * ((S.filter fun x => f x + z ∈ M).card : ℝ) -
    (S.card : ℝ) * ((D.filter fun y => g y + z ∈ M).card : ℝ) with hFz
  have zmax' : ∀ z' ∈ (Finset.univ : Finset G),
      (2*(D.card : ℝ)+1) * ((S.filter fun x => f x + z' ∈ M).card : ℝ) -
        (S.card : ℝ) * ((D.filter fun y => g y + z' ∈ M).card : ℝ) ≤ Fz := zmax
  have keyA : (∑ z' : G, ((S.filter fun x => f x + z' ∈ M).card : ℝ)) = (S.card : ℝ) * (M.card : ℝ) := by
    have h := sum_card_translate S M f
    exact_mod_cast h
  have keyC : (∑ z' : G, ((D.filter fun y => g y + z' ∈ M).card : ℝ)) = (D.card : ℝ) * (M.card : ℝ) := by
    have h := sum_card_translate D M g
    exact_mod_cast h
  have hsumF : (∑ z' : G, ((2*(D.card : ℝ)+1) * ((S.filter fun x => f x + z' ∈ M).card : ℝ) -
      (S.card : ℝ) * ((D.filter fun y => g y + z' ∈ M).card : ℝ))) =
      ((D.card : ℝ)+1) * (S.card : ℝ) * (M.card : ℝ) := by
    have hsd : (∑ z' : G, ((2*(D.card : ℝ)+1) * ((S.filter fun x => f x + z' ∈ M).card : ℝ) -
        (S.card : ℝ) * ((D.filter fun y => g y + z' ∈ M).card : ℝ))) =
        (2*(D.card : ℝ)+1) * (∑ z' : G, ((S.filter fun x => f x + z' ∈ M).card : ℝ)) -
        (S.card : ℝ) * (∑ z' : G, ((D.filter fun y => g y + z' ∈ M).card : ℝ)) := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    rw [hsd, keyA, keyC]; ring
  have hsumle : (∑ z' : G, ((2*(D.card : ℝ)+1) * ((S.filter fun x => f x + z' ∈ M).card : ℝ) -
      (S.card : ℝ) * ((D.filter fun y => g y + z' ∈ M).card : ℝ))) ≤ (Fintype.card G : ℝ) * Fz := by
    have h1 : (∑ z' : G, ((2*(D.card : ℝ)+1) * ((S.filter fun x => f x + z' ∈ M).card : ℝ) -
        (S.card : ℝ) * ((D.filter fun y => g y + z' ∈ M).card : ℝ))) ≤ ∑ _z' : G, Fz :=
      Finset.sum_le_sum fun z' hz' => zmax' z' hz'
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    exact h1
  have hFbound : ((D.card : ℝ)+1) * (S.card : ℝ) * (M.card : ℝ) ≤ (Fintype.card G : ℝ) * Fz := by
    rw [← hsumF]; exact hsumle
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
  have hMpos : (0 : ℝ) < (M.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hMnn
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨m0⟩
  have hFFpos : 0 < Fz := by
    have h1 : (0 : ℝ) < ((D.card : ℝ)+1) * (S.card : ℝ) * (M.card : ℝ) := by positivity
    have h2 := lt_of_lt_of_le h1 hFbound
    exact (mul_pos_iff_of_pos_left hGpos).mp h2
  have hsecond : (S.card : ℝ) * ((D.filter fun y => g y + z ∈ M).card : ℝ) ≤
      (2*(D.card : ℝ)+1) * ((S.filter fun x => f x + z ∈ M).card : ℝ) := by
    rw [hFz] at hFFpos
    linarith
  have hApos : (0 : ℝ) < ((S.filter fun x => f x + z ∈ M).card : ℝ) := by
    have hcpos : (0 : ℝ) < 2*(D.card : ℝ)+1 := by positivity
    have h1 : (0:ℝ) < (2*(D.card : ℝ)+1) * ((S.filter fun x => f x + z ∈ M).card : ℝ) := by
      have hcc : (0:ℝ) ≤ (S.card : ℝ) * ((D.filter fun y => g y + z ∈ M).card : ℝ) := by positivity
      rw [hFz] at hFFpos
      linarith
    exact (mul_pos_iff_of_pos_left hcpos).mp h1
  have hAnonempty : (S.filter fun x => f x + z ∈ M).Nonempty := by
    have : 0 < (S.filter fun x => f x + z ∈ M).card := by exact_mod_cast hApos
    exact Finset.card_pos.mp this
  have hFFle : Fz ≤ (2*(D.card : ℝ)+1) * ((S.filter fun x => f x + z ∈ M).card : ℝ) := by
    rw [hFz]
    have : (0 : ℝ) ≤ (S.card : ℝ) * ((D.filter fun y => g y + z ∈ M).card : ℝ) := by positivity
    linarith
  have hchain : ((D.card : ℝ)+1) * (S.card : ℝ) * (M.card : ℝ) ≤
      (2*(D.card : ℝ)+1) * (Fintype.card G : ℝ) * ((S.filter fun x => f x + z ∈ M).card : ℝ) := by
    have h1 : (Fintype.card G : ℝ) * Fz ≤ (Fintype.card G : ℝ) *
        ((2*(D.card : ℝ)+1) * ((S.filter fun x => f x + z ∈ M).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hFFle (Nat.cast_nonneg _)
    calc ((D.card : ℝ)+1) * (S.card : ℝ) * (M.card : ℝ) ≤ (Fintype.card G : ℝ) * Fz := hFbound
      _ ≤ (Fintype.card G : ℝ) * ((2*(D.card : ℝ)+1) * ((S.filter fun x => f x + z ∈ M).card : ℝ)) := h1
      _ = (2*(D.card : ℝ)+1) * (Fintype.card G : ℝ) * ((S.filter fun x => f x + z ∈ M).card : ℝ) := by ring
  have hfirst : (S.card : ℝ) * M.card ≤
      2 * Fintype.card G * ((S.filter fun x => f x + z ∈ M).card : ℝ) := by
    have hSMnn : (0 : ℝ) ≤ (S.card : ℝ) * (M.card : ℝ) := by positivity
    have hcpos : (0 : ℝ) < 2*(D.card : ℝ)+1 := by positivity
    nlinarith [hchain, hcpos, hSMnn]
  exact ⟨z, hAnonempty, hfirst, hsecond⟩

end TransPigeon

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4_H1_R1_H2_R1.H1 := by
  intro X Y G _ _ _ S D M f g hM hS
  exact TransPigeon.trans_pigeonhole S D M f g hM hS
