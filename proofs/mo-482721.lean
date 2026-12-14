import OMAStatements.S_mo_482721

open OMA.S_mo_482721

namespace OMA.P_mo_482721

abbrev F := Filling 3 [2,1,0]
def A : F := ![0,0,1]
def B : F := ![0,0,2]
def C : F := ![0,1,1]
def D : F := ![0,1,2]
def E : F := ![0,2,1]
def H : F := ![0,2,2]
def J : F := ![1,1,2]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma sel₁ : selected 3 [2,1,0] [0,2,1] = {A,B,C,D,J} := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma sel₂ : selected 3 [2,1,0] [1,0,2] = {A,B,C,E,H} := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma zero_charge (T : F) (hs : semistandard T = true)
    (hw : weight T ≠ [1,1,1]) : charge T = 0 := by
  revert T
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
lemma unique_charge (T : F) (hs : semistandard T = true)
    (hw : weight T = [1,1,1]) (hc : charge T = 1) : T = E := by
  revert T
  decide

lemma nonmixed (Γ : Equiv.Perm F)
    (hs : ∀ T, semistandard (Γ T) = semistandard T)
    (hw : ∀ T, semistandard T = true → weight (Γ T) = weight T)
    (T : F) (hT : semistandard T = true) (hn : weight T ≠ [1,1,1]) :
    charge (Γ T) = 0 := by
  apply zero_charge
  · rw [hs, hT]
  · rw [hw T hT]
    exact hn

lemma mixed_coeff (T : F) (hT : weight T = [1,1,1]) (c : ℕ) :
    shiftedCoeff (weight T) [1,1,1] 1 c = if c = 1 then 1 else 0 := by
  rw [hT]
  rcases c with _ | c
  · decide
  rcases c with _ | c
  · decide
  · have h : ¬ c + 2 ≤ 1 := by omega
    simp [shiftedCoeff, show ¬ Nat.succ (Nat.succ c) ≤ 1 by omega]

end OMA.P_mo_482721

open OMA.P_mo_482721

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_482721.main) := by
  intro h
  obtain ⟨Γ, hs, hw, he⟩ := h 3 [2,1,0] (by decide) (by decide)
  have ha := nonmixed Γ hs hw A (by decide) (by decide)
  have hb := nonmixed Γ hs hw B (by decide) (by decide)
  have hc := nonmixed Γ hs hw C (by decide) (by decide)
  have hh := nonmixed Γ hs hw H (by decide) (by decide)
  have hj := nonmixed Γ hs hw J (by decide) (by decide)
  have h₁ := he [0,2,1] [1,1,1] 1 (by decide)
  have h₂ := he [1,0,2] [1,1,1] 1 (by decide)
  rw [sel₁] at h₁
  rw [sel₂] at h₂
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton] at h₁ h₂
  rw [ha, hb, hc, hj, mixed_coeff D (by decide)] at h₁
  rw [ha, hb, hc, hh, mixed_coeff E (by decide)] at h₂
  have hA : shiftedCoeff (weight A) [1,1,1] 1 0 = 0 := by decide
  have hB : shiftedCoeff (weight B) [1,1,1] 1 0 = 0 := by decide
  have hC : shiftedCoeff (weight C) [1,1,1] 1 0 = 0 := by decide
  have hJ : shiftedCoeff (weight J) [1,1,1] 1 0 = -1 := by decide
  have hH : shiftedCoeff (weight H) [1,1,1] 1 0 = -1 := by decide
  rw [hA,hB,hC,hJ] at h₁
  rw [hA,hB,hC,hH] at h₂
  have hd : charge (Γ D) = 1 := by
    by_contra hn
    simp [hn] at h₁
  have hex : charge (Γ E) = 1 := by
    by_contra hn
    simp [hn] at h₂
  have hd' : Γ D = E := unique_charge (Γ D) (by rw [hs]; decide)
    (by rw [hw D (by decide)]; decide) hd
  have he' : Γ E = E := unique_charge (Γ E) (by rw [hs]; decide)
    (by rw [hw E (by decide)]; decide) hex
  exact (by decide : D ≠ E) (Γ.injective (hd'.trans he'.symm))
