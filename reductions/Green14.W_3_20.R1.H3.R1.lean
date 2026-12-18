-- Credit: @MBimrose
-- This file is part of the formalization of the known result by Michal Kouril,
-- “Leveraging FPGA clusters for SAT computations” (ParCo 2015,
-- DOI 10.3233/978-1-61499-621-7-525).
-- The j = 10 forced-colour observations are credited to the earlier root/H3 brief notes.
import OMAReductions.R_Green14_W_3_20_R1

-- Reduction Green14.W_3_20.R1.H3.R1 of step Green14.W_3_20.R1.H3
-- Builds on reductions/Green14.W_3_20.R1.lean.
--
-- The target H3 of R1 treats central-gap radii j = 6, 7, 8, 9, 10 uniformly.
-- Here we isolate the radius j = 10 case and discharge its three immediate
-- witness branches outright:
--   * r(204) = false gives the blue 20-term progression 185, ..., 204;
--   * r(204) = true and r(164) = true gives the red 3-term progression 164, 184, 204;
--   * r(204) = true and r(224) = true gives the red 3-term progression 184, 204, 224.
-- The remaining branch r(204)=true, r(164)=false, r(224)=false is packaged as H2,
-- and the radii 6 <= j <= 9 are packaged as H1.  Both are strictly narrower
-- than H3 and neither is vacuous.

namespace OMA.R_Green14_W_3_20_R1_H3_R1

private lemma idx_val (i : ℕ) (hi : i < 389) : (Fin.ofNat 389 i).val = i :=
  Nat.mod_eq_of_lt hi

private lemma blue20_of_204_false (r : Fin 389 → Bool)
    (hi : ∀ i : Fin 389, 184 < i.val → i.val < 204 → r i = false)
    (h204 : r (Fin.ofNat 389 204) = false) :
    ∃ (b : Bool) (a d : Fin 389), 0 < d.val ∧
      a.val + (if b then 2 else 19) * d.val < 389 ∧
      ∀ t : Fin 20, t.val ≤ (if b then 2 else 19) →
        r (Fin.ofNat 389 (a.val + t.val * d.val)) = b := by
  refine ⟨false, ⟨185, by omega⟩, ⟨1, by omega⟩, by decide, by decide, ?_⟩
  intro t ht
  change t.val ≤ 19 at ht
  by_cases h18 : t.val ≤ 18
  · have heq : 185 + t.val * 1 = 185 + t.val := by omega
    rw [heq]
    refine hi (Fin.ofNat 389 (185 + t.val)) ?_ ?_
    · rw [idx_val _ (by omega)]
      omega
    · rw [idx_val _ (by omega)]
      omega
  · have ht19 : t.val = 19 := by
      have := t.isLt
      omega
    rw [show 185 + t.val * 1 = 204 by omega]
    exact h204

private lemma red3_of_164 (r : Fin 389 → Bool)
    (h184 : r (Fin.ofNat 389 184) = true)
    (h204 : r (Fin.ofNat 389 204) = true)
    (h164 : r (Fin.ofNat 389 164) = true) :
    ∃ (b : Bool) (a d : Fin 389), 0 < d.val ∧
      a.val + (if b then 2 else 19) * d.val < 389 ∧
      ∀ t : Fin 20, t.val ≤ (if b then 2 else 19) →
        r (Fin.ofNat 389 (a.val + t.val * d.val)) = b := by
  refine ⟨true, ⟨164, by omega⟩, ⟨20, by omega⟩, by decide, by decide, ?_⟩
  intro t ht
  change t.val ≤ 2 at ht
  have hcases : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
  rcases hcases with h | h | h
  · rw [show 164 + t.val * 20 = 164 by omega]
    exact h164
  · rw [show 164 + t.val * 20 = 184 by omega]
    exact h184
  · rw [show 164 + t.val * 20 = 204 by omega]
    exact h204

private lemma red3_of_224 (r : Fin 389 → Bool)
    (h184 : r (Fin.ofNat 389 184) = true)
    (h204 : r (Fin.ofNat 389 204) = true)
    (h224 : r (Fin.ofNat 389 224) = true) :
    ∃ (b : Bool) (a d : Fin 389), 0 < d.val ∧
      a.val + (if b then 2 else 19) * d.val < 389 ∧
      ∀ t : Fin 20, t.val ≤ (if b then 2 else 19) →
        r (Fin.ofNat 389 (a.val + t.val * d.val)) = b := by
  refine ⟨true, ⟨184, by omega⟩, ⟨20, by omega⟩, by decide, by decide, ?_⟩
  intro t ht
  change t.val ≤ 2 at ht
  have hcases : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
  rcases hcases with h | h | h
  · rw [show 184 + t.val * 20 = 184 by omega]
    exact h184
  · rw [show 184 + t.val * 20 = 204 by omega]
    exact h204
  · rw [show 184 + t.val * 20 = 224 by omega]
    exact h224

def H1 : Prop :=
  ∀ r : Fin 389 → Bool, ∀ j : Fin 11, 6 ≤ j.val → j.val ≤ 9 →
    r (Fin.ofNat 389 (194 - j.val)) = true →
    (∀ i : Fin 389, 194 - j.val < i.val → i.val < 194 + j.val → r i = false) →
    ∃ (b : Bool) (a d : Fin 389), 0 < d.val ∧ a.val + (if b then 2 else 19) * d.val < 389 ∧
      ∀ t : Fin 20, t.val ≤ (if b then 2 else 19) → r (Fin.ofNat 389 (a.val + t.val * d.val)) = b

def H2 : Prop := ∀ r : Fin 389 → Bool,
  r (Fin.ofNat 389 184) = true →
  (∀ i : Fin 389, 184 < i.val → i.val < 204 → r i = false) →
  r (Fin.ofNat 389 204) = true →
  r (Fin.ofNat 389 164) = false →
  r (Fin.ofNat 389 224) = false →
  ∃ (b : Bool) (a d : Fin 389), 0 < d.val ∧ a.val + (if b then 2 else 19) * d.val < 389 ∧
    ∀ t : Fin 20, t.val ≤ (if b then 2 else 19) → r (Fin.ofNat 389 (a.val + t.val * d.val)) = b

theorem main : H1 → H2 → OMA.R_Green14_W_3_20_R1.H3 := by
  intro h1 h2 r j hj6 hj10 hr hi
  have hj : j.val ≤ 9 ∨ j.val = 10 := by omega
  rcases hj with hj9 | hj10eq
  · exact h1 r j hj6 hj9 hr hi
  · rw [hj10eq] at hr hi
    by_cases h204 : r (Fin.ofNat 389 204) = true
    · by_cases h164 : r (Fin.ofNat 389 164) = true
      · exact red3_of_164 r hr h204 h164
      · have h164f : r (Fin.ofNat 389 164) = false := by
          cases h : r (Fin.ofNat 389 164) <;> simp_all
        by_cases h224 : r (Fin.ofNat 389 224) = true
        · exact red3_of_224 r hr h204 h224
        · have h224f : r (Fin.ofNat 389 224) = false := by
            cases h : r (Fin.ofNat 389 224) <;> simp_all
          exact h2 r hr hi h204 h164f h224f
    · have h204f : r (Fin.ofNat 389 204) = false := by
        cases h : r (Fin.ofNat 389 204) <;> simp_all
      exact blue20_of_204_false r hi h204f

end OMA.R_Green14_W_3_20_R1_H3_R1
