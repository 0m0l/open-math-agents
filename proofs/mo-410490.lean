import OMAStatements.S_mo_410490

namespace OMA.P410490
open Polynomial

/-- The image of `X` in `RatFunc F`. -/
noncomputable abbrev XX (F : Type) [Field F] : RatFunc F := algebraMap F[X] (RatFunc F) X

/-- Exponential coefficients of the Drinfeld module `T + tau^2`. -/
noncomputable def cc (F : Type) [Field F] (q : ℕ) : ℕ → RatFunc F
  | 0 => 1
  | 1 => 0
  | (n + 2) => cc F q n ^ (q ^ 2) / (XX F ^ (q ^ (n + 2)) - XX F)

lemma cc_odd (F : Type) [Field F] (q : ℕ) (hq : 0 < q) (k : ℕ) : cc F q (2 * k + 1) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show cc F q (2 * k + 1 + 2) = 0
    rw [cc, ih, zero_pow (by positivity), zero_div]

lemma denom_ne (F : Type) [Field F] (q : ℕ) (hq : 2 ≤ q) (n : ℕ) :
    XX F ^ (q ^ (n + 2)) - XX F ≠ 0 := by
  intro h
  have h1 : (X : F[X]) ^ (q ^ (n + 2)) = X := by
    apply IsFractionRing.injective F[X] (RatFunc F)
    rw [map_pow]
    exact sub_eq_zero.mp h
  have h2 := congrArg natDegree h1
  rw [natDegree_X_pow, natDegree_X] at h2
  have : 2 ≤ q ^ (n + 2) :=
    le_trans hq (Nat.le_self_pow (by omega) q)
  omega

end OMA.P410490

open OMA.S_mo_410490 OMA.P410490 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_410490.main := by
  intro F _ _
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  set q := Fintype.card F with hqdef
  let g : ℕ → F[X] := fun i => if i = 2 then 1 else 0
  refine ⟨2, g, cc F q, ⟨by norm_num, by simp [g], by simp [g], fun i hi => ?_⟩, ⟨rfl, ?_⟩, ?_⟩
  · simp only [g]; rw [if_neg (by omega)]
  · intro n
    rcases n with _ | _ | m
    · simp
      ring
    · have : (Finset.range (0 + 1 + 1)).erase 0 = {1} := by decide
      rw [this, Finset.sum_singleton]
      simp [g, cc]
    · have hsum : ∑ i ∈ (Finset.range (m + 2 + 1)).erase 0,
          (algebraMap F[X] (RatFunc F) (g i)) * cc F q (m + 2 - i) ^ (q ^ i) =
          cc F q m ^ (q ^ 2) := by
        rw [Finset.sum_eq_single 2]
        · simp [g]
        · intro b _ hb
          simp [g, hb]
        · intro h
          exact absurd (Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_range.mpr (by omega)⟩) h
      rw [hsum]
      have hd := denom_ne F q hq m
      show cc F q m ^ (q ^ 2) / (XX F ^ (q ^ (m + 2)) - XX F) * XX F ^ (q ^ (m + 2)) =
        XX F * (cc F q m ^ (q ^ 2) / (XX F ^ (q ^ (m + 2)) - XX F)) + cc F q m ^ (q ^ 2)
      field_simp
      ring
  · have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by simp at h; omega
    exact Set.infinite_of_injective_forall_mem hinj (fun k => cc_odd F q (by omega) k)
