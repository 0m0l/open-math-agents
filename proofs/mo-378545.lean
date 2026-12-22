import OMAStatements.S_mo_378545
import Mathlib

namespace OMA.S_mo_378545

lemma card_mono {w e : ℕ} (H : Graph w e) (s : Finset (Fin e)) (k : ℕ) :
    (Finset.univ.filter (fun c : Fin w → Fin k => ∀ i ∈ s, c (H.left i) = c (H.right i))).card =
      k ^ components H s := by
  classical
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  let eqv : {c : Fin w → Fin k // ∀ i ∈ s, c (H.left i) = c (H.right i)} ≃
      (Quot (joined H s) → Fin k) :=
    { toFun := fun c => Quot.lift c.1 (by rintro a b ⟨i, hi, rfl, rfl⟩; exact c.2 i hi)
      invFun := fun f => ⟨f ∘ Quot.mk _, fun i hi => congrArg f (Quot.sound ⟨i, hi, rfl, rfl⟩)⟩
      left_inv := fun c => rfl
      right_inv := fun f => by funext q; induction q using Quot.ind; rfl }
  rw [Nat.card_congr eqv, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin]
  rfl

lemma whitney {w e : ℕ} (H : Graph w e) (k : ℕ) : (properCount H k : ℤ) =
    ∑ s : Finset (Fin e), (-1 : ℤ)^s.card * (k : ℤ)^(components H s) := by
  classical
  unfold properCount
  have hpt : ∀ c : Fin w → Fin k,
      (if (∀ i, c (H.left i) ≠ c (H.right i)) then (1:ℤ) else 0) =
      ∑ s : Finset (Fin e), (-1 : ℤ)^s.card *
        (if ∀ i ∈ s, c (H.left i) = c (H.right i) then 1 else 0) := by
    intro c
    have h1 : (if (∀ i, c (H.left i) ≠ c (H.right i)) then (1:ℤ) else 0) =
        ∏ i, ((1:ℤ) - if c (H.left i) = c (H.right i) then 1 else 0) := by
      rw [show (∏ i, ((1:ℤ) - if c (H.left i) = c (H.right i) then 1 else 0)) =
          ∏ i, (if c (H.left i) ≠ c (H.right i) then (1:ℤ) else 0) from
          Finset.prod_congr rfl (fun i _ => by split_ifs <;> simp_all), Fintype.prod_boole]
      split_ifs <;> rfl
    rw [h1, Finset.prod_sub, Finset.powerset_univ]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.prod_const_one, mul_one, Finset.prod_boole]
    split_ifs <;> simp
  rw [Finset.natCast_card_filter, Finset.sum_congr rfl (fun c _ => hpt c), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [← Finset.mul_sum, Finset.sum_boole, card_mono H s k]
  push_cast
  ring

end OMA.S_mo_378545

open OMA.S_mo_378545 in
theorem OMA.solution : type_of% @OMA.S_mo_378545.main := by
  refine ⟨?_, fun w e H k => whitney H k, ?_⟩
  · intro v w u e G H J hH hJ k
    have hc : ∀ s, components H s = components J s := by
      have hr : ∀ s, rank H s = rank J s := fun s => by rw [hH.2 s, hJ.2 s]
      have hwu : (w : ℤ) = u := by
        have := hr Finset.univ
        simp only [rank, hH.1, hJ.1] at this
        push_cast at this
        linarith
      intro s
      have := hr s
      simp only [rank] at this
      have : (components H s : ℤ) = components J s := by linarith
      exact_mod_cast this
    have := whitney H k
    have h2 : (properCount H k : ℤ) = properCount J k := by
      rw [this, whitney J k]
      simp only [hc]
    exact_mod_cast h2
  · refine ⟨![1, 2, 4, 5, 6, 7, 3, 0], ![2, 6, 4, 5, 1, 7, 3, 0],
      ![0, 1, 0, 2, 2, 0, 0, 2], ![0, 1, 1, 2, 2, 1, 0, 2], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold OMA.S_mo_378545.torusMap; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
    · unfold OMA.S_mo_378545.torusMap; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
    all_goals decide +kernel
