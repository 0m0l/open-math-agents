import OMAStatements.S_mo_491694
import Mathlib.Tactic

open OMA.S_mo_491694

namespace BrauerProof

private lemma reflQ (x : QFrac) : qModZEq x x :=
  ⟨0, by ring⟩

private lemma symmQ {x y : QFrac} (h : qModZEq x y) : qModZEq y x := by
  obtain ⟨k, hk⟩ := h
  exact ⟨-k, by linear_combination -hk⟩

private lemma transQ {x y z : QFrac} (h : qModZEq x y) (g : qModZEq y z) :
    qModZEq x z := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨m, hm⟩ := g
  refine ⟨k + m, ?_⟩
  apply mul_right_cancel₀ (Int.ofNat_ne_zero.mpr y.den_pos.ne')
  linear_combination (z.den : Int) * hk + (x.den : Int) * hm

private lemma scaleQ (r : Nat) {x y : QFrac} (h : qModZEq x y) :
    qModZEq (qSmul r x) (qSmul r y) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨(r : Int) * k, ?_⟩
  simp only [qSmul]
  linear_combination (r : Int) * hk

private lemma scaleZero (r : Nat) : qModZEq (qSmul r qZero) qZero :=
  ⟨0, by simp [qSmul, qZero]⟩

private lemma orderPos (x : QFrac) : 0 < qOrder x :=
  Nat.div_pos (Nat.gcd_le_right _ x.den_pos) (Nat.gcd_pos_of_pos_right _ x.den_pos)

private lemma orderDvd (x : QFrac) (r : Nat) :
    qModZEq (qSmul r x) qZero ↔ qOrder x ∣ r := by
  have hd : qModZEq (qSmul r x) qZero ↔ (x.den : Int) ∣ (r : Int) * x.num := by
    simp only [qModZEq, qSmul, qZero, Nat.cast_one, mul_one, zero_mul, sub_zero]
    constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, hk.trans (mul_comm _ _)⟩
  rw [hd, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_natCast]
  set g := Nat.gcd x.num.natAbs x.den
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ x.den_pos
  have hc : Nat.Coprime (x.num.natAbs / g) (x.den / g) :=
    Nat.coprime_div_gcd_div_gcd hg
  have hden : x.den = x.den / g * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  have hnum : x.num.natAbs = x.num.natAbs / g * g :=
    (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  change x.den ∣ r * x.num.natAbs ↔ x.den / g ∣ r
  conv_lhs => rw [hden, hnum, ← mul_assoc]
  rw [Nat.mul_dvd_mul_iff_right hg]
  exact ⟨fun h => hc.symm.dvd_of_dvd_mul_right h, fun h => dvd_mul_of_dvd_left h _⟩

private lemma orderEq {x y : QFrac} (h : qModZEq x y) : qOrder x = qOrder y := by
  have aux : ∀ a b : QFrac, qModZEq a b → qOrder a ∣ qOrder b := by
    intro a b hab
    exact (orderDvd a _).mp (transQ (scaleQ _ hab) ((orderDvd b _).mpr (dvd_refl _)))
  exact Nat.dvd_antisymm (aux x y h) (aux y x (symmQ h))

private lemma lcmDvd (l : List Nat) (f : Nat → Nat) (r : Nat) :
    listLcm l f ∣ r ↔ ∀ v ∈ l, f v ∣ r := by
  induction l with
  | nil => simp [listLcm]
  | cons v vs ih =>
    simp only [listLcm, Nat.lcm_dvd_iff, List.mem_cons, forall_eq_or_imp, ih]

private lemma hasse (α : GlobalBrauerClass) (r : Nat) :
    SBIsotropic r (globalIndex α) ↔ ∀ v, SBIsotropic r (localIndex α v) := by
  unfold SBIsotropic globalIndex
  rw [lcmDvd]
  refine ⟨fun h v => ?_, fun h v _ => h v⟩
  by_cases hv : v ∈ α.supp
  · exact h v hv
  · unfold localIndex
    rw [orderEq (α.unramified_outside v hv)]
    exact one_dvd r

private lemma obstruction (α : GlobalBrauerClass) (r : Nat)
    (h : ¬ globalIndex α ∣ r) : ∃ v ∈ α.supp, ¬ localIndex α v ∣ r := by
  by_contra! h'
  exact h ((lcmDvd _ _ _).mpr h')

private lemma partTwo : part2_hasse_principle_sb_r := by
  refine ⟨hasse, ?_, ?_⟩
  · intro α h
    obtain ⟨v, _, hv⟩ := obstruction α 2 (fun d => h.not_ge (Nat.le_of_dvd (by decide) d))
    refine ⟨v, hv, ?_⟩
    have hp : 0 < localIndex α v := orderPos _
    by_contra! ht
    apply hv
    interval_cases (localIndex α v) <;> decide
  · intro α h
    obtain ⟨v, _, hv⟩ := obstruction α 1 (fun d => h.not_ge (Nat.le_of_dvd (by decide) d))
    refine ⟨v, hv, ?_⟩
    have hp : 0 < localIndex α v := orderPos _
    by_contra! ht
    apply hv
    rw [show localIndex α v = 1 by omega]

private def invEx : Nat → QFrac
  | 0 => ⟨1, 2, by decide⟩
  | 1 => ⟨1, 2, by decide⟩
  | 2 => ⟨1, 3, by decide⟩
  | 3 => ⟨2, 3, by decide⟩
  | _ => qZero

private def exampleClass : GlobalBrauerClass where
  supp := [0, 1, 2, 3]
  supp_nodup := by decide
  inv := invEx
  unramified_outside := by
    intro v hv
    match v with
    | 0 | 1 | 2 | 3 => simp at hv
    | _ + 4 => exact reflQ qZero
  reciprocity := ⟨2, by decide⟩

private lemma partThree : part3_index6_all_local_lt_4 := by
  refine ⟨exampleClass, by decide, by unfold SBIsotropic; decide, ?_⟩
  intro v
  match v with
  | 0 | 1 | 2 | 3 => decide
  | _ + 4 => change qOrder qZero < 4; decide

private lemma dropLeft (r : Nat) (x y : QFrac) (h : qOrder x ∣ r) :
    qModZEq (qSmul r (qAdd x y)) (qSmul r y) := by
  obtain ⟨k, hk⟩ := (orderDvd x r).mpr h
  simp only [qSmul, qZero, Nat.cast_one, mul_one, zero_mul, sub_zero] at hk
  refine ⟨k, ?_⟩
  simp only [qSmul, qAdd, Nat.cast_mul]
  linear_combination (y.den : Int)^2 * hk

private lemma dropRight (r : Nat) (x y : QFrac) (h : qOrder y ∣ r) :
    qModZEq (qSmul r (qAdd x y)) (qSmul r x) := by
  have he : qAdd x y = qAdd y x := by simp [qAdd, add_comm, Nat.mul_comm]
  rw [he]
  exact dropLeft r y x h

private lemma sumDvd (l : List Nat) (f : Nat → QFrac) (r : Nat)
    (h : ∀ v ∈ l, qOrder (f v) ∣ r) : qOrder (sumQFrac l f) ∣ r := by
  induction l with
  | nil =>
    rw [sumQFrac]
    exact (orderDvd qZero r).mp (scaleZero r)
  | cons v vs ih =>
    apply (orderDvd _ _).mp
    rw [sumQFrac]
    apply transQ (dropLeft r _ _ (h v (by simp)))
    exact (orderDvd _ _).mpr (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

private lemma isolate (l : List Nat) (f : Nat → QFrac) (r u : Nat)
    (hl : l.Nodup) (hu : u ∈ l) (h : ∀ v ∈ l, v ≠ u → qOrder (f v) ∣ r) :
    qModZEq (qSmul r (sumQFrac l f)) (qSmul r (f u)) := by
  induction l with
  | nil => simp at hu
  | cons v vs ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hl
    rw [sumQFrac]
    by_cases he : v = u
    · subst v
      apply dropRight
      apply sumDvd
      intro w hw
      exact h w (List.mem_cons_of_mem _ hw) (fun e => hn (e ▸ hw))
    · apply transQ (dropLeft r _ _ (h v (by simp) he))
      exact ih hd ((List.mem_cons.mp hu).resolve_left (Ne.symm he))
        (fun w hw => h w (List.mem_cons_of_mem _ hw))

private lemma twoPlaces (α : GlobalBrauerClass) (r n : Nat)
    (h : ¬ globalIndex α ∣ r)
    (classify : ∀ v, ¬ localIndex α v ∣ r → localIndex α v = n) :
    ∃ u v, u ∈ α.supp ∧ v ∈ α.supp ∧ u ≠ v ∧
      localIndex α u = n ∧ localIndex α v = n := by
  obtain ⟨u, hu, hbad⟩ := obstruction α r h
  have second : ∃ v ∈ α.supp, v ≠ u ∧ ¬ localIndex α v ∣ r := by
    by_contra! hrest
    have hs := isolate α.supp α.inv r u α.supp_nodup hu hrest
    exact hbad ((orderDvd _ r).mp (transQ (symmQ hs)
      (transQ (scaleQ r α.reciprocity) (scaleZero r))))
  obtain ⟨v, hv, hne, hvbad⟩ := second
  exact ⟨u, v, hu, hv, hne.symm, classify u hbad, classify v hvbad⟩

private lemma partFour : part4_min_four_ramified_places := by
  intro α h6 hlt
  have small (v : Nat) :
      localIndex α v = 1 ∨ localIndex α v = 2 ∨ localIndex α v = 3 := by
    have hp : 0 < localIndex α v := orderPos _
    specialize hlt v
    omega
  have h2 := twoPlaces α 3 2 (by rw [h6]; decide) (by
    intro v h
    rcases small v with e | e | e
    · exact (h (e ▸ one_dvd 3)).elim
    · exact e
    · exact (h (by rw [e])).elim)
  have h3 := twoPlaces α 2 3 (by rw [h6]; decide) (by
    intro v h
    rcases small v with e | e | e
    · exact (h (e ▸ one_dvd 2)).elim
    · exact (h (by rw [e])).elim
    · exact e)
  refine ⟨h2, h3, ?_⟩
  obtain ⟨a, b, ha, hb, hab, ea, eb⟩ := h2
  obtain ⟨c, d, hc, hd, hcd, ec, ed⟩ := h3
  have hnd : [a, b, c, d].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]
    grind
  have sub : [a, b, c, d] ⊆ α.supp := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  exact (List.subperm_of_subset hnd sub).length_le

end BrauerProof

open BrauerProof

theorem OMA.solution : type_of% @OMA.S_mo_491694.main :=
  ⟨⟨orderPos, orderDvd, fun _ _ h => orderEq h⟩, partTwo, partThree, partFour⟩
