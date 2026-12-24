import OMAStatements.S_mo_354243
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open OMA.S_mo_354243

namespace OMA.P_mo_354243

theorem coeff {d : Nat} (p q r : HomogPoly d) (k : Fin (d + 4)) :
    cubicPartialMap p q r k =
      (if h : k.val < d + 1 then p ⟨k.val, h⟩ else 0) +
      (if h : 2 ≤ k.val ∧ k.val < d + 3 then q ⟨k.val - 2, by omega⟩ else 0) +
      (if h : 3 ≤ k.val then r ⟨k.val - 3, by omega⟩ else 0) := by
  unfold cubicPartialMap HomogPoly.add HomogPoly.mulX0 HomogPoly.mulX1
  dsimp only
  repeat' (split <;> try omega)
  all_goals simp [Nat.sub_sub]

theorem low (p q r : HomogPoly 1) :
    cubicPartialMap p q r = HomogPoly.zero 4 ↔
    ∃ u : HomogPoly 0,
      (p = HomogPoly.zero 1 ∧ q = HomogPoly.mulX1 u ∧
        r = HomogPoly.neg (HomogPoly.mulX0 u)) ∧
      ∀ u' : HomogPoly 0,
        (p = HomogPoly.zero 1 ∧ q = HomogPoly.mulX1 u' ∧
          r = HomogPoly.neg (HomogPoly.mulX0 u')) → u' = u := by
  constructor
  · intro H
    have atK (k : Fin 5) := congrFun H k
    have h0 := atK 0
    have h1 := atK 1
    have h2 := atK 2
    have h3 := atK ⟨3, by decide⟩
    have h4 := atK ⟨4, by decide⟩
    norm_num [coeff, HomogPoly.zero] at h0 h1 h2 h3 h4
    refine ⟨fun _ => q 1, ⟨?_, ?_, ?_⟩, ?_⟩
    · funext i
      fin_cases i <;> assumption
    · funext i
      fin_cases i <;> norm_num [HomogPoly.mulX1, h2]
    · funext i
      fin_cases i <;> norm_num [HomogPoly.neg, HomogPoly.mulX0, h4] <;> omega
    · intro u' Hu
      funext i
      fin_cases i
      exact (congrFun Hu.2.1 1).symm
  · rintro ⟨u, ⟨rfl, rfl, rfl⟩, _⟩
    funext i
    fin_cases i <;> norm_num [coeff, HomogPoly.zero, HomogPoly.mulX1, HomogPoly.mulX0, HomogPoly.neg]

theorem high (m : Nat) (p q r : HomogPoly (m + 2)) :
    cubicPartialMap p q r = HomogPoly.zero (m + 5) ↔
    ∃ uv : HomogPoly (m + 1) × HomogPoly m,
      (p = HomogPoly.mulX1 (HomogPoly.mulX1 uv.2) ∧
        q = HomogPoly.sub (HomogPoly.mulX1 uv.1)
          (HomogPoly.mulX0 (HomogPoly.mulX0 uv.2)) ∧
        r = HomogPoly.neg (HomogPoly.mulX0 uv.1)) ∧
      ∀ uv' : HomogPoly (m + 1) × HomogPoly m,
        (p = HomogPoly.mulX1 (HomogPoly.mulX1 uv'.2) ∧
          q = HomogPoly.sub (HomogPoly.mulX1 uv'.1)
            (HomogPoly.mulX0 (HomogPoly.mulX0 uv'.2)) ∧
          r = HomogPoly.neg (HomogPoly.mulX0 uv'.1)) → uv' = uv := by
  let u : HomogPoly (m + 1) := fun i => -r ⟨i.val, by omega⟩
  let v : HomogPoly m := fun i => p ⟨i.val + 2, by omega⟩
  constructor
  · intro H
    have atK (k : Fin (m + 6)) := congrFun H k
    simp only [coeff, HomogPoly.zero] at atK
    refine ⟨(u, v), ⟨?_, ?_, ?_⟩, ?_⟩
    · funext i
      simp only [HomogPoly.mulX1, v]
      by_cases hi : 2 ≤ i.val
      · rw [dif_pos (by omega), dif_pos (by omega)]
        exact congrArg p (Fin.ext (by dsimp; omega))
      · have h := atK ⟨i.val, by omega⟩
        dsimp only at h
        rw [dif_pos (by omega), dif_neg (by omega), dif_neg (by omega)] at h
        have hp : p i = 0 := by simpa using h
        rw [hp]
        repeat' (split <;> try omega)
    · funext i
      have h := atK ⟨i.val + 2, by omega⟩
      dsimp only at h
      rw [dif_pos (show 2 ≤ i.val + 2 ∧ i.val + 2 < m + 2 + 3 by omega)] at h
      simp only [Nat.add_sub_cancel] at h
      simp only [HomogPoly.sub, HomogPoly.mulX0, HomogPoly.mulX1, u, v]
      have he : i.val + 2 - 3 = i.val - 1 := by omega
      simp only [he, Fin.eta] at h
      repeat' (first | split at h | split | omega)
    · funext i
      simp only [HomogPoly.neg, HomogPoly.mulX0, u]
      split
      · simp
      · have h := atK ⟨i.val + 3, by omega⟩
        dsimp only at h
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)] at h
        simp_all
    · intro uv' H'
      apply Prod.ext
      · funext i
        have h := congrFun H'.2.2 ⟨i.val, by omega⟩
        simpa [HomogPoly.neg, HomogPoly.mulX0, u, show i.val < m + 1 + 1 by omega]
          using (congrArg Neg.neg h).symm
      · funext i
        have h := congrFun H'.1 ⟨i.val + 2, by omega⟩
        simpa [HomogPoly.mulX1, v, Nat.sub_sub, show 0 < i.val + 2 by omega,
          show 0 < i.val + 2 - 1 by omega] using h.symm
  · rintro ⟨⟨a, b⟩, ⟨rfl, rfl, rfl⟩, _⟩
    funext k
    simp only [coeff, HomogPoly.zero, HomogPoly.mulX0, HomogPoly.mulX1,
      HomogPoly.sub, HomogPoly.neg, Nat.sub_sub]
    repeat' (split <;> try omega)
    all_goals
      try simp only [Nat.sub_sub, Nat.reduceAdd]
      omega

end OMA.P_mo_354243

open OMA.P_mo_354243

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_354243.main := by
  refine ⟨?_, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, ⟨rfl, rfl⟩, ?_,
    rfl, rfl, rfl, rfl, ?_, ?_, ⟨⟨80, -2, 82, 81, rfl, rfl, rfl, rfl⟩, rfl⟩, ?_, low, high⟩
  · intro x y z
    cases x
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [Gr25Chow.add, Gr25Chow.zero, Gr25Chow.neg, Gr25Chow.mul, Gr25Chow.mulC1,
        Gr25Chow.mulC2, Gr25Chow.smul, Gr25Chow.sub, Gr25Chow.one, Gr25Chow.mk.injEq] <;>
      (repeat' apply And.intro) <;> first | trivial | ring
  · intro a b
    ring
  · intro x y z
    cases x
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [IncidenceChow.add, IncidenceChow.zero, IncidenceChow.neg, IncidenceChow.mul,
        IncidenceChow.mulH, IncidenceChow.mulXi, IncidenceChow.smul, IncidenceChow.one,
        IncidenceChow.mk.injEq] <;>
      (repeat' apply And.intro) <;> first | trivial | ring
  · intro a b
    constructor <;>
      simp only [pullbackC0, IncidenceChow.add, IncidenceChow.mul, IncidenceChow.mulH,
        IncidenceChow.mulXi, IncidenceChow.smul, LineChow.add, LineChow.mul, LineChow.mk.injEq] <;>
      (repeat' apply And.intro) <;> first | trivial | ring
  · intro d
    obtain ⟨a, b, c, e, ha, hb, hc, he⟩ := d
    change 4 * a = 320 at ha
    change a = 80 ∧ b = -2 ∧ c = 82 ∧ e = 81 ∧ e = 81
    omega
  · intro d e
    have hd := d.incidentCount_eq
    have he := e.incidentCount_eq
    have ha := d.scrollClass_eq
    have hb := e.scrollClass_eq
    have hc := d.adjunction_eq
    have hf := e.adjunction_eq
    have hg := d.scrollRestrict_eq
    have hh := e.scrollRestrict_eq
    omega
  · intro x y hx _ hy
    constructor
    · exact (mul_eq_zero.mp hx).elim (fun h => (mul_eq_zero.mp h).elim id id) id
    · exact (mul_eq_zero.mp hy).elim (fun h => (mul_eq_zero.mp h).elim id id) id
