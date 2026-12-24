import OMAStatements.S_mo_338768
import Mathlib

namespace OMA.MO338768

open OMA.S_mo_338768

open OMA.S_mo_338768

abbrev V : Type := Fin 2 → ℝ

abbrev SO2 : Type := ↥(Matrix.specialOrthogonalGroup (Fin 2) ℝ)

instance act : MulAction SO2 V :=
  { smul := fun g x => g.1.mulVec x
    one_smul := fun x => by simp
    mul_smul := fun g₁ g₂ x => by
      change (g₁.1 * g₂.1).mulVec x = g₁.1.mulVec (g₂.1.mulVec x)
      rw [Matrix.mulVec_mulVec] }

def negOne : SO2 := ⟨-1, by
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨by simp, by simp [Matrix.det_fin_two]⟩⟩

theorem negOne_val : (negOne : SO2).1 = -1 := rfl

theorem negOne_ne : negOne ≠ 1 := by
  intro h
  have h1 : ((negOne : SO2).1 : Matrix (Fin 2) (Fin 2) ℝ) = ((1 : SO2).1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [h]
  have h2 : (-1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := h1
  have h3 := congrFun (congrFun h2 0) 0
  norm_num at h3

theorem negOne_mul : negOne * negOne = 1 := by
  apply Subtype.ext
  show (negOne : SO2).1 * (negOne : SO2).1 = 1
  rw [negOne_val]
  simp

theorem mem_G (g : SO2) (hg : g ∈ Subgroup.zpowers negOne) : g = 1 ∨ g = negOne := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    rw [← two_mul, zpow_mul, zpow_two, negOne_mul, one_zpow]
  · right
    rw [zpow_add_one, zpow_mul, zpow_two, negOne_mul, one_zpow, one_mul]

theorem card_G : Nat.card (Subgroup.zpowers negOne) = 2 := by
  rw [Nat.card_zpowers]
  exact orderOf_eq_prime (by rw [pow_two, negOne_mul]) negOne_ne

theorem eq_neg_zero (x : V) (h : x = -x) : x = 0 := by
  funext i
  have h1 := congrFun h i
  simp only [Pi.neg_apply, Pi.zero_apply] at h1 ⊢
  linarith

theorem relG (a b : V) :
    (MulAction.orbitRel (Subgroup.zpowers negOne) V).r a b ↔ (a = b ∨ a = -b) := by
  constructor
  · rintro ⟨g, hg⟩
    have hg' : (g : SO2).1.mulVec b = a := hg
    rcases mem_G g.1 g.2 with h | h
    · left
      rw [← hg', h]
      show (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec b = b
      exact Matrix.one_mulVec b
    · right
      rw [← hg', h, negOne_val, Matrix.neg_mulVec, Matrix.one_mulVec]
  · rintro (h | h)
    · refine ⟨1, ?_⟩
      rw [h]
      show (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec b = b
      exact Matrix.one_mulVec b
    · refine ⟨⟨negOne, Subgroup.mem_zpowers negOne⟩, ?_⟩
      rw [h]
      show (negOne : SO2).1.mulVec b = -b
      rw [negOne_val, Matrix.neg_mulVec, Matrix.one_mulVec]

theorem relH (a b : V) :
    (MulAction.orbitRel (⊥ : Subgroup SO2) V).r a b ↔ a = b := by
  constructor
  · rintro ⟨g, hg⟩
    have hg' : (g : SO2).1.mulVec b = a := hg
    have h1 : (g : SO2) = 1 := Subgroup.mem_bot.mp g.2
    rw [← hg', h1]
    show (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec b = b
    exact Matrix.one_mulVec b
  · intro h
    refine ⟨1, ?_⟩
    rw [h]
    show (1 : Matrix (Fin 2) (Fin 2) ℝ).mulVec b = b
    exact Matrix.one_mulVec b

theorem mkG_eq (a b : V) :
    (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers negOne) V) a = Quotient.mk _ b)
      ↔ (a = b ∨ a = -b) :=
  ⟨fun h => (relG a b).mp (Quotient.exact h), fun h => Quotient.sound ((relG a b).mpr h)⟩

theorem mkH_eq (a b : V) :
    (Quotient.mk (MulAction.orbitRel (⊥ : Subgroup SO2) V) a = Quotient.mk _ b) ↔ a = b :=
  ⟨fun h => (relH a b).mp (Quotient.exact h), fun h => Quotient.sound ((relH a b).mpr h)⟩

theorem main' : 
    ∃ (G H : Subgroup (Matrix.specialOrthogonalGroup (Fin 2) ℝ)) (hHG : H < G),
      Finite G ∧
      Nat.card G = 2 ∧
      (∀ g : G, (g : Matrix.specialOrthogonalGroup (Fin 2) ℝ).1.mulVec 0 = 0) ∧
      (∀ g : G, ∀ x : Fin 2 → ℝ, x ≠ 0 →
        (g : Matrix.specialOrthogonalGroup (Fin 2) ℝ).1.mulVec x = x → g = 1) ∧
      letI : MulAction (Matrix.specialOrthogonalGroup (Fin 2) ℝ) (Fin 2 → ℝ) :=
        { smul := fun g x => g.1.mulVec x
          one_smul := fun x => by simp
          mul_smul := fun g₁ g₂ x => by
            change (g₁.1 * g₂.1).mulVec x = g₁.1.mulVec (g₂.1.mulVec x)
            rw [Matrix.mulVec_mulVec] }
      let q : MulAction.orbitRel.Quotient H (Fin 2 → ℝ) →
          MulAction.orbitRel.Quotient G (Fin 2 → ℝ) :=
        Quotient.lift (fun x => Quotient.mk (MulAction.orbitRel G (Fin 2 → ℝ)) x)
          (fun _ _ hxy => Quotient.sound (by
            obtain ⟨h, hh⟩ := hxy
            exact ⟨⟨h.1, hHG.le h.2⟩, hh⟩))
      Continuous q ∧
      Function.Surjective q ∧
      let U_H : Set (MulAction.orbitRel.Quotient H (Fin 2 → ℝ)) :=
        {p | p ≠ Quotient.mk (MulAction.orbitRel H (Fin 2 → ℝ)) 0}
      let U_G : Set (MulAction.orbitRel.Quotient G (Fin 2 → ℝ)) :=
        {p | p ≠ Quotient.mk (MulAction.orbitRel G (Fin 2 → ℝ)) 0}
      Set.MapsTo q U_H U_G ∧
      ¬ Set.InjOn q U_H ∧
      ∀ y ∈ U_G, (q ⁻¹' {y} ∩ U_H).ncard = 2
    := by
  refine ⟨Subgroup.zpowers negOne, ⊥,
    bot_lt_iff_ne_bot.mpr (Subgroup.zpowers_ne_bot.mpr negOne_ne),
    Nat.finite_of_card_ne_zero (by rw [card_G]; norm_num), card_G,
    fun g => Matrix.mulVec_zero _, ?_, ?_⟩
  · intro g x hx h
    rcases mem_G g.1 g.2 with h1 | h1
    · exact Subtype.ext h1
    · exfalso
      rw [h1, negOne_val, Matrix.neg_mulVec, Matrix.one_mulVec] at h
      exact hx (eq_neg_zero x h.symm)
  · intro q
    refine ⟨Continuous.quotient_lift continuous_quot_mk _, ?_, ?_⟩
    · intro y
      induction y using Quotient.inductionOn with
      | h x => exact ⟨Quotient.mk _ x, rfl⟩
    · intro U_H U_G
      refine ⟨?_, ?_, ?_⟩
      · intro pp hp
        induction pp using Quotient.inductionOn with
        | h x =>
          intro hq
          apply hp
          have hq' : Quotient.mk (MulAction.orbitRel (Subgroup.zpowers negOne) V) x
              = Quotient.mk _ 0 := hq
          rcases (mkG_eq x 0).mp hq' with h | h
          · rw [h]
          · rw [h, neg_zero]
      · intro hinj
        have he : (fun _ => 1 : V) ≠ 0 := by
          intro h
          have h1 := congrFun h 0
          norm_num at h1
        have h1 : Quotient.mk (MulAction.orbitRel (⊥ : Subgroup SO2) V) (fun _ => 1 : V) ∈ U_H :=
          fun h => he ((mkH_eq _ 0).mp h)
        have h2 : Quotient.mk (MulAction.orbitRel (⊥ : Subgroup SO2) V) (-(fun _ => 1 : V)) ∈ U_H :=
          fun h => he (neg_eq_zero.mp ((mkH_eq _ 0).mp h))
        have h3 : Quotient.mk (MulAction.orbitRel (Subgroup.zpowers negOne) V) (fun _ => 1 : V)
            = Quotient.mk _ (-(fun _ => 1 : V)) :=
          (mkG_eq _ _).mpr (Or.inr (neg_neg _).symm)
        have h4 := hinj h1 h2 h3
        exact he (eq_neg_zero _ ((mkH_eq _ _).mp h4))
      · intro y hy
        induction y using Quotient.inductionOn with
        | h x =>
          have hx0 : x ≠ 0 := by
            intro h
            apply hy
            rw [h]
          have hset : q ⁻¹' {Quotient.mk _ x} ∩ U_H
              = {Quotient.mk (MulAction.orbitRel (⊥ : Subgroup SO2) V) x,
                Quotient.mk (MulAction.orbitRel (⊥ : Subgroup SO2) V) (-x)} := by
            ext pp
            induction pp using Quotient.inductionOn with
            | h z =>
              rw [Set.mem_insert_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨hz1, -⟩
                have hz1' : Quotient.mk (MulAction.orbitRel (Subgroup.zpowers negOne) V) z
                    = Quotient.mk _ x := hz1
                rcases (mkG_eq z x).mp hz1' with h | h
                · left
                  rw [h]
                · right
                  rw [h]
              · rintro (h | h)
                · have hz : z = x := (mkH_eq z x).mp h
                  refine ⟨?_, ?_⟩
                  · show q (Quotient.mk _ z) = Quotient.mk _ x
                    rw [hz]
                    rfl
                  · intro h0
                    exact hx0 (hz ▸ (mkH_eq z 0).mp h0)
                · have hz : z = -x := (mkH_eq z (-x)).mp h
                  refine ⟨?_, ?_⟩
                  · exact (mkG_eq z x).mpr (Or.inr hz)
                  · intro h0
                    have hz0 : z = 0 := (mkH_eq z 0).mp h0
                    rw [hz0] at hz
                    exact hx0 (neg_eq_zero.mp hz.symm)
          rw [hset]
          exact Set.ncard_pair (fun h => hx0 (eq_neg_zero x ((mkH_eq x (-x)).mp h)))

end OMA.MO338768

theorem OMA.solution : type_of% @OMA.S_mo_338768.main := by
  exact OMA.MO338768.main'
