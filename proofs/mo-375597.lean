import OMAStatements.S_mo_375597
import Mathlib

namespace OMA.W261f

open OMA.S_mo_375597

inductive BF : Type
  | p0 | p1 | q0 | q1
  deriving DecidableEq

instance : Fintype BF := ⟨{BF.p0, BF.p1, BF.q0, BF.q1}, by intro x; cases x <;> decide⟩

def lo : BF → Bool
  | .p0 => true
  | .p1 => true
  | .q0 => false
  | .q1 => false

def ble (a b : BF) : Prop := a = b ∨ (lo a = true ∧ lo b = false)

instance : DecidableRel ble := fun a b => inferInstanceAs (Decidable (a = b ∨ _))

instance : PartialOrder BF where
  le := ble
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

instance : DecidableRel (fun a b : BF => a ≤ b) := fun a b => inferInstanceAs (Decidable (ble a b))

instance : DecidableRel (fun a b : BF => a < b) :=
  fun a b => decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm

instance : LocallyFiniteOrder BF := Fintype.toLocallyFiniteOrder

theorem mid : ∀ a x b : BF, a ≤ x → x ≤ b → x = a ∨ x = b := by decide

abbrev IA : Type := IncidenceAlgebra ℚ BF

def cw (l : ℚ) (a b : BF) : ℚ := if a = BF.p0 ∧ b = BF.q0 then l else 1

theorem cw_self (l : ℚ) (a : BF) : cw l a a = 1 := by
  unfold cw
  rw [if_neg]
  rintro ⟨rfl, h⟩
  exact absurd h (by decide)

theorem cw_ne (l : ℚ) (hl : l ≠ 0) (a b : BF) : cw l a b ≠ 0 := by
  unfold cw; split_ifs
  · exact hl
  · exact one_ne_zero

theorem cw_mul (l : ℚ) (a x b : BF) (h1 : a ≤ x) (h2 : x ≤ b) : cw l a x * cw l x b = cw l a b := by
  rcases mid a x b h1 h2 with rfl | rfl
  · rw [cw_self, one_mul]
  · rw [cw_self, mul_one]

def scl (l : ℚ) (f : IA) : IA :=
  ⟨fun a b => cw l a b * f a b, fun a b h => by
    rw [IncidenceAlgebra.apply_eq_zero_of_not_le h, mul_zero]⟩

theorem scl_apply (l : ℚ) (f : IA) (a b : BF) : scl l f a b = cw l a b * f a b := rfl

noncomputable def phiL (l : ℚ) (hl : l ≠ 0) : IA ≃ₗ[ℚ] IA where
  toFun := scl l
  invFun := scl l⁻¹
  map_add' f g := by
    ext a b _
    simp only [scl_apply, IncidenceAlgebra.add_apply]
    ring
  map_smul' r f := by
    ext a b _
    simp only [scl_apply, IncidenceAlgebra.constSMul_apply, RingHom.id_apply, smul_eq_mul]
    ring
  left_inv f := by
    ext a b _
    simp only [scl_apply]
    unfold cw
    split_ifs
    · field_simp
    · ring
  right_inv f := by
    ext a b _
    simp only [scl_apply]
    unfold cw
    split_ifs
    · field_simp
    · ring

noncomputable def phi (l : ℚ) (hl : l ≠ 0) : IA ≃ₐ[ℚ] IA :=
  AlgEquiv.ofLinearEquiv (phiL l hl)
    (by
      ext a b _
      change scl l 1 a b = _
      rw [scl_apply, IncidenceAlgebra.one_apply]
      split_ifs with h
      · subst h; rw [cw_self, one_mul]
      · rw [mul_zero])
    (by
      intro f g
      ext a b _
      change scl l (f * g) a b = (scl l f * scl l g) a b
      rw [scl_apply, IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      rw [Finset.mem_Icc] at hx
      rw [scl_apply, scl_apply, ← cw_mul l a x b hx.1 hx.2]
      ring)

theorem phi_apply (l : ℚ) (hl : l ≠ 0) (f : IA) (a b : BF) :
    phi l hl f a b = cw l a b * f a b := rfl

/-- elementary matrix -/
def EE (a b : BF) (h : a ≤ b) : IA :=
  ⟨fun x y => if x = a ∧ y = b then 1 else 0, fun x y hxy => by
    rw [if_neg]
    rintro ⟨rfl, rfl⟩
    exact hxy h⟩

theorem EE_apply (a b : BF) (h : a ≤ b) (x y : BF) :
    EE a b h x y = if x = a ∧ y = b then 1 else 0 := rfl

theorem rel (l m : ℚ) (hl : l ≠ 0) (hm : m ≠ 0) (u : IAˣ)
    (h : ∀ f : IA, phi l hl ((u : IA) * f * ((u⁻¹ : IAˣ) : IA)) = phi m hm f)
    (a b : BF) (hab : a ≤ b) :
    cw l a b * (u : IA) a a = cw m a b * (u : IA) b b := by
  obtain ⟨w, hw⟩ : ∃ w : IA, w = (u : IA) * EE a b hab * ((u⁻¹ : IAˣ) : IA) := ⟨_, rfl⟩
  have h1 : w * (u : IA) = (u : IA) * EE a b hab := by
    rw [hw, mul_assoc, Units.inv_mul, mul_one]
  have h2 : ∀ x y, cw l x y * w x y = cw m x y * EE a b hab x y := by
    intro x y
    have := congrArg (fun F : IA => F x y) (h (EE a b hab))
    simp only [phi_apply] at this
    rw [hw]; exact this
  have h3 := congrArg (fun F : IA => F a b) h1
  simp only [IncidenceAlgebra.mul_apply] at h3
  rw [Finset.sum_eq_single_of_mem b (Finset.right_mem_Icc.mpr hab), Finset.sum_eq_single_of_mem a
    (Finset.left_mem_Icc.mpr hab)] at h3
  · have h4 := h2 a b
    rw [EE_apply, if_pos ⟨rfl, rfl⟩, mul_one] at h4
    rw [EE_apply, if_pos ⟨rfl, rfl⟩, mul_one] at h3
    rw [← h3, ← mul_assoc, h4]
  · intro x _ hx
    rw [EE_apply, if_neg (fun hh => hx hh.1), mul_zero]
  · intro x _ hx
    have h4 := h2 a x
    rw [EE_apply, if_neg (fun hh => hx hh.2), mul_zero] at h4
    rcases mul_eq_zero.mp h4 with h5 | h5
    · exact absurd h5 (cw_ne l hl a x)
    · rw [h5, zero_mul]

theorem unit_diag (u : IAˣ) (a : BF) : (u : IA) a a ≠ 0 := by
  intro h0
  have := congrArg (fun F : IA => F a a) (Units.mul_inv u)
  simp only [IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton,
    IncidenceAlgebra.one_apply, if_true] at this
  rw [h0, zero_mul] at this
  exact zero_ne_one this

theorem eq_of (l m : ℚ) (hl : l ≠ 0) (hm : m ≠ 0) (u : IAˣ)
    (h : ∀ f : IA, phi l hl ((u : IA) * f * ((u⁻¹ : IAˣ) : IA)) = phi m hm f) : l = m := by
  have r1 := rel l m hl hm u h BF.p0 BF.q0 (by decide)
  have r2 := rel l m hl hm u h BF.p0 BF.q1 (by decide)
  have r3 := rel l m hl hm u h BF.p1 BF.q0 (by decide)
  have r4 := rel l m hl hm u h BF.p1 BF.q1 (by decide)
  simp [cw] at r1 r2 r3 r4
  have hd := unit_diag u BF.q0
  rw [r2, ← r4, r3] at r1
  exact mul_right_cancel₀ hd r1

theorem conn : PosetConnected BF := by
  have h : ∀ a : BF, Relation.ReflTransGen (fun s t : BF => s ≤ t ∨ t ≤ s) BF.p0 a := by
    intro a
    cases a
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (b := BF.q0)
        (Or.inl (by decide))) (Or.inr (by decide))
    · exact Relation.ReflTransGen.single (Or.inl (by decide))
    · exact Relation.ReflTransGen.single (Or.inl (by decide))
  have h' : ∀ a : BF, Relation.ReflTransGen (fun s t : BF => s ≤ t ∨ t ≤ s) a BF.p0 := by
    intro a
    cases a
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (b := BF.q0)
        (Or.inl (by decide))) (Or.inr (by decide))
    · exact Relation.ReflTransGen.single (Or.inr (by decide))
    · exact Relation.ReflTransGen.single (Or.inr (by decide))
  intro a b
  exact (h' a).trans (h b)

theorem inf : Infinite (OuterAut ℚ BF) := by
  have hpos : ∀ n : ℕ, ((n : ℚ) + 1) ≠ 0 := fun n => by positivity
  apply Infinite.of_injective (fun n : ℕ => (QuotientGroup.mk (phi ((n : ℚ) + 1) (hpos n)) :
    OuterAut ℚ BF))
  intro n m hnm
  rw [QuotientGroup.eq] at hnm
  obtain ⟨g, hg⟩ := hnm
  have key : ∀ f : IA, phi ((n : ℚ) + 1) (hpos n)
      (((ConjAct.ofConjAct g : IAˣ) : IA) * f * (((ConjAct.ofConjAct g)⁻¹ : IAˣ) : IA)) =
      phi ((m : ℚ) + 1) (hpos m) f := by
    intro f
    have h1 := congrArg (fun F : IA ≃ₐ[ℚ] IA => phi ((n : ℚ) + 1) (hpos n) (F f)) hg
    have e1 : (MulSemiringAction.toAlgAut (ConjAct IAˣ) ℚ IA g) f =
        ((ConjAct.ofConjAct g : IAˣ) : IA) * f * (((ConjAct.ofConjAct g)⁻¹ : IAˣ) : IA) :=
      ConjAct.units_smul_def g f
    have e2 : ((phi ((n : ℚ) + 1) (hpos n))⁻¹ * phi ((m : ℚ) + 1) (hpos m)) f =
        (phi ((n : ℚ) + 1) (hpos n)).symm (phi ((m : ℚ) + 1) (hpos m) f) := rfl
    beta_reduce at h1
    rw [e2, AlgEquiv.apply_symm_apply] at h1
    rw [← e1]
    exact h1
  have := eq_of _ _ (hpos n) (hpos m) _ key
  exact_mod_cast add_right_cancel this

end OMA.W261f

theorem OMA.solution : type_of% @OMA.S_mo_375597.main :=
  ⟨OMA.W261f.BF, inferInstance, inferInstance, inferInstance, inferInstance, OMA.W261f.conn,
    ℚ, inferInstance, OMA.W261f.inf⟩
