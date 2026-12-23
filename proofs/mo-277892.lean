import OMAStatements.S_mo_277892
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs

namespace OMA_mo_277892

open OMA.S_mo_277892

private lemma part1 (S : HyperplaneCohomSeq) (m : ℤ)
    (hX : IsCMRegular S.HX S.addX m) : IsCMRegular S.HXH S.addXH m := by
  intro i hi y
  have hcast : m - ((i + 1 : ℕ) : ℤ) = m - (i : ℤ) - 1 := by omega
  have hconn0 : S.conn i (m - i) y = (S.addX (i + 1) (m - i - 1)).zero := by
    have hreg := hX (i + 1) (by omega)
    rw [hcast] at hreg
    exact hreg (S.conn i (m - i) y)
  obtain ⟨x, hx⟩ := (S.exact_XH i (m - i) y).mp hconn0
  have hx0 : x = (S.addX i (m - i)).zero := hX i hi x
  rw [← hx, hx0]
  let _ := S.addX i (m - i)
  let _ := S.addXH i (m - i)
  exact (S.res i (m - i)).map_zero

private lemma part2 (S : HyperplaneCohomSeq) (m : ℤ) :
    IsCMRegular S.HXH S.addXH (m - 1) ↔
      (∀ i : ℕ, 1 ≤ i →
        Function.Surjective (S.mulH i (m - 1 - i)) ∧
        Function.Injective (S.mulH (i + 1) (m - 1 - i))) := by
  constructor
  · intro hXH i hi
    let k : ℤ := m - 1 - i
    constructor
    · intro x
      have hres0 : S.res i k x = (S.addXH i k).zero := hXH i hi (S.res i k x)
      exact (S.exact_X i k x).mp hres0
    · intro z1 z2 hz
      letI : AddCommGroup (S.HX (i + 1) (k - 1)) := S.addX (i + 1) (k - 1)
      letI : AddCommGroup (S.HX (i + 1) k) := S.addX (i + 1) k
      have hsub : S.mulH (i + 1) k (z1 - z2) = (S.addX (i + 1) k).zero := by
        have hneg : S.mulH (i + 1) k (-z2) = -(S.mulH (i + 1) k z2) := by
          have h := (S.mulH (i + 1) k).map_add z2 (-z2)
          rw [add_neg_cancel, (S.mulH (i + 1) k).map_zero] at h
          exact eq_neg_of_add_eq_zero_right h.symm
        rw [sub_eq_add_neg z1 z2, (S.mulH (i + 1) k).map_add, hneg, hz, add_neg_cancel]
        rfl
      obtain ⟨y, hy⟩ := (S.exact_conn i k (z1 - z2)).mp hsub
      have hy0 : y = (S.addXH i k).zero := hXH i hi y
      let _ := S.addXH i k
      have h0 : S.conn i k (S.addXH i k).zero = 0 := (S.conn i k).map_zero
      rw [hy0, h0] at hy
      exact sub_eq_zero.mp hy.symm
  · intro h i hi y
    let k : ℤ := m - 1 - i
    obtain ⟨hsurj, hinj⟩ := h i hi
    have hmul0 : S.mulH (i + 1) k (S.conn i k y) = (S.addX (i + 1) k).zero :=
      (S.exact_conn i k (S.conn i k y)).mpr ⟨y, rfl⟩
    have hconn0 : S.conn i k y = (S.addX (i + 1) (k - 1)).zero := by
      let _ := S.addX (i + 1) (k - 1)
      let _ := S.addX (i + 1) k
      apply hinj
      have h0 : S.mulH (i + 1) k (S.addX (i + 1) (k - 1)).zero = (S.addX (i + 1) k).zero :=
        (S.mulH (i + 1) k).map_zero
      exact hmul0.trans h0.symm
    obtain ⟨x, hx⟩ := (S.exact_XH i k y).mp hconn0
    obtain ⟨x', hx'⟩ := hsurj x
    rw [← hx]
    exact (S.exact_X i k x).mpr ⟨x', hx'⟩

private def punitAddCommGroup : AddCommGroup PUnit where
  add _ _ := PUnit.unit
  zero := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  nsmul := fun _ _ => PUnit.unit
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := fun _ _ => PUnit.unit
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  neg_add_cancel _ := rfl
  add_comm _ _ := rfl

private abbrev ZOrUnit : Bool → Type
  | true => ℤ
  | false => PUnit

private def zOrUnitAdd : (b : Bool) → AddCommGroup (ZOrUnit b)
  | true => inferInstance
  | false => punitAddCommGroup

private def zOrUnitMap : (b1 b2 : Bool) →
    @AddMonoidHom (ZOrUnit b1) (ZOrUnit b2)
      (zOrUnitAdd b1).toAddZeroClass.toAddZero (zOrUnitAdd b2).toAddZeroClass.toAddZero
  | true, true =>
      @AddMonoidHom.mk (ZOrUnit true) (ZOrUnit true)
        (zOrUnitAdd true).toAddZeroClass.toAddZero (zOrUnitAdd true).toAddZeroClass.toAddZero
        (@ZeroHom.mk ℤ ℤ _ _ id rfl) (fun _ _ => rfl)
  | true, false =>
      @AddMonoidHom.mk (ZOrUnit true) (ZOrUnit false)
        (zOrUnitAdd true).toAddZeroClass.toAddZero (zOrUnitAdd false).toAddZeroClass.toAddZero
        (@ZeroHom.mk ℤ PUnit _ (punitAddCommGroup.toZero) (fun _ => PUnit.unit) rfl) (fun _ _ => rfl)
  | false, true =>
      @AddMonoidHom.mk (ZOrUnit false) (ZOrUnit true)
        (zOrUnitAdd false).toAddZeroClass.toAddZero (zOrUnitAdd true).toAddZeroClass.toAddZero
        (@ZeroHom.mk PUnit ℤ (punitAddCommGroup.toZero) _ (fun _ => 0) rfl) (fun _ _ => rfl)
  | false, false =>
      @AddMonoidHom.mk (ZOrUnit false) (ZOrUnit false)
        (zOrUnitAdd false).toAddZeroClass.toAddZero (zOrUnitAdd false).toAddZeroClass.toAddZero
        (@ZeroHom.mk PUnit PUnit (punitAddCommGroup.toZero) (punitAddCommGroup.toZero) (fun _ => PUnit.unit) rfl) (fun _ _ => rfl)

private lemma zOrUnit_exact (b1 b2 b3 : Bool) (h : b2 = true → b1 ≠ b3) (x : ZOrUnit b2) :
    zOrUnitMap b2 b3 x = (zOrUnitAdd b3).zero ↔ ∃ y : ZOrUnit b1, zOrUnitMap b1 b2 y = x := by
  cases b1 <;> cases b2 <;> cases b3
  · exact ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩
  · exact ⟨fun _ => ⟨PUnit.unit, rfl⟩, fun _ => rfl⟩
  · exact absurd rfl (h rfl)
  · exact ⟨fun hx => ⟨PUnit.unit, hx.symm⟩, fun ⟨_, hy⟩ => hy.symm⟩
  · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  · exact ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  · exact absurd rfl (h rfl)

private lemma zOrUnit_eq_zero (b : Bool) (hb : b = false) (x : ZOrUnit b) :
    x = (zOrUnitAdd b).zero := by
  subst hb; rfl

private lemma zOrUnit_not_all_zero (b : Bool) (hb : b = true)
    (h : ∀ x : ZOrUnit b, x = (zOrUnitAdd b).zero) : False := by
  subst hb
  have h10 : (1 : ℤ) = 0 := h 1
  omega

private lemma part3 (m : ℤ) :
    ∃ S : HyperplaneCohomSeq,
      IsCMRegular S.HX S.addX m ∧
      ¬ IsCMRegular S.HX S.addX (m - 1) ∧
      IsCMRegular S.HXH S.addXH (m - 1) := by
  let bX : ℕ → ℤ → Bool := fun i k => decide (i = 1 ∧ k ≤ m - 2)
  let bXH : ℕ → ℤ → Bool := fun i k => decide (i = 0 ∧ k = m - 1)
  let S : HyperplaneCohomSeq :=
    { HX := fun i k => ZOrUnit (bX i k)
      HXH := fun i k => ZOrUnit (bXH i k)
      addX := fun i k => zOrUnitAdd (bX i k)
      addXH := fun i k => zOrUnitAdd (bXH i k)
      mulH := fun i k => zOrUnitMap (bX i (k - 1)) (bX i k)
      res := fun i k => zOrUnitMap (bX i k) (bXH i k)
      conn := fun i k => zOrUnitMap (bXH i k) (bX (i + 1) (k - 1))
      exact_X := fun i k x => zOrUnit_exact _ _ _ (by
        intro h2
        simp only [bX, bXH, decide_eq_true_eq] at h2 ⊢
        have h1 : decide (i = 1 ∧ k - 1 ≤ m - 2) = true := by simp; omega
        have h3 : decide (i = 0 ∧ k = m - 1) = false := by simp; omega
        rw [h1, h3]; decide) x
      exact_XH := fun i k y => zOrUnit_exact _ _ _ (by
        intro h2
        simp only [bX, bXH, decide_eq_true_eq] at h2 ⊢
        have h1 : decide (i = 1 ∧ k ≤ m - 2) = false := by simp; omega
        have h3 : decide (i + 1 = 1 ∧ k - 1 ≤ m - 2) = true := by simp; omega
        rw [h1, h3]; decide) y
      exact_conn := fun i k z => zOrUnit_exact _ _ _ (by
        intro h2
        simp only [bX, bXH, decide_eq_true_eq] at h2 ⊢
        by_cases hk : k = m - 1
        · have h1 : decide (i = 0 ∧ k = m - 1) = true := by simp; omega
          have h3 : decide (i + 1 = 1 ∧ k ≤ m - 2) = false := by simp; omega
          rw [h1, h3]; decide
        · have h1 : decide (i = 0 ∧ k = m - 1) = false := by simp; omega
          have h3 : decide (i + 1 = 1 ∧ k ≤ m - 2) = true := by simp; omega
          rw [h1, h3]; decide) z }
  refine ⟨S, ?_, ?_, ?_⟩
  · intro i hi x
    exact zOrUnit_eq_zero (bX i (m - i)) (by simp only [bX, decide_eq_false_iff_not]; omega) x
  · intro hreg
    exact zOrUnit_not_all_zero (bX 1 (m - 1 - (1 : ℕ)))
      (by simp only [bX, decide_eq_true_eq]; exact ⟨trivial, by omega⟩) (hreg 1 (Nat.le_refl 1))
  · intro i hi y
    exact zOrUnit_eq_zero (bXH i (m - 1 - i)) (by simp only [bXH, decide_eq_false_iff_not]; omega) y

end OMA_mo_277892

theorem OMA.solution : type_of% @OMA.S_mo_277892.main := by
  exact ⟨OMA_mo_277892.part1, OMA_mo_277892.part2, OMA_mo_277892.part3⟩
