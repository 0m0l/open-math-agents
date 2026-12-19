import OMAReductions.R_mo_161149_R1
import Mathlib

namespace OMA.P_mo_161149_R1_H3

open OMA.S_mo_161149 OMA.R_mo_161149_R1

private lemma zmod2_cases (r : ZMod 2) : r = 0 ∨ r = 1 := by
  fin_cases r
  · left; rfl
  · right; rfl

private lemma alt_add_left (c : V → V → ZMod 2) (hc : Cocycle2 (fun _ a => a) c) (x y z : V) :
    (c (x + y) z - c z (x + y)) = (c x z - c z x) + (c y z - c z y) := by
  have e1 := hc x y z
  have e2 := hc z x y
  have e3 := hc x z y
  dsimp only at e1 e2 e3
  rw [add_comm z x] at e2
  rw [add_comm z y] at e3
  linear_combination -e1 - e2 + e3

private lemma alt_add_right (c : V → V → ZMod 2) (hc : Cocycle2 (fun _ a => a) c) (x y z : V) :
    (c x (y + z) - c (y + z) x) = (c x y - c y x) + (c x z - c z x) := by
  have h := alt_add_left c hc y z x
  linear_combination -h

private structure Ext (c : V → V → ZMod 2) where
  fst : V
  snd : ZMod 2

private lemma Ext.ext' {c : V → V → ZMod 2} {p q : Ext c} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) :
    p = q := by
  cases p; cases q; congr

end OMA.P_mo_161149_R1_H3

theorem OMA.solution : OMA.R_mo_161149_R1.H3 := by
  open OMA.S_mo_161149 OMA.P_mo_161149_R1_H3 in
  intro c hc
  let c₁ : V → V → ZMod 2 := fun x y => c x y - c 0 0
  have hc₁ : Cocycle2 (fun _ a => a) c₁ := by
    intro x y z
    have h := hc x y z
    dsimp only [c₁] at h ⊢
    linear_combination h
  have hc₁_0l : ∀ y, c₁ 0 y = 0 := by
    intro y
    have h := hc 0 0 y
    dsimp only at h
    simp only [zero_add] at h
    dsimp only [c₁]
    linear_combination h
  have hc₁_0r : ∀ x, c₁ x 0 = 0 := by
    intro x
    have h := hc x 0 0
    dsimp only at h
    simp only [add_zero] at h
    dsimp only [c₁]
    linear_combination -h
  let e : ℕ → V := fun i => Finsupp.single i 1
  let B : ℕ → ℕ → ZMod 2 := fun i j =>
    if i < j then c₁ (e i) (e j) - c₁ (e j) (e i)
    else if i = j then c₁ (e i) (e i)
    else 0
  let β_row (i : ℕ) : V →+ ZMod 2 :=
    { toFun := fun y => Finsupp.sum y fun j yj => yj * B i j
      map_zero' := by simp
      map_add' := fun y₁ y₂ =>
        Finsupp.sum_add_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul]) }
  let β : V →+ (V →+ ZMod 2) :=
    { toFun := fun x =>
        { toFun := fun y => Finsupp.sum x fun i xi => xi * β_row i y
          map_zero' := by simp
          map_add' := fun y₁ y₂ => by
            unfold Finsupp.sum
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            dsimp only
            rw [map_add, mul_add] }
      map_zero' := by
        apply AddMonoidHom.ext
        intro y
        simp
      map_add' := fun x₁ x₂ => by
        apply AddMonoidHom.ext
        intro y
        change Finsupp.sum (x₁ + x₂) (fun i xi => xi * β_row i y) =
          Finsupp.sum x₁ (fun i xi => xi * β_row i y) + Finsupp.sum x₂ (fun i xi => xi * β_row i y)
        exact Finsupp.sum_add_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul]) }
  have hβ_e (i j : ℕ) : β (e i) (e j) = B i j := by
    change Finsupp.sum (Finsupp.single i 1)
      (fun k xk => xk * (Finsupp.sum (Finsupp.single j 1) fun l yl => yl * B k l)) = B i j
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp
  let c₂ : V → V → ZMod 2 := fun x y => c₁ x y - β x y
  have hc₂ : Cocycle2 (fun _ a => a) c₂ := by
    intro x y z
    have h := hc₁ x y z
    dsimp only [c₂] at h ⊢
    simp only [map_add, AddMonoidHom.add_apply]
    linear_combination h
  have hc₂_0l (y : V) : c₂ 0 y = 0 := by
    simp [c₂, hc₁_0l]
  have hc₂_0r (x : V) : c₂ x 0 = 0 := by
    simp [c₂, hc₁_0r]
  have hc₂_diag_e (i : ℕ) : c₂ (e i) (e i) = 0 := by
    simp [c₂, hβ_e, B]
  have halt₂_e (i j : ℕ) : c₂ (e i) (e j) - c₂ (e j) (e i) = 0 := by
    dsimp only [c₂]
    rw [hβ_e, hβ_e]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hne : j ≠ i := ne_of_gt hij
      have hnl : ¬ j < i := not_lt.mpr (le_of_lt hij)
      simp [B, hij, hne, hnl]
    · abel
    · have hne : i ≠ j := ne_of_gt hji
      have hnl : ¬ i < j := not_lt.mpr (le_of_lt hji)
      simp only [B, hji, hne, hnl, ↓reduceIte]
      abel
  have halt₂ (x y : V) : c₂ x y - c₂ y x = 0 := by
    induction x using Finsupp.induction with
    | zero => simp [hc₂_0l, hc₂_0r]
    | single_add i r x _ _ ihx =>
      rw [alt_add_left c₂ hc₂, ihx, add_zero]
      clear ihx
      induction y using Finsupp.induction with
      | zero => simp [hc₂_0l, hc₂_0r]
      | single_add j s y _ _ ihy =>
        rw [alt_add_right c₂ hc₂, ihy, add_zero]
        rcases zmod2_cases r with rfl | rfl <;> rcases zmod2_cases s with rfl | rfl
        · simp [hc₂_0l]
        · simp [hc₂_0l, hc₂_0r]
        · simp [hc₂_0l, hc₂_0r]
        · exact halt₂_e i j
  have hc₂_sym (x y : V) : c₂ x y = c₂ y x := sub_eq_zero.mp (halt₂ x y)
  let : Zero (Ext c₂) := ⟨⟨0, 0⟩⟩
  let : Add (Ext c₂) := ⟨fun p q => ⟨p.fst + q.fst, p.snd + q.snd + c₂ p.fst q.fst⟩⟩
  let : AddCommMonoid (Ext c₂) :=
    { add_assoc := fun p q r => by
        apply Ext.ext' (add_assoc p.fst q.fst r.fst)
        change (p.snd + q.snd + c₂ p.fst q.fst) + r.snd + c₂ (p.fst + q.fst) r.fst =
          p.snd + (q.snd + r.snd + c₂ q.fst r.fst) + c₂ p.fst (q.fst + r.fst)
        have h := hc₂ p.fst q.fst r.fst
        dsimp only at h
        linear_combination -h
      zero_add := fun p => by
        apply Ext.ext' (zero_add p.fst)
        change (0 : ZMod 2) + p.snd + c₂ 0 p.fst = p.snd
        simp [hc₂_0l]
      add_zero := fun p => by
        apply Ext.ext' (add_zero p.fst)
        change p.snd + 0 + c₂ p.fst 0 = p.snd
        simp [hc₂_0r]
      add_comm := fun p q => by
        apply Ext.ext' (add_comm p.fst q.fst)
        change p.snd + q.snd + c₂ p.fst q.fst = q.snd + p.snd + c₂ q.fst p.fst
        rw [hc₂_sym p.fst q.fst]
        abel
      nsmul := nsmulRec }
  let φ (i : ℕ) : ZMod 2 →+ Ext c₂ :=
    { toFun := fun r => ⟨Finsupp.single i r, 0⟩
      map_zero' := by
        apply Ext.ext'
        · exact Finsupp.single_zero i
        · rfl
      map_add' := fun r s => by
        apply Ext.ext'
        · exact Finsupp.single_add i r s
        · show (0 : ZMod 2) = 0 + 0 + c₂ (Finsupp.single i r) (Finsupp.single i s)
          rcases zmod2_cases r with rfl | rfl <;> rcases zmod2_cases s with rfl | rfl
          · simp [hc₂_0l]
          · simp [hc₂_0l]
          · simp [hc₂_0r]
          · simpa [e] using (hc₂_diag_e i).symm }
  let σ : V →+ Ext c₂ := Finsupp.liftAddHom φ
  let fstHom : Ext c₂ →+ V :=
    { toFun := Ext.fst
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hσ_fst (x : V) : (σ x).fst = x := by
    have hcomp : fstHom.comp σ = AddMonoidHom.id V := by
      apply Finsupp.addHom_ext'
      intro i
      apply AddMonoidHom.ext
      intro r
      change (σ (Finsupp.single i r)).fst = Finsupp.single i r
      rw [Finsupp.liftAddHom_apply_single]
      rfl
    exact DFunLike.congr_fun hcomp x
  refine ⟨β, fun x => -(σ x).snd + c 0 0, fun x y => ?_⟩
  have hadd := congrArg Ext.snd (map_add σ x y)
  change (σ (x + y)).snd = (σ x).snd + (σ y).snd + c₂ (σ x).fst (σ y).fst at hadd
  rw [hσ_fst, hσ_fst] at hadd
  dsimp only [c₂, c₁] at hadd
  linear_combination -hadd
