import OMAStatements.S_mo_376523
import Mathlib

open OMA.S_mo_376523
noncomputable section

private def symb {n : ℕ} {K : Type} [Field K] (v : Fin n → Kˣ) : Milnor n K := classOf (FreeAbelianGroup.of v)

private lemma multi {n : ℕ} {K : Type} [Field K] (v : Fin n → Kˣ) (i : Fin n) (a b : Kˣ) :
    symb (Function.update v i (a*b)) = symb (Function.update v i a) + symb (Function.update v i b) := by
  have h := QuotientAddGroup.eq_zero_iff _ |>.2 (AddSubgroup.subset_closure (Relation.multilinear v i a b))
  change classOf (_ - _ - _) = 0 at h
  simp only [map_sub] at h
  unfold symb
  abel_nf at *
  grind

private lemma vanish {n : ℕ} (hn : 2 ≤ n) : symb (fun _ : Fin n => (-1 : ℂˣ)) = 0 := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let v := fun _ : Fin n => (-1 : ℂˣ)
  let u : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hu : u*u = -1 := Units.ext (by simpa [u] using Complex.I_mul_I)
  let w := Function.update v i u
  have he : Function.update w j (-1) = w := Function.update_eq_self_iff.mpr (by simp [w, v, i, j])
  have hz := multi w j (1 : ℂˣ) 1
  simp only [one_mul] at hz
  have hz' : symb (Function.update w j 1) = 0 := by grind
  have hd := multi w j (-1) (-1)
  rw [neg_one_mul, neg_neg, hz', he] at hd
  have hf := multi v i u u
  rw [hu, show Function.update v i (-1) = v from Function.update_eq_self_iff.mpr rfl] at hf
  exact hf.trans hd.symm

private def sgn (x : ℝˣ) : ZMod 2 := if (x : ℝ) < 0 then 1 else 0

private lemma sgn_mul (a b : ℝˣ) : sgn (a*b) = sgn a + sgn b := by
  have ha := a.ne_zero
  have hb := b.ne_zero
  rcases lt_or_gt_of_ne ha with h|h <;> rcases lt_or_gt_of_ne hb with g|g <;>
    simp [sgn, Units.val_mul, h, g, *, mul_neg_iff, not_lt_of_gt, ZMod] <;> norm_num

private def weight {n : ℕ} (v : Fin n → ℝˣ) : ZMod 2 := ∏ i, sgn (v i)

private lemma upd {n : ℕ} (v : Fin n → ℝˣ) (i : Fin n) (a : ℝˣ) :
    weight (Function.update v i a) = sgn a * ∏ j ∈ Finset.univ.erase i, sgn (v j) := by
  unfold weight
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

private def detect (n : ℕ) : Milnor n ℝ →+ ZMod 2 :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift weight) (by
    refine (AddSubgroup.closure_le _).2  ?_
    intro x hx
    change FreeAbelianGroup.lift weight x = 0
    cases hx with
    | multilinear v i a b => simp [upd, sgn_mul, add_mul]
    | steinberg v i j h hs =>
      simp only [FreeAbelianGroup.lift_apply_of, weight]
      apply Finset.prod_eq_zero (Finset.mem_univ (if (v i : ℝ) < 0 then j else i))
      split_ifs with hi
      · have hj : ¬ ((v j : ℝ) < 0) := by
          intro hj
          have : (v i : ℝ) + (v j : ℝ) < 0 := add_neg hi hj
          linarith
        simp [sgn, hj]
      · simp [sgn, hi])

theorem OMA.solution : type_of% @OMA.S_mo_376523.main := by
  intro n hn h
  obtain ⟨A, r, H, e, he⟩ := h ℝ
  let v := fun _ : Fin n => (-1 : ℝˣ)
  let f := Algebra.ofId ℝ ℂ
  have h1 := he ℝ ℂ f (FreeAbelianGroup.of v)
  have h0 := he ℝ ℂ f 0
  have hv : (fun i => Units.map f.toMonoidHom (v i)) = fun _ : Fin n => (-1 : ℂˣ) := by ext; simp [v, f]
  have h1' : e ℂ (classOf (FreeAbelianGroup.of (fun i => Units.map f.toMonoidHom (v i)))) =
      f.comp (e ℝ (classOf (FreeAbelianGroup.of v))) := by
    simpa only [FreeAbelianGroup.map, FreeAbelianGroup.lift_apply_of, Function.comp_apply] using h1
  rw [hv] at h1'
  rw [← symb, vanish hn] at h1'
  simp only [map_zero] at h0
  have hh := h1'.symm.trans h0
  have eq := e ℝ |>.injective (show e ℝ (classOf (FreeAbelianGroup.of v)) = e ℝ 0 by
    ext a
    exact f.injective (DFunLike.congr_fun hh a))
  have hh' := congrArg (detect n) eq
  have hc : detect n (classOf (FreeAbelianGroup.of v)) = 1 := by
    change FreeAbelianGroup.lift weight (FreeAbelianGroup.of v) = 1
    simp [weight, sgn, v]
  have hz : detect n 0 = 0 := map_zero (detect n)
  rw [hc, hz] at hh'
  norm_num at hh'
