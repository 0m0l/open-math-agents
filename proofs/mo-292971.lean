import OMAStatements.S_mo_292971
import Mathlib

open OMA.S_mo_292971 Finset Set Matrix

private lemma forwardInc {m n r : ℕ} {ι : Type*} {P : Set (ι → ℂ)} : Split m n r P ⊆ Merged m n r P := by
  rintro T ⟨x,y,v,h,e⟩
  exact ⟨fun a i j => x a i * y a j, v,h,e⟩

private lemma reverseInc {m n r : ℕ} {ι : Type*} {P : Set (ι → ℂ)} : Merged m n r P ⊆ Split m n (r * min m n) P := by
  classical
  rintro T ⟨M,v,h,e⟩
  rcases le_total m n with hm|hn
  · rw [min_eq_left hm]
    let f := @finProdFinEquiv r m
    refine ⟨fun b i => if (f.symm b).2 = i then 1 else 0, fun b j => M (f.symm b).1 (f.symm b).2 j, fun b => v (f.symm b).1, fun b => h _, ?_⟩
    intro i j k
    rw [e, ← f.sum_comp, Fintype.sum_prod_type]
    simp [ite_mul]
  · rw [min_eq_right hn]
    let f := @finProdFinEquiv r n
    refine ⟨fun b i => M (f.symm b).1 i (f.symm b).2, fun b j => if (f.symm b).2 = j then 1 else 0, fun b => v (f.symm b).1, fun b => h _, ?_⟩
    intro i j k
    rw [e, ← f.sum_comp, Fintype.sum_prod_type]
    simp [mul_ite, ite_mul]

private lemma lowDet {m n q r : ℕ} {ι : Type*} {P : Set (ι → ℂ)} (I : Fin q → Fin m) (J : Fin q → Fin n) (k : ι) (hr : r < q) {T} (hT : T ∈ closure (Split m n r P)) : (Matrix.of fun a b => T (I a) (J b) k).det = 0 := by
  classical
  let F := fun (U : Fin m → Fin n → ι → ℂ) => (Matrix.of fun a b => U (I a) (J b) k).det
  have hc : Continuous F := by unfold F; apply Continuous.matrix_det; fun_prop
  apply closure_minimal (t := {U | F U = 0}) _ (isClosed_eq hc continuous_const) hT
  rintro U ⟨x,y,v,h,e⟩
  let A := Matrix.of fun (a : Fin q) (t : Fin r) => x t (I a)
  let B := Matrix.of fun (t : Fin r) (b : Fin q) => y t (J b) * v t k
  have he : (Matrix.of fun a b => U (I a) (J b) k) = A * B := by ext a b; simp [A,B, Matrix.mul_apply,e,mul_assoc]
  change (Matrix.of fun a b => U (I a) (J b) k).det = 0
  rw [he]
  by_contra hz
  have hu := Matrix.rank_of_isUnit (A * B) ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hz))
  have hl := (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width
  rw [hu] at hl
  simp at hl
  omega

theorem OMA.solution : type_of% @OMA.S_mo_292971.main := by
  classical
  intro m n s hm hn d hd
  let k : (t : Fin s) → Fin (d t) := fun t => ⟨0,hd t⟩
  have atom : (fun _ => (1:ℂ)) ∈ atoms d := ⟨fun _ _ => 1, by simp⟩
  refine ⟨fun r => ⟨forwardInc,reverseInc,closure_mono forwardInc,closure_mono reverseInc⟩, ?_, ?_⟩
  · refine ⟨fun _ _ _ => 1, ⟨fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,fun _ => atom,by simp⟩, ?_⟩
    intro h
    have hh : (fun _ _ _ => (1:ℂ)) ∈ closure (Split m n 0 (atoms d)) := by simpa using (closure_mono reverseInc h)
    have z := lowDet (P := atoms d) (fun _ : Fin 1 => (⟨0,hm⟩ : Fin m)) (fun _ : Fin 1 => (⟨0,hn⟩ : Fin n)) k (by decide : 0 < 1) hh
    simpa [Matrix.det_fin_one] using z
  · let T := fun (i : Fin m) (j : Fin n) (_ : (t : Fin s) → Fin (d t)) => if i.val = j.val then (1:ℂ) else 0
    refine ⟨T, ⟨fun _ i j => if i.val = j.val then 1 else 0,fun _ _ => 1,fun _ => atom,by simp [T]⟩, ?_⟩
    intro r hr h
    have z := lowDet (Fin.castLE (min_le_left m n)) (Fin.castLE (min_le_right m n)) k hr h
    have eq : (Matrix.of fun a b : Fin (min m n) => T (Fin.castLE (min_le_left m n) a) (Fin.castLE (min_le_right m n) b) k) = 1 := by
      ext a b
      simp [T, Matrix.one_apply, Fin.ext_iff]
    rw [eq, Matrix.det_one] at z
    exact one_ne_zero z
