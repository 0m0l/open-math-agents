import OMAStatements.S_mo_232876
import Mathlib

open OMA.S_mo_232876 in
private def code232876 {m : ℕ} : List (A m) → ℕ
  | [] => 0
  | a :: s => a.val * (2 ^ m) ^ s.length + code232876 s

open OMA.S_mo_232876 in
theorem OMA.solution : type_of% @OMA.S_mo_232876.main := by
  intro n m f h k s t hl w g
  have rowInd {P : A m → Prop} (hz : P 0) (hs : ∀ i, i.val + 1 < 2 ^ m → P i → P (f i 0)) (y : A m) : P y := by
    obtain ⟨v, hv⟩ := y
    induction v with
    | zero => exact hz
    | succ v ih =>
      let i : A m := ⟨v, by omega⟩
      have e : f i 0 = ⟨v + 1, hv⟩ := Fin.ext (by rw [h.1, Nat.mod_eq_of_lt hv])
      rw [← e]; exact hs i hv (ih _)
  have topid (a : A m) (ha : ¬ a.val + 1 < 2 ^ m) (b : A m) : f a b = b := by
    have e : f a 0 = 0 := Fin.ext (by rw [h.1, show a.val + 1 = 2 ^ m by have := a.isLt; omega, Nat.mod_self]; rfl)
    exact rowInd (P := fun b => f a b = b) e (fun i _ hi => by rw [h.2, hi, e]) b
  have growth (x y : A m) (hx : x.val + 1 < 2 ^ m) : x.val < (f x y).val := by
    induction x using (measure fun x : A m => 2 ^ m - x.val).wf.induction generalizing y with
    | h x ih =>
      refine rowInd (P := fun y => x.val < (f x y).val) (by rw [h.1, Nat.mod_eq_of_lt hx]; omega) (fun i _ hi => ?_) y
      rw [h.2]
      by_cases ht : (f x i).val + 1 < 2 ^ m
      · exact hi.trans (ih _ (by change 2 ^ m - (f x i).val < 2 ^ m - x.val; have := (f x i).isLt; omega) _ ht)
      · rw [topid _ ht, h.1, Nat.mod_eq_of_lt hx]; omega
  have bnd (u : List (A m)) : code232876 u < (2 ^ m) ^ u.length := by
    induction u with
    | nil => simp [code232876]
    | cons a u ih =>
      simp only [code232876, List.length_cons, pow_succ]
      have := Nat.mul_le_mul_right ((2 ^ m) ^ u.length) (show a.val + 1 ≤ 2 ^ m from a.isLt); nlinarith
  let good (u : List (A m)) := ∀ a ∈ u, a.val + 1 < 2 ^ m
  have step {u v} (mv : Move f u v) (gv : good v) : good u ∧ u.length = v.length ∧ code232876 u < code232876 v := by
    induction mv with
    | head a b u =>
      simp only [good, List.mem_cons, forall_eq_or_imp] at gv ⊢
      obtain ⟨hab, ha, hu⟩ := gv
      have inc := growth a b ha
      have hb : b.val + 1 < 2 ^ m := by
        by_contra hn
        have eq := h.2 a b 0; rw [topid b hn 0] at eq
        have gr := growth (f a b) (f a 0) hab; rw [← eq, h.1, Nat.mod_eq_of_lt ha] at gr; omega
      refine ⟨⟨ha, hb, hu⟩, rfl, ?_⟩
      have := bnd (b :: u)
      have hh := Nat.mul_le_mul_right ((2 ^ m) ^ (u.length + 1)) (show a.val + 1 ≤ (f a b).val from inc)
      rw [Nat.add_mul, one_mul] at hh; simp only [code232876, List.length_cons] at *; omega
    | tail a _ ih =>
      simp only [good, List.mem_cons, forall_eq_or_imp] at gv ⊢
      obtain ⟨hu, hle, hc⟩ := ih gv.2; exact ⟨⟨gv.1, hu⟩, by simp [hle], by simp only [code232876, hle]; omega⟩
  have path {j u v} (wd : Word f j u v) (gv : good v) : good u ∧ u.length = v.length ∧ code232876 u + j ≤ code232876 v := by
    induction wd with
    | nil => exact ⟨gv, rfl, by omega⟩
    | cons mv _ ih =>
      specialize ih gv; have z := step mv ih.1
      exact ⟨z.1, z.2.1.trans ih.2.1, by have := z.2.2; have := ih.2.2; omega⟩
  have z := path w g; have b := bnd t; rw [← z.2.1, hl] at b; have := z.2.2; omega
