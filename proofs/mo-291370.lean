import OMAStatements.S_mo_291370
import Mathlib
open OMA.S_mo_291370

theorem OMA.solution : type_of% @OMA.S_mo_291370.main := by
  constructor
  · intro X _ e C f g a _ _ _ _ h hex
    have eqn (i) (hi : Other f g a i) (t) (ht : Meet f g a i t) : (f i - f a) / (g a - g i) = t := by
      have hn : g a ≠ g i := fun he => hi.elim (fun hf => hf (by unfold Meet at ht; rw [he] at ht; linarith)) (· he.symm)
      rw [div_eq_iff (sub_ne_zero.2 hn)]
      unfold Meet at ht
      linarith
    obtain ⟨i, hi, hm⟩ := Set.exists_min_image {i | Other f g a i} (fun i => |C - (f i - f a) / (g a - g i)|) (Set.toFinite _) h
    obtain ⟨t, ht⟩ := hex i hi
    exact ⟨i, hi, by rwa [eqn i hi t ht], fun j u hj hu => eqn j hj u hu ▸ hm j hj⟩
  · intro e C he
    set k := e + 1 + (e + 1) / |C|
    have : 0 ≤ (e + 1) / |C| := by positivity
    have hk : e < k := by linarith
    have h0 : 0 ≤ k := by linarith
    refine ⟨fun b => if b then |C * k| + C * k else |C * k|, fun b => if b then 0 else k, ?_, ?_, ?_, Or.inr (by simp; linarith), by simp [Meet]; ring⟩
    · rintro (_ | _) <;> simp [abs_of_nonneg h0, h0] <;> nlinarith [neg_abs_le C, abs_nonneg C]
    · rintro (_ | _) (_ | _) <;> simp [abs_mul, abs_of_nonneg (h0)] <;> intro hC hk <;>
        rw [show k = e + 1 + (e + 1) / |C| from rfl, mul_add, mul_div_cancel₀ _ (abs_ne_zero.2 hC)] <;> nlinarith [abs_nonneg C]
    · rintro (_ | _) (_ | _) <;> simp [abs_of_nonneg (h0), hk]
