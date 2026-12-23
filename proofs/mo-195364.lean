import OMAStatements.S_mo_195364
import Mathlib

-- Problem: mo-195364
-- Upstream: https://mathoverflow.net/questions/195364
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_195364 Polynomial
namespace OMA.Aux_mo_195364

lemma transport {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (k : ℕ) (x : R)
    (h : HasRingSLP k x) : HasRingSLP k (φ x) := by
  obtain ⟨v,h0,hx,hv⟩ := h
  refine ⟨fun i => φ (v i), by simp [h0], by simp [hx], fun i => ?_⟩
  obtain ⟨a,b,ha,hb,e⟩ := hv i
  refine ⟨a,b,ha,hb,?_⟩
  rcases e with e|e|e <;> simp [e]

lemma factorial (m : ℕ) (f : ℤ[X])
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ m → f.IsRoot (j : ℤ)) :
    (m.factorial : ℤ) ∣ f.eval 0 := by
  induction m generalizing f with
  | zero => simp
  | succ m ih =>
    obtain ⟨g,rfl⟩ := dvd_iff_isRoot.mpr (h (m+1) (by omega) le_rfl)
    have hg : ∀ j : ℕ, 1 ≤ j → j ≤ m → g.IsRoot (j : ℤ) := by
      intro j hj hjm
      have e := h j hj (by omega)
      simp only [IsRoot, eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero] at e
      exact e.resolve_left (by omega)
    obtain ⟨a,ha⟩ := ih g hg
    refine ⟨-a, ?_⟩
    rw [eval_mul, eval_sub, eval_X, eval_C, ha, Nat.factorial_succ, Nat.cast_mul]
    ring

lemma evaluate (k : ℕ) (f : ℤ[X]) (h : HasPolySLP k f) :
    HasRingSLP (k+1) (f.eval 0) := by
  obtain ⟨v,h0,h1,hf,hv⟩ := h
  refine ⟨fun i => (v i).eval 0, by simp [h0], by simp [hf], fun i => ?_⟩
  obtain ⟨_|j,hj⟩ := i
  · refine ⟨0,0,le_rfl,le_rfl,Or.inr (Or.inl ?_)⟩
    change (v 1).eval 0 = _
    simp [h1]
  obtain ⟨a,b,ha,hb,e⟩ := hv ⟨j,by omega⟩
  refine ⟨a,b,ha,hb,?_⟩
  rcases e with e|e|e
  · exact Or.inl ((congrArg (eval 0) e).trans eval_add)
  · exact Or.inr (Or.inl ((congrArg (eval 0) e).trans (eval_sub _ _ _)))
  · exact Or.inr (Or.inr ((congrArg (eval 0) e).trans eval_mul))

lemma growth (k : ℕ) (n : ℤ) (h : HasRingSLP k n) : |n| ≤ (2 : ℤ) ^ (2 ^ k) := by
  obtain ⟨v,h0,hn,hv⟩ := h
  suffices ∀ t : ℕ, ∀ j : Fin (k+1), j.val ≤ t → |v j| ≤ (2 : ℤ) ^ (2 ^ t) by
    rw [← hn]
    exact this k _ le_rfl
  intro t
  induction t with
  | zero =>
    intro j hj
    have e : j = 0 := Fin.ext (by change j.val = 0; omega)
    norm_num [e,h0]
  | succ t ih =>
    intro j hj
    rw [pow_succ (2 : ℕ), pow_mul]
    let B := (2 : ℤ) ^ (2 ^ t)
    have hb : 2 ≤ B := by
      exact le_self_pow₀ (by norm_num) (by positivity)
    by_cases hjt : j.val ≤ t
    · exact (ih j hjt).trans (by change B ≤ B^2; nlinarith)
    obtain ⟨a,b,ha,hb',e⟩ := hv ⟨t,by omega⟩
    have ha' := ih a ha
    have hc := ih b hb'
    have hs : |v a| + |v b| ≤ B^2 := (add_le_add ha' hc).trans (by change B+B ≤ B^2; nlinarith)
    rw [show j = ⟨t+1,by omega⟩ from Fin.ext (by simp; omega)]
    rcases e with e|e|e
    · rw [e]; exact (abs_add_le _ _).trans hs
    · rw [e]; exact (abs_sub _ _).trans hs
    · rw [e, abs_mul, sq]
      exact mul_le_mul ha' hc (abs_nonneg _) (by positivity)

lemma degrees (k : ℕ) (f : ℤ[X]) (h : HasPolySLP k f) : f.natDegree ≤ 2 ^ k := by
  obtain ⟨v,h0,h1,hf,hv⟩ := h
  suffices ∀ t : ℕ, ∀ j : Fin (k+2), j.val ≤ t+1 → (v j).natDegree ≤ 2 ^ t by
    rw [← hf]
    exact this k _ le_rfl
  intro t
  induction t with
  | zero =>
    intro j hj
    have e : j = 0 ∨ j = 1 := by
      rcases show j.val = 0 ∨ j.val = 1 by omega with e|e
      · exact Or.inl (Fin.ext e)
      · exact Or.inr (Fin.ext e)
    rcases e with rfl|rfl <;> simp [h0,h1]
  | succ t ih =>
    intro j hj
    rw [pow_succ]
    by_cases hjt : j.val ≤ t+1
    · exact (ih j hjt).trans (by omega)
    obtain ⟨a,b,ha,hb,e⟩ := hv ⟨t,by omega⟩
    have ha' := ih a ha
    have hb' := ih b hb
    rw [show j = ⟨t+2,by omega⟩ from Fin.ext (by simp; omega)]
    rcases e with e|e|e
    · rw [e]; exact (natDegree_add_le _ _).trans (by omega)
    · rw [e]; exact (natDegree_sub_le _ _).trans (by omega)
    · rw [e]; exact natDegree_mul_le.trans (by omega)

lemma squares (k : ℕ) : HasRingSLP (k+1) ((2 : ℤ) ^ (2 ^ k)) := by
  refine ⟨fun i => if i.val = 0 then 1 else (2 : ℤ) ^ (2 ^ (i.val-1)),
    by simp, by simp, fun i => ?_⟩
  let a : Fin (k+1+1) := ⟨i.val,by omega⟩
  refine ⟨a,a,le_rfl,le_rfl,?_⟩
  obtain ⟨_|j,hj⟩ := i
  · left
    norm_num [a]
  · right; right
    simp only [a, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [pow_succ (2 : ℕ), pow_mul, sq]

lemma powers (k : ℕ) : HasPolySLP k (X ^ (2 ^ k)) := by
  refine ⟨fun i => if i.val = 0 then 1 else (X : ℤ[X]) ^ (2 ^ (i.val-1)),
    by simp, by simp, by simp, fun i => ?_⟩
  let a : Fin (k+2) := ⟨i.val+1,by omega⟩
  refine ⟨a,a,le_rfl,le_rfl,Or.inr (Or.inr ?_)⟩
  simp only [a, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [show i.val + 2 - 1 = i.val + 1 by omega, pow_succ (2 : ℕ), pow_mul, sq]

end OMA.Aux_mo_195364

open OMA.Aux_mo_195364

theorem OMA.solution : type_of% @OMA.S_mo_195364.main := by
  refine ⟨transport, ?_, ?_, ⟨growth,squares⟩, ⟨degrees,powers⟩⟩
  · intro k m N p M h hd hN hp hpm hpn hn
    have hm := (Nat.dvd_factorial (by omega : 0 < p) hpm).trans (Int.natCast_dvd.mp hd)
    have hg := Nat.dvd_gcd hm hpn
    have hr := Nat.gcd_dvd_right M.natAbs N
    have hl := Nat.gcd_dvd_left M.natAbs N
    have hpos := Nat.gcd_pos_of_pos_right M.natAbs hN
    refine ⟨?_, hp.trans_le (Nat.le_of_dvd hpos hg), ?_, hr⟩
    · simpa using transport (Int.castRingHom (ZMod N)) k M h
    · apply lt_of_le_of_ne (Nat.le_of_dvd hN hr)
      intro e
      exact hn (Int.natCast_dvd.mpr (e ▸ hl))
  · intro k m f h hn hr
    obtain ⟨a,ha⟩ := factorial m f hr
    refine ⟨a, ?_, ha, ?_⟩
    · intro e
      exact hn (by simp [ha,e])
    · rw [← ha]
      exact evaluate k f h
