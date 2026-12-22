import OMAStatements.S_mo_341945
import Mathlib

-- Problem: mo-341945
-- Upstream: https://mathoverflow.net/questions/341945
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_341945
open OMA.S_mo_341945

lemma eqRay {x y : LiftedRay} (e : x = y) : rayEq x y := by
  subst y
  rcases x with ⟨k, _ | ⟨a,b⟩⟩ <;> simp [rayEq]

lemma braid (x : LiftedRay) :
    rayEq (twistGammaPow 1 (twistC (twistGammaPow 1 x)))
      (twistC (twistGammaPow 1 (twistC x))) := by
  rcases x with ⟨k, _ | ⟨a,b⟩⟩
  · exact eqRay rfl
  · simp only [twistGammaPow, twistC, one_mul]
    split_ifs <;> try omega
    all_goals
      try dsimp only [twistGammaPow, twistC, one_mul]
      try split_ifs
      all_goals try solve | apply eqRay; simp <;> omega
    all_goals simp [rayEq] ; omega

lemma deck (q d : ℤ) (x : LiftedRay) : stab q (shift1 d x) = shift1 d (stab q x) := by
  rcases x with ⟨k, _ | ⟨a,b⟩⟩
  · rfl
  · simp only [stab, shift1, twistGammaPow, twistC]
    split_ifs <;> simp [add_right_comm]

lemma oneStep (k a : ℤ) (b : ℕ) :
    stab 1 ⟨k, .slope a b⟩ =
      if a < 0 then ⟨k, .slope (a + (b + 1 : ℤ)) ((-a).toNat - 1)⟩
      else if a = 0 then ⟨k+1, .horiz⟩
      else ⟨k+1, .slope (-(a + (b + 1 : ℤ))) (a.toNat - 1)⟩ := by
  simp only [stab, twistGammaPow, twistC, one_mul]
  split_ifs <;> simp <;> omega

lemma horiz (q k : ℤ) : stab q ⟨k, .horiz⟩ = ⟨k, .slope (-1) 0⟩ := rfl

lemma triple (x : LiftedRay) : rayEq (stab 1 (stab 1 (stab 1 x))) (shift1 1 x) := by
  rcases x with ⟨k, _ | ⟨a,b⟩⟩
  · exact eqRay rfl
  · rw [oneStep]
    split_ifs
    all_goals simp only [oneStep, horiz, shift1]
    all_goals try split_ifs
    all_goals try omega
    all_goals try simp only [oneStep, horiz]
    all_goals try split_ifs
    all_goals try solve | apply eqRay; simp; omega
    all_goals simp [rayEq] ; omega

lemma gammaMono (q : ℤ) (x y : LiftedRay) (h : rayLt x y) :
    rayLt (twistGammaPow q x) (twistGammaPow q y) := by
  rcases x with ⟨k, _ | ⟨a,b⟩⟩ <;> rcases y with ⟨l, _ | ⟨c,d⟩⟩ <;>
    simp [rayLt, twistGammaPow] at *
  all_goals first | exact h | grind

lemma denEq (z : ℤ) (h : 0 < z) : ((z.toNat - 1 : ℕ) : ℤ) + 1 = z := by omega

lemma cMono (x y : LiftedRay) (h : rayLt x y) :
    rayLt (twistC x) (twistC y) := by
  rcases x with ⟨k, _ | ⟨a,b⟩⟩ <;> rcases y with ⟨l, _ | ⟨c,d⟩⟩ <;>
    simp only [twistC, rayLt] at *
  all_goals try split_ifs
  all_goals simp at *
  all_goals try omega
  all_goals
    have hh : a ≥ (b : ℤ) + 1 → c ≤ (d : ℤ) + 1 → k < l := by
      intro ha hc
      rcases h with h | ⟨_, h⟩
      · exact h
      · nlinarith
    try simp (disch := omega) only [denEq]
    try have hl := hh (by omega) (by omega)
    try have hp : c * (↑b + 1) < a * (↑d + 1) := by nlinarith
    grind

lemma mono (q : ℤ) (x y : LiftedRay) (h : rayLt x y) : rayLt (stab q x) (stab q y) :=
  cMono _ _ (gammaMono q x y h)

lemma bound (q : ℤ) (m : ℕ) (x y : LiftedRay) (h : x.sheet < y.sheet) :
    (iterRay (stab q) m x).sheet ≤ (iterRay (stab q) m y).sheet := by
  have ht : rayLt (iterRay (stab q) m x) (iterRay (stab q) m y) := by
    induction m with
    | zero => exact Or.inl h
    | succ m ih => exact mono q _ _ ih
  exact ht.elim le_of_lt fun t => t.1.le

lemma refOrbit (q p : ℤ) (d : ℕ) (hd : 0 < d) (r : RayCoord)
    (h : ∀ (m : ℕ) (k : ℤ),
      -(d : ℤ) ≤ d * ((iterRay (stab q) m ⟨k,r⟩).sheet - k) - 2 * (m : ℤ) * p ∧
      d * ((iterRay (stab q) m ⟨k,r⟩).sheet - k) - 2 * (m : ℤ) * p ≤ d) :
    HasFDTC (stab q) p d := by
  refine ⟨hd, fun x m _ => ?_⟩
  have lo := bound q m ⟨x.sheet-1,r⟩ x (by simp)
  have hi := bound q m x ⟨x.sheet+1,r⟩ (by simp)
  constructor
  · linarith only [(h m (x.sheet-1)).1, mul_le_mul_of_nonneg_left lo (Int.natCast_nonneg d)]
  · linarith only [(h m (x.sheet+1)).2, mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg d)]

lemma iterAdd (f : LiftedRay → LiftedRay) (m n : ℕ) (x : LiftedRay) :
    iterRay f (m+n) x = iterRay f m (iterRay f n x) := by
  induction m with
  | zero => rw [Nat.zero_add, iterRay]
  | succ m ih => rw [Nat.succ_add, iterRay, ih, iterRay]

lemma small (q : ℤ) (hq : q ≤ 0) : HasFDTC (stab q) 0 1 := by
  apply refOrbit _ _ _ (by decide) .horiz
  intro m k
  have inv (m : ℕ) : ∃ a b, iterRay (stab q) (m+1) ⟨k,.horiz⟩ = ⟨k,.slope a b⟩ ∧ a ≤ 0 := by
    induction m with
    | zero => exact ⟨-1, 0, rfl, by decide⟩
    | succ m ih =>
      obtain ⟨a,b,e,ha⟩ := ih
      have hn : a + q * (↑b + 1) ≤ 0 := by nlinarith
      rw [iterRay, e]
      simp only [stab, twistGammaPow, twistC, if_pos (show a + q * (↑b + 1) < ↑b + 1 by omega)]
      exact ⟨_, _, rfl, hn⟩
  cases m with
  | zero => simp [iterRay]
  | succ m =>
    obtain ⟨a,b,e,_⟩ := inv m
    simp [e]

lemma large (q : ℤ) (hq : 4 ≤ q) : HasFDTC (stab q) 1 2 := by
  apply refOrbit _ _ _ (by decide) (.slope (-2) 0)
  intro m k
  have inv : ∃ a b, iterRay (stab q) m ⟨k,.slope (-2) 0⟩ = ⟨k+m,.slope a b⟩ ∧
      -2 * (↑b + 1 : ℤ) ≤ a := by
    induction m with
    | zero => exact ⟨-2, 0, by simp [iterRay]⟩
    | succ m ih =>
      obtain ⟨a,b,e,ha⟩ := ih
      have hn : 2 * (↑b + 1) ≤ a + q * (↑b + 1) := by nlinarith
      rw [iterRay, e]
      simp only [stab, twistGammaPow, twistC, if_neg (show ¬ a + q * (↑b + 1) < ↑b + 1 by omega),
        if_neg (show ¬ a + q * (↑b + 1) = ↑b + 1 by omega), Nat.cast_succ, ← add_assoc]
      exact ⟨_, _, rfl, by omega⟩
  obtain ⟨a,b,e,_⟩ := inv
  rw [e]
  simp

lemma boundary (x : LiftedRay) : rayEq (iterRay (stab 1) 6 x) (shiftFull x) := by
  let y := stab 1 (stab 1 (stab 1 x))
  let z := stab 1 (stab 1 (stab 1 y))
  have comp (u v w : LiftedRay) (h : rayEq v (shift1 1 u)) (g : rayEq w (shift1 1 v)) :
      rayEq w (shiftFull u) := by
    rcases u with ⟨i, _ | ⟨a,b⟩⟩ <;> rcases v with ⟨j, _ | ⟨c,d⟩⟩ <;>
      rcases w with ⟨k, _ | ⟨e,f⟩⟩ <;> simp [rayEq, shiftFull, shift1] at *
    · omega
    · refine ⟨by omega, ?_⟩
      apply mul_right_cancel₀ (show (↑d + 1 : ℤ) ≠ 0 by omega)
      linear_combination (↑b + 1 : ℤ) * g.2 + (↑f + 1 : ℤ) * h.2
  exact comp x y z (triple x) (triple y)

lemma period1 : HasFDTC (stab 1) 1 6 := by
  apply refOrbit _ _ _ (by decide) .horiz
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro k
    by_cases hm : m < 3
    · interval_cases m <;> norm_num [iterRay, stab, twistC, twistGammaPow]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
      rw [Nat.add_comm 3 j, iterAdd]
      have e : iterRay (stab 1) 3 ⟨k,.horiz⟩ = ⟨k+1,.horiz⟩ := by
        norm_num [iterRay, stab, twistC, twistGammaPow]
      rw [e]
      have := ih j (by omega) (k+1)
      omega

lemma period2 : HasFDTC (stab 2) 1 4 := by
  apply refOrbit _ _ _ (by decide) .horiz
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro k
    by_cases hm : m < 2
    · interval_cases m <;> norm_num [iterRay, stab, twistC, twistGammaPow]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
      rw [Nat.add_comm 2 j, iterAdd]
      have e : iterRay (stab 2) 2 ⟨k,.horiz⟩ = ⟨k+1,.horiz⟩ := by
        norm_num [iterRay, stab, twistC, twistGammaPow]
      rw [e]
      have := ih j (by omega) (k+1)
      omega

lemma period3 : HasFDTC (stab 3) 1 3 := by
  apply refOrbit _ _ _ (by decide) .horiz
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro k
    by_cases hm : m < 3
    · interval_cases m <;> norm_num [iterRay, stab, twistC, twistGammaPow]
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ m by omega)
      rw [Nat.add_comm 3 j, iterAdd]
      have e : iterRay (stab 3) 3 ⟨k,.horiz⟩ = ⟨k+2,.horiz⟩ := by
        norm_num [iterRay, stab, twistC, twistGammaPow]; omega
      rw [e]
      have := ih j (by omega) (k+2)
      omega

lemma unique (f : LiftedRay → LiftedRay) (p r : ℤ) (d e : ℕ)
    (h : HasFDTC f p d) (g : HasFDTC f r e) : p * e = r * d := by
  let m := 2*d*e+1
  let x : LiftedRay := ⟨0,.horiz⟩
  have hm : 1 ≤ m := by unfold m; omega
  have hm' : (m : ℤ) = 2*d*e+1 := by simp [m]
  obtain ⟨a,b⟩ := h.2 x m hm
  obtain ⟨c,t⟩ := g.2 x m hm
  have h₁ := mul_le_mul_of_nonneg_left a (Int.natCast_nonneg e)
  have h₂ := mul_le_mul_of_nonneg_left b (Int.natCast_nonneg e)
  have h₃ := mul_le_mul_of_nonneg_left c (Int.natCast_nonneg d)
  have h₄ := mul_le_mul_of_nonneg_left t (Int.natCast_nonneg d)
  have pos : 0 ≤ (m : ℤ) := by omega
  rcases lt_trichotomy (p * e) (r * d) with hl | he | hr
  · have := mul_le_mul_of_nonneg_left (show p * e + 1 ≤ r * d by omega) pos
    linarith only [this, h₂, h₃, hm']
  · exact he
  · have := mul_le_mul_of_nonneg_left (show r * d + 1 ≤ p * e by omega) pos
    linarith only [this, h₁, h₄, hm']

lemma strictPos (q : ℤ) (hq : 0 < q) : IsStrictlyRightVeering (stab q) := by
  rintro ⟨k, _ | ⟨a,b⟩⟩
  · exact Or.inr ⟨rfl, trivial⟩
  · simp only [stab, twistGammaPow, twistC]
    split_ifs with h
    · refine Or.inr ⟨rfl, ?_⟩
      dsimp
      rw [denEq _ (by omega)]
      have hp : 0 < q * (↑b + 1) := by positivity
      nlinarith [mul_pos hp (sub_pos.mpr h), sq_nonneg (a + q * (↑b + 1))]
    all_goals exact Or.inl (by simp)

lemma zeroRight : IsRightVeering (stab 0) := by
  rintro ⟨k, _ | ⟨a,b⟩⟩
  · exact Or.inl (Or.inr ⟨rfl, trivial⟩)
  · simp only [stab, twistGammaPow, twistC, zero_mul, add_zero]
    split_ifs with h
    · have le : a * (↑(((↑b + 1 : ℤ) - a).toNat - 1) + 1) ≤ a * (↑b + 1) := by
        rw [denEq _ (by omega)]
        nlinarith [sq_nonneg a]
      rcases le.eq_or_lt with he | hl
      · exact Or.inr ⟨rfl, he⟩
      · exact Or.inl (Or.inr ⟨rfl, hl⟩)
    all_goals exact Or.inl (Or.inl (by simp))

lemma right (q : ℤ) : IsRightVeering (stab q) ↔ 0 ≤ q := by
  constructor
  · intro h
    have := h ⟨0,.slope (-q) 0⟩
    simp [rayLe, rayLt, rayEq, stab, twistGammaPow, twistC] at this
    omega
  · intro h
    rcases h.eq_or_lt with e | hp
    · subst q
      exact zeroRight
    · exact fun x => Or.inl (strictPos q hp x)

lemma strict (q : ℤ) : IsStrictlyRightVeering (stab q) ↔ 0 < q := by
  refine ⟨fun h => ?_, strictPos q⟩
  have hn := (right q).mp fun x => Or.inl (h x)
  rcases hn.eq_or_lt with e | hp
  · subst q
    exact False.elim (by simpa [rayLt, stab, twistGammaPow, twistC] using h ⟨0,.slope 0 0⟩)
  · exact hp

end OMA.Aux_mo_341945

open OMA.Aux_mo_341945

theorem OMA.solution : type_of% @OMA.S_mo_341945.main := by
  refine ⟨⟨braid, boundary, deck, mono⟩, OMA.Aux_mo_341945.unique,
    ⟨small, period1, period2, period3, large, ?_⟩, ⟨right, strict⟩,
    small _ (by decide), fun h => ?_⟩
  · intro q
    by_cases h : q ≤ 0
    · exact ⟨0, 1, small q h, by decide, by decide⟩
    by_cases g : 4 ≤ q
    · exact ⟨1, 2, large q g, by decide, by decide⟩
    have : q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases this with rfl | rfl | rfl
    · exact ⟨1, 6, period1, by decide, by decide⟩
    · exact ⟨1, 4, period2, by decide, by decide⟩
    · exact ⟨1, 3, period3, by decide, by decide⟩
  · have := (right _).mp h
    omega
