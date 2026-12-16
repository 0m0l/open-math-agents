import OMAStatements.S_mo_191883
import Mathlib

-- Problem: mo-191883
-- Upstream: https://mathoverflow.net/questions/191883
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P191883
open OMA.S_mo_191883

theorem rec_heq {D : Nat → Type} {a b : Nat} (x : D a) (h : a = b) :
    HEq (Eq.rec (motive := fun t _ => D t) x h : D b) x := by
  cases h; exact HEq.rfl

theorem L_heq {n : Nat} (G : GradedLefschetz n) {a b : Nat} (h : a = b) {x : G.deg a}
    {y : G.deg b} (hxy : HEq x y) : HEq (G.L a x) (G.L b y) := by
  cases h; cases hxy; exact HEq.rfl

theorem exists_heq {D : Nat → Type} {a b : Nat} (h : a = b) (x : D a) : ∃ z : D b, HEq z x := by
  cases h; exact ⟨x, HEq.rfl⟩

theorem incl_iter {n m s : Nat} {G : GradedLefschetz n} {F : GradedLefschetz m}
    (R : LefschetzRetract G F s) (j : Nat) (x : F.deg j) : ∀ k : Nat,
    HEq (R.incl (j + 2 * k) (iterL F k j x)) (iterL G k (j + s) (R.incl j x))
  | 0 => HEq.rfl
  | k + 1 => by
    have h1 := R.incl_L (j + 2 * k) (iterL F k j x)
    have h2 := L_heq G (by omega : j + 2 * k + s = j + s + 2 * k) (incl_iter R j x k)
    exact (heq_of_eq h1).trans ((rec_heq (D := G.deg) _ _).trans h2)

theorem retr_iter {n m s : Nat} {G : GradedLefschetz n} {F : GradedLefschetz m}
    (R : LefschetzRetract G F s) (j : Nat) (y : G.deg (j + s)) : ∀ (k : Nat)
    (y' : G.deg (j + 2 * k + s)), HEq y' (iterL G k (j + s) y) →
    R.retr (j + 2 * k) y' = iterL F k j (R.retr j y)
  | 0, y', h => by
    have : y' = y := eq_of_heq h
    rw [this]; rfl
  | k + 1, y', h => by
    obtain ⟨z, hz⟩ := exists_heq (D := G.deg) (by omega : j + s + 2 * k = j + 2 * k + s)
      (iterL G k (j + s) y)
    have h1 := R.retr_L (j + 2 * k) z
    rw [retr_iter R j y k z hz] at h1
    refine Eq.trans ?_ h1
    refine congrArg (R.retr (j + 2 * k + 2)) (eq_of_heq ?_)
    have h2 := L_heq G (by omega : j + 2 * k + s = j + s + 2 * k) hz
    exact h.trans (h2.symm.trans (rec_heq (D := G.deg) _ _).symm)

theorem retract {n m s : Nat} (G : GradedLefschetz n) (F : GradedLefschetz m)
    (hG : SatisfiesHardLefschetz G) (R : LefschetzRetract G F s) : SatisfiesHardLefschetz F := by
  intro k hk
  have hd := R.dim_eq
  have h := hG k (by omega)
  unfold HasLefschetzIso at h ⊢
  have e : n - k = m - k + s := by omega
  rw [e] at h
  generalize m - k = j at h ⊢
  obtain ⟨inv, h1, h2⟩ := h
  have e2 : G.deg (j + 2 * k + s) = G.deg (j + s + 2 * k) := congrArg G.deg (by omega)
  refine ⟨fun y => R.retr j (inv (cast e2 (R.incl (j + 2 * k) y))), ?_, ?_⟩
  · intro x
    have : cast e2 (R.incl (j + 2 * k) (iterL F k j x)) = iterL G k (j + s) (R.incl j x) :=
      eq_of_heq ((cast_heq _ _).trans (incl_iter R j x k))
    show R.retr j (inv (cast e2 (R.incl (j + 2 * k) (iterL F k j x)))) = x
    rw [this, h1, R.retr_incl]
  · intro y
    show iterL F k j (R.retr j (inv (cast e2 (R.incl (j + 2 * k) y)))) = y
    rw [← retr_iter R j _ k (R.incl (j + 2 * k) y) (by rw [h2]; exact (cast_heq _ _).symm),
      R.retr_incl]

theorem total_append (a b : List (Nat × (Nat → Nat))) (k : Nat) :
    totalBetti (a ++ b) k = totalBetti a k + totalBetti b k := by
  induction a with
  | nil => simp [totalBetti]
  | cons c cs ih => simp only [List.cons_append, totalBetti, ih]; omega

theorem euler_add (f g : Nat → Nat) (N : Nat) :
    eulerUpTo (fun k => f k + g k) N = eulerUpTo f N + eulerUpTo g N := by
  induction N with
  | zero => simp [eulerUpTo]
  | succ N ih => simp only [eulerUpTo, ih]; split <;> omega

theorem euler_zero (f : Nat → Nat) (N : Nat) (h : ∀ k, k ≤ N → f k = 0) : eulerUpTo f N = 0 := by
  induction N with
  | zero => simp [eulerUpTo, h 0]
  | succ N ih =>
    simp only [eulerUpTo, ih (fun k hk => h k (by omega)), h (N + 1) (by omega)]
    split <;> omega

theorem euler_tail (f : Nat → Nat) (M : Nat) (h : ∀ d, M < d → f d = 0) (r : Nat) :
    eulerUpTo f (M + r) = eulerUpTo f M := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [← Nat.add_assoc]
    simp only [eulerUpTo, ih, h (M + r + 1) (by omega)]
    split <;> omega

theorem euler_shift (c : Nat × (Nat → Nat)) (t : Nat) :
    eulerUpTo (compBetti c) (2 * c.1 + t) = eulerUpTo c.2 t := by
  induction t with
  | zero =>
    obtain ⟨l, b⟩ := c
    cases l with
    | zero => simp [eulerUpTo, compBetti]
    | succ l =>
      have hz := euler_zero (compBetti (l + 1, b)) (2 * l + 1) (by
        intro k hk
        have : ¬ 2 * (l + 1) ≤ k := by omega
        simp [compBetti, this])
      show eulerUpTo (compBetti (l + 1, b)) (2 * l + 1 + 1) = _
      have hb : compBetti (l + 1, b) (2 * l + 1 + 1) = b 0 := by
        have h1 : 2 * (l + 1) ≤ 2 * l + 1 + 1 := by omega
        have h2 : 2 * l + 1 + 1 - 2 * (l + 1) = 0 := by omega
        simp only [compBetti, if_pos h1, h2]
      have hp : (2 * l + 1 + 1) % 2 = 0 := by omega
      have hs : ∀ (f : Nat → Nat) (q : Nat), eulerUpTo f (q + 1) = eulerUpTo f q +
        (if (q + 1) % 2 = 0 then (f (q + 1) : Int) else -(f (q + 1) : Int)) := fun _ _ => rfl
      rw [hs, hz, hb, if_pos hp]
      simp [eulerUpTo]
  | succ t ih =>
    have hb : compBetti c (2 * c.1 + t + 1) = c.2 (t + 1) := by
      have h1 : 2 * c.1 ≤ 2 * c.1 + t + 1 := by omega
      have h2 : 2 * c.1 + t + 1 - 2 * c.1 = t + 1 := by omega
      simp only [compBetti, if_pos h1, h2]
    have hp : (2 * c.1 + t + 1) % 2 = (t + 1) % 2 := by omega
    rw [← Nat.add_assoc, eulerUpTo, ih, hb, hp, eulerUpTo]

theorem euler_total (cs : List (Nat × (Nat → Nat))) (M N : Nat)
    (h : ∀ c, c ∈ cs → 2 * c.1 + M ≤ N ∧ ∀ d, M < d → c.2 d = 0) :
    eulerUpTo (totalBetti cs) N = sumCompEuler M cs := by
  induction cs with
  | nil => exact euler_zero _ _ (fun _ _ => rfl)
  | cons c cs ih =>
    have h0 := h c (by simp)
    have e : totalBetti (c :: cs) = fun k => compBetti c k + totalBetti cs k := rfl
    rw [e, euler_add, ih (fun d hd => h d (by simp [hd])), sumCompEuler]
    have hN : N = 2 * c.1 + (M + (N - 2 * c.1 - M)) := by omega
    have := euler_shift c (M + (N - 2 * c.1 - M))
    rw [← hN, euler_tail _ _ h0.2] at this
    rw [this]

theorem symp6 : SatisfiesHardLefschetz symp6Lefschetz := by
  intro k hk
  match k, hk with
  | 0, _ => exact ⟨fun x => x, fun _ => rfl, fun _ => rfl⟩
  | 1, _ => exact ⟨fun x => x, fun _ => rfl, fun _ => rfl⟩
  | 2, _ => exact ⟨fun x => x, fun _ => rfl, fun _ => rfl⟩
  | 3, _ => exact ⟨fun x => x, fun _ => rfl, fun _ => rfl⟩
  | k + 4, h => omega

theorem kt : ¬ SatisfiesHardLefschetz kodairaThurston4 := by
  intro h
  obtain ⟨inv, _, h2⟩ := h 1 (by omega)
  have h3 := h2 ((0, 0, 1) : Int × Int × Int)
  have h4 : (0 : Int) = 1 := congrArg (fun v : Int × Int × Int => v.2.2) h3
  omega

end OMA.P191883

theorem OMA.solution : type_of% @OMA.S_mo_191883.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨OMA.P191883.total_append, OMA.P191883.euler_total⟩,
    OMA.P191883.symp6, OMA.P191883.kt, ?_⟩
  · intro G k hk
    obtain rfl : k = 0 := by omega
    exact ⟨fun x => x, fun _ => rfl, fun _ => rfl⟩
  · intro H1 k hk
    match k, hk with
    | 0, _ => exact ⟨fun x => x, fun _ => rfl, fun _ => rfl⟩
    | 1, _ => exact ⟨fun x => x, fun _ => rfl, fun _ => rfl⟩
    | k + 2, h => omega
  · intro n m s G F hG R
    exact OMA.P191883.retract G F hG R
  · rintro s ⟨R⟩
    exact OMA.P191883.kt (OMA.P191883.retract _ _ OMA.P191883.symp6 R)
