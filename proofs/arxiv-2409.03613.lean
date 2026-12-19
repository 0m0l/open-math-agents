import OMAStatements.S_arxiv_2409_03613
import Mathlib

namespace P2409

open OMA.S_arxiv_2409_03613

variable {N : ℕ} [NeZero N]

theorem reidx (i : ZMod N) (g : ℕ → ℝ) :
    ∑ j : ZMod N, g (j - i).val = ∑ m ∈ Finset.range N, g m := by
  rw [show (∑ j : ZMod N, g (j - i).val) = ∑ k : ZMod N, g k.val from
    Fintype.sum_equiv (Equiv.subRight i) _ _ (fun j => rfl)]
  refine Finset.sum_nbij' (fun k => k.val) (fun m => (m : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro k _; simpa using ZMod.val_lt k
  · intro m _; simp
  · intro k _; simp
  · intro m hm
    simp only [Finset.mem_range] at hm
    simp [ZMod.val_cast_of_lt hm]
  · intro k _; rfl

theorem fullsum (i : ZMod N) (h : ZMod N → ℝ) :
    ∑ m ∈ Finset.range N, h (i + (m : ZMod N)) = ∑ k : ZMod N, h k := by
  rw [← reidx i (fun m => h (i + (m : ZMod N)))]
  apply Fintype.sum_congr; intro j; simp

theorem sum_shift (f : ZMod N → ℝ) (c : ZMod N) : ∑ i, f (i + c) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.addRight c) _ _ (fun _ => rfl)

theorem sum_shift' (f : ZMod N → ℝ) (c : ZMod N) : ∑ i, f (i - c) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.subRight c) _ _ (fun _ => rfl)

noncomputable def E (Y : ZMod N → ℝ) (i : ZMod N) (m : ℕ) : ℝ :=
  Real.exp (∑ l ∈ Finset.range m, Y (i + (l : ZMod N)))

noncomputable def S (Y : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  ∑ j : ZMod N, Real.exp (cycSum Y i j)

theorem S_eq (Y : ZMod N → ℝ) (i : ZMod N) : S Y i = ∑ m ∈ Finset.range N, E Y i (m+1) := by
  unfold S cycSum E
  exact reidx i (fun m => Real.exp (∑ l ∈ Finset.range (m+1), Y (i + (l : ZMod N))))

theorem E_succ (Y : ZMod N → ℝ) (i : ZMod N) (m : ℕ) :
    E Y i (m+1) = Real.exp (Y i) * E Y (i+1) m := by
  unfold E
  rw [Finset.sum_range_succ', ← Real.exp_add]
  congr 1
  rw [add_comm]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro l _
    congr 1
    push_cast
    ring

theorem E_zero (Y : ZMod N → ℝ) (i : ZMod N) : E Y i 0 = 1 := by simp [E]

theorem E_full (Y : ZMod N → ℝ) (i : ZMod N) : E Y i N = Real.exp (∑ k, Y k) := by
  unfold E; rw [fullsum i Y]

theorem S_rec (Y : ZMod N → ℝ) (i : ZMod N) :
    S Y i = Real.exp (Y i) * (1 + S Y (i+1) - Real.exp (∑ k, Y k)) := by
  rw [S_eq, S_eq]
  simp_rw [E_succ Y i]
  rw [← Finset.mul_sum]
  congr 1
  have h1 := Finset.sum_range_succ (E Y (i+1)) N
  have h2 := Finset.sum_range_succ' (E Y (i+1)) N
  rw [E_zero, E_full] at *
  linarith

theorem S_pos (Y : ZMod N → ℝ) (i : ZMod N) : 0 < S Y i :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem T_eq (X₁ X₂ : ZMod N → ℝ) (i : ZMod N) :
    T X₁ X₂ i = X₁ i + Real.log (S (fun l => X₂ l - X₁ l) i / S (fun l => X₂ l - X₁ l) (i+1)) :=
  rfl

theorem key1 (X₁ X₂ : ZMod N → ℝ) (i : ZMod N) :
    Real.exp (T X₁ X₂ i - X₂ i) =
      1 + (1 - Real.exp (∑ k, (X₂ k - X₁ k))) / S (fun l => X₂ l - X₁ l) (i+1) := by
  have h1 := S_pos (fun l => X₂ l - X₁ l) i
  have h2 := S_pos (fun l => X₂ l - X₁ l) (i+1)
  have hr := S_rec (fun l => X₂ l - X₁ l) i
  simp only at hr
  rw [T_eq, show X₁ i + Real.log (S (fun l => X₂ l - X₁ l) i / S (fun l => X₂ l - X₁ l) (i+1))
      - X₂ i = -(X₂ i - X₁ i) + Real.log (S (fun l => X₂ l - X₁ l) i /
        S (fun l => X₂ l - X₁ l) (i+1)) by ring]
  rw [Real.exp_add, Real.exp_log (div_pos h1 h2), Real.exp_neg, hr]
  field_simp
  ring

theorem part1 (X₁ X₂ : ZMod N → ℝ) (hs : ∑ i, X₁ i ≠ ∑ i, X₂ i) :
    InR (T X₁ X₂) X₂ ∧ ∑ i, T X₁ X₂ i = ∑ i, X₁ i ∧ L (T X₁ X₂) X₂ = X₁ := by
  have hσ : ∑ k, (X₂ k - X₁ k) = ∑ k, X₂ k - ∑ k, X₁ k := Finset.sum_sub_distrib _ _
  refine ⟨?_, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hs with h | h
    · left; intro i
      have hk := key1 X₁ X₂ i
      have hp := S_pos (fun l => X₂ l - X₁ l) (i+1)
      have he : 1 < Real.exp (∑ k, (X₂ k - X₁ k)) := by have h0 := Real.exp_lt_exp.mpr (show (0:ℝ) < ∑ k, (X₂ k - X₁ k) by linarith); rwa [Real.exp_zero] at h0
      have hn : (1 - Real.exp (∑ k, (X₂ k - X₁ k))) / S (fun l => X₂ l - X₁ l) (i+1) < 0 :=
        div_neg_of_neg_of_pos (by linarith) hp
      have hlt : Real.exp (T X₁ X₂ i - X₂ i) < 1 := by rw [hk]; linarith
      have := Real.exp_lt_exp.mp (show Real.exp (T X₁ X₂ i - X₂ i) < Real.exp 0 by rwa [Real.exp_zero])
      linarith
    · right; intro i
      have hk := key1 X₁ X₂ i
      have hp := S_pos (fun l => X₂ l - X₁ l) (i+1)
      have he : Real.exp (∑ k, (X₂ k - X₁ k)) < 1 := by have h0 := Real.exp_lt_exp.mpr (show ∑ k, (X₂ k - X₁ k) < 0 by linarith); rwa [Real.exp_zero] at h0
      have hn : 0 < (1 - Real.exp (∑ k, (X₂ k - X₁ k))) / S (fun l => X₂ l - X₁ l) (i+1) :=
        div_pos (by linarith) hp
      have hlt : 1 < Real.exp (T X₁ X₂ i - X₂ i) := by rw [hk]; linarith
      have := Real.exp_lt_exp.mp (show Real.exp 0 < Real.exp (T X₁ X₂ i - X₂ i) by rwa [Real.exp_zero])
      linarith
  · rw [Fintype.sum_congr _ _ (T_eq X₁ X₂), Finset.sum_add_distrib]
    have : ∑ i, Real.log (S (fun l => X₂ l - X₁ l) i / S (fun l => X₂ l - X₁ l) (i+1)) = 0 := by
      rw [Fintype.sum_congr _ (fun i => Real.log (S (fun l => X₂ l - X₁ l) i) -
          Real.log (S (fun l => X₂ l - X₁ l) (i+1)))
        (fun i => Real.log_div (S_pos _ _).ne' (S_pos _ _).ne')]
      rw [Finset.sum_sub_distrib, sum_shift (fun i => Real.log (S (fun l => X₂ l - X₁ l) i)) 1]
      ring
    rw [this, add_zero]
  · funext i
    have hc : 1 - Real.exp (∑ k, (X₂ k - X₁ k)) ≠ 0 := by
      intro h0
      have : Real.exp (∑ k, (X₂ k - X₁ k)) = 1 := by linarith
      rw [Real.exp_eq_one_iff, hσ] at this
      exact hs (by linarith)
    have hk1 := key1 X₁ X₂ (i - 1)
    have hk2 := key1 X₁ X₂ i
    rw [sub_add_cancel] at hk1
    have hp1 := S_pos (fun l => X₂ l - X₁ l) i
    have hp2 := S_pos (fun l => X₂ l - X₁ l) (i+1)
    show T X₁ X₂ i + Real.log ((1 - Real.exp (T X₁ X₂ (i - 1) - X₂ (i - 1))) /
      (1 - Real.exp (T X₁ X₂ i - X₂ i))) = X₁ i
    rw [hk1, hk2, T_eq]
    have hr : (1 - (1 + (1 - Real.exp (∑ k, (X₂ k - X₁ k))) / S (fun l => X₂ l - X₁ l) i)) /
        (1 - (1 + (1 - Real.exp (∑ k, (X₂ k - X₁ k))) / S (fun l => X₂ l - X₁ l) (i+1))) =
        S (fun l => X₂ l - X₁ l) (i+1) / S (fun l => X₂ l - X₁ l) i := by
      rw [show ∀ a b : ℝ, 1 - (1 + a / b) = -(a / b) from fun a b => by ring,
        show ∀ a b : ℝ, 1 - (1 + a / b) = -(a / b) from fun a b => by ring, neg_div_neg_eq]
      field_simp
    rw [hr, Real.log_div hp1.ne' hp2.ne', Real.log_div hp2.ne' hp1.ne']
    ring


noncomputable def A (U₁ U₂ : ZMod N → ℝ) (k : ZMod N) : ℝ := 1 - Real.exp (U₁ k - U₂ k)

theorem A_pos (U₁ U₂ : ZMod N → ℝ) (h : InR U₁ U₂) (p q : ZMod N) : 0 < A U₁ U₂ p / A U₁ U₂ q := by
  unfold A
  rcases h with h | h
  · have hp : Real.exp (U₁ p - U₂ p) < 1 := by
      have h0 := Real.exp_lt_exp.mpr (show U₁ p - U₂ p < 0 by linarith [h p]); rwa [Real.exp_zero] at h0
    have hq : Real.exp (U₁ q - U₂ q) < 1 := by
      have h0 := Real.exp_lt_exp.mpr (show U₁ q - U₂ q < 0 by linarith [h q]); rwa [Real.exp_zero] at h0
    exact div_pos (by linarith) (by linarith)
  · have hp : 1 < Real.exp (U₁ p - U₂ p) := by
      have h0 := Real.exp_lt_exp.mpr (show 0 < U₁ p - U₂ p by linarith [h p]); rwa [Real.exp_zero] at h0
    have hq : 1 < Real.exp (U₁ q - U₂ q) := by
      have h0 := Real.exp_lt_exp.mpr (show 0 < U₁ q - U₂ q by linarith [h q]); rwa [Real.exp_zero] at h0
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)

theorem A_ne (U₁ U₂ : ZMod N → ℝ) (h : InR U₁ U₂) (p : ZMod N) : A U₁ U₂ p ≠ 0 := by
  intro h0
  have := A_pos U₁ U₂ h p p
  rw [h0] at this; simp at this

theorem L_eq (U₁ U₂ : ZMod N → ℝ) (h : InR U₁ U₂) (i : ZMod N) :
    L U₁ U₂ i = U₁ i + (Real.log (A U₁ U₂ (i-1)) - Real.log (A U₁ U₂ i)) := by
  show U₁ i + Real.log (A U₁ U₂ (i-1) / A U₁ U₂ i) = _
  rw [Real.log_div (A_ne U₁ U₂ h _) (A_ne U₁ U₂ h _)]

theorem L_sum (U₁ U₂ : ZMod N → ℝ) (h : InR U₁ U₂) : ∑ i, L U₁ U₂ i = ∑ i, U₁ i := by
  rw [Fintype.sum_congr _ _ (L_eq U₁ U₂ h), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sum_shift' (fun i => Real.log (A U₁ U₂ i)) 1]
  ring

theorem sum_ne (U₁ U₂ : ZMod N → ℝ) (h : InR U₁ U₂) : ∑ i, U₁ i ≠ ∑ i, U₂ i := by
  rcases h with h | h
  · exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)).ne
  · exact (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)).ne'

theorem E2 (U₁ U₂ : ZMod N → ℝ) (h : InR U₁ U₂) (i : ZMod N) (m : ℕ) :
    E (fun l => U₂ l - L U₁ U₂ l) i m =
      Real.exp (∑ l ∈ Finset.range m, (U₂ (i + (l : ZMod N)) - U₁ (i + (l : ZMod N)))) *
        (A U₁ U₂ (i + (m : ZMod N) - 1) / A U₁ U₂ (i - 1)) := by
  unfold E
  have hsum : ∑ l ∈ Finset.range m, (U₂ (i + (l : ZMod N)) - L U₁ U₂ (i + (l : ZMod N))) =
      ∑ l ∈ Finset.range m, (U₂ (i + (l : ZMod N)) - U₁ (i + (l : ZMod N))) +
        (Real.log (A U₁ U₂ (i + (m : ZMod N) - 1)) - Real.log (A U₁ U₂ (i - 1))) := by
    have := Finset.sum_range_sub (fun l : ℕ => Real.log (A U₁ U₂ (i + (l : ZMod N) - 1))) m
    simp only [Nat.cast_zero, add_zero] at this
    rw [← this, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [L_eq U₁ U₂ h]
    have e : i + ((l + 1 : ℕ) : ZMod N) - 1 = i + (l : ZMod N) := by push_cast; ring
    rw [e]
    ring
  rw [hsum, Real.exp_add, Real.exp_sub, Real.exp_log_eq_abs (A_ne U₁ U₂ h _),
    Real.exp_log_eq_abs (A_ne U₁ U₂ h _), ← abs_div, abs_of_pos (A_pos U₁ U₂ h _ _)]

theorem S2 (U₁ U₂ : ZMod N → ℝ) (h : InR U₁ U₂) (i : ZMod N) :
    S (fun l => U₂ l - L U₁ U₂ l) i =
      (Real.exp (∑ k, (U₂ k - U₁ k)) - 1) / A U₁ U₂ (i - 1) := by
  set Q : ℕ → ℝ := fun m =>
    Real.exp (∑ l ∈ Finset.range m, (U₂ (i + (l : ZMod N)) - U₁ (i + (l : ZMod N)))) with hQ
  have hterm : ∀ m : ℕ, E (fun l => U₂ l - L U₁ U₂ l) i (m+1) =
      (Q (m+1) - Q m) / A U₁ U₂ (i - 1) := by
    intro m
    rw [E2 U₁ U₂ h]
    have e : i + ((m + 1 : ℕ) : ZMod N) - 1 = i + (m : ZMod N) := by push_cast; ring
    rw [e]
    have hQs : Q (m+1) = Q m * Real.exp (U₂ (i + (m : ZMod N)) - U₁ (i + (m : ZMod N))) := by
      simp only [hQ]
      rw [Finset.sum_range_succ, Real.exp_add]
    change Q (m+1) * (A U₁ U₂ (i + (m : ZMod N)) / A U₁ U₂ (i - 1)) = (Q (m+1) - Q m) / A U₁ U₂ (i - 1)
    rw [← mul_div_assoc]
    congr 1
    rw [hQs]
    unfold A
    rw [show U₁ (i + (m : ZMod N)) - U₂ (i + (m : ZMod N)) =
      -(U₂ (i + (m : ZMod N)) - U₁ (i + (m : ZMod N))) by ring, Real.exp_neg]
    have := Real.exp_pos (U₂ (i + (m : ZMod N)) - U₁ (i + (m : ZMod N)))
    field_simp
  rw [S_eq, Finset.sum_congr rfl (fun m _ => hterm m), ← Finset.sum_div,
    Finset.sum_range_sub Q N]
  congr 1
  simp only [hQ]
  rw [fullsum i (fun k => U₂ k - U₁ k)]
  simp

theorem part2 (U₁ U₂ : ZMod N → ℝ) (h : InR U₁ U₂) :
    ∑ i, L U₁ U₂ i = ∑ i, U₁ i ∧ ∑ i, L U₁ U₂ i ≠ ∑ i, U₂ i ∧ T (L U₁ U₂) U₂ = U₁ := by
  refine ⟨L_sum U₁ U₂ h, by rw [L_sum U₁ U₂ h]; exact sum_ne U₁ U₂ h, ?_⟩
  funext i
  have hc : Real.exp (∑ k, (U₂ k - U₁ k)) - 1 ≠ 0 := by
    intro h0
    have : Real.exp (∑ k, (U₂ k - U₁ k)) = 1 := by linarith
    rw [Real.exp_eq_one_iff, Finset.sum_sub_distrib] at this
    exact sum_ne U₁ U₂ h (by linarith)
  rw [T_eq, S2 U₁ U₂ h, S2 U₁ U₂ h, add_sub_cancel_right, L_eq U₁ U₂ h]
  have ha1 := A_ne U₁ U₂ h (i - 1)
  have ha2 := A_ne U₁ U₂ h i
  rw [show (Real.exp (∑ k, (U₂ k - U₁ k)) - 1) / A U₁ U₂ (i - 1) /
      ((Real.exp (∑ k, (U₂ k - U₁ k)) - 1) / A U₁ U₂ i) = A U₁ U₂ i / A U₁ U₂ (i - 1) by
    field_simp]
  rw [Real.log_div ha2 ha1]
  ring

end P2409

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_03613.main := by
  intro N _
  exact ⟨fun X₁ X₂ hs => P2409.part1 X₁ X₂ hs, fun U₁ U₂ h => P2409.part2 U₁ U₂ h⟩
