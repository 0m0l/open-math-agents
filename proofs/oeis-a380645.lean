import OMAStatements.S_oeis_a380645
import Mathlib
-- Credit: @pankajarm

namespace OMA.X127w3
open OMA.S_oeis_a380645

def G (w : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, h, g => if h = g then 1 else 0
  | t+1, h, g => (if g = 0 then 0 else G w t h (g-1)) + w g * G w t h (g+1)

lemma G_zero_of_lt (w : ℕ → ℕ) : ∀ t h g, h + t < g → G w t h g = 0 := by
  intro t
  induction t with
  | zero => intro h g hg; simp [G]; omega
  | succ t ih =>
    intro h g hg
    simp only [G]
    rw [ih h (g-1) (by omega), ih h (g+1) (by omega)]
    simp

lemma G_parity (w : ℕ → ℕ) : ∀ t h g, (t + h + g) % 2 = 1 → G w t h g = 0 := by
  intro t
  induction t with
  | zero => intro h g hg; simp [G]; omega
  | succ t ih =>
    intro h g hg
    simp only [G]
    rw [ih h (g+1) (by omega)]
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · simp [h0]
    · rw [ih h (g-1) (by omega)]; simp

lemma G_diag (w : ℕ → ℕ) : ∀ t, G w t 0 t = 1 := by
  intro t
  induction t with
  | zero => simp [G]
  | succ t ih =>
    simp only [G]
    rw [G_zero_of_lt w t 0 (t+1+1) (by omega)]
    simp [ih]

lemma G_add (w : ℕ → ℕ) (s h B : ℕ) (hB : h + s < B) :
    ∀ t g, G w (s+t) h g = ∑ k ∈ Finset.range B, G w s h k * G w t k g := by
  intro t
  induction t with
  | zero =>
    intro g
    simp only [G, add_zero, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    split_ifs with hg
    · rfl
    · exact G_zero_of_lt w s h g (by simp at hg; omega)
  | succ t ih =>
    intro g
    rw [show s + (t+1) = (s+t)+1 by ring]
    simp only [G]
    rw [ih (g+1)]
    split_ifs with hg
    · simp [Finset.mul_sum, mul_left_comm]
    · rw [ih (g-1), Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring

lemma G_one (w : ℕ → ℕ) (h k : ℕ) :
    G w 1 h k = (if k = h + 1 then 1 else 0) + (if k + 1 = h then w k else 0) := by
  simp only [G]
  congr 1
  · split_ifs <;> omega
  · split_ifs <;> first | omega | simp_all

lemma G_succ_left (w : ℕ → ℕ) (t h g : ℕ) :
    G w (t+1) h g = G w t (h+1) g + (if h = 0 then 0 else w (h-1) * G w t (h-1) g) := by
  rw [show t + 1 = 1 + t by ring, G_add w 1 h (h+2) (by omega)]
  simp only [G_one, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq' (Finset.range (h+2)) (h+1)]
  simp only [Finset.mem_range, show h + 1 < h + 2 by omega, if_true]
  congr 1
  rcases Nat.eq_zero_or_pos h with h0 | h0
  · subst h0; simp
  · rw [if_neg (by omega)]
    rw [Finset.sum_eq_single (h-1)]
    · rw [if_pos (by omega)]
    · intro b _ hb; rw [if_neg (by omega)]
    · intro hb; simp at hb; omega

def Wt (w : ℕ → ℕ) (h : ℕ) : ℕ := ∏ i ∈ Finset.range h, w i

lemma G_rev (w : ℕ → ℕ) : ∀ t h g, Wt w h * G w t g h = Wt w g * G w t h g := by
  intro t
  induction t with
  | zero =>
    intro h g
    simp only [G]
    by_cases e : h = g
    · subst e; rfl
    · rw [if_neg (Ne.symm e), if_neg e]; simp
  | succ t ih =>
    intro h g
    rw [G_succ_left w t h g]
    simp only [G]
    rcases Nat.eq_zero_or_pos h with h0 | h0
    · subst h0
      have e := ih 1 g
      simp only [Wt, Finset.prod_range_succ, Finset.prod_range_zero, one_mul] at e ⊢
      simp only [if_true, zero_add, mul_zero, add_zero]
      rw [← e]
    · obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
      have e1 := ih k g
      have e2 := ih (k+2) g
      simp only [show k + 1 - 1 = k by omega, show k + 1 + 1 = k + 2 by omega,
        show k + 1 ≠ 0 by omega, if_false] at e1 e2 ⊢
      have W1 : Wt w (k+1) = Wt w k * w k := Finset.prod_range_succ _ _
      have W2 : Wt w (k+2) = Wt w (k+1) * w (k+1) := Finset.prod_range_succ _ _
      calc Wt w (k + 1) * (G w t g k + w (k + 1) * G w t g (k + 2))
          = w k * (Wt w k * G w t g k) + Wt w (k+2) * G w t g (k + 2) := by
            rw [W2, W1]; ring
        _ = Wt w g * (G w t (k + 2) g + w k * G w t k g) := by
            rw [e1, e2]; ring

def stepOK {L B : ℕ} (p : Fin (L+1) → Fin (B+1)) : Prop :=
  ∀ i : Fin L, (p i.succ).val = (p i.castSucc).val + 1 ∨ (p i.castSucc).val = (p i.succ).val + 1

def wtp (w : ℕ → ℕ) {L B : ℕ} (p : Fin (L+1) → Fin (B+1)) : ℕ :=
  ∏ i : Fin L, (if (p i.succ).val < (p i.castSucc).val then w (p i.succ).val else 1)

instance stepOK_dec {L B : ℕ} (p : Fin (L+1) → Fin (B+1)) : Decidable (stepOK p) := by
  unfold stepOK; infer_instance

def S (w : ℕ → ℕ) (B L h : ℕ) : ℕ :=
  ∑ p : Fin (L+1) → Fin (B+1),
    if (p 0).val = 0 ∧ (p (Fin.last L)).val = h ∧ stepOK p then wtp w p else 0

lemma S_gt (w : ℕ → ℕ) (B L h : ℕ) (hh : B < h) : S w B L h = 0 := by
  unfold S
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [if_neg]
  rintro ⟨-, h2, -⟩
  have := (p (Fin.last L)).isLt
  omega

lemma S_zero (w : ℕ → ℕ) (B h : ℕ) : S w B 0 h = if h = 0 then 1 else 0 := by
  unfold S
  rw [Fintype.sum_eq_single (fun _ => (0 : Fin (B+1)))]
  · simp [stepOK, wtp]
    split_ifs <;> omega
  · intro p hp
    rw [if_neg]
    rintro ⟨h1, -, -⟩
    apply hp
    funext i
    obtain rfl : i = 0 := Fin.ext (by have := i.isLt; omega)
    exact Fin.ext h1

lemma snoc_stepOK {L B : ℕ} (q : Fin (L+1) → Fin (B+1)) (x : Fin (B+1)) :
    stepOK (Fin.snoc q x : Fin (L+2) → Fin (B+1)) ↔ stepOK q ∧
      (x.val = (q (Fin.last L)).val + 1 ∨ (q (Fin.last L)).val = x.val + 1) := by
  unfold stepOK
  rw [Fin.forall_fin_succ']
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

lemma snoc_wtp (w : ℕ → ℕ) {L B : ℕ} (q : Fin (L+1) → Fin (B+1)) (x : Fin (B+1)) :
    wtp w (Fin.snoc q x : Fin (L+2) → Fin (B+1)) = wtp w q *
      (if x.val < (q (Fin.last L)).val then w x.val else 1) := by
  unfold wtp
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

lemma snoc_zero' {L B : ℕ} (q : Fin (L+1) → Fin (B+1)) (x : Fin (B+1)) :
    (Fin.snoc q x : Fin (L+2) → Fin (B+1)) 0 = q 0 := by
  rw [← Fin.castSucc_zero, Fin.snoc_castSucc]

lemma S_succ (w : ℕ → ℕ) (B L h : ℕ) (hh : h ≤ B) :
    S w B (L+1) h = (if h = 0 then 0 else S w B L (h-1)) + w h * S w B L (h+1) := by
  unfold S
  rw [← (Fin.snocEquiv fun _ : Fin (L+2) => Fin (B+1)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  have hE : ∀ (x : Fin (B+1)) (y : Fin (L+1) → Fin (B+1)),
      (Fin.snocEquiv fun _ : Fin (L+2) => Fin (B+1)) (x, y) = Fin.snoc y x := fun _ _ => rfl
  simp only [hE, snoc_zero', Fin.snoc_last, snoc_stepOK, snoc_wtp]
  have key : ∀ q : Fin (L+1) → Fin (B+1),
      (∑ x : Fin (B+1), if (q 0).val = 0 ∧ x.val = h ∧ stepOK q ∧
        (x.val = (q (Fin.last L)).val + 1 ∨ (q (Fin.last L)).val = x.val + 1) then
        wtp w q * (if x.val < (q (Fin.last L)).val then w x.val else 1) else 0) =
      (if h = 0 then 0 else
        (if (q 0).val = 0 ∧ (q (Fin.last L)).val = h - 1 ∧ stepOK q then wtp w q else 0)) +
      w h * (if (q 0).val = 0 ∧ (q (Fin.last L)).val = h + 1 ∧ stepOK q then wtp w q else 0) := by
    intro q
    rw [Fintype.sum_eq_single (⟨h, by omega⟩ : Fin (B+1))]
    · simp only
      by_cases c0 : (q 0).val = 0 <;> by_cases cs : stepOK q <;> simp only [c0, cs, true_and,
        and_true, false_and, and_false, if_false, mul_zero, add_zero] <;>
        by_cases ch : h = 0 <;> simp only [ch, if_true, if_false, zero_add] <;>
        split_ifs <;> (try simp only [false_or] at *) <;> first | omega | ring | skip
    · intro x hx
      rw [if_neg]
      rintro ⟨-, h2, -⟩
      exact hx (Fin.ext h2)
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  split_ifs
  · simp
  · rfl

lemma S_eq_G (w : ℕ → ℕ) (B : ℕ) : ∀ L h, L + h ≤ 2 * B → S w B L h = G w L 0 h := by
  intro L
  induction L with
  | zero =>
    intro h _
    rw [S_zero]; simp only [G]
    split_ifs <;> omega
  | succ L ih =>
    intro h hL
    by_cases hB : B < h
    · rw [S_gt w B _ h hB, G_zero_of_lt w _ 0 h (by omega)]
    · rw [S_succ w B L h (by omega)]
      simp only [G]
      rw [ih (h+1) (by omega)]
      congr 1
      split_ifs
      · rfl
      · exact ih (h-1) (by omega)

lemma moment_eq (a : ℕ → ℕ) (n : ℕ) : moment a n = G (weight a) (2*n) 0 0 := by
  rw [← S_eq_G (weight a) n (2*n) 0 (by omega)]
  unfold moment S
  refine Finset.sum_congr rfl fun p _ => ?_
  have hiff : IsDyck p ↔ ((p 0).val = 0 ∧ (p (Fin.last (2*n))).val = 0 ∧ stepOK p) := by
    unfold IsDyck stepOK
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨by rw [h1]; rfl, by rw [h2]; rfl, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨Fin.ext h1, Fin.ext h2, h3⟩
  by_cases hd : IsDyck p
  · rw [if_pos hd, if_pos (hiff.mp hd)]; rfl
  · rw [if_neg hd, if_neg (fun h => hd (hiff.mpr h))]

lemma G_congr (w w' : ℕ → ℕ) : ∀ t g, (∀ x, 2*x+2 ≤ t+g → w x = w' x) →
    G w t 0 g = G w' t 0 g := by
  intro t
  induction t with
  | zero => intro g _; rfl
  | succ t ih =>
    intro g hw
    simp only [G]
    rw [ih (g+1) (fun x hx => hw x (by omega))]
    congr 1
    · split_ifs
      · rfl
      · exact ih (g-1) (fun x hx => hw x (by omega))
    · by_cases hg : g + 1 ≤ t
      · rw [hw g (by omega)]
      · rw [G_zero_of_lt w' t 0 (g+1) (by omega)]; simp

lemma weight_idx (h : ℕ) (hh : h ≠ 0) : 1 + (h - 2 ^ h.log2) ≤ h := by
  have h1 := Nat.log2_self_le hh
  have h2 : 1 ≤ 2 ^ h.log2 := Nat.one_le_two_pow
  omega

def Aseq : ℕ → ℕ
  | n => G (weight (fun k => if _hk : k < n then Aseq k else 0)) (2*n) 0 0

lemma Aseq_eq (n : ℕ) : Aseq n = G (weight Aseq) (2*n) 0 0 := by
  conv_lhs => rw [Aseq]
  apply G_congr
  intro x hx
  unfold weight
  split_ifs with h0
  · rfl
  · exact dif_pos (by have := weight_idx x h0; omega)

lemma G_pos (w : ℕ → ℕ) (hw : w 0 = 1) : ∀ m, 1 ≤ G w (2*m) 0 0 := by
  intro m
  induction m with
  | zero => simp [G]
  | succ m ih =>
    rw [show 2 * (m+1) = (2*m+1)+1 by ring]
    simp only [G, if_true, zero_add, hw, one_mul]
    simp only [one_ne_zero, if_false, Nat.sub_self]
    omega

lemma Aseq_pos (m : ℕ) : 1 ≤ Aseq m := by
  rw [Aseq_eq]; exact G_pos _ (by simp [weight]) m

lemma weight_pos (h : ℕ) : 1 ≤ weight Aseq h := by
  unfold weight; split_ifs
  · rfl
  · exact Aseq_pos _

def wv (x : ℕ) : ℕ := if x = 3 then 2 else 1

lemma Aseq_val (n : ℕ) (hn : n ≤ 5) (h1 : n ≥ 2 → Aseq 1 = 1) (h2 : n ≥ 4 → Aseq 2 = 2) :
    Aseq n = G wv (2*n) 0 0 := by
  rw [Aseq_eq]
  apply G_congr
  intro x hx
  have hx4 : x ≤ 4 := by omega
  have l1 : Nat.log2 1 = 0 := by decide
  have l2 : Nat.log2 2 = 1 := by decide
  have l3 : Nat.log2 3 = 1 := by decide
  have l4 : Nat.log2 4 = 2 := by decide
  interval_cases x <;> simp [weight, wv, l1, l2, l3, l4]
  · exact h1 (by omega)
  · exact h1 (by omega)
  · exact h2 (by omega)
  · exact h1 (by omega)

lemma Aseq_vals : Aseq 0 = 1 ∧ Aseq 1 = 1 ∧ Aseq 2 = 2 ∧ Aseq 3 = 5 ∧ Aseq 4 = 15 ∧
    Aseq 5 = 52 := by
  have e0 : Aseq 0 = 1 := by rw [Aseq_val 0 (by omega) (by omega) (by omega)]; decide
  have e1 : Aseq 1 = 1 := by rw [Aseq_val 1 (by omega) (by omega) (by omega)]; decide
  have e2 : Aseq 2 = 2 := by rw [Aseq_val 2 (by omega) (fun _ => e1) (by omega)]; decide
  have e3 : Aseq 3 = 5 := by rw [Aseq_val 3 (by omega) (fun _ => e1) (by omega)]; decide
  have e4 : Aseq 4 = 15 := by rw [Aseq_val 4 (by omega) (fun _ => e1) (fun _ => e2)]; decide
  have e5 : Aseq 5 = 52 := by rw [Aseq_val 5 (by omega) (fun _ => e1) (fun _ => e2)]; decide
  exact ⟨e0, e1, e2, e3, e4, e5⟩

lemma sum_range_double (f : ℕ → ℕ) (n : ℕ) :
    ∑ k ∈ Finset.range (2*n), f k = ∑ m ∈ Finset.range n, (f (2*m) + f (2*m+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n+1) = 2*n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

lemma Wt_zero (w : ℕ → ℕ) : Wt w 0 = 1 := by simp [Wt]

lemma entry (w : ℕ → ℕ) (n i j r : ℕ) (hi : i < n) (hr : r ≤ 1) :
    G w ((2*i+r) + (2*j+r)) 0 0 = ∑ m ∈ Finset.range n,
      G w (2*i+r) 0 (2*m+r) * Wt w (2*m+r) * G w (2*j+r) 0 (2*m+r) := by
  rw [G_add w (2*i+r) 0 (2*n) (by omega), sum_range_double]
  refine Finset.sum_congr rfl fun m _ => ?_
  have rv : ∀ k, G w (2*j+r) k 0 = Wt w k * G w (2*j+r) 0 k := by
    intro k; have := G_rev w (2*j+r) k 0; rw [Wt_zero, one_mul] at this; exact this.symm
  rw [rv, rv]
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · rw [G_parity w (2*i+0) 0 (2*m+1) (by omega)]; simp; ring
  · rw [G_parity w (2*i+1) 0 (2*m) (by omega)]; simp; ring

lemma hankel_eq (a : ℕ → ℕ) (ha : ∀ m, a m = G (weight a) (2*m) 0 0) (r : ℕ) (hr : r ≤ 1)
    (n : ℕ) : hankel a r n = ∏ m ∈ Finset.range n, ((Wt (weight a) (2*m+r) : ℕ) : ℤ) := by
  unfold hankel
  set w := weight a with hwdef
  let Lm : Matrix (Fin n) (Fin n) ℤ := fun i m => (G w (2*i.val+r) 0 (2*m.val+r) : ℤ)
  have hM : (fun i j : Fin n => (a (r + i.val + j.val) : ℤ)) =
      Lm * Matrix.diagonal (fun m : Fin n => (Wt w (2*m.val+r) : ℤ)) * Lm.transpose := by
    ext i j
    rw [Matrix.mul_apply]
    rw [ha, show 2 * (r + i.val + j.val) = (2*i.val+r) + (2*j.val+r) by omega,
      entry w n i.val j.val r i.isLt hr]
    push_cast
    rw [← Fin.sum_univ_eq_sum_range (fun m => (G w (2*i.val+r) 0 (2*m+r) : ℤ) *
      (Wt w (2*m+r) : ℤ) * (G w (2*j.val+r) 0 (2*m+r) : ℤ)) n]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Matrix.mul_diagonal]; rfl
  have hL : Lm.IsLowerTriangular := by
    intro i j hij
    have : i < j := hij
    simp only [Lm]
    rw [G_zero_of_lt w _ 0 _ (by have : i.val < j.val := this; omega)]
    simp
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Matrix.det_of_isLowerTriangular Lm hL]
  have hd : ∀ i : Fin n, Lm i i = 1 := by
    intro i; simp only [Lm]; rw [G_diag]; simp
  simp only [hd, Finset.prod_const_one, one_mul, mul_one]
  exact Fin.prod_univ_eq_prod_range (fun m => (Wt w (2*m+r) : ℤ)) n

lemma Wt_even (w : ℕ → ℕ) (m : ℕ) :
    Wt w (2*m) = ∏ i ∈ Finset.range m, (w (2*i) * w (2*i+1)) := by
  induction m with
  | zero => simp [Wt]
  | succ m ih =>
    rw [show 2 * (m+1) = 2*m+1+1 by ring]
    unfold Wt at *
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, Finset.prod_range_succ]
    ring

lemma Wt_odd (w : ℕ → ℕ) (m : ℕ) :
    Wt w (2*m+1) = w 0 * ∏ i ∈ Finset.range m, (w (2*i+1) * w (2*i+2)) := by
  induction m with
  | zero => simp [Wt]
  | succ m ih =>
    rw [show 2 * (m+1) + 1 = 2*m+1+1+1 by ring]
    unfold Wt at *
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, Finset.prod_range_succ]
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring]
    ring

lemma prodTri (c : ℕ → ℕ) (n : ℕ) :
    ∏ m ∈ Finset.range n, ∏ i ∈ Finset.range m, c i =
      ∏ i ∈ Finset.range (n-1), c i ^ (n-1-i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [show k + 1 - 1 = k by omega, show k + 1 + 1 - 1 = k + 1 by omega]
      rw [Finset.prod_range_succ (fun i => c i ^ (k + 1 - i)), Finset.prod_range_succ c,
        show k + 1 - k = 1 by omega, pow_one, ← mul_assoc, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have : i < k := Finset.mem_range.mp hi
      rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ]

lemma Wt_pos (k : ℕ) : 0 < Wt (weight Aseq) k :=
  Finset.prod_pos fun i _ => weight_pos i

theorem solution' : type_of% @OMA.S_oeis_a380645.main := by
  refine ⟨Aseq, fun n => (Aseq_eq n).trans (moment_eq Aseq n).symm, Aseq_vals.1, Aseq_vals.2.1,
    Aseq_vals.2.2.1, Aseq_vals.2.2.2.1, Aseq_vals.2.2.2.2.1, Aseq_vals.2.2.2.2.2, fun n => ?_⟩
  have h0 := hankel_eq Aseq Aseq_eq 0 (by omega) n
  have h1 := hankel_eq Aseq Aseq_eq 1 (by omega) n
  simp only [add_zero] at h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]
    simp only [Wt_even]
    rw [← Nat.cast_prod, prodTri]
    push_cast; rfl
  · rw [h1]
    simp only [Wt_odd]
    rw [← Nat.cast_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, prodTri]
    push_cast; rfl
  · rw [h0]
    exact Finset.prod_pos fun m _ => by exact_mod_cast Wt_pos _
  · rw [h1]
    exact Finset.prod_pos fun m _ => by exact_mod_cast Wt_pos _

end OMA.X127w3

theorem OMA.solution : type_of% @OMA.S_oeis_a380645.main := OMA.X127w3.solution'
