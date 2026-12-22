import OMAStatements.S_mo_141686
import Mathlib

open Finset


namespace D3G

def G (Z a : ℕ) : ℕ := ∑ u ∈ range a, min u (Z - 1 - u)

theorem G_succ (Z a : ℕ) : G Z (a+1) = G Z a + min a (Z - 1 - a) := by
  simp [G, sum_range_succ]

theorem G_mono (Z : ℕ) {a b : ℕ} (h : a ≤ b) : G Z a ≤ G Z b := by
  unfold G
  exact sum_le_sum_of_subset (range_mono h)

theorem G_diag_add_two (Z : ℕ) : G (Z+2) (Z+2) = G Z Z + Z := by
  unfold G
  rw [sum_range_succ', sum_range_succ]
  have : ∀ u ∈ range Z, min (u+1) (Z + 2 - 1 - (u+1)) = min u (Z - 1 - u) + 1 := by
    intro u hu
    simp only [mem_range] at hu
    omega
  rw [sum_congr rfl this, sum_add_distrib]
  simp

theorem G_diag_le (Z : ℕ) : 4 * G Z Z ≤ Z^2 := by
  induction Z using Nat.strong_induction_on with
  | _ Z ih =>
    match Z, ih with
    | 0, _ => simp [G]
    | 1, _ => simp [G]
    | k+2, ih =>
      rw [G_diag_add_two]
      have := ih k (by omega)
      nlinarith

theorem chain_fwd (n : ℕ) (b w : ℕ → ℕ) (i s : ℕ)
    (h0 : ∀ t, i < t → t < i + s → b t + w t ≤ n)
    (h1 : ∀ t, i ≤ t → t < i + s → b t + w (t+1) ≤ n) :
    ∀ k, k < s → b i + w (i+1+k) ≤ n + ∑ t ∈ range k, (n - b (i+1+t) - w (i+1+t)) := by
  intro k
  induction k with
  | zero =>
    intro hs
    simpa using h1 i le_rfl (by omega)
  | succ k ih =>
    intro hs
    have ih' := ih (by omega)
    have e : i + 1 + (k+1) = (i+1+k) + 1 := by omega
    rw [e, sum_range_succ]
    have a1 := h1 (i+1+k) (by omega) (by omega)
    have a0 := h0 (i+1+k) (by omega) (by omega)
    omega

theorem chain_bwd (n : ℕ) (b w : ℕ → ℕ) (j s : ℕ)
    (h0 : ∀ t, j < t → t < j + s → b t + w t ≤ n)
    (h2 : ∀ t, j ≤ t → t < j + s → w t + b (t+1) ≤ n) :
    ∀ k, k < s → b (j+1+k) + w j ≤ n + ∑ t ∈ range k, (n - b (j+1+t) - w (j+1+t)) := by
  intro k
  induction k with
  | zero =>
    intro hs
    have := h2 j le_rfl (by omega)
    simp only [add_zero, range_zero, sum_empty]
    omega
  | succ k ih =>
    intro hs
    have ih' := ih (by omega)
    have e : j + 1 + (k+1) = (j+1+k) + 1 := by omega
    rw [e, sum_range_succ]
    have a2 := h2 (j+1+k) (by omega) (by omega)
    have a0 := h0 (j+1+k) (by omega) (by omega)
    omega

/-- one-sided potential bound for the open grid -/
theorem path1D (n s : ℕ) (b w : ℕ → ℕ) (hb0 : b 0 = n)
    (h0 : ∀ t ≤ s, b t + w t ≤ n)
    (h1 : ∀ t < s, b t + w (t+1) ≤ n) (h2 : ∀ t < s, w t + b (t+1) ≤ n)
    (hW : ∀ t ≤ s, w t < n)
    (hfree : ∀ t < s, ¬ ((1 ≤ b t ∧ 1 ≤ w t ∧ b t + w t = n) ∧
        (1 ≤ b (t+1) ∧ 1 ≤ w (t+1) ∧ b (t+1) + w (t+1) = n))) :
    ∑ t ∈ range s, w (t+1) ≤ (∑ t ∈ range s, (n - b (t+1) - w (t+1)))^2 := by
  have chain : ∀ r, r < s → w (r+1) ≤ ∑ t ∈ range r, (n - b (t+1) - w (t+1)) := by
    intro r hr
    have := chain_fwd n b w 0 s (fun t _ h => h0 t (by omega)) (fun t _ h => h1 t (by omega)) r hr
    have e1 : 0 + 1 + r = r + 1 := by omega
    rw [e1] at this
    have e2 : ∀ t ∈ range r, n - b (0+1+t) - w (0+1+t) = n - b (t+1) - w (t+1) := by
      intro t _
      rw [show 0 + 1 + t = t + 1 by omega]
    rw [sum_congr rfl e2] at this
    omega
  obtain ⟨P, hPd⟩ : ∃ P : ℕ → ℕ, P = fun r => ∑ t ∈ range r, w (t+1) := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A : ℕ → ℕ, A = fun r => ∑ t ∈ range r, (n - b (t+1) - w (t+1)) := ⟨_, rfl⟩
  have hP : ∀ r, P (r+1) = P r + w (r+1) := fun r => by rw [hPd]; exact sum_range_succ _ _
  have hA : ∀ r, A (r+1) = A r + (n - b (r+1) - w (r+1)) := fun r => by
    rw [hAd]; exact sum_range_succ _ _
  have hc' : ∀ r, r < s → w (r+1) ≤ A r := fun r hr => by rw [hAd]; exact chain r hr
  have inv : ∀ r, r ≤ s →
      P r + (if 1 ≤ r ∧ 1 ≤ n - b r - w r then A r else 0) ≤ (A r)^2 := by
    intro r
    induction r with
    | zero => intro _; simp [hPd, hAd]
    | succ r ih =>
      intro hr
      have ih' := ih (by omega)
      have hc := hc' r (by omega)
      rw [hP, hA]
      have hb := h0 (r+1) hr
      have hPr : P r ≤ A r ^ 2 := by split_ifs at ih' <;> omega
      by_cases hz : 1 ≤ n - b (r+1) - w (r+1)
      · rw [if_pos ⟨by omega, hz⟩]
        generalize n - b (r+1) - w (r+1) = z at *
        generalize P r = p at *
        generalize A r = a at *
        nlinarith
      · rw [if_neg (by omega)]
        have hz0 : n - b (r+1) - w (r+1) = 0 := by omega
        rw [hz0, add_zero, add_zero]
        by_cases hw : w (r+1) = 0
        · rw [hw, add_zero]
          exact hPr
        · have hWr := hW (r+1) hr
          have free1 : 1 ≤ b (r+1) ∧ 1 ≤ w (r+1) ∧ b (r+1) + w (r+1) = n := by omega
          rcases Nat.eq_zero_or_pos r with hr0 | hr0
          · subst hr0
            have := h1 0 (by omega)
            omega
          · have hzr : 1 ≤ n - b r - w r := by
              by_contra hcon
              have hbr := h0 r (by omega)
              have hWr' := hW r (by omega)
              have h1r := h1 r (by omega)
              have hfr := hfree r (by omega)
              apply hfr
              refine ⟨?_, free1⟩
              omega
            rw [if_pos ⟨hr0, hzr⟩] at ih'
            omega
  have := inv s le_rfl
  have e1 : P s = ∑ t ∈ range s, w (t+1) := by rw [hPd]
  have e2 : A s = ∑ t ∈ range s, (n - b (t+1) - w (t+1)) := by rw [hAd]
  rw [← e1, ← e2]
  omega

end D3G

namespace D3G

theorem cyc0 (L n : ℕ) (hL : 1 ≤ L) (b w : ℕ → ℕ) (hb0 : b 0 = n) (hbL : b L = n)
    (h0 : ∀ t ≤ L, b t + w t ≤ n) (h1 : ∀ t < L, b t + w (t+1) ≤ n)
    (h2 : ∀ t < L, w t + b (t+1) ≤ n)
    (hW : ∀ t ≤ L, w t < n) (hmix : ∀ t ≤ L, 1 ≤ b t → 1 ≤ w t → b t + w t < n) :
    4 * ∑ t ∈ range (L-1), w (t+1) ≤ (∑ t ∈ range (L-1), (n - b (t+1) - w (t+1)))^2 := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ t ∈ range (L-1), (n - b (t+1) - w (t+1)) := ⟨_, rfl⟩
  rw [← hZ]
  obtain ⟨P, hPd⟩ : ∃ P : ℕ → ℕ, P = fun r => ∑ t ∈ range r, w (t+1) := ⟨_, rfl⟩
  obtain ⟨A, hAd⟩ : ∃ A : ℕ → ℕ, A = fun r => ∑ t ∈ range r, (n - b (t+1) - w (t+1)) := ⟨_, rfl⟩
  have hP : ∀ r, P (r+1) = P r + w (r+1) := fun r => by rw [hPd]; exact sum_range_succ _ _
  have hA : ∀ r, A (r+1) = A r + (n - b (r+1) - w (r+1)) := fun r => by
    rw [hAd]; exact sum_range_succ _ _
  have fwd : ∀ r, r < L → w (r+1) ≤ A r := by
    intro r hr
    have := chain_fwd n b w 0 L (fun t _ h => h0 t (by omega)) (fun t _ h => h1 t (by omega)) r hr
    have e1 : 0 + 1 + r = r + 1 := by omega
    rw [e1] at this
    have e2 : ∀ t ∈ range r, n - b (0+1+t) - w (0+1+t) = n - b (t+1) - w (t+1) := by
      intro t _
      rw [show 0 + 1 + t = t + 1 by omega]
    rw [sum_congr rfl e2] at this
    rw [hAd]
    beta_reduce
    omega
  have bwd : ∀ r, r + 1 < L → w (r+1) + A r + (n - b (r+1) - w (r+1)) ≤ Z := by
    intro r hr
    have := chain_bwd n b w (r+1) (L - 1 - r) (fun t _ h => h0 t (by omega))
      (fun t h h' => h2 t (by omega)) (L - 2 - r) (by omega)
    have e1 : r + 1 + 1 + (L - 2 - r) = L := by omega
    rw [e1, hbL] at this
    have hsplit : Z = A (r+1) + ∑ t ∈ range (L - 2 - r), (n - b (r+1+1+t) - w (r+1+1+t)) := by
      rw [hZ, hAd]
      have e3 : L - 1 = (r + 1) + (L - 2 - r) := by omega
      rw [e3, sum_range_add]
      congr 1
      apply sum_congr rfl
      intro t _
      rw [show r + 1 + t + 1 = r + 1 + 1 + t by omega]
    rw [hA] at hsplit
    omega
  have inv : ∀ r, r ≤ L - 1 → P r ≤ G Z (A r) := by
    intro r
    induction r with
    | zero => intro _; simp [hPd, hAd, G]
    | succ r ih =>
      intro hr
      have ih' := ih (by omega)
      rw [hP, hA]
      have hb := h0 (r+1) (by omega)
      by_cases hz : 1 ≤ n - b (r+1) - w (r+1)
      · have f1 := fwd r (by omega)
        have b1 := bwd r (by omega)
        have g1 := G_succ Z (A r)
        have g2 := G_mono Z (show A r + 1 ≤ A r + (n - b (r+1) - w (r+1)) by omega)
        have hmin : w (r+1) ≤ min (A r) (Z - 1 - A r) := by
          apply le_min <;> omega
        omega
      · have hz0 : n - b (r+1) - w (r+1) = 0 := by omega
        rw [hz0, add_zero]
        have hw0 : w (r+1) = 0 := by
          have := hW (r+1) (by omega)
          have := hmix (r+1) (by omega)
          omega
        rw [hw0, add_zero]
        exact ih'
  have := inv (L-1) le_rfl
  have hAL : A (L-1) = Z := by rw [hAd, hZ]
  rw [hAL] at this
  have hPL : P (L-1) = ∑ t ∈ range (L-1), w (t+1) := by rw [hPd]
  rw [← hPL]
  have := G_diag_le Z
  omega

theorem sum_rot (L : ℕ) (f : ℕ → ℕ) (hp : ∀ t, f (t + L) = f t) (a : ℕ) :
    ∑ t ∈ range L, f (a + t) = ∑ t ∈ range L, f t := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [← ih]
    have e : ∑ t ∈ range L, f (a + 1 + t) = ∑ t ∈ range L, f (a + (t+1)) :=
      sum_congr rfl (fun t _ => by rw [show a + 1 + t = a + (t+1) by omega])
    rw [e]
    have h1 := sum_range_succ (fun t => f (a + t)) L
    have h2 := sum_range_succ' (fun t => f (a + t)) L
    have h3 : f (a + L) = f a := by rw [hp]
    simp only [add_zero] at h1 h2
    omega

theorem per_mod (L : ℕ) (f : ℕ → ℕ) (hp : ∀ t, f (t + L) = f t) (hL : 1 ≤ L) :
    ∀ t, f t = f (t % L) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases h : t < L
    · rw [Nat.mod_eq_of_lt h]
    · have e : t = (t - L) + L := by omega
      rw [e, hp, ih (t - L) (by omega), Nat.add_mod_right]

theorem sum_shift_le (f : ℕ → ℕ) (i k L : ℕ) (h : i + k ≤ L) :
    ∑ t ∈ range k, f (i + t) ≤ ∑ t ∈ range L, f t := by
  have e : L = (i + k) + (L - i - k) := by omega
  rw [e, sum_range_add, sum_range_add]
  omega

theorem sum_const_nat (L n : ℕ) (b w : ℕ → ℕ) (h0 : ∀ t < L, b t + w t ≤ n) :
    ∑ t ∈ range L, (b t + w t) + ∑ t ∈ range L, (n - b t - w t) = L * n := by
  rw [← sum_add_distrib]
  rw [sum_congr rfl (g := fun _ => n)]
  · simp
  · intro t ht
    have := h0 t (mem_range.mp ht)
    omega

theorem torus_caseB (L n : ℕ) (hL : 1 ≤ L) (hn : 1 ≤ n) (b w : ℕ → ℕ)
    (hpb : ∀ t, b (t+L) = b t) (hpw : ∀ t, w (t+L) = w t)
    (h0 : ∀ t, b t + w t ≤ n) (h1 : ∀ t, b t + w (t+1) ≤ n) (h2 : ∀ t, w t + b (t+1) ≤ n)
    (hmix : ∀ t, 1 ≤ b t → 1 ≤ w t → b t + w t < n)
    (hbal : ∑ t ∈ range L, b t = ∑ t ∈ range L, w t) (hb0 : b 0 = n) :
    min L (2*n) + ∑ t ∈ range L, (b t + w t) ≤ L * n := by
  have hs := sum_const_nat L n b w (fun t _ => h0 t)
  have hbw : ∑ t ∈ range L, (b t + w t) = 2 * ∑ t ∈ range L, w t := by
    rw [sum_add_distrib, hbal]; ring
  have hbL : b L = n := by rw [← hb0]; simpa using hpb 0
  have hw0 : w 0 = 0 := by have := h0 0; omega
  by_cases hc : ∃ c, w c = n
  · obtain ⟨c, hc⟩ := hc
    have hc' : w (c % L) = n := by rw [← per_mod L w hpw hL]; exact hc
    set c' := c % L with hc'def
    have hcL : c' < L := Nat.mod_lt _ (by omega)
    have hc0 : c' ≠ 0 := by intro h; rw [h] at hc'; omega
    have f1 := chain_fwd n b w 0 L (fun t _ _ => h0 t) (fun t _ _ => h1 t) (c' - 1) (by omega)
    have e1 : 0 + 1 + (c' - 1) = c' := by omega
    rw [e1, hb0, hc'] at f1
    have b1 := chain_bwd n b w c' (L - c') (fun t _ _ => h0 t) (fun t _ _ => h2 t)
      (L - c' - 1) (by omega)
    have e2 : c' + 1 + (L - c' - 1) = L := by omega
    rw [e2, hbL, hc'] at b1
    have s1 := sum_shift_le (fun t => n - b t - w t) (0+1) (c' - 1) c' (by omega)
    have hZ : ∑ t ∈ range L, (n - b t - w t) =
        ∑ t ∈ range c', (n - b t - w t) + ∑ t ∈ range (L - c'), (n - b (c' + t) - w (c' + t)) := by
      rw [← sum_range_add, show c' + (L - c') = L by omega]
    have hZ2 : ∑ t ∈ range (L - c'), (n - b (c' + t) - w (c' + t)) =
        ∑ t ∈ range (L - c' - 1), (n - b (c' + 1 + t) - w (c' + 1 + t)) + (n - b c' - w c') := by
      have e3 : L - c' = (L - c' - 1) + 1 := by omega
      rw [e3, sum_range_succ']
      congr 1
      apply sum_congr rfl
      intro t _
      rw [show c' + (t + 1) = c' + 1 + t by omega]
    beta_reduce at s1
    omega
  · push Not at hc
    have hW : ∀ t, w t < n := fun t => lt_of_le_of_ne (by have := h0 t; omega) (hc t)
    have key := cyc0 L n hL b w hb0 hbL (fun t _ => h0 t) (fun t _ => h1 t) (fun t _ => h2 t)
      (fun t _ => hW t) (fun t _ => hmix t)
    have eW : ∑ t ∈ range L, w t = ∑ t ∈ range (L-1), w (t+1) := by
      have e3 : L = (L - 1) + 1 := by omega
      conv_lhs => rw [e3]
      rw [sum_range_succ', hw0, add_zero]
    have eZ : ∑ t ∈ range L, (n - b t - w t) = ∑ t ∈ range (L-1), (n - b (t+1) - w (t+1)) := by
      have e3 : L = (L - 1) + 1 := by omega
      conv_lhs => rw [e3]
      rw [sum_range_succ', hb0, hw0]
      simp
    rw [← eW, ← eZ] at key
    generalize ∑ t ∈ range L, w t = W at *
    generalize ∑ t ∈ range L, (n - b t - w t) = Z at *
    generalize ∑ t ∈ range L, (b t + w t) = S at *
    subst hbw
    by_contra hcon
    have hM1 : Z + 1 ≤ min L (2*n) := by omega
    have hM2 : (Z + 1) * (Z + 1) ≤ L * (2 * n) :=
      Nat.mul_le_mul (le_trans hM1 (min_le_left _ _)) (le_trans hM1 (min_le_right _ _))
    nlinarith

theorem torus1D (L n : ℕ) (hL : 1 ≤ L) (hn : 1 ≤ n) (b w : ℕ → ℕ)
    (hpb : ∀ t, b (t+L) = b t) (hpw : ∀ t, w (t+L) = w t)
    (h0 : ∀ t, b t + w t ≤ n) (h1 : ∀ t, b t + w (t+1) ≤ n) (h2 : ∀ t, w t + b (t+1) ≤ n)
    (hmix : ∀ t, 1 ≤ b t → 1 ≤ w t → b t + w t < n)
    (hbal : ∑ t ∈ range L, b t = ∑ t ∈ range L, w t) :
    min L (2*n) + ∑ t ∈ range L, (b t + w t) ≤ L * n := by
  by_cases hB : ∃ a, b a = n
  · obtain ⟨a, ha⟩ := hB
    have := torus_caseB L n hL hn (fun t => b (a+t)) (fun t => w (a+t))
      (fun t => by show b (a + (t+L)) = b (a+t); rw [← add_assoc, hpb]) (fun t => by show w (a + (t+L)) = w (a+t); rw [← add_assoc, hpw])
      (fun t => h0 (a+t)) (fun t => h1 (a+t)) (fun t => h2 (a+t)) (fun t => hmix (a+t))
      (by rw [sum_rot L b hpb a, sum_rot L w hpw a]; exact hbal) (by simpa using ha)
    rwa [sum_rot L (fun t => b t + w t) (fun t => by show b (t+L) + w (t+L) = b t + w t; rw [hpb, hpw]) a] at this
  · by_cases hWf : ∃ c, w c = n
    · obtain ⟨a, ha⟩ := hWf
      have := torus_caseB L n hL hn (fun t => w (a+t)) (fun t => b (a+t))
        (fun t => by show w (a + (t+L)) = w (a+t); rw [← add_assoc, hpw]) (fun t => by show b (a + (t+L)) = b (a+t); rw [← add_assoc, hpb])
        (fun t => by have := h0 (a+t); show w (a+t) + b (a+t) ≤ n; omega) (fun t => h2 (a+t)) (fun t => h1 (a+t))
        (fun t h h' => by have := hmix (a+t) h' h; show w (a+t) + b (a+t) < n; omega)
        (by rw [sum_rot L b hpb a, sum_rot L w hpw a]; exact hbal.symm) (by simpa using ha)
      rw [sum_rot L (fun t => w t + b t) (fun t => by show w (t+L) + b (t+L) = w t + b t; rw [hpb, hpw]) a] at this
      have e : ∑ t ∈ range L, (w t + b t) = ∑ t ∈ range L, (b t + w t) :=
        sum_congr rfl (fun t _ => add_comm _ _)
      rwa [e] at this
    · push Not at hB hWf
      have hlt : ∀ t, b t + w t + 1 ≤ n := by
        intro t
        have := h0 t; have := hB t; have := hWf t
        by_contra hc
        have := hmix t (by omega) (by omega)
        omega
      have : ∑ t ∈ range L, (b t + w t + 1) ≤ ∑ t ∈ range L, n := sum_le_sum (fun t _ => hlt t)
      rw [sum_add_distrib] at this
      simp at this
      have := min_le_left L (2*n)
      nlinarith

end D3G

namespace D3G

theorem sum_pairs (f : ℕ → ℕ) (m : ℕ) :
    ∑ t ∈ range (2*m), f t = ∑ i ∈ range m, (f (2*i) + f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

def Free (n : ℕ) (b w : ℕ → ℕ) (t : ℕ) : Prop := 1 ≤ b t ∧ 1 ≤ w t ∧ b t + w t = n

theorem open_caseB (L n k : ℕ) (b w : ℕ → ℕ)
    (h0 : ∀ t < L, b t + w t ≤ n) (h1 : ∀ t, t + 1 < L → b t + w (t+1) ≤ n)
    (h2 : ∀ t, t + 1 < L → w t + b (t+1) ≤ n)
    (hfree : ∀ t, t + 1 < L → ¬ (Free n b w t ∧ Free n b w (t+1)))
    (hbal : ∑ t ∈ range L, b t = ∑ t ∈ range L, w t)
    (hk : 2 * (k * k) ≤ L * n) (hkn : k ≤ n) (hk1 : 1 ≤ k)
    (a : ℕ) (ha : a < L) (hba : b a = n) :
    k ≤ ∑ t ∈ range L, (n - b t - w t) := by
  have hs := sum_const_nat L n b w h0
  have hwa : w a = 0 := by have := h0 a ha; omega
  by_cases hc : ∃ c < L, w c = n
  · obtain ⟨c, hcL, hc⟩ := hc
    have hca : c ≠ a := by intro h; subst h; omega
    rcases Nat.lt_or_gt_of_ne hca with hlt | hlt
    · -- c < a : backward chain from c
      have b1 := chain_bwd n b w c (a - c) (fun t _ h => h0 t (by omega))
        (fun t _ h => h2 t (by omega)) (a - c - 1) (by omega)
      rw [show c + 1 + (a - c - 1) = a by omega, hba, hc] at b1
      have s1 := sum_shift_le (fun t => n - b t - w t) (c+1) (a - c - 1) L (by omega)
      beta_reduce at s1
      omega
    · have f1 := chain_fwd n b w a (c - a) (fun t _ h => h0 t (by omega))
        (fun t _ h => h1 t (by omega)) (c - a - 1) (by omega)
      rw [show a + 1 + (c - a - 1) = c by omega, hba, hc] at f1
      have s1 := sum_shift_le (fun t => n - b t - w t) (a+1) (c - a - 1) L (by omega)
      beta_reduce at s1
      omega
  · push Not at hc
    have hW : ∀ t < L, w t < n := fun t ht => lt_of_le_of_ne (by have := h0 t ht; omega) (hc t ht)
    -- right side
    have R := path1D n (L - 1 - a) (fun t => b (a + t)) (fun t => w (a + t)) (by simpa using hba)
      (fun t ht => h0 (a+t) (by omega)) (fun t ht => h1 (a+t) (by omega))
      (fun t ht => h2 (a+t) (by omega)) (fun t ht => hW (a+t) (by omega))
      (fun t ht => hfree (a+t) (by omega))
    -- left side
    have Lf := path1D n a (fun t => b (a - t)) (fun t => w (a - t)) (by simpa using hba)
      (fun t ht => h0 (a-t) (by omega))
      (fun t ht => by
        have := h2 (a - (t+1)) (by omega)
        rw [show a - (t+1) + 1 = a - t by omega] at this
        show b (a - t) + w (a - (t+1)) ≤ n
        omega)
      (fun t ht => by
        have := h1 (a - (t+1)) (by omega)
        rw [show a - (t+1) + 1 = a - t by omega] at this
        show w (a - t) + b (a - (t+1)) ≤ n
        omega)
      (fun t ht => hW (a-t) (by omega))
      (fun t ht => by
        have := hfree (a - (t+1)) (by omega)
        rw [show a - (t+1) + 1 = a - t by omega] at this
        intro hh
        exact this ⟨hh.2, hh.1⟩)
    beta_reduce at R Lf
    -- decompose sums
    have dec : ∀ f : ℕ → ℕ, ∑ t ∈ range L, f t =
        ∑ t ∈ range a, f (a - (t+1)) + f a + ∑ t ∈ range (L - 1 - a), f (a + (t+1)) := by
      intro f
      have e : L = a + ((L - 1 - a) + 1) := by omega
      rw [e, sum_range_add, sum_range_succ']
      have r1 : ∑ t ∈ range a, f (a - (t+1)) = ∑ t ∈ range a, f t := by
        rw [← sum_range_reflect]
        apply sum_congr rfl
        intro t ht
        rw [mem_range] at ht
        congr 1
        omega
      rw [r1]
      simp only [add_zero]
      have r2 : L - 1 - a = a + (L - 1 - a + 1) - 1 - a := by omega
      rw [← r2]
      ring
    have dW := dec w
    have dZ := dec (fun t => n - b t - w t)
    beta_reduce at dZ
    rw [hwa] at dW
    have hbw : ∑ t ∈ range L, (b t + w t) = 2 * ∑ t ∈ range L, w t := by
      rw [sum_add_distrib, hbal]; ring
    generalize ∑ t ∈ range a, w (a - (t+1)) = WL at *
    generalize ∑ t ∈ range (L - 1 - a), w (a + (t+1)) = WR at *
    generalize ∑ t ∈ range a, (n - b (a - (t+1)) - w (a - (t+1))) = ZL at *
    generalize ∑ t ∈ range (L - 1 - a), (n - b (a + (t+1)) - w (a + (t+1))) = ZR at *
    generalize ∑ t ∈ range L, (n - b t - w t) = Z at *
    generalize ∑ t ∈ range L, w t = W at *
    generalize ∑ t ∈ range L, (b t + w t) = S at *
    by_contra hcon
    have hZ : ZL + ZR + 1 ≤ k := by omega
    nlinarith

theorem open1D (m n : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (b w : ℕ → ℕ)
    (h0 : ∀ t < 2*m, b t + w t ≤ n) (h1 : ∀ t, t + 1 < 2*m → b t + w (t+1) ≤ n)
    (h2 : ∀ t, t + 1 < 2*m → w t + b (t+1) ≤ n)
    (hfree : ∀ t, t + 1 < 2*m → ¬ (Free n b w t ∧ Free n b w (t+1)))
    (hbal : ∑ t ∈ range (2*m), b t = ∑ t ∈ range (2*m), w t) :
    ∑ t ∈ range (2*m), (b t + w t) + 2 * ((min m n + 1)/2) ≤ 2 * (m * n) := by
  have hs := sum_const_nat (2*m) n b w h0
  have hbw : ∑ t ∈ range (2*m), (b t + w t) = 2 * ∑ t ∈ range (2*m), w t := by
    rw [sum_add_distrib, hbal]; ring
  have hk : 2 * (min m n * min m n) ≤ 2 * m * n := by
    have := Nat.mul_le_mul (min_le_left m n) (min_le_right m n)
    nlinarith
  have hk1 : 1 ≤ min m n := le_min hm hn
  have key : min m n ≤ ∑ t ∈ range (2*m), (n - b t - w t) := by
    by_cases hB : ∃ a < 2*m, b a = n
    · obtain ⟨a, ha, hba⟩ := hB
      exact open_caseB (2*m) n (min m n) b w h0 h1 h2 hfree hbal hk (min_le_right _ _) hk1 a ha hba
    · by_cases hWf : ∃ c < 2*m, w c = n
      · obtain ⟨a, ha, hba⟩ := hWf
        have := open_caseB (2*m) n (min m n) w b (fun t ht => by have := h0 t ht; omega) h2 h1
          (fun t ht hh => hfree t ht ⟨⟨hh.1.2.1, hh.1.1, by have := hh.1.2.2; omega⟩,
            ⟨hh.2.2.1, hh.2.1, by have := hh.2.2.2; omega⟩⟩)
          hbal.symm hk (min_le_right _ _) hk1 a ha hba
        have e : ∑ t ∈ range (2*m), (n - w t - b t) = ∑ t ∈ range (2*m), (n - b t - w t) :=
          sum_congr rfl (fun t _ => by omega)
        omega
      · push Not at hB hWf
        rw [sum_pairs]
        have : ∑ i ∈ range m, 1 ≤ ∑ i ∈ range m, ((n - b (2*i) - w (2*i)) + (n - b (2*i+1) - w (2*i+1))) := by
          apply sum_le_sum
          intro i hi
          rw [mem_range] at hi
          have a0 := h0 (2*i) (by omega)
          have a1 := h0 (2*i+1) (by omega)
          have c0 := hB (2*i) (by omega)
          have c1 := hB (2*i+1) (by omega)
          have d0 := hWf (2*i) (by omega)
          have d1 := hWf (2*i+1) (by omega)
          have hf := hfree (2*i) (by omega)
          unfold Free at hf
          omega
        simp at this
        have := min_le_left m n
        omega
  have e2 : 2 * m * n = 2 * (m * n) := by ring
  rw [e2] at hs hk
  omega

end D3G

namespace D3G
open OMA.S_mo_141686

theorem next_val {k : ℕ} (i : Fin (2*k)) : (next i).val = (i.val + 1) % (2*k) := by
  haveI : NeZero (2*k) := ⟨by have := i.pos; omega⟩
  unfold next
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

theorem parity_true {m n : ℕ} (x : Grid m n) : parity x = true ↔ x.1.val % 2 = x.2.val % 2 := by
  simp [parity]

theorem parity_false {m n : ℕ} (x : Grid m n) : parity x = false ↔ x.1.val % 2 ≠ x.2.val % 2 := by
  simp [parity]

def bR {m n : ℕ} (s : Finset (Grid m n)) (r : Fin (2*m)) : ℕ :=
  (s.filter (fun x => x.1 = r ∧ parity x = true)).card

def wR {m n : ℕ} (s : Finset (Grid m n)) (r : Fin (2*m)) : ℕ :=
  (s.filter (fun x => x.1 = r ∧ parity x = false)).card

theorem row_card {m n : ℕ} (s : Finset (Grid m n)) (r : Fin (2*m)) :
    (s.filter (fun x => x.1 = r)).card = bR s r + wR s r := by
  unfold bR wR
  rw [← card_filter_add_card_filter_not (s := s.filter (fun x => x.1 = r))
    (fun x : Grid m n => parity x = true), filter_filter, filter_filter]
  congr 1
  congr 1
  apply filter_congr
  intro x _
  simp

theorem card_split {m n : ℕ} (s : Finset (Grid m n)) :
    s.card = ∑ r : Fin (2*m), (bR s r + wR s r) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun x _ => mem_coe.mpr (mem_univ _))]
  apply sum_congr rfl
  intro r _
  exact row_card s r

theorem black_split {m n : ℕ} (s : Finset (Grid m n)) :
    countColor s true = ∑ r : Fin (2*m), bR s r := by
  unfold countColor
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun x _ => mem_coe.mpr (mem_univ _))]
  apply sum_congr rfl
  intro r _
  unfold bR
  rw [filter_filter]
  congr 1
  apply filter_congr
  intro x _
  tauto

theorem white_split {m n : ℕ} (s : Finset (Grid m n)) :
    countColor s false = ∑ r : Fin (2*m), wR s r := by
  unfold countColor
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun x _ => mem_coe.mpr (mem_univ _))]
  apply sum_congr rfl
  intro r _
  unfold wR
  rw [filter_filter]
  congr 1
  apply filter_congr
  intro x _
  tauto

theorem row_injOn {m n : ℕ} (s : Finset (Grid m n)) (r : Fin (2*m))
    (H : ∀ c c' : Fin (2*n), c ≠ c' → c.val / 2 = c'.val / 2 → (r, c) ∈ s → (r, c') ∉ s) :
    Set.InjOn (fun x : Grid m n => x.2.val / 2) ↑(s.filter (fun x => x.1 = r)) := by
  intro x hx y hy hxy
  rw [mem_coe, mem_filter] at hx hy
  simp only at hxy
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  by_contra hne
  have hc : x.2 ≠ y.2 := by
    intro h
    apply hne
    exact Prod.ext (hx2.trans hy2.symm) h
  have h1 : (r, x.2) ∈ s := by rw [← hx2]; exact hx1
  have h2 : (r, y.2) ∈ s := by rw [← hy2]; exact hy1
  exact H x.2 y.2 hc hxy h1 h2

theorem row_le {m n : ℕ} (s : Finset (Grid m n)) (r : Fin (2*m))
    (H : ∀ c c' : Fin (2*n), c ≠ c' → c.val / 2 = c'.val / 2 → (r, c) ∈ s → (r, c') ∉ s) :
    bR s r + wR s r ≤ n := by
  rw [← row_card]
  have := card_le_card_of_injOn (s := s.filter (fun x => x.1 = r)) (t := range n)
    (fun x => x.2.val / 2) ?_ (row_injOn s r H)
  · simpa using this
  · intro x _
    rw [mem_coe, mem_range]; show x.2.val / 2 < n
    have := x.2.isLt
    omega

theorem vert_le {m n : ℕ} (s : Finset (Grid m n)) (r r' : Fin (2*m))
    (hp : (r.val + 1) % 2 = r'.val % 2)
    (V : ∀ c : Fin (2*n), (r, c) ∈ s → (r', c) ∉ s) : bR s r + wR s r' ≤ n := by
  unfold bR wR
  rw [← card_union_of_disjoint]
  · apply le_trans (card_le_card_of_injOn (t := range n) (fun x : Grid m n => x.2.val / 2) ?_ ?_)
    · simp
    · intro x _
      rw [mem_coe, mem_range]; show x.2.val / 2 < n
      have := x.2.isLt
      omega
    · intro x hx y hy hxy
      rw [mem_coe, mem_union, mem_filter, mem_filter] at hx hy
      simp only at hxy
      rw [parity_true, parity_false] at hx hy
      have key : ∀ u v : Grid m n, u ∈ s → v ∈ s → u.1 = r → v.1 = r' →
          u.1.val % 2 = u.2.val % 2 → v.1.val % 2 ≠ v.2.val % 2 → u.2.val / 2 = v.2.val / 2 → False := by
        intro u v hu hv hu1 hv1 hup hvp huv
        have hu1' : u.1.val = r.val := by rw [hu1]
        have hv1' : v.1.val = r'.val := by rw [hv1]
        have hc : u.2 = v.2 := Fin.ext (by omega)
        have h1 : (r, u.2) ∈ s := by rw [← hu1]; exact hu
        have h2 : (r', u.2) ∈ s := by rw [hc, ← hv1]; exact hv
        exact V u.2 h1 h2
      rcases hx with ⟨hxs, hx1, hxp⟩ | ⟨hxs, hx1, hxp⟩ <;>
        rcases hy with ⟨hys, hy1, hyp⟩ | ⟨hys, hy1, hyp⟩
      · have e1 : x.1.val = y.1.val := by rw [hx1, hy1]
        exact Prod.ext (hx1.trans hy1.symm) (Fin.ext (by omega))
      · exact (key x y hxs hys hx1 hy1 hxp hyp hxy).elim
      · exact (key y x hys hxs hy1 hx1 hyp hxp hxy.symm).elim
      · have e1 : x.1.val = y.1.val := by rw [hx1, hy1]
        exact Prod.ext (hx1.trans hy1.symm) (Fin.ext (by omega))
  · rw [disjoint_filter]
    intro x _ h1 h2
    rw [h1.2] at h2
    exact Bool.noConfusion h2.2

theorem pairs_filled {m n : ℕ} (s : Finset (Grid m n)) (r : Fin (2*m))
    (H : ∀ c c' : Fin (2*n), c ≠ c' → c.val / 2 = c'.val / 2 → (r, c) ∈ s → (r, c') ∉ s)
    (hfull : bR s r + wR s r = n) :
    ∀ c : Fin (2*n), (r, c) ∈ s ∨ ∃ c' : Fin (2*n), c'.val / 2 = c.val / 2 ∧ (r, c') ∈ s := by
  intro c
  right
  have hinj := row_injOn s r H
  have himg : (s.filter (fun x => x.1 = r)).image (fun x : Grid m n => x.2.val / 2) = range n := by
    apply eq_of_subset_of_card_le
    · intro j hj
      rw [mem_image] at hj
      obtain ⟨x, _, rfl⟩ := hj
      rw [mem_range]
      have := x.2.isLt
      omega
    · rw [card_image_of_injOn hinj, row_card, hfull, card_range]
  have hj : c.val / 2 ∈ range n := by
    rw [mem_range]; have := c.isLt; omega
  rw [← himg, mem_image] at hj
  obtain ⟨x, hx, hxc⟩ := hj
  rw [mem_filter] at hx
  refine ⟨x.2, hxc, ?_⟩
  rw [← hx.2]
  exact hx.1

theorem full_row {m n : ℕ} (s : Finset (Grid m n)) (r : Fin (2*m)) (hn : 1 ≤ n)
    (H : ∀ c c' : Fin (2*n), c ≠ c' → c.val / 2 = c'.val / 2 → (r, c) ∈ s → (r, c') ∉ s)
    (Hh : ∀ c c' : Fin (2*n), c.val + 1 = c'.val → (r, c) ∈ s → (r, c') ∉ s)
    (hfull : bR s r + wR s r = n) (hb : 1 ≤ bR s r) (hw : 1 ≤ wR s r) :
    (r, (⟨0, by omega⟩ : Fin (2*n))) ∈ s ∧ (r, (⟨2*n-1, by omega⟩ : Fin (2*n))) ∈ s := by
  have pf := pairs_filled s r H hfull
  -- pair j filled: either even or odd member
  have pair : ∀ j (hj : j < n), (r, (⟨2*j, by omega⟩ : Fin (2*n))) ∈ s ∨
      (r, (⟨2*j+1, by omega⟩ : Fin (2*n))) ∈ s := by
    intro j hj
    rcases pf ⟨2*j, by omega⟩ with h | ⟨c', hc', h⟩
    · exact Or.inl h
    · simp only at hc'
      have : c'.val = 2*j ∨ c'.val = 2*j+1 := by omega
      rcases this with e | e
      · left; have : c' = ⟨2*j, by omega⟩ := Fin.ext e
        rw [← this]; exact h
      · right; have : c' = ⟨2*j+1, by omega⟩ := Fin.ext e
        rw [← this]; exact h
  have even : ∀ j (hj : j < n), (r, (⟨2*j, by omega⟩ : Fin (2*n))) ∈ s →
      (r, (⟨0, by omega⟩ : Fin (2*n))) ∈ s := by
    intro j
    induction j with
    | zero => intro _ h; simpa using h
    | succ j ih =>
      intro hj h
      have h1 : (r, (⟨2*j+1, by omega⟩ : Fin (2*n))) ∉ s := by
        intro h'
        exact Hh ⟨2*j+1, by omega⟩ ⟨2*(j+1), by omega⟩ (by simp; ring) h' h
      rcases pair j (by omega) with h2 | h2
      · exact ih (by omega) h2
      · exact absurd h2 h1
  have odd : ∀ d j (hj : j < n), j + d + 1 = n → (r, (⟨2*j+1, by omega⟩ : Fin (2*n))) ∈ s →
      (r, (⟨2*n-1, by omega⟩ : Fin (2*n))) ∈ s := by
    intro d
    induction d with
    | zero =>
      intro j hj hd h
      have : (⟨2*j+1, by omega⟩ : Fin (2*n)) = ⟨2*n-1, by omega⟩ := Fin.ext (by simp; omega)
      rw [← this]; exact h
    | succ d ih =>
      intro j hj hd h
      have h1 : (r, (⟨2*(j+1), by omega⟩ : Fin (2*n))) ∉ s :=
        Hh ⟨2*j+1, by omega⟩ ⟨2*(j+1), by omega⟩ (by simp; ring) h
      rcases pair (j+1) (by omega) with h2 | h2
      · exact absurd h2 h1
      · exact ih (j+1) (by omega) (by omega) h2
  -- a black and a white point in the row
  have hb' : (s.filter (fun x => x.1 = r ∧ parity x = true)).Nonempty := by
    rw [← card_pos]; exact hb
  have hw' : (s.filter (fun x => x.1 = r ∧ parity x = false)).Nonempty := by
    rw [← card_pos]; exact hw
  obtain ⟨x, hx⟩ := hb'
  obtain ⟨y, hy⟩ := hw'
  rw [mem_filter, parity_true] at hx
  rw [mem_filter, parity_false] at hy
  have hx1 : x.1.val = r.val := by rw [hx.2.1]
  have hy1 : y.1.val = r.val := by rw [hy.2.1]
  have hxs : (r, x.2) ∈ s := by rw [← hx.2.1]; exact hx.1
  have hys : (r, y.2) ∈ s := by rw [← hy.2.1]; exact hy.1
  have hx2 := x.2.isLt
  have hy2 := y.2.isLt
  -- one of x.2, y.2 is even, the other odd
  have cev : ∀ c : Fin (2*n), (r, c) ∈ s → c.val % 2 = 0 → (r, (⟨0, by omega⟩ : Fin (2*n))) ∈ s := by
    intro c hc he
    have := c.isLt
    have e : c = ⟨2*(c.val/2), by omega⟩ := Fin.ext (by simp; omega)
    rw [e] at hc
    exact even (c.val/2) (by omega) hc
  have cod : ∀ c : Fin (2*n), (r, c) ∈ s → c.val % 2 = 1 →
      (r, (⟨2*n-1, by omega⟩ : Fin (2*n))) ∈ s := by
    intro c hc he
    have := c.isLt
    have e : c = ⟨2*(c.val/2)+1, by omega⟩ := Fin.ext (by simp; omega)
    rw [e] at hc
    exact odd (n - 1 - c.val/2) (c.val/2) (by omega) (by omega) hc
  rcases Nat.mod_two_eq_zero_or_one x.2.val with h | h
  · exact ⟨cev x.2 hxs h, cod y.2 hys (by omega)⟩
  · exact ⟨cev y.2 hys (by omega), cod x.2 hxs h⟩

end D3G

namespace D3G
open OMA.S_mo_141686

theorem tor_upper {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (s : Finset (Grid m n))
    (hind : torIndependent s) (hbal : balanced s) :
    min (2*m) (2*n) + s.card ≤ 2*m*n := by
  have hL : 0 < 2*m := by omega
  have H : ∀ r : Fin (2*m), ∀ c c' : Fin (2*n), c ≠ c' → c.val / 2 = c'.val / 2 →
      (r, c) ∈ s → (r, c') ∉ s := by
    intro r c c' hne hdiv hc hc'
    have hcv := c.isLt
    have hcv' := c'.isLt
    rcases Nat.mod_two_eq_zero_or_one c.val with he | he
    · have : c' = next c := by
        apply Fin.ext; rw [next_val]
        have : c.val + 1 < 2*n := by omega
        rw [Nat.mod_eq_of_lt this]
        have : c.val ≠ c'.val := fun h => hne (Fin.ext h)
        omega
      exact (hind _ hc).2 (by rw [← this]; exact hc')
    · have : c = next c' := by
        apply Fin.ext; rw [next_val]
        have : c'.val + 1 < 2*n := by
          have : c.val ≠ c'.val := fun h => hne (Fin.ext h)
          omega
        rw [Nat.mod_eq_of_lt this]
        have : c.val ≠ c'.val := fun h => hne (Fin.ext h)
        omega
      exact (hind _ hc').2 (by rw [← this]; exact hc)
  have Hh : ∀ r : Fin (2*m), ∀ c c' : Fin (2*n), c.val + 1 = c'.val → (r, c) ∈ s → (r, c') ∉ s := by
    intro r c c' he hc hc'
    have : c' = next c := by
      apply Fin.ext; rw [next_val]
      have := c'.isLt
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    exact (hind _ hc).2 (by rw [← this]; exact hc')
  let R : ℕ → Fin (2*m) := fun t => ⟨t % (2*m), Nat.mod_lt _ hL⟩
  have hRnext : ∀ t, R (t+1) = next (R t) := by
    intro t; apply Fin.ext; rw [next_val]
    show (t+1) % (2*m) = (t % (2*m) + 1) % (2*m)
    rw [Nat.mod_add_mod]
  have hRpar : ∀ t, (R t).val % 2 = t % 2 := by
    intro t; show t % (2*m) % 2 = t % 2
    exact Nat.mod_mod_of_dvd _ (by simp)
  let B : ℕ → ℕ := fun t => bR s (R t)
  let W : ℕ → ℕ := fun t => wR s (R t)
  have hRper : ∀ t, R (t + 2*m) = R t := by
    intro t; apply Fin.ext; show (t + 2*m) % (2*m) = t % (2*m); exact Nat.add_mod_right _ _
  have h0 : ∀ t, B t + W t ≤ n := fun t => row_le s (R t) (H (R t))
  have V : ∀ r : Fin (2*m), ∀ c : Fin (2*n), (r, c) ∈ s → (next r, c) ∉ s :=
    fun r c hc => (hind _ hc).1
  have h1 : ∀ t, B t + W (t+1) ≤ n := by
    intro t
    show bR s (R t) + wR s (R (t+1)) ≤ n
    rw [hRnext]
    apply vert_le s (R t) (next (R t))
    · rw [← hRnext]; have a := hRpar t; have b := hRpar (t+1); omega
    · exact V (R t)
  have h2 : ∀ t, W t + B (t+1) ≤ n := by
    intro t
    show wR s (R t) + bR s (R (t+1)) ≤ n
    rw [hRnext, add_comm]
    apply vert_le s (next (R t)) (R t)
    · rw [← hRnext]; have a := hRpar t; have b := hRpar (t+1); omega
    · intro c hc hc'
      exact V (R t) c hc' hc
  have hmix : ∀ t, 1 ≤ B t → 1 ≤ W t → B t + W t < n := by
    intro t hb hw
    by_contra hcon
    have hfull : bR s (R t) + wR s (R t) = n := by have := h0 t; show B t + W t = n; omega
    obtain ⟨_, h2'⟩ := full_row s (R t) hn (H (R t)) (Hh (R t)) hfull hb hw
    obtain ⟨h1', _⟩ := full_row s (R t) hn (H (R t)) (Hh (R t)) hfull hb hw
    have hnx : next (⟨2*n-1, by omega⟩ : Fin (2*n)) = ⟨0, by omega⟩ := by
      apply Fin.ext; rw [next_val]; show (2*n-1+1) % (2*n) = 0
      rw [show 2*n-1+1 = 2*n by omega, Nat.mod_self]
    have hcontra := (hind _ h2').2
    rw [hnx] at hcontra
    exact hcontra h1'
  have hsumB : ∑ r : Fin (2*m), bR s r = ∑ t ∈ range (2*m), B t := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro r _
    show bR s r = bR s (R r.val)
    congr 1; apply Fin.ext; show r.val = r.val % (2*m); rw [Nat.mod_eq_of_lt r.isLt]
  have hsumW : ∑ r : Fin (2*m), wR s r = ∑ t ∈ range (2*m), W t := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro r _
    show wR s r = wR s (R r.val)
    congr 1; apply Fin.ext; show r.val = r.val % (2*m); rw [Nat.mod_eq_of_lt r.isLt]
  have hb : ∑ t ∈ range (2*m), B t = ∑ t ∈ range (2*m), W t := by
    rw [← hsumB, ← hsumW, ← black_split, ← white_split]; exact hbal
  have key := torus1D (2*m) n (by omega) hn B W (fun t => by show bR s (R (t + 2*m)) = bR s (R t); rw [hRper])
    (fun t => by show wR s (R (t + 2*m)) = wR s (R t); rw [hRper]) h0 h1 h2 hmix hb
  have hc : s.card = ∑ t ∈ range (2*m), (B t + W t) := by
    rw [card_split, sum_add_distrib, sum_add_distrib, hsumB, hsumW]
  rw [hc]
  exact key

theorem open_upper {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (s : Finset (Grid m n))
    (hind : independent s) (hbal : balanced s) :
    s.card + 2 * ((min m n + 1)/2) ≤ 2 * (m * n) := by
  have adj : ∀ x y : Grid m n, x ∈ s → y ∈ s → x.1.val = y.1.val →
      (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val) → False := by
    intro x y hx hy h1 h2
    apply hind x hx y hy
    unfold adjacent
    omega
  have adjv : ∀ x y : Grid m n, x ∈ s → y ∈ s → x.1.val + 1 = y.1.val → x.2.val = y.2.val → False := by
    intro x y hx hy h1 h2
    apply hind x hx y hy
    unfold adjacent
    omega
  have H : ∀ r : Fin (2*m), ∀ c c' : Fin (2*n), c ≠ c' → c.val / 2 = c'.val / 2 →
      (r, c) ∈ s → (r, c') ∉ s := by
    intro r c c' hne hdiv hc hc'
    have : c.val ≠ c'.val := fun h => hne (Fin.ext h)
    exact adj (r, c) (r, c') hc hc' rfl (by simp only; omega)
  have Hh : ∀ r : Fin (2*m), ∀ c c' : Fin (2*n), c.val + 1 = c'.val → (r, c) ∈ s → (r, c') ∉ s := by
    intro r c c' he hc hc'
    exact adj (r, c) (r, c') hc hc' rfl (Or.inl he)
  let B : ℕ → ℕ := fun t => if h : t < 2*m then bR s ⟨t, h⟩ else 0
  let W : ℕ → ℕ := fun t => if h : t < 2*m then wR s ⟨t, h⟩ else 0
  have hB : ∀ t (h : t < 2*m), B t = bR s ⟨t, h⟩ := fun t h => dif_pos h
  have hW : ∀ t (h : t < 2*m), W t = wR s ⟨t, h⟩ := fun t h => dif_pos h
  have h0 : ∀ t < 2*m, B t + W t ≤ n := by
    intro t ht; rw [hB t ht, hW t ht]; exact row_le s _ (H _)
  have V : ∀ t (ht : t + 1 < 2*m), ∀ c : Fin (2*n), ((⟨t, by omega⟩ : Fin (2*m)), c) ∈ s →
      ((⟨t+1, ht⟩ : Fin (2*m)), c) ∉ s := by
    intro t ht c hc hc'
    exact adjv _ _ hc hc' rfl rfl
  have h1 : ∀ t, t + 1 < 2*m → B t + W (t+1) ≤ n := by
    intro t ht
    rw [hB t (by omega), hW (t+1) ht]
    exact vert_le s _ _ (by simp) (V t ht)
  have h2 : ∀ t, t + 1 < 2*m → W t + B (t+1) ≤ n := by
    intro t ht
    rw [hW t (by omega), hB (t+1) ht, add_comm]
    apply vert_le s _ _ (by simp only; omega)
    intro c hc hc'
    exact V t ht c hc' hc
  have hfree : ∀ t, t + 1 < 2*m → ¬ (Free n B W t ∧ Free n B W (t+1)) := by
    intro t ht ⟨f1, f2⟩
    unfold Free at f1 f2
    rw [hB t (by omega), hW t (by omega)] at f1
    rw [hB (t+1) ht, hW (t+1) ht] at f2
    obtain ⟨a1, _⟩ := full_row s _ hn (H _) (Hh _) f1.2.2 f1.1 f1.2.1
    obtain ⟨a2, _⟩ := full_row s _ hn (H _) (Hh _) f2.2.2 f2.1 f2.2.1
    exact adjv _ _ a1 a2 rfl rfl
  have hsumB : ∑ r : Fin (2*m), bR s r = ∑ t ∈ range (2*m), B t := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro r _
    rw [hB r.val r.isLt]
  have hsumW : ∑ r : Fin (2*m), wR s r = ∑ t ∈ range (2*m), W t := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro r _
    rw [hW r.val r.isLt]
  have hb : ∑ t ∈ range (2*m), B t = ∑ t ∈ range (2*m), W t := by
    rw [← hsumB, ← hsumW, ← black_split, ← white_split]; exact hbal
  have key := open1D m n hn hm B W h0 h1 h2 hfree hb
  have hc : s.card = ∑ t ∈ range (2*m), (B t + W t) := by
    rw [card_split, sum_add_distrib, sum_add_distrib, hsumB, hsumW]
  rw [hc]
  exact key

end D3G

namespace D3G
open OMA.S_mo_141686

def cons (m n : ℕ) (sep lim : ℕ → ℕ) : Finset (Grid m n) :=
  univ.filter (fun x => (x.2.val < sep (x.1.val/2) ∧ x.2.val % 2 = x.1.val % 2) ∨
    (sep (x.1.val/2) < x.2.val ∧ x.2.val < lim (x.1.val/2) ∧ x.2.val % 2 ≠ x.1.val % 2))

theorem count_grid (m n : ℕ) (P : ℕ → ℕ → Prop) [DecidableRel P] :
    (univ.filter (fun x : Grid m n => P x.1.val x.2.val)).card =
      ∑ i ∈ range m, ∑ c ∈ range (2*n),
        ((if P (2*i) c then 1 else 0) + (if P (2*i+1) c then 1 else 0)) := by
  rw [card_filter, Fintype.sum_prod_type]
  rw [Fin.sum_univ_eq_sum_range (fun t => ∑ c : Fin (2*n), if P t c.val then 1 else 0) (2*m)]
  rw [sum_pairs]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_eq_sum_range (fun c => if P (2*i) c then 1 else 0) (2*n),
    Fin.sum_univ_eq_sum_range (fun c => if P (2*i+1) c then 1 else 0) (2*n), sum_add_distrib]

theorem sum_lt (N a : ℕ) : ∑ c ∈ range N, (if c < a then 1 else 0) = min N a := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    split_ifs <;> omega

theorem sum_btw (N a b : ℕ) :
    ∑ c ∈ range N, (if a < c ∧ c < b then 1 else 0) = min N b - min N (a+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]
    split_ifs <;> omega

theorem cons_black (m n : ℕ) (sep lim : ℕ → ℕ) :
    countColor (cons m n sep lim) true = ∑ i ∈ range m, min (2*n) (sep i) := by
  unfold countColor cons
  rw [filter_filter]
  rw [filter_congr (q := fun x : Grid m n => (fun r c => c < sep (r/2) ∧ c % 2 = r % 2) x.1.val x.2.val)]
  · refine (count_grid m n (fun r c => c < sep (r/2) ∧ c % 2 = r % 2)).trans ?_
    apply sum_congr rfl
    intro i _
    rw [← sum_lt]
    apply sum_congr rfl
    intro c _
    have e1 : 2*i/2 = i := by omega
    have e2 : (2*i+1)/2 = i := by omega
    simp only [e1, e2]
    split_ifs <;> omega
  · intro x _
    rw [parity_true]
    omega

theorem cons_white (m n : ℕ) (sep lim : ℕ → ℕ) :
    countColor (cons m n sep lim) false =
      ∑ i ∈ range m, (min (2*n) (lim i) - min (2*n) (sep i + 1)) := by
  unfold countColor cons
  rw [filter_filter]
  rw [filter_congr (q := fun x : Grid m n =>
    (fun r c => sep (r/2) < c ∧ c < lim (r/2) ∧ c % 2 ≠ r % 2) x.1.val x.2.val)]
  · refine (count_grid m n
      (fun r c => sep (r/2) < c ∧ c < lim (r/2) ∧ c % 2 ≠ r % 2)).trans ?_
    apply sum_congr rfl
    intro i _
    rw [← sum_btw]
    apply sum_congr rfl
    intro c _
    have e1 : 2*i/2 = i := by omega
    have e2 : (2*i+1)/2 = i := by omega
    simp only [e1, e2]
    split_ifs <;> omega
  · intro x _
    rw [parity_false]
    omega

theorem card_colors {m n : ℕ} (s : Finset (Grid m n)) :
    s.card = countColor s true + countColor s false := by
  unfold countColor
  rw [← card_filter_add_card_filter_not (s := s) (fun x : Grid m n => parity x = true)]
  congr 2
  ext x
  simp

theorem cons_indep (m n : ℕ) (sep lim : ℕ → ℕ)
    (hsep : ∀ i, i + 1 < m → sep i ≤ sep (i+1) + 1 ∧ sep (i+1) ≤ sep i + 1) :
    independent (cons m n sep lim) := by
  intro x hx y hy hadj
  simp only [cons, mem_filter, mem_univ, true_and] at hx hy
  unfold adjacent at hadj
  have hx1 := x.1.isLt
  have hy1 := y.1.isLt
  rcases (show x.1.val = y.1.val ∨ x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val by omega)
    with h | h | h
  · have e : x.1.val / 2 = y.1.val / 2 := by rw [h]
    rw [e] at hx
    omega
  · by_cases hq : x.1.val / 2 = y.1.val / 2
    · rw [hq] at hx
      omega
    · have hq' : y.1.val / 2 = x.1.val / 2 + 1 := by omega
      have := hsep (x.1.val / 2) (by omega)
      rw [hq'] at hy
      omega
  · by_cases hq : x.1.val / 2 = y.1.val / 2
    · rw [hq] at hx
      omega
    · have hq' : x.1.val / 2 = y.1.val / 2 + 1 := by omega
      have := hsep (y.1.val / 2) (by omega)
      rw [hq'] at hx
      omega

theorem cons_tor (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    torIndependent (cons m n (fun _ => n - 1) (fun _ => 2*n - 1)) := by
  intro p hp
  simp only [cons, mem_filter, mem_univ, true_and] at hp ⊢
  have hr := p.1.isLt
  have hc := p.2.isLt
  have hnr : (next p.1).val % 2 = (p.1.val + 1) % 2 := by
    rw [next_val]
    by_cases h : p.1.val + 1 < 2*m
    · rw [Nat.mod_eq_of_lt h]
    · rw [show p.1.val + 1 = 2*m by omega, Nat.mod_self]
      omega
  have hnc : (next p.2).val = p.2.val + 1 := by
    rw [next_val]
    rw [Nat.mod_eq_of_lt (by omega)]
  constructor
  · intro h
    omega
  · intro h
    rw [hnc] at h
    omega

def sepO (m n i : ℕ) : ℕ := if i % 2 = 0 ∧ i + 1 < m then n else n - 1
def limO (m n i : ℕ) : ℕ := if i % 2 = 0 ∧ i + 1 = m then 2*n - 1 else 2*n

theorem open_sums (m n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ range m, min (2*n) (sepO m n i) = (m/2) * (2*n-1) + (m%2) * (n-1) ∧
    ∑ i ∈ range m, (min (2*n) (limO m n i) - min (2*n) (sepO m n i + 1)) =
      (m/2) * (2*n-1) + (m%2) * (n-1) := by
  have pairs : ∀ q, ∀ F : ℕ → ℕ, (∀ j < q, F (2*j) + F (2*j+1) = 2*n-1) →
      ∑ i ∈ range (2*q), F i = q * (2*n-1) := by
    intro q F hF
    rw [sum_pairs, sum_congr rfl (fun j hj => hF j (mem_range.mp hj))]
    simp
  have A : ∀ q, 2*q ≤ m → ∑ i ∈ range (2*q), min (2*n) (sepO m n i) = q * (2*n-1) := by
    intro q hq
    apply pairs q
    intro j hj
    have c1 : (2*j) % 2 = 0 ∧ 2*j+1 < m := by omega
    have c2 : ¬ ((2*j+1) % 2 = 0 ∧ 2*j+1+1 < m) := by omega
    simp only [sepO]
    rw [if_pos c1, if_neg c2]
    omega
  have Bq : ∀ q, 2*q ≤ m → ∑ i ∈ range (2*q),
      (min (2*n) (limO m n i) - min (2*n) (sepO m n i + 1)) = q * (2*n-1) := by
    intro q hq
    apply pairs q
    intro j hj
    have c1 : (2*j) % 2 = 0 ∧ 2*j+1 < m := by omega
    have c2 : ¬ ((2*j+1) % 2 = 0 ∧ 2*j+1+1 < m) := by omega
    have c3 : ¬ ((2*j) % 2 = 0 ∧ 2*j+1 = m) := by omega
    have c4 : ¬ ((2*j+1) % 2 = 0 ∧ 2*j+1+1 = m) := by omega
    simp only [sepO, limO]
    rw [if_pos c1, if_neg c2, if_neg c3, if_neg c4]
    omega
  rcases Nat.mod_two_eq_zero_or_one m with he | he
  · have hr : range m = range (2*(m/2)) := by congr 1; omega
    rw [hr, A _ (by omega), Bq _ (by omega), he]
    simp
  · have hr : range m = range (2*(m/2) + 1) := by congr 1; omega
    rw [hr, sum_range_succ, sum_range_succ, A _ (by omega), Bq _ (by omega), he]
    have c5 : ¬ ((2*(m/2)) % 2 = 0 ∧ 2*(m/2) + 1 < m) := by omega
    have c6 : (2*(m/2)) % 2 = 0 ∧ 2*(m/2) + 1 = m := by omega
    simp only [sepO, limO]
    rw [if_neg c5, if_pos c6]
    constructor <;> omega

theorem open_lower_le (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hmn : m ≤ n) :
    2 * (m * (n - 1) + m / 2) ∈ attainable m n := by
  refine ⟨cons m n (sepO m n) (limO m n), cons_indep m n _ _ ?_, ?_, ?_⟩
  · intro i hi
    simp only [sepO]
    split_ifs <;> omega
  · unfold balanced
    rw [cons_black, cons_white]
    obtain ⟨a, b⟩ := open_sums m n hn
    rw [a, b]
  · rw [card_colors, cons_black, cons_white]
    obtain ⟨a, b⟩ := open_sums m n hn
    rw [a, b]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [show 2 * (n' + 1) - 1 = 2 * n' + 1 by omega, show n' + 1 - 1 = n' by omega]
    have hmn : m * n' = 2*(m/2)*n' + (m%2)*n' := by
      conv_lhs => rw [← Nat.div_add_mod m 2]
      ring
    rw [hmn]
    ring

theorem tor_lower_le (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    2 * m * (n - 1) ∈ torAttainable m n := by
  refine ⟨cons m n (fun _ => n - 1) (fun _ => 2*n - 1), cons_tor m n hm hn, ?_, ?_⟩
  · unfold balanced
    rw [cons_black, cons_white]
    apply sum_congr rfl
    intro i _
    omega
  · rw [card_colors, cons_black, cons_white]
    have e1 : min (2*n) (n-1) = n - 1 := by omega
    have e2 : min (2*n) (2*n-1) - min (2*n) (n - 1 + 1) = n - 1 := by omega
    simp only [e1, e2, sum_const, card_range, smul_eq_mul]
    ring

def swapE {m n : ℕ} : Grid n m ↪ Grid m n := ⟨Prod.swap, Prod.swap_injective⟩

theorem parity_swap {m n : ℕ} (x : Grid n m) : parity (swapE x : Grid m n) = parity x := by
  simp only [parity, swapE, Function.Embedding.coeFn_mk, Prod.fst_swap, Prod.snd_swap]
  exact decide_eq_decide.mpr eq_comm

theorem count_swap {m n : ℕ} (s : Finset (Grid n m)) (b : Bool) :
    countColor (s.map swapE : Finset (Grid m n)) b = countColor s b := by
  unfold countColor
  rw [filter_map, card_map]
  congr 1
  apply filter_congr
  intro x _
  simp only [Function.comp_apply, parity_swap]

theorem attain_swap {m n k : ℕ} (h : k ∈ attainable n m) : k ∈ attainable m n := by
  obtain ⟨s, hi, hb, hk⟩ := h
  refine ⟨s.map swapE, ?_, ?_, ?_⟩
  · intro x hx y hy hadj
    rw [mem_map] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    apply hi x' hx' y' hy'
    unfold adjacent at hadj ⊢
    simp only [swapE, Function.Embedding.coeFn_mk, Prod.fst_swap, Prod.snd_swap] at hadj
    omega
  · unfold balanced
    rw [count_swap, count_swap]
    exact hb
  · rw [card_map]; exact hk

theorem tor_swap {m n k : ℕ} (h : k ∈ torAttainable n m) : k ∈ torAttainable m n := by
  obtain ⟨s, hi, hb, hk⟩ := h
  refine ⟨s.map swapE, ?_, ?_, ?_⟩
  · intro p hp
    rw [mem_map] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    obtain ⟨h1, h2⟩ := hi p' hp'
    simp only [swapE, Function.Embedding.coeFn_mk, Prod.fst_swap, Prod.snd_swap]
    constructor
    · intro h
      rw [mem_map] at h
      obtain ⟨z, hz, hz'⟩ := h
      have : z = (p'.1, next p'.2) := by
        have := congrArg Prod.swap hz'
        simpa [swapE] using this
      rw [this] at hz
      exact h2 hz
    · intro h
      rw [mem_map] at h
      obtain ⟨z, hz, hz'⟩ := h
      have : z = (next p'.1, p'.2) := by
        have := congrArg Prod.swap hz'
        simpa [swapE] using this
      rw [this] at hz
      exact h1 hz
  · unfold balanced
    rw [count_swap, count_swap]
    exact hb
  · rw [card_map]; exact hk

end D3G

theorem OMA.solution : type_of% @OMA.S_mo_141686.main := by
  intro m n hm hn
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rcases le_total m n with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact D3G.open_lower_le m n hm hn h
    · rw [min_eq_right h, max_eq_left h]
      exact D3G.attain_swap (D3G.open_lower_le n m hn hm h)
  · rintro k ⟨s, hi, hb, rfl⟩
    have key := D3G.open_upper hm hn s hi hb
    rcases le_total m n with h | h
    · rw [min_eq_left h, max_eq_right h]
      rw [min_eq_left h] at key
      have e : m * (n - 1) = m * n - m := Nat.mul_sub_one m n
      have : m ≤ m * n := Nat.le_mul_of_pos_right m hn
      omega
    · rw [min_eq_right h, max_eq_left h]
      rw [min_eq_right h] at key
      have e : n * (m - 1) = n * m - n := Nat.mul_sub_one n m
      have e2 : m * n = n * m := Nat.mul_comm m n
      have : n ≤ n * m := Nat.le_mul_of_pos_right n hm
      omega
  · rcases le_total m n with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact D3G.tor_lower_le m n hm hn
    · rw [min_eq_right h, max_eq_left h]
      exact D3G.tor_swap (D3G.tor_lower_le n m hn hm)
  · rintro k ⟨s, hi, hb, rfl⟩
    have key := D3G.tor_upper hm hn s hi hb
    rcases le_total m n with h | h
    · rw [min_eq_left h, max_eq_right h]
      rw [min_eq_left (by omega : 2*m ≤ 2*n)] at key
      have e : 2 * m * (n - 1) = 2 * m * n - 2 * m := Nat.mul_sub_one (2*m) n
      have : 2*m ≤ 2*m*n := Nat.le_mul_of_pos_right _ hn
      omega
    · rw [min_eq_right h, max_eq_left h]
      rw [min_eq_right (by omega : 2*n ≤ 2*m)] at key
      have e : 2 * n * (m - 1) = 2 * n * m - 2 * n := Nat.mul_sub_one (2*n) m
      have e2 : 2 * m * n = 2 * n * m := by ring
      have : 2*n ≤ 2*n*m := Nat.le_mul_of_pos_right _ hm
      omega
