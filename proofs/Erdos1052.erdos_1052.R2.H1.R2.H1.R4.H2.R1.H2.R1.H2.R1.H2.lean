import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1

open Nat Finset List

private lemma ratioEstimate (a : List ℕ) (M : ℕ) (h : ∀ x ∈ a, M ≤ x) :
    (hm : 0 < M) :
    M * (a.map succ).prod ≤ (M + (2 ^ a.length - 1)) * a.prod := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hi := ih (fun y hy => h y (by simp [hy])) hm
    have hc : 0 < (2 : ℕ) ^ xs.length := by positivity
    have he : 2 ^ (xs.length + 1) - 1 = 2 * (2 ^ xs.length - 1) + 1 := by
      rw [pow_succ]
      omega
    simp only [List.map_cons, List.prod_cons, length_cons, he]
    calc
      _ = (x + 1) * (M * (xs.map succ).prod) := by simp only [succ_eq_add_one]; ring
      _ ≤ (x + 1) * ((M + (2 ^ xs.length - 1)) * xs.prod) :=
        mul_le_mul_left _ hi
      _ ≤ _ := by
        have ht := Nat.mul_le_mul_right (2 ^ xs.length - 1) (show 1 ≤ x by omega)
        have hh : (x + 1) * (M + (2 ^ xs.length - 1)) ≤
            (M + (2 * (2 ^ xs.length - 1) + 1)) * x := by nlinarith
        simpa only [mul_assoc] using Nat.mul_le_mul_right xs.prod hh

private lemma boundedRatio (k p q : ℕ) (hp : 0 < p) :
    ∃ B : ℕ, ∀ a : List ℕ, a.length ≤ k →
      p * (a.map succ).prod = q * a.prod → a.prod ≤ B := by
  classical
  induction k generalizing p q with
  | zero =>
    exact ⟨1, fun a ha _ => by simp [length_eq_zero_iff.mp (by omega : a.length = 0)]⟩
  | succ k ih =>
    let M := p * 2 ^ (k + 1) + 1
    have sub (x : ℕ) := ih (p * (x + 1)) (q * x) (by positivity)
    choose B hb using sub
    refine ⟨1 + ∑ x ∈ range M, x * B x, ?_⟩
    intro a ha eqn
    by_cases hnil : a = []
    · simp [hnil]
    by_cases hz : a.prod = 0
    · simp [hz]
    have strict (l : List ℕ) : l ≠ [] → l.prod < (l.map succ).prod := by
      induction l with
      | nil => simp
      | cons x xs hi =>
        intro _
        have hh : xs.prod ≤ (xs.map succ).prod := by
          by_cases e : xs = []
          · simp [e]
          · exact (hi e).le
        have pos : 0 < (xs.map succ).prod := by
          apply List.prod_pos
          simp
        simp only [List.prod_cons, List.map_cons]
        nlinarith [mul_le_mul_left x hh]
    have pq : p < q := by
      by_contra! h
      nlinarith [mul_le_mul_right a.prod h, mul_lt_mul_of_pos_left (strict a hnil) hp]
    have small : ∃ x ∈ a, x < M := by
      by_contra! h
      have est := ratioEstimate a M h (by dsimp [M]; positivity)
      have hk : 2 ^ a.length ≤ (2:ℕ) ^ (k+1) := Nat.pow_le_pow_right (by decide) ha
      have gap : p * (2 ^ a.length - 1) < M := by
        dsimp [M]
        have := mul_le_mul_left p (le_trans (sub_le _ 1) hk)
        omega
      have hc : p * (M + (2 ^ a.length - 1)) < M * q := by
        nlinarith [mul_le_mul_left M (show p+1 ≤ q by omega)]
      nlinarith [mul_le_mul_left p est, mul_lt_mul_of_pos_right hc (pos_of_ne_zero hz),
        congrArg (fun t : ℕ => M*t) eqn]
    obtain ⟨x, hx, hM⟩ := small
    obtain ⟨u,v,rfl⟩ := mem_iff_append.mp hx
    have ht := hb x (u ++ v) (by simp at ha ⊢; omega) (by
      simp [prod_append] at eqn ⊢
      simpa only [mul_assoc, mul_comm, mul_left_comm] using eqn)
    have hs := single_le_sum (f := fun y => y * B y)
      (fun y _ => zero_le _) (mem_range.mpr hM)
    have hh := mul_le_mul_left x ht
    simp [prod_append, mul_left_comm] at hh ⊢
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H2_R1_H2_R1_H2_R1.H2 := by
  intro k
  simpa using boundedRatio k 1 2 (by decide)
