import OMAStatements.S_mo_415163

open OMA.S_mo_415163
open Finset Finset.Nat

namespace OMA.P_mo_415163


noncomputable abbrev M := Ring.multichoose (R := ℝ)
noncomputable abbrev C := Ring.choose (R := ℝ)

lemma negC (r : ℝ) (n : ℕ) : C (-r) n = (-1 : ℝ)^n * M r n := by
  change Ring.choose (-r) n = (-1 : ℝ)^n * Ring.multichoose r n
  rw [Ring.choose_neg']
  change ((Int.negOnePow (n:ℤ) : ℤ) • Ring.multichoose r n) = _
  rw [zsmul_eq_mul, Int.cast_negOnePow_natCast]

lemma chooseV (r s : ℝ) (n : ℕ) :
    (∑ p ∈ antidiagonal n, C r p.1 * C s p.2) = C (r+s) n :=
  (Ring.add_choose_eq n (Commute.all r s)).symm

lemma multiV (r s : ℝ) (n : ℕ) :
    (∑ p ∈ antidiagonal n, M r p.1 * M s p.2) = M (r+s) n := by
  have h := chooseV (-r) (-s) n
  rw [show -r + -s = -(r+s) by ring, negC] at h
  simp_rw [negC] at h
  have he : (∑ p ∈ antidiagonal n, (-1 : ℝ)^p.1 * M r p.1 * ((-1 : ℝ)^p.2 * M s p.2)) =
      ∑ p ∈ antidiagonal n, (-1 : ℝ)^n * (M r p.1 * M s p.2) := by
    apply sum_congr rfl
    intro p hp
    rw [← HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
    ring
  rw [he, ← mul_sum] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h

lemma shiftC (r : ℝ) (n : ℕ) :
    r * C (r-1) n = (r-n) * C r n := by
  have h := Ring.choose_smul_choose r (n := n+1) (k := 1) (by omega)
  have h' := Ring.choose_smul_choose r (n := n+1) (k := n) (by omega)
  simp only [Nat.choose_one_right, Nat.choose_succ_self_right, nsmul_eq_mul,
    Nat.add_sub_cancel, Nat.add_sub_cancel_left, Nat.cast_one, Ring.choose_one_right] at h h'
  rw [← h, h']
  ring

lemma shiftM (r : ℝ) (n : ℕ) :
    r * M (r+1) n = (r+n) * M r n := by
  have h := shiftC (r+n) n
  rw [show r+n-(n:ℝ) = r by ring] at h
  change r * Ring.multichoose (r+1) n = (r+n) * Ring.multichoose r n
  rw [Ring.multichoose_eq r n, Ring.multichoose_eq (r+1) n]
  rw [show r+1+(n:ℝ)-1 = r+n by ring]
  exact h.symm

lemma reindex (t : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℝ) :
    (∑ p ∈ antidiagonal t, ∑ q ∈ antidiagonal p.2,
      ∑ z ∈ antidiagonal p.1, f z.1 z.2 q.1 q.2) =
    ∑ p ∈ antidiagonal t, ∑ q ∈ antidiagonal p.1,
      ∑ z ∈ antidiagonal p.2, f q.1 z.1 q.2 z.2 := by
  simp_rw [sum_sigma']
  refine sum_bij'
    (fun p _ => ⟨(p.2.2.1+p.2.1.1,p.2.2.2+p.2.1.2), (p.2.2.1,p.2.1.1), (p.2.2.2,p.2.1.2)⟩)
    (fun p _ => ⟨(p.2.1.1+p.2.2.1,p.2.1.2+p.2.2.2), (p.2.1.2,p.2.2.2), (p.2.1.1,p.2.2.1)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨p,q⟩,⟨i,j⟩,⟨a,b⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h ⊢
    exact ⟨by omega, trivial, trivial⟩
  · rintro ⟨⟨p,q⟩,⟨a,i⟩,⟨b,j⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h ⊢
    exact ⟨by omega, trivial, trivial⟩
  · rintro ⟨⟨p,q⟩,⟨i,j⟩,⟨a,b⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨_, hq, hp⟩ := h
    simp [hq, hp]
  · rintro ⟨⟨p,q⟩,⟨a,i⟩,⟨b,j⟩⟩ h
    simp only [mem_sigma, HasAntidiagonal.mem_antidiagonal] at h
    obtain ⟨_, hp, hq⟩ := h
    simp [hp, hq]
  · intros
    rfl

lemma sep (u v : ℕ) (f g : ℕ × ℕ → ℝ) :
    (∑ p ∈ antidiagonal u, ∑ q ∈ antidiagonal v, f p * g q) =
      (∑ p ∈ antidiagonal u, f p) * (∑ q ∈ antidiagonal v, g q) := by
  rw [sum_mul]
  exact sum_congr rfl fun p _ => (mul_sum ..).symm

lemma weighted (s : ℝ) (u v : ℕ) :
    (∑ p ∈ antidiagonal u, ∑ q ∈ antidiagonal v,
      ((p.1 : ℝ)+(q.1 : ℝ)+1) * M s p.2 * C s q.2 * (-1 : ℝ)^q.1) =
      M (s+2) u * C (s-1) v + M (s+1) u * C (s-2) v - M (s+1) u * C (s-1) v := by
  have he : ∀ p q : ℕ × ℕ,
      ((p.1 : ℝ)+(q.1 : ℝ)+1) * M s p.2 * C s q.2 * (-1 : ℝ)^q.1 =
      (M 2 p.1 * M s p.2) * (C (-1) q.1 * C s q.2) +
      (M 1 p.1 * M s p.2) * (C (-2) q.1 * C s q.2) -
      (M 1 p.1 * M s p.2) * (C (-1) q.1 * C s q.2) := by
    intro p q
    rw [negC, negC]
    simp only [Ring.multichoose_one, Ring.multichoose_two]
    ring
  simp_rw [he, sum_sub_distrib, sum_add_distrib, sep, multiV, chooseV]
  congr 1 <;> ring_nf

lemma normalized (s : ℝ) (t u v : ℕ) (h₁ : M (s+1) u ≠ 0)
    (h₂ : C (s-1) v ≠ 0) (hs₁ : s+1 ≠ 0) (hs₂ : s-1 ≠ 0) :
    (∑ p ∈ antidiagonal u, ∑ q ∈ antidiagonal v,
      (((p.1 : ℝ)+(q.1 : ℝ)+1) * M s p.2 * C s q.2 * (-1 : ℝ)^q.1) /
      (((t : ℝ)+1)*M (s+1) u*C (s-1) v)) =
      (1 + (u:ℝ)/(s+1) - (v:ℝ)/(s-1))/((t:ℝ)+1) := by
  simp_rw [← sum_div]
  rw [weighted]
  have hm := shiftM (s+1) u
  have hc := shiftC (s-1) v
  rw [show s+1+1 = s+2 by ring] at hm
  rw [show s-1-1 = s-2 by ring] at hc
  have ht : (t:ℝ)+1 ≠ 0 := by positivity
  field_simp [h₁,h₂,hs₁,hs₂,ht]
  linear_combination (s-1) * C (s-1) v * hm + (s+1) * M (s+1) u * hc


end OMA.P_mo_415163

open OMA.P_mo_415163

theorem OMA.solution : type_of% @OMA.S_mo_415163.main := by
  intro x y h₁ h₂ t
  have hs₁ : x+y+1 ≠ 0 := by simpa [Ring.multichoose_one_right] using h₁ 1
  have hs₂ : x+y-1 ≠ 0 := by simpa [Ring.choose_one_right] using h₂ 1
  unfold diagonalCoeff
  simp_rw [sum_const, card_antidiagonal, nsmul_eq_mul, mul_one, multiV, chooseV, Nat.cast_add, Nat.cast_one]
  have he : ∀ p q : ℕ × ℕ,
    (∑ k ∈ range (p.1+1),
      ((p.1:ℝ)+1)*M (x+y) q.1*C (x+y) q.2*(-1:ℝ)^k /
        (((t:ℝ)+1)*M (x+y+1) (p.1-k+q.1)*C (x+y-1) (k+q.2))) =
    ∑ z ∈ antidiagonal p.1,
      ((z.1:ℝ)+(z.2:ℝ)+1)*M (x+y) q.1*C (x+y) q.2*(-1:ℝ)^z.2 /
        (((t:ℝ)+1)*M (x+y+1) (z.1+q.1)*C (x+y-1) (z.2+q.2)) := by
    intro p q
    rw [← sum_antidiagonal_eq_sum_range_succ (fun k a =>
      ((p.1:ℝ)+1)*M (x+y) q.1*C (x+y) q.2*(-1:ℝ)^k /
        (((t:ℝ)+1)*M (x+y+1) (a+q.1)*C (x+y-1) (k+q.2))) p.1]
    rw [← sum_antidiagonal_swap]
    apply sum_congr rfl
    intro z hz
    have h := HasAntidiagonal.mem_antidiagonal.mp hz
    have hh : p.1-z.2 = z.1 := by omega
    simp [hh, ← Nat.cast_add, h]
  simp_rw [he]
  rw [reindex t (fun a b i j =>
    ((a:ℝ)+(b:ℝ)+1)*M (x+y) i*C (x+y) j*(-1:ℝ)^b /
      (((t:ℝ)+1)*M (x+y+1) (a+i)*C (x+y-1) (b+j)))]
  have hn : ∀ p ∈ antidiagonal t,
      (∑ q ∈ antidiagonal p.1, ∑ z ∈ antidiagonal p.2,
      ((q.1:ℝ)+(z.1:ℝ)+1)*M (x+y) q.2*C (x+y) z.2*(-1:ℝ)^z.1 /
        (((t:ℝ)+1)*M (x+y+1) (q.1+q.2)*C (x+y-1) (z.1+z.2))) =
      (1+(p.1:ℝ)/(x+y+1)-(p.2:ℝ)/(x+y-1))/((t:ℝ)+1) := by
    intro p hp
    rw [← normalized (x+y) t p.1 p.2 (h₁ _) (h₂ _) hs₁ hs₂]
    apply sum_congr rfl
    intro q hq
    apply sum_congr rfl
    intro z hz
    rw [HasAntidiagonal.mem_antidiagonal.mp hq, HasAntidiagonal.mem_antidiagonal.mp hz]
  rw [sum_congr rfl hn]
  let F : ℕ × ℕ → ℝ := fun p => (1+(p.1:ℝ)/(x+y+1)-(p.2:ℝ)/(x+y-1))/((t:ℝ)+1)
  change (∑ p ∈ antidiagonal t, F p) = _
  have hswap := sum_antidiagonal_swap (n := t) (f := F)
  have hc : ∀ p ∈ antidiagonal t, F p + F p.swap =
      (2 + (t:ℝ)/(x+y+1) - (t:ℝ)/(x+y-1))/((t:ℝ)+1) := by
    intro p hp
    have h := congrArg (fun n : ℕ => (n:ℝ)) (HasAntidiagonal.mem_antidiagonal.mp hp)
    push_cast at h
    dsimp [F]
    rw [← h]
    ring
  have hsum := sum_congr (rfl : antidiagonal t = antidiagonal t) hc
  rw [sum_add_distrib, hswap, sum_const, card_antidiagonal, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
  have ht : (t:ℝ)+1 ≠ 0 := by positivity
  have hsq : (x+y)^2-1 ≠ 0 := by rw [show (x+y)^2-1 = (x+y+1)*(x+y-1) by ring]; exact mul_ne_zero hs₁ hs₂
  field_simp [ht, hs₁, hs₂] at hsum
  field_simp [hsq]
  linear_combination (1/2 : ℝ) * hsum
