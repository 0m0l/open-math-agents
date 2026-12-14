import OMAStatements.S_oeis_a121437
import Mathlib

namespace OMA.S_oeis_a121437
open Finset

def c (k : ℕ) := k * (k + 1) / 2 + 2

theorem cs (k) : c (k + 1) = c k + k + 1 := by
  unfold c; rw [show (k+1)*(k+1+1) = k*(k+1)+2*(k+1) by ring, Nat.add_mul_div_left _ _ two_pos]; ring

theorem cl (j m) : c j ≤ c (j + m) := by unfold c; gcongr <;> omega

def D : ℕ → ℕ → ℕ → ℕ
  | _, 0, _ => 1
  | k, r + 1, a => ∑ i ∈ range a, D (k + 1) r (i + 1 + k)

theorem Ds (k r a) : D k (r+1) (a+1) = D k (r+1) a + D (k+1) r (a+1+k) := sum_range_succ ..

def W (m a : ℕ) := (a + m - 1).choose m

theorem Wp (m a) : W (m+1) (a+1) = W (m+1) a + W m (a+1) := by
  unfold W; rw [show a+1+(m+1)-1 = a+m+1 by omega, Nat.choose_succ_succ', add_comm]; congr 2 <;> omega

def E (j m : ℕ) := c (j + m) - c j

theorem Es (j m) : E j (m+1) = E j m + (j+m) + 1 := by
  have := cl j m; simp only [E, ← add_assoc, cs]; omega

def t (j L a m : ℕ) : ℚ := (-1) ^ (L - m) * W m a * D (j + m) (L - m) (a + E j m)

def P (j L a : ℕ) := ∑ m ∈ range (L + 1), t j L a m

def Y (j L a m : ℕ) : ℚ := W m (a+1) * D (j+m+1) (L-m) (a + E j (m+1))

theorem tel (Y : ℕ → ℚ) (L) : ∑ m ∈ range L, (-1 : ℚ) ^ (L - m) * (Y m + Y (m + 1))
    = (-1) ^ L * Y 0 - Y L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, sum_congr rfl fun m hm => by
      rw [show L + 1 - m = L - m + 1 by simp at hm; omega, pow_succ, mul_neg_one, neg_mul],
      sum_neg_distrib, ih]; simp; ring

theorem W0 (a) : W 0 a = 1 := by simp [W]

theorem dm (j L a m) (h : m < L) :
    t j (L+1) (a+1) (m+1) - t j (L+1) a (m+1) = (-1)^(L-m) * (Y j L a m + Y j L a (m+1)) := by
  obtain ⟨r, hr⟩ : ∃ r, L - m = r + 1 := ⟨L - m - 1, by omega⟩
  rw [t, t, Y, Y, show L+1-(m+1) = r+1 by omega, show L-(m+1) = r by omega, hr,
    show a+1+E j (m+1) = a+E j (m+1)+1 by ring, Ds, Wp, show j+(m+1) = j+m+1 by ring]
  simp only [Es]; push_cast; ring_nf

theorem Ps (j L a) : P j (L+1) (a+1) = P j (L+1) a := by
  rw [← sub_eq_zero, P, P, ← sum_sub_distrib, sum_range_succ', sum_range_succ,
    sum_congr rfl fun m hm => dm j L a m (by simpa using hm), tel]
  simp [t, Y, D, E, Ds, Wp, W0, cs, add_assoc]
  ring_nf

theorem Pz (j L) : ∀ a, P j (L+1) a = 0
  | 0 => sum_eq_zero fun m _ => by cases m <;> simp [t, E, D, W]
  | a + 1 => by rw [Ps, Pz]

def Tf (n k : ℕ) : ℚ := if k ≤ n then (-1) ^ (n - k) * D k (n - k) (c k + 1) else 0

theorem Ae (k j) : A122177 k j = if j ≤ k then (W (k - j) (c j + 1) : ℚ) else 0 := by
  unfold A122177 W c; split_ifs; congr 2; omega; rfl

theorem pe (N n j) (hn : n ≤ N) :
    ∑ k ∈ range (N + 1), Tf n k * A122177 k j = if n = j then 1 else 0 := by
  have z : ∀ k, ¬ (j ≤ k ∧ k ≤ n) → Tf n k * A122177 k j = 0 := fun k h => by
    simp only [Tf, Ae]; split_ifs <;> simp_all
  by_cases hj : j ≤ n
  · rw [← sum_subset (s₁ := Ico j (n+1)) (fun x => by simp; omega) fun x _ h => z x (by simpa using h),
      sum_Ico_eq_sum_range, show n+1-j = n-j+1 by omega]
    trans P j (n-j) (c j+1)
    · refine sum_congr rfl fun m hm => ?_
      simp at hm
      rw [Tf, Ae, t, if_pos (by omega), if_pos (by omega), show n-(j+m) = n-j-m by omega,
        show j+m-j = m by omega, show c (j+m)+1 = c j+1+E j m by have := cl j m; unfold E; omega]
      ring
    rcases hj.eq_or_lt with rfl | h
    · simp [P, t, W, D]
    · obtain ⟨L, hL⟩ : ∃ L, n - j = L + 1 := ⟨n - j - 1, by omega⟩
      rw [hL, Pz, if_neg (by omega)]
  · rw [if_neg (by omega)]; exact sum_eq_zero fun k _ => z k (by omega)

theorem Te (n k) (h : k ≤ n) : T n k = Tf n k := by
  rw [T, dif_pos h, Matrix.inv_eq_left_inv (B := .of fun i k : Fin (n+1) => Tf i k)]; rfl
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Mat, Matrix.of_apply]
  rw [Fin.sum_univ_eq_sum_range (fun k => Tf i k * A122177 k j), pe n i j (by omega)]
  simp [Fin.ext_iff]

theorem LD (r) : ∀ s a, L r s a = D s (r+2) a := by
  induction r <;> intro s a <;> rw [L, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range] <;>
    simp [D, *, add_comm, add_left_comm]

end OMA.S_oeis_a121437
open OMA.S_oeis_a121437

theorem OMA.solution : type_of% @OMA.S_oeis_a121437.main := by
  intro d hd
  rw [Te _ _ (by omega), Tf, if_pos (by omega), LD, show d-1+2 = d+1 by omega]; rfl
