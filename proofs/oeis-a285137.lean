import OMAStatements.S_oeis_a285137
import Mathlib
namespace MG

-- structural facts about W k = F^[k] s0
theorem flatMap_len (τ : ℕ → List ℕ) (h2 : ∀ x, 2 ≤ (τ x).length) (w : List ℕ) :
    2 * w.length ≤ (w.flatMap τ).length := by
  induction w with
  | nil => simp
  | cons y ys ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := h2 y
    omega

theorem W_len (τ : ℕ → List ℕ) (h2 : ∀ x, 2 ≤ (τ x).length) (s0 : List ℕ) (hs0 : 1 ≤ s0.length) (k : ℕ) :
    k + 1 ≤ ((fun w : List ℕ => w.flatMap τ)^[k] s0).length := by
  induction k with
  | zero => simpa using hs0
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have := flatMap_len τ h2 ((fun w : List ℕ => w.flatMap τ)^[k] s0)
    omega

theorem W_prefix (τ : ℕ → List ℕ) (s0 : List ℕ) (hpre : s0 <+: s0.flatMap τ) (k : ℕ) :
    ((fun w : List ℕ => w.flatMap τ)^[k] s0) <+: ((fun w : List ℕ => w.flatMap τ)^[k+1] s0) := by
  induction k with
  | zero => rw [Function.iterate_succ_apply']; simpa using hpre
  | succ k ih =>
    rw [Function.iterate_succ_apply' _ (k+1), Function.iterate_succ_apply' _ k]
    obtain ⟨u, hu⟩ := ih
    rw [Function.iterate_succ_apply'] at hu
    refine ⟨u.flatMap τ, ?_⟩
    rw [← List.flatMap_append, hu]

theorem W_prefix_le (τ : ℕ → List ℕ) (s0 : List ℕ) (hpre : s0 <+: s0.flatMap τ) {k k' : ℕ} (h : k ≤ k') :
    ((fun w : List ℕ => w.flatMap τ)^[k] s0) <+: ((fun w : List ℕ => w.flatMap τ)^[k'] s0) := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (W_prefix τ s0 hpre _)

theorem getD_prefix {l1 l2 : List ℕ} (h : l1 <+: l2) {j : ℕ} (hj : j < l1.length) :
    l1.getD j 0 = l2.getD j 0 := by
  rw [List.prefix_iff_eq_take] at h
  rw [h, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj]

set_option maxHeartbeats 1000000 in
theorem a_val (τ : ℕ → List ℕ) (s0 : List ℕ) (hpre : s0 <+: s0.flatMap τ) (hs0 : 1 ≤ s0.length)
    (h2 : ∀ x, 2 ≤ (τ x).length) (A : ℕ → ℕ) (b : ℕ)
    (hA : ∀ i, 1 ≤ i → A i = (((fun w : List ℕ => w.flatMap τ)^[i] s0).getD (i - 1) 0))
    (n0 m0 k : ℕ)
    (hk : m0 < (((fun w : List ℕ => w.flatMap τ)^[k] s0)).length)
    (hp : 1 ≤ m0 ∧ (((fun w : List ℕ => w.flatMap τ)^[k] s0)).getD (m0 - 1) 0 = b)
    (hc : Nat.count (fun i => 1 ≤ i ∧ (((fun w : List ℕ => w.flatMap τ)^[k] s0)).getD (i - 1) 0 = b) m0 = n0 - 1) :
    Nat.nth (fun i => 1 ≤ i ∧ A i = b) (n0 - 1) = m0 := by
  set W := fun k => (fun w : List ℕ => w.flatMap τ)^[k] s0 with hW
  have hk' : m0 < (W k).length := hk
  have hAe : ∀ i, 1 ≤ i → i ≤ m0 → A i = (W k).getD (i - 1) 0 := by
    intro i hi him
    rw [hA i hi]
    have hli : i - 1 < (W i).length := by
      have : i + 1 ≤ (W i).length := W_len τ h2 s0 hs0 i
      omega
    rcases le_total k i with hki | hik
    · exact (getD_prefix (W_prefix_le τ s0 hpre hki) (by omega)).symm
    · exact getD_prefix (W_prefix_le τ s0 hpre hik) hli
  have hpm : 1 ≤ m0 ∧ A m0 = b := ⟨hp.1, by rw [hAe m0 hp.1 le_rfl]; exact hp.2⟩
  have hcount : Nat.count (fun i => 1 ≤ i ∧ A i = b) m0 = n0 - 1 := by
    rw [← hc, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro i hi
    rw [Finset.mem_range] at hi
    constructor
    · rintro ⟨h1, h3⟩; exact ⟨h1, by rw [← hAe i h1 hi.le]; exact h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨h1, by rw [hAe i h1 hi.le]; exact h3⟩
  have := Nat.nth_count (p := fun i => 1 ≤ i ∧ A i = b) hpm
  rwa [hcount] at this

end MG

namespace OMA.S_oeis_a285137

def tau : ℕ → List ℕ
  | 0 => [0, 0, 0, 1, 1, 0]
  | _ => [1, 0, 1, 0, 1, 0, 0, 0, 0, 1]

def s0 : List ℕ := [1, 0]

theorem hs1 : ((173205:ℝ)/100000) < (Real.sqrt 3) := by
  apply Real.lt_sqrt_of_sq_lt; norm_num
theorem hs2 : (Real.sqrt 3) < ((173206:ℝ)/100000) := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num
theorem hpre : s0 <+: s0.flatMap tau := ⟨[1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0], by simp [s0, tau]⟩

theorem f2 : (fun w : List ℕ => w.flatMap sigma)^[2] = fun w : List ℕ => w.flatMap tau := by
  funext w
  show (w.flatMap sigma).flatMap sigma = _
  rw [List.flatMap_assoc]
  congr 1
  funext x
  rcases x with _ | x <;> rfl
theorem iter_eq (i : ℕ) : iter (2 * i + 1) = (fun w : List ℕ => w.flatMap tau)^[i] s0 := by
  unfold iter
  rw [Function.iterate_succ_apply, Function.iterate_mul, f2]
  rfl
theorem hA' (i : ℕ) (_ : 1 ≤ i) : A285136 i = (((fun w : List ℕ => w.flatMap tau)^[i] s0).getD (i - 1) 0) := by
  show ((iter (2 * i + 1)).getD (i - 1) 0) = _
  rw [iter_eq]

theorem hr12 : Real.sqrt (1 / 3) = Real.sqrt 3 / 3 := by
  rw [show (1 / 3 : ℝ) = 3 / 3 ^ 2 by norm_num, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]

theorem a_n0 : a 3 = 6 := by
  have h2 : ∀ x, 2 ≤ (tau x).length := by intro x; rcases x with _ | x <;> simp [tau]
  exact MG.a_val tau s0 hpre (by simp [s0]) h2 A285136 0 hA' 3 6 1 (by decide) (by decide) (by decide)
theorem disp : ¬ (∀ n : ℕ, 1 ≤ n → -1 < (n : ℝ) * (1 + Real.sqrt (1 / 3)) - a n ∧ (n : ℝ) * (1 + Real.sqrt (1 / 3)) - a n < 1) := by
  intro h
  have h0 := h 3 (by norm_num)
  rw [a_n0] at h0
  simp only [hr12] at h0
  have h1 := hs1; have h2 := hs2
  obtain ⟨h3, h4⟩ := h0
  push_cast at h3 h4
  nlinarith [hs1, hs2]
end OMA.S_oeis_a285137

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a285137.main) := OMA.S_oeis_a285137.disp
