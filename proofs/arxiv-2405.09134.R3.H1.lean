import OMAReductions.R_arxiv_2405_09134_R3

/-!
# A parity-sensitive center on the integer lattice

Credit: @William7743 with Codex. This proves H1 of @Deldor14's R3 reduction,
using its suggestion to weight a point by t−1 plus the size of the opposite class.
Source: https://github.com/lefttosolve2/open-math-agents/blob/b3fd676637087af5610a525f2f24a2670e45a86c/reductions/arxiv-2405.09134.R3.lean

Doubling the weights lets us express them using the sum B of the signs.
The total weight contains a correction of −B². In the distance estimate
the two terms that are linear in B cancel exactly.
-/

open Finset OMA.S_arxiv_2405_09134 OMA.R_arxiv_2405_09134_R3
namespace OMA.ParityCenter
variable {n : ℕ}

/-- The parity of the distance is the difference of the two colors. -/
lemma color_dist (x y : Lattice n) :
    (l1Distance x y : ℤ) ≡ (∑ i, x i) - (∑ i, y i) [ZMOD 2] := by
  unfold l1Distance
  rw [Nat.cast_sum, ← sum_sub_distrib]
  suffices ∀ s : Finset (Fin n),
      (∑ i ∈ s, ((x i - y i).natAbs : ℤ)) ≡ ∑ i ∈ s, (x i - y i) [ZMOD 2] from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    apply Int.ModEq.add _ ih
    unfold Int.ModEq
    omega

/-- Estimate the distance sum of the weighted center before normalizing it. -/
lemma average (A : Finset (Lattice n)) (w : Lattice n → ℝ)
    (hw : ∀ y ∈ A, 0 ≤ w y) (hW : 0 < ∑ y ∈ A, w y)
    (x : Lattice n) (r : ℝ)
    (h : ∑ y ∈ A, w y * (l1Distance y x : ℝ) ≤ (∑ y ∈ A, w y) * r) :
    ∑ i, |(∑ y ∈ A, w y * (y i : ℝ)) / (∑ y ∈ A, w y) - x i| ≤ r := by
  let W := ∑ y ∈ A, w y
  have one (i : Fin n) :
      |(∑ y ∈ A, w y * (y i : ℝ)) / W - x i| ≤
      (∑ y ∈ A, w y * |(y i : ℝ) - x i|) / W := by
    rw [div_sub' hW.ne', abs_div, abs_of_pos hW]
    apply div_le_div_of_nonneg_right _ hW.le
    rw [sum_mul, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl ?_))
    intro y hy
    rw [← mul_sub, abs_mul, abs_of_nonneg (hw y hy)]
  refine (sum_le_sum (fun i _ => one i)).trans ?_
  rw [← sum_div, sum_comm, div_le_iff₀ hW, mul_comm r]
  simp_rw [← mul_sum, taxi_lift]
  exact h

/-- The signs are ±1 in the parity case and identically zero otherwise.
The contribution from the diagonal compensates for the imbalance of the signs. -/
lemma weights (A : Finset (Lattice n)) (ne : A.Nonempty) (t k e : ℝ)
    (hk : (A.card : ℝ) ≤ k) (he : 0 ≤ e) (hr : 0 < t-e)
    (s : Lattice n → ℝ) (hs : ∀ x, s x * s x = e)
    (hd : ∀ x ∈ A, ∀ y ∈ A, 2 * (l1Distance y x : ℝ) ≤
      2*t - e - s x * s y - (if y = x then 2*(t-e) else 0)) :
    ∃ w : Lattice n → ℝ, (∀ y ∈ A, 0 ≤ w y) ∧ 0 < ∑ y ∈ A, w y ∧
      ∀ x ∈ A, ∑ y ∈ A, w y * (l1Distance y x : ℝ) ≤
        (∑ y ∈ A, w y) * (t - ((t-e)/k + e/2)) := by
  let m : ℝ := A.card
  let B := ∑ y ∈ A, s y
  let D := 2*(t-e) + m*e
  let w := fun y => D - s y * B
  let W := ∑ y ∈ A, w y
  have hm : 0 < m := by unfold m; exact_mod_cast card_pos.mpr ne
  have kp : 0 < k := hm.trans_le hk
  have dp : 0 < D := by unfold D; positivity
  have wp (y : Lattice n) : 0 < w y := by
    have bd : s y * B ≤ m * e := by
      unfold B
      rw [mul_sum]
      calc
        _ ≤ ∑ _i ∈ A, e := by
          apply sum_le_sum
          intro i _
          nlinarith [hs y, hs i, sq_nonneg (s y - s i)]
        _ = _ := by simp [m]
    unfold w D
    linarith
  have pos : 0 < W := sum_pos (fun y _ => wp y) ne
  have mass : W = m*D - B*B := by
    unfold W w
    rw [sum_sub_distrib, ← sum_mul]
    simp [m,B]
  have signed : ∑ y ∈ A, w y * s y = 2*(t-e)*B := by
    calc
      _ = ∑ y ∈ A, (D * s y - e * B) := by
        refine sum_congr rfl ?_
        intro y _
        unfold w
        rw [sub_mul, mul_right_comm (s y) B, hs]
      _ = D*B - m*(e*B) := by rw [sum_sub_distrib, ← mul_sum]; simp [m,B]
      _ = _ := by unfold D; ring
  have gain : W * ((t-e)/k) ≤ D*(t-e) := by
    rw [← mul_div_assoc, div_le_iff₀ kp, mul_right_comm D]
    apply mul_le_mul_of_nonneg_right _ hr.le
    rw [mass, mul_comm D]
    exact (sub_le_self _ (mul_self_nonneg B)).trans (mul_le_mul_of_nonneg_right hk dp.le)
  refine ⟨w,fun y _ => (wp y).le,pos,?_⟩
  intro x hx
  have bound : 2 * (∑ y ∈ A, w y * (l1Distance y x : ℝ)) ≤
      (2*t-e)*W - s x * (2*(t-e)*B) - 2*(t-e)*w x := by
    have diag : (∑ y ∈ A, if y = x then 2*(t-e)*w y else 0) = 2*(t-e)*w x := by
      simp [hx]
    rw [← signed, show W = ∑ y ∈ A, w y from rfl, mul_sum, mul_sum, mul_sum,
      ← sum_sub_distrib, ← diag,
      ← sum_sub_distrib]
    refine sum_le_sum ?_
    intro y hy
    have h := mul_le_mul_of_nonneg_left (hd x hx y hy) (wp y).le
    split_ifs at h ⊢ <;> linarith
  change _ ≤ W * _
  unfold w at bound
  linarith

noncomputable def sign (x : Lattice n) : ℝ :=
  if (∑ i, x i) % 2 = 0 then 1 else -1

lemma sign_square (x : Lattice n) : sign x * sign x = 1 := by
  unfold sign
  split <;> norm_num

lemma parity_bound (x y : Lattice n) (t : ℕ) (ht : Odd t)
    (h : (l1Distance y x : ℝ) ≤ t) :
    2 * (l1Distance y x : ℝ) ≤ 2*(t : ℝ) - 1 - sign x * sign y -
      (if y = x then 2*((t : ℝ)-1) else 0) := by
  by_cases eq : y = x
  · subst y
    rw [if_pos rfl, sign_square]
    simp [l1Distance]
    linarith
  rw [if_neg eq]
  have hp := color_dist y x
  unfold Int.ModEq at hp
  have le : l1Distance y x ≤ t := by exact_mod_cast h
  obtain ⟨u,hu⟩ := ht
  have strict (e : (∑ i, x i) % 2 = (∑ i, y i) % 2) :
      (l1Distance y x : ℝ) + 1 ≤ t := by
    exact_mod_cast (show l1Distance y x + 1 ≤ t by omega)
  unfold sign
  split_ifs <;> first | linarith | linarith [strict (by omega)]

end OMA.ParityCenter

open OMA.ParityCenter

theorem OMA.solution : OMA.R_arxiv_2405_09134_R3.H1 := by
  classical
  intro n t k ht hk S small A sub size
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rcases S.eq_empty_or_nonempty with rfl | ⟨y,hy⟩
    · exact ⟨0, by simp⟩
    · exact ⟨fun i => y i, fun x hx => by rw [taxi_lift]; exact small y hy x hx, by simp⟩
  have size' : (A.card : ℝ) ≤ k := by exact_mod_cast size
  have get : ∃ w : Lattice n → ℝ, (∀ y ∈ A, 0 ≤ w y) ∧ 0 < ∑ y ∈ A, w y ∧
      ∀ x ∈ A, ∑ y ∈ A, w y * (l1Distance y x : ℝ) ≤
        (∑ y ∈ A, w y) * ((t : ℝ) -
        (if Odd t ∧ 1 < t then ((t : ℝ)-1) / k + 1/2 else (t : ℝ)/k)) := by
    by_cases odd : Odd t ∧ 1 < t
    · simp only [if_pos odd]
      exact weights A hA t k 1 size' zero_le_one
        (sub_pos.mpr (by exact_mod_cast odd.2)) sign sign_square
        (fun x hx y hy => parity_bound x y t odd.1 (small y (sub hy) x (sub hx)))
    · simp only [if_neg odd]
      have g := weights A hA t k 0 size' le_rfl
        (by simpa using (show (0:ℝ) < t by exact_mod_cast ht)) (fun _ => 0) (by simp)
      simp only [sub_zero, zero_mul, zero_div, add_zero] at g
      apply g
      intro x hx y hy
      split
      · next eq => subst y; simp [l1Distance]
      · linarith [small y (sub hy) x (sub hx)]
  obtain ⟨w, hw, hW, gain⟩ := get
  refine ⟨fun i => (∑ y ∈ A, w y * (y i : ℝ)) / (∑ y ∈ A, w y), ?_,
    fun x hx => average A w hw hW x _ (gain x hx)⟩
  intro x hx
  apply average A w hw hW
  rw [sum_mul]
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (small y (sub hy) x hx) (hw y hy)

