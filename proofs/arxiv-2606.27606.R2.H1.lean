import OMAReductions.R_arxiv_2606_27606_R2

/-!
Proof of `OMA.R_arxiv_2606_27606_R2.H1`: polarization identity identifying the
rows `L` of the odd-index quadratic form `Q`.

Expanding `Q (v + d) - Q v - Q d` separates into the cubic convolution term
`C N (e + v + d) - C N (e + v) - C N (e + d) + C N e` and the energy term
`-2 * a * (E3 N (v + d) - E3 N v - E3 N d)`. By parity support of `e`, `v`,
and `d = 1_{· = i}` (with `i` odd), each summand of the convolution difference
splits into six bilinear terms that pair by symmetry `K x y = K y x` into
`2 * L i`.
-/

namespace OMA.P_arxiv_2606_27606_R2_H1

open OMA.S_arxiv_2606_27606 Finset

private def K (a b : ℕ) : ℝ :=
  ((a : ℝ) + b) * ((a : ℝ) ^ 2 + a * b + (b : ℝ) ^ 2)

private lemma K_symm (a b : ℕ) : K a b = K b a := by
  unfold K
  ring

private lemma term_polar (e v d : ℕ → ℝ)
    (he : ∀ k, k % 2 = 1 → e k = 0)
    (hv : ∀ k, k % 2 = 0 → v k = 0)
    (hd : ∀ k, k % 2 = 0 → d k = 0)
    (x y : ℕ) :
    (e x + (v x + d x)) * (e y + (v y + d y)) * (e (x + y) + (v (x + y) + d (x + y))) -
      (e x + v x) * (e y + v y) * (e (x + y) + v (x + y)) -
      (e x + d x) * (e y + d y) * (e (x + y) + d (x + y)) +
      e x * e y * e (x + y) =
    e y * d x * v (x + y) + e x * d y * v (x + y) +
      e (x + y) * d x * v y + e (x + y) * v x * d y +
      e x * v y * d (x + y) + e y * v x * d (x + y) := by
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;>
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy
  · rw [hv x hx, hd x hx, hv y hy, hd y hy, hv (x + y) (by omega), hd (x + y) (by omega)]
    ring
  · rw [hv x hx, hd x hx, he y hy, he (x + y) (by omega)]
    ring
  · rw [he x hx, hv y hy, hd y hy, he (x + y) (by omega)]
    ring
  · rw [he x hx, he y hy, hv (x + y) (by omega), hd (x + y) (by omega)]
    ring

private lemma sum_swap_Icc (N : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, f x y = ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, f y x := by
  rw [Finset.sum_comm]

private lemma sum_out_eq (N i : ℕ) (hi : i ∈ Icc 1 N) (e v : ℕ → ℝ) :
    (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
        K x y * (e x * v y * (if x + y = i then (1 : ℝ) else 0))) =
      ∑ j ∈ Icc 1 (i - 1), K j (i - j) * e j * v (i - j) := by
  have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
  have hiN : i ≤ N := (mem_Icc.mp hi).2
  have hsub : Icc 1 (i - 1) ⊆ Icc 1 N := by
    intro x hx
    rw [mem_Icc] at hx ⊢
    omega
  calc
    (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
        K x y * (e x * v y * (if x + y = i then (1 : ℝ) else 0)))
        = ∑ x ∈ Icc 1 (i - 1), ∑ y ∈ Icc 1 N,
            K x y * (e x * v y * (if x + y = i then (1 : ℝ) else 0)) := by
          symm
          refine Finset.sum_subset hsub fun x hx hnot => ?_
          rw [mem_Icc] at hx hnot
          refine Finset.sum_eq_zero fun y hy => ?_
          rw [mem_Icc] at hy
          have hne : x + y ≠ i := by omega
          simp [hne]
    _ = ∑ j ∈ Icc 1 (i - 1), K j (i - j) * e j * v (i - j) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [mem_Icc] at hj
          have hij : i - j ∈ Icc 1 N := mem_Icc.mpr ⟨by omega, by omega⟩
          rw [Finset.sum_eq_single (i - j)]
          · have hadd : j + (i - j) = i := by omega
            simp [hadd, mul_assoc]
          · intro y _ hyne
            have hne : j + y ≠ i := by omega
            simp [hne]
          · intro hnot
            exact absurd hij hnot

end OMA.P_arxiv_2606_27606_R2_H1

theorem OMA.solution : OMA.R_arxiv_2606_27606_R2.H1 := by
  intro N e v a he hv
  dsimp only
  intro i hi hiodd
  open OMA.S_arxiv_2606_27606 OMA.P_arxiv_2606_27606_R2_H1 Finset in
  let d : ℕ → ℝ := fun j => if j = i then (1 : ℝ) else 0
  have he' : ∀ k, k % 2 = 1 → e k = 0 := fun k hk => he k (Or.inl hk)
  have hv' : ∀ k, k % 2 = 0 → v k = 0 := fun k hk => hv k (Or.inl hk)
  have hd' : ∀ k, k % 2 = 0 → d k = 0 := by
    intro k hk
    have hne : k ≠ i := by omega
    simp [d, hne]
  have hE3 :
      E3 N (fun j => v j + d j) - E3 N v - E3 N d = 2 * (i : ℝ) ^ 3 * v i := by
    unfold E3
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hcongr :
        (∑ n ∈ Icc 1 N,
            ((n : ℝ) ^ 3 * (v n + d n) ^ 2 - (n : ℝ) ^ 3 * v n ^ 2 - (n : ℝ) ^ 3 * d n ^ 2)) =
          ∑ n ∈ Icc 1 N, if n = i then 2 * (i : ℝ) ^ 3 * v i else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hni : n = i
      · subst hni
        simp [d]
        ring
      · simp [d, hni]
    rw [hcongr, Finset.sum_ite_eq' (Icc 1 N) i]
    simp [hi]
  have hC :
      C N (fun j => e j + (v j + d j)) - C N (fun j => e j + v j) -
          C N (fun j => e j + d j) + C N e =
        2 * ((∑ j ∈ Icc 1 N, K i j * (e j * v (i + j) + v j * e (i + j))) +
          (∑ j ∈ Icc 1 (i - 1), K j (i - j) * e j * v (i - j))) := by
    have hC_expand :
        C N (fun j => e j + (v j + d j)) - C N (fun j => e j + v j) -
            C N (fun j => e j + d j) + C N e =
          ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
            K x y *
              (e y * d x * v (x + y) + e x * d y * v (x + y) +
                e (x + y) * d x * v y + e (x + y) * v x * d y +
                e x * v y * d (x + y) + e y * v x * d (x + y)) := by
      unfold C
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      have htp := term_polar e v d he' hv' hd' x y
      have hK : ((x : ℝ) + y) * ((x : ℝ) ^ 2 + x * y + (y : ℝ) ^ 2) = K x y := rfl
      rw [hK]
      linear_combination K x y * htp
    have hsplit :
        (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N,
            K x y *
              (e y * d x * v (x + y) + e x * d y * v (x + y) +
                e (x + y) * d x * v y + e (x + y) * v x * d y +
                e x * v y * d (x + y) + e y * v x * d (x + y))) =
          (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, K x y * (e y * d x * v (x + y))) +
          (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, K x y * (e x * d y * v (x + y))) +
          (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, K x y * (e (x + y) * d x * v y)) +
          (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, K x y * (e (x + y) * v x * d y)) +
          (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, K x y * (e x * v y * d (x + y))) +
          (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, K x y * (e y * v x * d (x + y))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    have h1 :
        (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, K x y * (e y * d x * v (x + y))) =
          ∑ j ∈ Icc 1 N, K i j * (e j * v (i + j)) := by
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp [d]
      · intro x _ hxne
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [d, hxne]
      · intro hnot
        exact absurd hi hnot
    have h2 :
        (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, K x y * (e x * d y * v (x + y))) =
          ∑ j ∈ Icc 1 N, K i j * (e j * v (i + j)) := by
      rw [sum_swap_Icc]
      have heq :
          (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, K y x * (e y * d x * v (y + x))) =
            ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, K x y * (e y * d x * v (x + y)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [K_symm y x, add_comm y x]
      rw [heq, h1]
    have h3 :
        (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, K x y * (e (x + y) * d x * v y)) =
          ∑ j ∈ Icc 1 N, K i j * (v j * e (i + j)) := by
      rw [Finset.sum_eq_single i]
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [d, ↓reduceIte, mul_one]
        ring
      · intro x _ hxne
        refine Finset.sum_eq_zero fun y _ => ?_
        simp [d, hxne]
      · intro hnot
        exact absurd hi hnot
    have h4 :
        (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, K x y * (e (x + y) * v x * d y)) =
          ∑ j ∈ Icc 1 N, K i j * (v j * e (i + j)) := by
      rw [sum_swap_Icc]
      have heq :
          (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, K y x * (e (y + x) * v y * d x)) =
            ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, K x y * (e (x + y) * d x * v y) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [K_symm y x, add_comm y x]
        ring
      rw [heq, h3]
    have h5 :
        (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, K x y * (e x * v y * d (x + y))) =
          ∑ j ∈ Icc 1 (i - 1), K j (i - j) * e j * v (i - j) :=
      sum_out_eq N i hi e v
    have h6 :
        (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, K x y * (e y * v x * d (x + y))) =
          ∑ j ∈ Icc 1 (i - 1), K j (i - j) * e j * v (i - j) := by
      rw [sum_swap_Icc]
      have heq :
          (∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, K y x * (e x * v y * d (y + x))) =
            ∑ x ∈ Icc 1 N, ∑ y ∈ Icc 1 N, K x y * (e x * v y * d (x + y)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [K_symm y x, add_comm y x]
      rw [heq, h5]
    rw [hC_expand, hsplit, h1, h2, h3, h4, h5, h6]
    have hcomb :
        (∑ j ∈ Icc 1 N, K i j * (e j * v (i + j))) +
          (∑ j ∈ Icc 1 N, K i j * (v j * e (i + j))) =
        ∑ j ∈ Icc 1 N, K i j * (e j * v (i + j) + v j * e (i + j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith
  change
    (C N (fun j => e j + (v j + d j)) - C N e - 2 * a * E3 N (fun j => v j + d j)) -
      (C N (fun j => e j + v j) - C N e - 2 * a * E3 N v) -
      (C N (fun j => e j + d j) - C N e - 2 * a * E3 N d) =
    2 * ((∑ j ∈ Icc 1 N, K i j * (e j * v (i + j) + v j * e (i + j))) +
      (∑ j ∈ Icc 1 (i - 1), K j (i - j) * e j * v (i - j)) -
      2 * a * (i : ℝ) ^ 3 * v i)
  linear_combination hC - 2 * a * hE3
