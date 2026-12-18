import OMAReductions.R_Erdos30_erdos_30_R1_H2_R2

/-!
For k marks use the window length t = kq, q = floor(sqrt k). Count a
missing positive difference d below t with weight t-d. The first step is
a finite overlap count for arbitrary marks, with multiplicities retained.
The second is an inverse question about short differences and the tails
of the occupancy distribution. Only sets missing less than kt/2 in
weighted differences need to be considered.

The calculation below eliminates the pair multiplicities, computes the
first moment, and converts the two tails into a centered second moment.
In particular the large missing-weight regime needs no tail estimate.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H2_R2_H1_R1
open Finset

/-- Each pair of distinct marks contributes twice its overlap length. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (a b t : ℕ), A ⊆ Icc a b →
    (∑ j ∈ Ico a (b + t), ((A.filter (fun x => x ≤ j ∧ j < x + t)).card : ℝ) ^ 2) =
      (A.card : ℝ) * t + 2 * ∑ p ∈ (A ×ˢ A).filter
        (fun p => p.1 < p.2 ∧ p.2 - p.1 < t), ((t : ℝ) - ↑(p.2 - p.1))

/-- With few missing short differences, the two occupancy tails must
carry enough mass. Layer i counts windows more than i away from q. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ A : Finset ℕ, IsSidon (A : Set ℕ) → K ≤ A.card →
    ∀ a b : ℕ, a ∈ A → b ∈ A → A ⊆ Icc a b →
    let k := A.card
    let q := Nat.sqrt k
    let t := k * q
    let D := ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < t)).image
      (fun p => p.2 - p.1)
    let M := ∑ d ∈ Ico 1 t \ D, (t - d)
    let c := fun j => (A.filter (fun x => x ≤ j ∧ j < x + t)).card
    2 * M < k * t →
      k * t ≤ 2 * M + ∑ i ∈ range k, (2 * i + 1) *
        ((Ico a (b + t)).filter (fun j => c j + i < q ∨ q + i < c j)).card

section Proof

private lemma odd_sum (m : ℕ) :
    (∑ i ∈ range m, (2 * i + 1)) = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; ring

private lemma layer (k q c : ℕ) (hq : q ≤ k) (hc : c ≤ k) :
    ((∑ i ∈ range k, if c + i < q ∨ q + i < c then 2 * i + 1 else 0 : ℕ) : ℝ) =
      ((c : ℝ) - q) ^ 2 := by
  rw [← sum_filter]
  rcases le_total q c with h | h
  · have e : (range k).filter (fun i => c + i < q ∨ q + i < c) = range (c - q) := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    rw [e, odd_sum, Nat.cast_pow, Nat.cast_sub h]
  · have e : (range k).filter (fun i => c + i < q ∨ q + i < c) = range (q - c) := by
      ext i
      simp only [mem_filter, mem_range]
      omega
    rw [e, odd_sum, Nat.cast_pow, Nat.cast_sub h]
    ring

private lemma tails (S : Finset ℕ) (c : ℕ → ℕ) (k q : ℕ)
    (hq : q ≤ k) (hc : ∀ j, c j ≤ k) :
    ((∑ i ∈ range k, (2 * i + 1) *
        (S.filter (fun j => c j + i < q ∨ q + i < c j)).card : ℕ) : ℝ) =
      ∑ j ∈ S, ((c j : ℝ) - q) ^ 2 := by
  have e (i : ℕ) : (2 * i + 1) * (S.filter (fun j => c j + i < q ∨ q + i < c j)).card =
      ∑ j ∈ S, if c j + i < q ∨ q + i < c j then 2 * i + 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  simp_rw [e]
  rw [sum_comm, Nat.cast_sum]
  exact sum_congr rfl fun j _ => layer k q (c j) hq (hc j)

private lemma mass (A : Finset ℕ) (a b t : ℕ) (ha : A ⊆ Icc a b) :
    (∑ j ∈ Ico a (b + t), ((A.filter (fun x => x ≤ j ∧ j < x + t)).card : ℝ)) =
      (A.card : ℝ) * t := by
  have e (j : ℕ) : ((A.filter (fun x => x ≤ j ∧ j < x + t)).card : ℝ) =
      ∑ x ∈ A, if x ≤ j ∧ j < x + t then (1 : ℝ) else 0 := by
    rw [← sum_filter]; simp
  simp_rw [e]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ A, (t : ℝ) := by
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨hl, hu⟩ := mem_Icc.mp (ha hx)
      have f : (Ico a (b + t)).filter (fun j => x ≤ j ∧ j < x + t) = Ico x (x + t) := by
        ext j
        simp only [mem_filter, mem_Ico]
        omega
      rw [← sum_filter, f]
      simp
    _ = _ := by simp

private lemma triangle (t : ℕ) :
    2 * (∑ d ∈ Ico 1 t, ((t : ℝ) - d)) = (t : ℝ) ^ 2 - t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases ht : t = 0
    · subst t; simp
    have he : Ico 1 (t + 1) = insert t (Ico 1 t) := by
      ext d
      simp only [mem_insert, mem_Ico]
      omega
    rw [he, sum_insert (by simp)]
    push_cast
    simp_rw [show ∀ d : ℕ, (t : ℝ) + 1 - d = ((t : ℝ) - d) + 1 from fun d => by ring]
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Ico, Nat.cast_sub (by omega)]
    push_cast
    linarith

private lemma overlap (h : H1) (A : Finset ℕ) (a b t : ℕ)
    (hs : IsSidon (A : Set ℕ)) (ha : A ⊆ Icc a b) :
    let P := (A ×ˢ A).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < t)
    let D := P.image (fun p => p.2 - p.1)
    let M := ∑ d ∈ Ico 1 t \ D, (t - d)
    (∑ j ∈ Ico a (b + t), ((A.filter (fun x => x ≤ j ∧ j < x + t)).card : ℝ) ^ 2) +
      2 * M = (A.card : ℝ) * t + (t : ℝ)^2 - t := by
  intro P D M
  have inj : Set.InjOn (fun p : ℕ × ℕ => p.2 - p.1) (P : Set (ℕ × ℕ)) := by
    intro p hp r hr e
    simp only [P, mem_coe, mem_filter, mem_product] at hp hr
    have eq := Finset.IsSidon.eq_of_tsub hs hp.1.2 hp.1.1 hr.1.2 hr.1.1 hp.2.1 hr.2.1 e
    exact Prod.ext eq.2 eq.1
  have hd : D ⊆ Ico 1 t := by
    intro d hmem
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hmem
    obtain ⟨_, hl, hu⟩ := mem_filter.mp hp
    exact mem_Ico.mpr ⟨by omega, hu⟩
  have hm : (M : ℝ) = ∑ d ∈ Ico 1 t \ D, ((t : ℝ) - d) := by
    unfold M
    rw [Nat.cast_sum]
    exact sum_congr rfl fun d hmem => Nat.cast_sub
      (mem_Ico.mp (mem_sdiff.mp hmem).1).2.le
  have hw := sum_sdiff hd (f := fun d : ℕ => (t : ℝ) - d)
  rw [← hm, show D = P.image (fun p => p.2 - p.1) from rfl, sum_image inj] at hw
  rw [h A a b t ha]
  dsimp only [P] at hw
  linarith only [hw, triangle t]

private lemma diameter (h : H1) (A : Finset ℕ) (a b q : ℕ)
    (hs : IsSidon (A : Set ℕ)) (ha : A ⊆ Icc a b) (hab : a ≤ b) (hq : 0 < q)
    (hbound :
      let t := A.card * q
      let D := ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < t)).image
        (fun p => p.2 - p.1)
      let M := ∑ d ∈ Ico 1 t \ D, (t - d)
      let c := fun j => (A.filter (fun x => x ≤ j ∧ j < x + t)).card
      (A.card : ℝ) * t ≤ 2 * (M : ℝ) + ∑ j ∈ Ico a (b + t), ((c j : ℝ) - q) ^ 2) :
    (A.card : ℝ)^2 - A.card * (q : ℝ) ≤ (b : ℝ) - a := by
  let t := A.card * q
  let S := Ico a (b + t)
  let c := fun j => (A.filter (fun x => x ≤ j ∧ j < x + t)).card
  have cent : (∑ j ∈ S, ((c j : ℝ) - q) ^ 2) =
      (∑ j ∈ S, (c j : ℝ) ^ 2) - 2 * (q : ℝ) * (A.card * (t : ℝ)) +
      ((b : ℝ) + t - a) * q ^ 2 := by
    have e (j : ℕ) : ((c j : ℝ) - q)^2 =
        (c j : ℝ)^2 - 2 * (q : ℝ) * c j + q ^ 2 := by ring
    have hm : (∑ j ∈ S, (c j : ℝ)) = (A.card : ℝ) * t := mass A a b t ha
    have card : (S.card : ℝ) = (b : ℝ) + t - a := by
      rw [show S = Ico a (b+t) from rfl, Nat.card_Ico, Nat.cast_sub (by omega), Nat.cast_add]
    simp_rw [e]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hm, sum_const, nsmul_eq_mul, card]
  have e := overlap h A a b t hs ha
  dsimp only [S, c, t] at cent
  dsimp only [t] at e hbound
  have step : (A.card : ℝ) * q ≤
      ((b : ℝ) - a - ((A.card : ℝ)^2 - A.card * (q : ℝ))) * q ^ 2 := by
    rw [Nat.cast_mul] at e hbound cent
    linarith only [e, cent, hbound]
  have hq2 : 0 < (q : ℝ)^2 := by positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (le_trans (by positivity) step) hq2)

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H2_R2.H1 := by
  rintro h₁ ⟨K, h₂⟩
  refine ⟨max K 1, ?_⟩
  intro A hs hk
  have hn : A.Nonempty := card_pos.mp (by omega)
  let a := A.min' hn
  let b := A.max' hn
  have ha : a ∈ A := min'_mem A hn
  have hb : b ∈ A := max'_mem A hn
  have sub : A ⊆ Icc a b := fun x hx => mem_Icc.mpr ⟨min'_le A x hx, le_max' A x hx⟩
  let q := Nat.sqrt A.card
  have hq : 0 < q := Nat.sqrt_pos.mpr (by omega)
  have hu : q ≤ A.card := Nat.sqrt_le_self _
  have hr : (q : ℝ) ≤ Real.sqrt A.card := by
    apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
    rw [sq]
    exact_mod_cast (Nat.le_sqrt.mp (le_refl (Nat.sqrt A.card)) : q * q ≤ A.card)
  have hp : (A.card : ℝ) ^ ((3 : ℝ) / 2) = A.card * Real.sqrt A.card := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by exact_mod_cast card_pos.mpr hn : (0 : ℝ) < A.card),
      Real.rpow_one, Real.sqrt_eq_rpow]
  refine ⟨a, ha, b, hb, ?_⟩
  rw [hp]
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg A.card)) _)
    (diameter h₁ A a b q hs sub (mem_Icc.mp (sub ha)).2 hq ?_)
  let t := A.card * q
  let D := ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < t)).image
    (fun p => p.2 - p.1)
  let M := ∑ d ∈ Ico 1 t \ D, (t - d)
  let c := fun j => (A.filter (fun x => x ≤ j ∧ j < x + t)).card
  change (A.card : ℝ) * t ≤ 2 * (M : ℝ) + ∑ j ∈ Ico a (b + t), ((c j : ℝ) - q) ^ 2
  rcases lt_or_ge (2 * M) (A.card * t) with hm | hm
  · rw [← tails _ c A.card q hu (fun j => card_filter_le _ _)]
    exact_mod_cast h₂ A hs (by omega) a b ha hb sub hm
  · exact le_add_of_le_of_nonneg (by exact_mod_cast hm) (sum_nonneg fun _ _ => sq_nonneg _)

end OMA.R_Erdos30_erdos_30_R1_H2_R2_H1_R1
