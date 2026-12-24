import OMAStatements.S_mo_476259

open OMA.S_mo_476259
open Finset Polynomial

namespace OMA.P_mo_476259

def weight (V : Finset ℕ) : ℤ :=
  ∏ v ∈ V with Even (V.filter (fun u => u < v)).card, (v : ℤ)

def total (n m : ℕ) : ℤ :=
  ∑ V ∈ (Finset.Icc 1 n).powersetCard m, weight V

lemma weight_insert (j : ℕ) (V : Finset ℕ) (h : ∀ v ∈ V, v < j) :
    weight (insert j V) = (if Even V.card then (j : ℤ) else 1) * weight V := by
  have hj : j ∉ V := fun hj => (Nat.lt_irrefl j) (h j hj)
  have htop : (insert j V).filter (fun u => u < j) = V := by
    ext x
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | hx, hlt⟩
      · exact False.elim ((Nat.lt_irrefl _) hlt)
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, h x hx⟩
  unfold weight
  simp only [Finset.prod_filter]
  rw [Finset.prod_insert hj, htop]
  apply congrArg (fun x : ℤ => (if Even V.card then (j : ℤ) else 1) * x)
  apply Finset.prod_congr rfl
  intro v hv
  have heq : (insert j V).filter (fun u => u < v) = V.filter (fun u => u < v) := by
    ext x
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | hx, hlt⟩
      · exact False.elim (Nat.lt_asymm hlt (h v hv))
      · exact ⟨hx, hlt⟩
    · rintro ⟨hx, hlt⟩
      exact ⟨Or.inr hx, hlt⟩
  rw [heq]

lemma total_step (n m : ℕ) :
    total (n+1) (m+1) =
      total n (m+1) + (if Even m then (n+1 : ℤ) else 1) * total n m := by
  have hi : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have hn : n+1 ∉ Finset.Icc 1 n := by simp
  have hsub (r : ℕ) (V : Finset ℕ) (hv : V ∈ (Finset.Icc 1 n).powersetCard r) :
      n+1 ∉ V := fun h => hn ((mem_powersetCard.mp hv).1 h)
  unfold total
  rw [hi, powersetCard_succ_insert hn, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro V hv
      rw [weight_insert _ _ (fun v hv' => by
        have := mem_Icc.mp ((mem_powersetCard.mp hv).1 hv')
        omega), (mem_powersetCard.mp hv).2]
      simp
    · intro A hA B hB heq
      have := congrArg (fun V : Finset ℕ => V.erase (n+1)) heq
      simpa [hsub m A hA, hsub m B hB] using this
  · apply Finset.disjoint_left.mpr
    intro V hv hv'
    obtain ⟨W, hw, rfl⟩ := mem_image.mp hv'
    exact hsub (m+1) _ hv (mem_insert_self _ _)

lemma total_zero (n : ℕ) : total n 0 = 1 := by
  simp [total, weight]

lemma even_step (n k : ℕ) :
    total (n+1) (2*(k+1)) = total n (2*(k+1)) + total n (2*k+1) := by
  rw [show 2*(k+1) = 2*k+1+1 by omega, total_step,
    if_neg (Nat.not_even_two_mul_add_one k), one_mul]

lemma odd_step (n k : ℕ) :
    total (n+1) (2*k+1) = total n (2*k+1) + (n+1 : ℤ) * total n (2*k) := by
  rw [total_step, if_pos (even_two_mul k)]

lemma base_small (n k : ℕ) (hn : n ≤ 1) :
    (1 : ℤ[X]).coeff k = total n (2*k) := by
  cases k with
  | zero => simp [total_zero]
  | succ k =>
    have he : (Finset.Icc 1 n).powersetCard (2*(k+1)) = ∅ := by
      apply powersetCard_eq_empty.mpr
      simp only [Nat.card_Icc]
      omega
    simp [total, he, coeff_one]

end OMA.P_mo_476259

open OMA.P_mo_476259

theorem OMA.solution : type_of% @OMA.S_mo_476259.main := by
  intro G h0 h1 hr n k
  have hrec (n : ℕ) :
      G (n+2) = 2 * G (n+1) - G n + ((n+1 : ℕ) : ℤ[X]) * (X * G n) := by
    have h := hr (n+1) (by omega)
    simp only [Nat.add_sub_cancel] at h
    linear_combination h
  have hp : ∀ n : ℕ, (∀ k, (G n).coeff k = total n (2*k)) ∧
      (∀ k, (G (n+1)).coeff k = total (n+1) (2*k)) := by
    intro n
    induction n with
    | zero =>
      exact ⟨fun k => h0 ▸ base_small 0 k (by omega),
        fun k => h1 ▸ base_small 1 k (by omega)⟩
    | succ n ih =>
      refine ⟨ih.2, fun k => ?_⟩
      cases k with
      | zero =>
        rw [hrec, two_mul]
        simp only [coeff_add, coeff_sub, coeff_natCast_mul,
          coeff_X_mul_zero, mul_zero, add_zero]
        rw [ih.1, ih.2]
        simp [total_zero]
      | succ k =>
        rw [hrec, two_mul]
        simp only [coeff_add, coeff_sub, coeff_natCast_mul, coeff_X_mul]
        rw [ih.1, ih.2, ih.1, even_step (n+1), even_step n, odd_step n]
        push_cast
        ring
  exact (hp n).1 k
