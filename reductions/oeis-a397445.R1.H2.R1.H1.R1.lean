import OMAReductions.R_oeis_a397445_R1_H2_R1

-- Reduction oeis-a397445.R1.H2.R1.H1.R1 of step oeis-a397445.R1.H2.R1.H1
-- Credit: @qtyan0721

/-!
Expand the permanent into a diagonal form on the multiplicity vectors of
the Pascal product. No Krawtchouk entries or permutations occur in the
two remaining targets. The split is at the change of 2-adic behavior of
the weight of label 1, which is -2 exactly in the first regime.
The binomial expansion is from the parent reduction by @i-kacba.
The signed square approach was also discussed by @Ho2ru on the desk.
-/

namespace OMA.R_oeis_a397445_R1_H2_R1_H1_R1

open Equiv Finset
open OMA.S_oeis_a397445 (krawtchouk)

section Gram

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A permutation matching two label assignments is a family of bijections
between their fibers. The assignments may have different multiplicities. -/
theorem fiber_count (f g : ι → κ) :
    #{σ : Perm ι | f ∘ σ.symm = g} =
      if (fun k => Fintype.card {i // f i = k}) =
         (fun k => Fintype.card {i // g i = k}) then
        ∏ k, (Fintype.card {i // f i = k}).factorial else 0 := by
  classical
  have he : ∀ σ : Perm ι, f ∘ σ.symm = g ↔ ∀ i, g (σ i) = f i := by
    intro σ
    constructor
    · intro h i
      simpa using (congrFun h (σ i)).symm
    · intro h
      funext i
      simpa using (h (σ.symm i)).symm
  let e : {σ : Perm ι // f ∘ σ.symm = g} ≃
      (∀ k, {i // f i = k} ≃ {i // g i = k}) :=
    { toFun := fun σ k => σ.val.subtypeEquiv
        (fun i => by rw [(he σ.val).mp σ.property i])
      invFun := fun p => ⟨Equiv.ofFiberEquiv p, (he _).mpr (Equiv.ofFiberEquiv_map p)⟩
      left_inv := by
        intro σ
        apply Subtype.ext
        ext i
        rfl
      right_inv := by
        intro p
        funext k
        ext ⟨i, hi⟩
        subst k
        rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e]
  split
  next h =>
    rw [Fintype.card_pi]
    refine prod_congr rfl fun k _ => ?_
    exact Fintype.card_equiv (Fintype.equivOfCardEq (congrFun h k))
  next h =>
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun p => h (funext fun k => Fintype.card_congr (p k))⟩

variable {R : Type} [CommSemiring R]

/-- Sum over arbitrary rearrangements of a fixed word, including stabilizers. -/
theorem orbit_sum (A : ι → κ → R) (f : ι → κ) :
    let c := fun (g : ι → κ) k => Fintype.card {i // g i = k}
    (∑ σ : Perm ι, ∏ i, A (σ i) (f i)) =
      (∏ k, ((c f k).factorial : R)) *
      ∑ g : ι → κ with c g = c f, ∏ i, A i (g i) := by
  classical
  intro c
  let p := fun (g : ι → κ) => ∏ i, A i (g i)
  have hh : (∑ σ : Perm ι, ∏ i, A (σ i) (f i)) =
      ∑ σ : Perm ι, p (f ∘ σ.symm) := by
    refine sum_congr rfl fun σ _ => ?_
    unfold p
    apply Fintype.prod_equiv σ
    intro i
    simp
  rw [hh, ← Finset.sum_fiberwise' univ (fun σ : Perm ι => f ∘ σ.symm) p,
    sum_filter, mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_const, nsmul_eq_mul, fiber_count]
  change (↑(if c f = c g then ∏ k, (c f k).factorial else 0) : R) * p g = _
  by_cases h : c f = c g
  · rw [if_pos h, if_pos h.symm, Nat.cast_prod]
  · rw [if_neg h, if_neg (Ne.symm h)]
    simp

/-- Diagonal Gram permanent identity over any commutative semiring. -/
theorem gram_expansion (A : ι → κ → R) (d : κ → R) :
    let c := fun (f : ι → κ) k => Fintype.card {i // f i = k}
    Matrix.permanent (fun i j : ι => ∑ k, A i k * A j k * d k) =
      ∑ t ∈ univ.image c,
        (∑ f : ι → κ with c f = t, ∏ i, A i (f i)) ^ 2 *
          ∏ k, ((t k).factorial : R) * d k ^ t k := by
  classical
  intro c
  let p := fun (f : ι → κ) => ∏ i, A i (f i)
  let B := fun t => ∑ f : ι → κ with c f = t, p f
  let W := fun t : κ → ℕ => ∏ k, ((t k).factorial : R) * d k ^ t k
  have he : ∀ f : ι → κ, (∏ i, d (f i)) = ∏ k, d k ^ c f k := by
    intro f
    rw [← Fintype.prod_fiberwise' f d]
    simp [c]
  calc
    _ = ∑ f : ι → κ, p f * (B (c f) * W (c f)) := by
      unfold Matrix.permanent
      simp_rw [Fintype.prod_sum]
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      simp_rw [prod_mul_distrib]
      rw [← sum_mul, ← sum_mul, orbit_sum, he]
      dsimp only [p,B,c,W]
      rw [prod_mul_distrib]
      ac_rfl
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to (g := c) (s := univ) (t := univ.image c)
        (fun f hf => mem_image_of_mem c hf) (fun f => p f * (B (c f) * W (c f)))]
      refine sum_congr rfl fun t _ => ?_
      change _ = B t ^ 2 * W t
      rw [pow_two, mul_assoc]
      change _ = (∑ f with c f = t, p f) * _
      rw [sum_mul]
      refine sum_congr rfl fun f hf => ?_
      rw [(mem_filter.mp hf).2]

end Gram

/-- Pascal factorization over the rationals, with all denominators nonzero. -/
theorem rational_entry (n : ℕ) (i j : Fin n) :
    (krawtchouk n i j : ℚ) = ((n-1).choose i.val : ℚ) *
      ∑ k : Fin n, (i.val.choose k.val : ℚ) * (j.val.choose k.val : ℚ) *
        ((-2 : ℚ)^k.val / ((n-1).choose k.val : ℚ)) := by
  rw [OMA.R_oeis_a397445_R1_H2_R1.krawtchouk_binomial_basis]
  rw [Fin.sum_univ_eq_sum_range (fun k => (i.val.choose k : ℚ) * (j.val.choose k : ℚ) *
      ((-2 : ℚ)^k / ((n-1).choose k : ℚ))) n, mul_sum]
  rw [← sum_subset (s₁ := range (j.val+1)) (s₂ := range n)
      (range_mono (by omega : j.val+1 ≤ n)) (f := fun k =>
        ((n-1).choose i.val : ℚ) * ((i.val.choose k : ℚ) * (j.val.choose k : ℚ) *
          ((-2 : ℚ)^k / ((n-1).choose k : ℚ)))) (by
            intro k _ hk
            have hj : j.val < k := by simp at hk; omega
            simp [Nat.choose_eq_zero_of_lt hj])]
  rw [Int.cast_sum]
  refine sum_congr rfl fun k hk => ?_
  have hj : k ≤ j.val := by simpa using hk
  by_cases h : k ≤ i.val
  · have hd : ((n-1).choose k : ℚ) ≠ 0 := by
      exact_mod_cast Nat.choose_ne_zero (show k ≤ n-1 by omega)
    have he : ((n-1).choose i.val : ℚ) * i.val.choose k =
        ((n-1).choose k : ℚ) * (n-1-k).choose (i.val-k) := by
      exact_mod_cast Nat.choose_mul (n:=n-1) h
    rw [if_pos h]
    push_cast
    rw [← mul_div_assoc, ← mul_div_assoc, eq_div_iff hd]
    linear_combination -((-2 : ℚ)^k * (j.val.choose k : ℚ)) * he
  · simp [h, Nat.choose_eq_zero_of_lt (show i.val < k by omega)]

/-- Coefficients of the Pascal product, squared and weighted by the factorials
of the fiber sizes. This holds for all orders, including zero. -/
theorem krawtchouk_squares (n : ℕ) :
    let c := fun (f : Fin n → Fin n) k => Fintype.card {i // f i = k}
    ((krawtchouk n).permanent : ℚ) = (∏ i : Fin n, ((n-1).choose i.val : ℚ)) *
      ∑ t ∈ univ.image c,
        (∑ f : Fin n → Fin n with c f = t, ∏ i : Fin n, (i.val.choose (f i).val : ℚ)) ^ 2 *
        ∏ k : Fin n, ((t k).factorial : ℚ) *
          ((-2 : ℚ)^k.val / ((n-1).choose k.val : ℚ)) ^ t k := by
  classical
  intro c
  have e := gram_expansion (fun i k : Fin n => (i.val.choose k.val : ℚ))
    (fun k => (-2 : ℚ)^k.val / ((n-1).choose k.val : ℚ))
  dsimp only at e
  rw [← e]
  unfold Matrix.permanent
  rw [Int.cast_sum, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Int.cast_prod]
  simp_rw [rational_entry]
  rw [prod_mul_distrib, Equiv.prod_comp σ (fun i => ((n-1).choose i.val : ℚ))]

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n % 16 = 9 →
    let c := fun (f : Fin n → Fin n) k => Fintype.card {i // f i = k}
    (∑ t ∈ univ.image c,
      (∑ f : Fin n → Fin n with c f = t, ∏ i : Fin n, (i.val.choose (f i).val : ℚ)) ^ 2 *
      ∏ k : Fin n, ((t k).factorial : ℚ) *
        ((-2 : ℚ)^k.val / ((n-1).choose k.val : ℚ)) ^ t k) ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 1 < n → n % 16 = 1 →
    let c := fun (f : Fin n → Fin n) k => Fintype.card {i // f i = k}
    (∑ t ∈ univ.image c,
      (∑ f : Fin n → Fin n with c f = t, ∏ i : Fin n, (i.val.choose (f i).val : ℚ)) ^ 2 *
      ∏ k : Fin n, ((t k).factorial : ℚ) *
        ((-2 : ℚ)^k.val / ((n-1).choose k.val : ℚ)) ^ t k) ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a397445_R1_H2_R1.H1 := by
  intro h1 h2 n hn h8 hz
  have hp : (∏ i : Fin n, ((n-1).choose i.val : ℚ)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast Nat.choose_ne_zero (show i.val ≤ n-1 by omega)
  have hq := krawtchouk_squares n
  rw [hz, Int.cast_zero, eq_comm, mul_eq_zero] at hq
  rcases hq with hp' | hs
  · exact hp hp'
  by_cases h9 : n % 16 = 9
  · exact h1 n hn h9 hs
  · exact h2 n hn (by omega) hs

end OMA.R_oeis_a397445_R1_H2_R1_H1_R1
