import OMAStatements.S_mo_330240

namespace OMA.R_mo_330240_R1

open Polynomial OMA.S_mo_330240

private lemma two_zero : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2

-- In characteristic two, the cross terms cancel when the step is doubled.
private lemma double_step (f : ℕ → (ZMod 2)[X]) (u v w : (ZMod 2)[X])
    (h : ∀ n, f (n+4) = u*f n + v*f (n+1) + w*f (n+2)) (n : ℕ) :
    f (n+8) = u^2*f n + v^2*f (n+2) + w^2*f (n+4) := by
  calc
    f (n+8) = u * f (n+4) + v * f (n+5) + w * f (n+6) := h (n+4)
    _ = _ := by
      conv_lhs =>
        rw [h n, h (n+1), h (n+2)]
      ring_nf
      simp [two_zero]

private lemma leap8 (n : ℕ) :
    A (n+8) = X^8*A n + X^4*A (n+2) + X^2*A (n+4) := by
  have h := double_step A (X^4) (X^2) X (fun _ => rfl) n
  simpa only [← pow_mul] using h

-- Decimation at the even indices, before completing the square.
private lemma even_step (n : ℕ) :
    A (2*n) = A (n+1)^2 + (X^2+X)*A n^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 | 3 => norm_num [A] <;> ring_nf <;> grind only [two_zero]
    | n+4 =>
      have h := leap8 (2*n)
      rw [show 2*n+2=2*(n+1) by omega, show 2*n+4=2*(n+2) by omega,
        show 2*n+8=2*(n+4) by omega] at h
      rw [h, ih n (by omega), ih (n+1) (by omega), ih (n+2) (by omega),
        show n+4+1=(n+1)+4 by omega, show A (n+1+4) = X^4*A (n+1) + X^2*A (n+1+1) + X*A (n+1+2) by rfl,
        show A (n+4) = X^4*A n + X^2*A (n+1) + X*A (n+2) by rfl]
      simp only [add_pow_char, mul_pow]
      ring

def H1 : Prop := ∀ j : ℕ, (X : (ZMod 2)[X]) ^ (4*j) ∈ Submodule.span (ZMod 2) (Set.range A)

def H2 : Prop := ∀ j : ℕ, (X : (ZMod 2)[X]) ^ (4*j+2) ∈ Submodule.span (ZMod 2) (Set.range A)

private lemma single_odd_step
    (hs : ∀ p : (ZMod 2)[X], p^2 ∈ Submodule.span (ZMod 2) (Set.range A)) (i : ℕ) :
    X * A i^2 ∈ Submodule.span (ZMod 2) (Set.range A) := by
  have h : X * A i^2 = A (2*i) + (A (i+1) + X*A i)^2 := by
    rw [even_step, add_pow_char, mul_pow]
    ring_nf
    simp [two_zero]
  rw [h]
  exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self _)) (hs _)

private lemma odd_step
    (hs : ∀ p : (ZMod 2)[X], p^2 ∈ Submodule.span (ZMod 2) (Set.range A))
    (p : (ZMod 2)[X]) (hp : p ∈ Submodule.span (ZMod 2) (Set.range A)) :
    X * p^2 ∈ Submodule.span (ZMod 2) (Set.range A) := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact single_odd_step hs i
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_pow_char, mul_add]
    exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have ha : a = 0 ∨ a = 1 := by revert a; decide
    rcases ha with rfl | rfl
    · simp
    · simpa only [one_smul] using hx

theorem main : H1 → H2 → type_of% @OMA.S_mo_330240.main := by
  intro zeroClass twoClass
  have even (d : ℕ) : (X : (ZMod 2)[X])^(2*d) ∈ Submodule.span (ZMod 2) (Set.range A) := by
    by_cases h : d % 2 = 0
    · simpa only [show 4*(d/2)=2*d by omega] using zeroClass (d/2)
    · simpa only [show 4*(d/2)+2=2*d by omega] using twoClass (d/2)
  have squares (p : (ZMod 2)[X]) : p^2 ∈ Submodule.span (ZMod 2) (Set.range A) := by
    induction p using Polynomial.induction_on' with
    | add f g hf hg =>
      rw [add_pow_char]
      exact Submodule.add_mem _ hf hg
    | monomial n c =>
      have hc : c = 0 ∨ c = 1 := by revert c; decide
      rcases hc with rfl | rfl
      · simp
      · simpa only [← C_mul_X_pow_eq_monomial, map_one, one_mul, ← pow_mul, Nat.mul_comm n 2]
          using even n
  have powers (d : ℕ) : (X : (ZMod 2)[X])^d ∈ Submodule.span (ZMod 2) (Set.range A) := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases he : d % 2 = 0
      · simpa only [show 2*(d/2)=d by omega] using even (d/2)
      convert odd_step squares _ (ih (d/2) (by omega)) using 1
      rw [← pow_mul, ← pow_succ', show d/2*2+1=d by omega]
  apply top_unique
  intro p hp
  clear hp
  induction p using Polynomial.induction_on' with
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul]
    exact Submodule.smul_mem _ c (powers n)

end OMA.R_mo_330240_R1
