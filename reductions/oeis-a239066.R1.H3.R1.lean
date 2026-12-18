import OMAReductions.R_oeis_a239066_R1
import Mathlib

/-
# Degree eight by opposite endpoints and a five-by-five interpolation table

Use the positive ideal multigrade of @gawydion and the width target of
@Air-crypto. Normalize both multisets and retain just the five outer
roots on each side. H1 gives necessary conditions for all widths.
The proof below then eliminates the eight inner nodes. A triangular
recursion forces the entries of an integral table, including the leading
coefficient 1 of a residual monic quartic. It suffices to rule out two
distinct integral zeros of this quartic between the retained endpoints.
-/

namespace Grid
open Polynomial

private theorem lin_quotient (f : ℤ[X]) (y : ℤ) :
    (X - C y) * (f /ₘ (X - C y)) = f - C (f.eval y) := by
  have hd := modByMonic_add_div f (X - C y)
  rw [modByMonic_X_sub_C_eq_C_eval] at hd
  exact eq_sub_of_add_eq' hd

private theorem lin_quotient_drop (q : ℤ[X]) (y c : ℤ) :
    ((X - C y) * q + C c) /ₘ (X - C y) = q := by
  apply mul_left_cancel₀ (monic_X_sub_C y).ne_zero
  rw [lin_quotient]
  simp

private theorem lin_quotient_mul (f : ℤ[X]) (x y c : ℤ) :
    ((X - C x) * f + C c) /ₘ (X - C y) =
      (X - C x) * (f /ₘ (X - C y)) + C (f.eval y) := by
  apply mul_left_cancel₀ (monic_X_sub_C y).ne_zero
  rw [lin_quotient]
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, map_add, map_mul, map_sub]
  linear_combination -(X - C x) * lin_quotient f y

private theorem tails (x : Fin 9 → ℕ) :
    ∃ (p : ℕ → ℤ[X]) (a : ℕ → ℤ),
      p 0 = (∏ i, (X - C (x i : ℤ))) ∧ p 9 = 1 ∧
      (∀ i, i < 9 → p i = (X - C (a i)) * p (i+1)) ∧
      ∀ i (hi : i < 9), a i = (x ⟨i,hi⟩ : ℤ) := by
  let a (i : ℕ) : ℤ := if hi : i < 9 then (x ⟨i,hi⟩ : ℤ) else 0
  let s (i : ℕ) := Finset.univ.filter (fun t : Fin 9 => i ≤ t.val)
  refine ⟨fun i => ∏ t ∈ s i, (X - C (x t : ℤ)), a, ?_, ?_, ?_, ?_⟩
  · simp [s]
  · have hs : s 9 = ∅ := by
      ext t
      simp [s,t.isLt]
    simp [hs]
  · intro i hi
    have hm : (⟨i,hi⟩ : Fin 9) ∈ s i := by simp [s]
    have hs : (s i).erase ⟨i,hi⟩ = s (i+1) := by
      ext t
      simp only [s,Finset.mem_erase,Finset.mem_filter,Finset.mem_univ,true_and,ne_eq,Fin.ext_iff]
      omega
    dsimp only
    rw [← Finset.mul_prod_erase _ _ hm, hs]
    simp [a,hi]
  · intro i hi
    simp [a,hi]

/-- Successive monic divisions give the integral Newton coefficients, with no
distinctness assumption on the interpolation nodes. -/
private theorem newton (p q : ℕ → ℤ[X]) (a b : ℕ → ℤ) (c : ℤ)
    (hp : ∀ i, i < 9 → p i = (X - C (a i)) * p (i+1))
    (hq : ∀ i, i < 9 → q i = (X - C (b i)) * q (i+1))
    (hp9 : p 9 = 1) (h0 : p 0 = q 0 + C c) :
    ∃ T : ℕ → ℕ → ℤ,
      (∀ i, T i 0 = 0) ∧ T 0 1 = c ∧
      (∀ j, 2 ≤ j → j ≤ 5 → T 0 j = 0) ∧
      (∀ (i j : ℕ), i < 5 → j < 5 →
        (b j - a i) * T (i+1) (j+1) = T i (j+1) - T (i+1) j) ∧
      T 5 5 = 1 ∧
      ∀ t : ℤ, (p 5).eval t = T 5 1 + (t-b 0)*(T 5 2 + (t-b 1)*(T 5 3 +
        (t-b 2)*(T 5 4 + (t-b 3)))) := by
  let d (f : ℤ[X]) : ℕ → ℤ[X] :=
    Nat.rec (motive := fun _ => ℤ[X]) f (fun j t => t /ₘ (X - C (b j)))
  let v (f : ℤ[X]) : ℕ → ℤ :=
    fun j => Nat.casesOn (motive := fun _ => ℤ) j 0 (fun j => (d f j).eval (b j))
  have d0 (f : ℤ[X]) : d f 0 = f := rfl
  have ds (f : ℤ[X]) (j : ℕ) : d f (j+1) = d f j /ₘ (X - C (b j)) := rfl
  have v0 (f : ℤ[X]) : v f 0 = 0 := rfl
  have vs (f : ℤ[X]) (j : ℕ) : v f (j+1) = (d f j).eval (b j) := rfl
  have dm (f : ℤ[X]) (x : ℤ) (j : ℕ) :
      d ((X - C x) * f) j = (X - C x) * d f j + C (v f j) := by
    induction j with
    | zero => simp only [d0, v0, map_zero, add_zero]
    | succ j ih => rw [ds, ih, lin_quotient_mul, ds, vs]
  refine ⟨fun i j => v (p i) j, fun i => v0 (p i), ?_, ?_, ?_, ?_⟩
  · change v (p 0) (0+1) = c
    rw [vs, d0, h0, hq 0 (by decide)]
    simp
  · intro j hj hj'
    have hstrip (k : ℕ) (hk : k < 5) : d (p 0) (k+1) = q (k+1) := by
      induction k with
      | zero => rw [ds, d0, h0, hq 0 (by decide), lin_quotient_drop]
      | succ k ih =>
        rw [ds (p 0) (k+1), ih (by omega), hq (k+1) (by omega), mul_divByMonic_cancel_left _ (monic_X_sub_C _)]
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k+1+1 := ⟨j-2, by omega⟩
    change v (p 0) (k+1+1) = 0
    rw [vs, hstrip k (by omega), hq (k+1) (by omega)]
    simp
  · intro i j hi _
    dsimp only
    rw [hp i (by omega), vs, vs, dm]
    simp
  · have step (i j : ℕ) (hi : i < 9) (he : d (p (i+1)) j = 1) :
        d (p i) (j+1) = 1 := by
      have hz : (1 : ℤ[X]) /ₘ (X - C (b j)) = 0 := by
        simpa using lin_quotient_drop 0 (b j) 1
      rw [hp i hi, dm (p (i+1)) (a i) (j+1), vs (p (i+1)) j, ds (p (i+1)) j, he, hz]
      simp
    have htop : d (p 5) 4 = 1 :=
      step 5 3 (by decide) (step 6 2 (by decide) (step 7 1 (by decide)
        (step 8 0 (by decide) (by rw [d0]; exact hp9))))
    constructor
    · change v (p 5) (4+1) = 1
      rw [vs, htop, eval_one]
    · intro t
      have expand (j : ℕ) :
          (d (p 5) j).eval t = v (p 5) (j+1) + (t-b j) * (d (p 5) (j+1)).eval t := by
        have h := congrArg (eval t) (lin_quotient (d (p 5) j) (b j))
        simp only [eval_sub, eval_mul, eval_C, eval_X] at h
        rw [vs, ds, h, add_sub_cancel]
      refine (congrArg (eval t) (d0 (p 5))).symm.trans ?_
      simp only [expand 0, expand 1, expand 2, expand 3, htop, eval_one, mul_one, Nat.reduceAdd]

theorem integral (X Y : Fin 9 → ℕ) (C : ℤ)
    (h : ∀ t : ℤ, (∏ i, (t-X i)) - (∏ i, (t-Y i)) = C) :
    ∃ T : ℕ → ℕ → ℤ, (∀ i, T i 0 = 0) ∧ T 0 1 = C ∧
      (∀ j, 2 ≤ j → j ≤ 5 → T 0 j = 0) ∧
      (∀ (i j : ℕ) (hi : i < 5) (hj : j < 5),
        ((Y ⟨j, by omega⟩ : ℤ) - X ⟨i, by omega⟩) * T (i+1) (j+1) =
          T i (j+1) - T (i+1) j) ∧ T 5 5 = 1 ∧
      ∀ t : ℤ, (∏ i : Fin 4, (t - X ⟨i.val + 5, by omega⟩)) =
        T 5 1 + (t-Y 0)*(T 5 2 + (t-Y 1)*(T 5 3 + (t-Y 2)*(T 5 4 + (t-Y 3)))) := by
  obtain ⟨p, a, hp0, hp9, hp, ha⟩ := tails X
  obtain ⟨q, b, hq0, _, hq, hb⟩ := tails Y
  have he : p 0 = q 0 + Polynomial.C C := by
    rw [hp0, hq0]
    apply Polynomial.funext
    intro t
    simp only [eval_prod, eval_add, eval_sub, eval_X, eval_C]
    exact sub_eq_iff_eq_add'.mp (h t)
  obtain ⟨T, ht, hc, hz, hr, h1, hex⟩ := newton p q a b C hp hq hp9 he
  refine ⟨T, ht, hc, hz, ?_, h1, ?_⟩
  · intro i j hi hj
    rw [← hb j (by omega), ← ha i (by omega)]
    exact hr i j hi hj
  · intro t
    have e := hex t
    rw [hb 0 (by decide), hb 1 (by decide), hb 2 (by decide), hb 3 (by decide)] at e
    refine Eq.trans ?_ e
    rw [Fin.prod_univ_four, hp 5 (by decide), hp 6 (by decide), hp 7 (by decide),
      hp 8 (by decide), hp9, ha 5 (by decide), ha 6 (by decide), ha 7 (by decide),
      ha 8 (by decide)]
    simp only [eval_mul, eval_sub, eval_X, eval_C, mul_one, mul_assoc]
    rfl

end Grid

namespace OMA.R_oeis_a239066_R1_H3_R1
open OMA.S_oeis_a239066

/-- Localization, divisibility and endpoint estimates at arbitrary width M. -/
def H1 : Prop :=
  ∀ (M : ℕ) (A B : Multiset ℕ), IsPositiveIdealMultigrade 8 A B →
    (∀ i ∈ A, i < M+2) → (∀ i ∈ B, i < M+2) →
    let good := fun L C a b x y : ℕ =>
      let r := (x-a)*(x-b)
      0 < a ∧ a ≤ b ∧ b < x ∧ x ≤ y ∧
      r*(7*r)^7 ≤ (7*r+x*(2*x-a-b))^7*(a*b) ∧
      a*b*L^7 ≤ r*(L-x)^7 ∧
      a*b*L^7 ≤ (y-a)*(y-b)*(L-y)^7 ∧
      a*b*L*(y+1)^6 ≤ C ∧
      a*(x-a)*(y-a)*(L-a)^6 ≤ b*(x-b)*(y-b)*(L-b)^6
    ∃ (X Y : Fin 9 → ℕ) (C : ℕ),
      let L := Y 8
      X 0 = 0 ∧ L ≤ M ∧ 0 < C ∧ 605404800 ∣ C ∧ 65536*C ≤ L^9 ∧
      (∀ t : ℤ, (∏ i, (t-X i)) - (∏ i, (t-Y i)) = (C:ℤ)) ∧
      good L C (Y 0) (Y 1) (X 1) (X 2) ∧
      good L C (L-X 8) (L-X 7) (L-Y 7) (L-Y 6) ∧
      X 2 + 5 ≤ Y 6 ∧ Y 6 ≤ Y 7 ∧ Y 7 < X 7 ∧ X 7 ≤ X 8 ∧ X 8 < L ∧
      X 2 < X 3 ∧ X 3 < X 5 ∧ X 5 < Y 6

/-- Finite integer obstruction involving nine endpoint coordinates.
The table is uniquely determined over the rationals. The final corner
fixes C, so there is no need to iterate over C or the entries of T. -/
def H2 : Prop :=
  ∀ (L C a b x y w z s i : ℕ),
    let good := fun L C a b x y : ℕ =>
      let r := (x-a)*(x-b)
      0 < a ∧ a ≤ b ∧ b < x ∧ x ≤ y ∧
      r*(7*r)^7 ≤ (7*r+x*(2*x-a-b))^7*(a*b) ∧
      a*b*L^7 ≤ r*(L-x)^7 ∧
      a*b*L^7 ≤ (y-a)*(y-b)*(L-y)^7 ∧
      a*b*L*(y+1)^6 ≤ C ∧
      a*(x-a)*(y-a)*(L-a)^6 ≤ b*(x-b)*(y-b)*(L-b)^6
    L ≤ 197 → 0 < C → 605404800 ∣ C → 65536*C ≤ L^9 →
    good L C a b x y → good L C (L-i) (L-s) (L-z) (L-w) →
    y+5 ≤ w → w ≤ z → z < s → s ≤ i → i < L →
    let U : Fin 5 → ℕ := ![0,x,y,s,i]
    let V : Fin 5 → ℕ := ![a,b,w,z,L]
    ∀ T : ℕ → ℕ → ℤ, (∀ j, T j 0 = 0) → T 0 1 = C →
      (∀ j, 2 ≤ j → j ≤ 5 → T 0 j = 0) →
      (∀ (r c : ℕ) (hr : r < 5) (hc : c < 5),
        ((V ⟨c,hc⟩ : ℤ) - U ⟨r,hr⟩) * T (r+1) (c+1) =
          T r (c+1) - T (r+1) c) → T 5 5 = 1 →
      let P := fun t : ℤ =>
        T 5 1 + (t-a)*(T 5 2 + (t-b)*(T 5 3 + (t-w)*(T 5 4 + (t-z))))
      ∀ u v : ℕ, y < u → u < v → v < w → P u = 0 → P v = 0 → False

theorem main : H1 → H2 → OMA.R_oeis_a239066_R1.H3 := by
  intro localized obstruct A B H ha hb
  obtain ⟨X,Y,C,h0,hM,hC,hD,hU,eq,l,r,gap,h67,h7,h78,h8,h23,h35,h56⟩ :=
    localized 197 A B H ha hb
  let f : Fin 9 → Fin 9 := ![0,1,2,7,8,3,4,5,6]
  let g : Fin 9 → Fin 9 := ![0,1,6,7,8,2,3,4,5]
  have pf : Function.Bijective f := by
    apply Finite.injective_iff_bijective.mp
    unfold Function.Injective
    decide
  have pg : Function.Bijective g := by
    apply Finite.injective_iff_bijective.mp
    unfold Function.Injective
    decide
  have perm (t : ℤ) :
      (∏ j, (t - (X ∘ f) j)) - (∏ j, (t - (Y ∘ g) j)) = C := by
    exact (congrArg₂ (· - ·)
      (Equiv.prod_comp (Equiv.ofBijective f pf) (fun j => t - X j))
      (Equiv.prod_comp (Equiv.ofBijective g pg) (fun j => t - Y j))).trans (eq t)
  obtain ⟨T,t0,t1,t2,recurr,top,quartic⟩ := Grid.integral _ _ _ perm
  refine obstruct (Y 8) C (Y 0) (Y 1) (X 1) (X 2) (Y 6) (Y 7) (X 7) (X 8)
    hM hC hD hU l r gap h67 h7 h78 h8 T t0 t1 t2 ?_ top (X 3) (X 5) h23 h35 h56 ?_ ?_
  · intro j k hj hk
    have hu : (![0,X 1,X 2,X 7,X 8] : Fin 5 → ℕ) ⟨j,hj⟩ = (X ∘ f) ⟨j,by omega⟩ := by
      interval_cases j <;> first | rfl | exact h0.symm
    have hv : (![Y 0,Y 1,Y 6,Y 7,Y 8] : Fin 5 → ℕ) ⟨k,hk⟩ = (Y ∘ g) ⟨k,by omega⟩ := by
      interval_cases k <;> rfl
    rw [hu,hv]
    exact recurr j k hj hk
  · exact (quartic (X 3)).symm.trans (Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) (sub_self _))
  · exact (quartic (X 5)).symm.trans (Finset.prod_eq_zero (Finset.mem_univ (2 : Fin 4)) (sub_self _))

end OMA.R_oeis_a239066_R1_H3_R1
