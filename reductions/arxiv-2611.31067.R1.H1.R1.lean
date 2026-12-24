import OMAReductions.R_arxiv_2611_31067_R1
import Mathlib

/-!
Reduces the odd-length ternary Legendre-pair conjecture to two finite
difference-count constructions. At prime powers one works on the cyclic
group directly. At other lengths the Chinese remainder theorem turns the
words into arrays whose shifts act separately on each coordinate.
The first five admissible odd lengths are proved here. The words of lengths
11, 23 and 29 come from Kotsireas, Liu and Winterhof, arXiv:2611.31067,
Appendix A and Section 4. The length 5 and 17 words were found by enumeration.
-/

namespace OMA.R_arxiv_2611_31067_R1_H1_R1

open OMA.S_arxiv_2611_31067

lemma thirds (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide

lemma certificate {L : ℕ} [NeZero L] (a b : ZMod L → ZMod 3)
    (h : ∀ s ≠ 0, let c (r : ZMod 3) : ℕ :=
      (∑ i, if a i - a (i+s) = r then 1 else 0) +
      (∑ i, if b i - b (i+s) = r then 1 else 0)
    c 1 = c 0 + 2 ∧ c 2 = c 0 + 2) :
    ∃ A B : ZMod L → ℂ, (∀ i, (A i)^3 = 1 ∧ (B i)^3 = 1) ∧
      ∀ s ≠ 0, periodicAutocorrelation A s + periodicAutocorrelation B s = -2 := by
  let phase : ZMod 3 → ℂ := fun d =>
    if d = 0 then 1 else if d = 1 then ⟨-1/2, Real.sqrt 3/2⟩ else ⟨-1/2, -Real.sqrt 3/2⟩

  have phase_sub (a b : ZMod 3) : phase a * star (phase b) = phase (a-b) := by
    rcases thirds a with rfl | rfl | rfl <;> rcases thirds b with rfl | rfl | rfl <;>
      (first | change _ = phase 0 | change _ = phase 1 | change _ = phase 2) <;>
      apply Complex.ext <;> norm_num [phase, Complex.mul_re, Complex.mul_im, Complex.star_def,
        show (2:ZMod 3) ≠ 0 by decide, show (2:ZMod 3) ≠ 1 by decide] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

  have phase_cube (a : ZMod 3) : (phase a)^3 = 1 := by
    rcases thirds a with rfl | rfl | rfl <;> apply Complex.ext <;>
      norm_num [phase, pow_succ, Complex.mul_re, Complex.mul_im,
        show (2:ZMod 3) ≠ 0 by decide, show (2:ZMod 3) ≠ 1 by decide] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
        congrArg (· * Real.sqrt 3) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]

  let count (a : ZMod L → ZMod 3) (s : ZMod L) (r : ZMod 3) : ℕ :=
    ∑ i, if a i - a (i+s) = r then 1 else 0

  have autocorrelation (a : ZMod L → ZMod 3) (s : ZMod L) :
      periodicAutocorrelation (phase ∘ a) s =
      count a s 0 + (count a s 1 : ℂ) * phase 1 + (count a s 2 : ℂ) * phase 2 := by
    unfold periodicAutocorrelation count
    simp only [Function.comp_apply, phase_sub, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases thirds (a i - a (i+s)) with h | h | h <;> rw [h] <;>
      norm_num [phase, show (0:ZMod 3) ≠ 2 by decide, show (1:ZMod 3) ≠ 2 by decide, show (2:ZMod 3) ≠ 0 by decide, show (2:ZMod 3) ≠ 1 by decide]

  refine ⟨phase ∘ a, phase ∘ b, fun i => ⟨phase_cube _,phase_cube _⟩, ?_⟩
  intro s hs
  obtain ⟨h1,h2⟩ := h s hs
  have t1 : (count a s 1 : ℂ) + count b s 1 = count a s 0 + (count b s 0 : ℂ) + 2 := by exact_mod_cast h1
  have t2 : (count a s 2 : ℂ) + count b s 2 = count a s 0 + (count b s 0 : ℂ) + 2 := by exact_mod_cast h2
  have hp : phase 1 + phase 2 = -1 := by
    apply Complex.ext <;> norm_num [phase, show (0:ZMod 3) ≠ 2 by decide, show (1:ZMod 3) ≠ 2 by decide, show (2:ZMod 3) ≠ 0 by decide,
      show (2:ZMod 3) ≠ 1 by decide] <;> ring
  rw [autocorrelation,autocorrelation]
  linear_combination phase 1 * t1 + phase 2 * t2 + ((count a s 0 : ℂ) + count b s 0 + 2) * hp
 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma length5 :
    ∃ A B : ZMod 5 → ℂ, (∀ i, (A i)^3 = 1 ∧ (B i)^3 = 1) ∧
      ∀ s ≠ 0, periodicAutocorrelation A s + periodicAutocorrelation B s = -2 := by
  let a : ZMod 5 → ZMod 3 := fun i => ([0, 1, 2, 2, 1] : List (ZMod 3))[i.val]!
  let b : ZMod 5 → ZMod 3 := fun i => ([0, 1, 2, 2, 1] : List (ZMod 3))[i.val]!
  apply certificate a b
  decide +revert

 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma length11 :
    ∃ A B : ZMod 11 → ℂ, (∀ i, (A i)^3 = 1 ∧ (B i)^3 = 1) ∧
      ∀ s ≠ 0, periodicAutocorrelation A s + periodicAutocorrelation B s = -2 := by
  let a : ZMod 11 → ZMod 3 := fun i => ([0, 0, 1, 2, 0, 2, 1, 1, 2, 1, 2] : List (ZMod 3))[i.val]!
  let b : ZMod 11 → ZMod 3 := fun i => ([0, 0, 0, 2, 1, 1, 2, 2, 1, 2, 1] : List (ZMod 3))[i.val]!
  apply certificate a b
  decide +revert

 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma length17 :
    ∃ A B : ZMod 17 → ℂ, (∀ i, (A i)^3 = 1 ∧ (B i)^3 = 1) ∧
      ∀ s ≠ 0, periodicAutocorrelation A s + periodicAutocorrelation B s = -2 := by
  let a : ZMod 17 → ZMod 3 := fun i => ([0, 1, 0, 1, 2, 2, 1, 2, 0, 0, 2, 1, 2, 2, 1, 0, 1] : List (ZMod 3))[i.val]!
  let b : ZMod 17 → ZMod 3 := fun i => ([0, 0, 2, 1, 0, 2, 2, 1, 1, 1, 1, 2, 2, 0, 1, 2, 0] : List (ZMod 3))[i.val]!
  apply certificate a b
  decide +revert

 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma length23 :
    ∃ A B : ZMod 23 → ℂ, (∀ i, (A i)^3 = 1 ∧ (B i)^3 = 1) ∧
      ∀ s ≠ 0, periodicAutocorrelation A s + periodicAutocorrelation B s = -2 := by
  let a : ZMod 23 → ZMod 3 := fun i => ([0, 1, 1, 2, 2, 1, 0, 0, 1, 2, 0, 2, 1, 1, 2, 0, 2, 1, 2, 1, 0, 0, 2] : List (ZMod 3))[i.val]!
  let b : ZMod 23 → ZMod 3 := fun i => ([0, 1, 1, 1, 2, 1, 2, 2, 1, 1, 2, 1, 1, 0, 0, 0, 2, 2, 0, 2, 0, 2, 0] : List (ZMod 3))[i.val]!
  apply certificate a b
  decide +revert

 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma length29 :
    ∃ A B : ZMod 29 → ℂ, (∀ i, (A i)^3 = 1 ∧ (B i)^3 = 1) ∧
      ∀ s ≠ 0, periodicAutocorrelation A s + periodicAutocorrelation B s = -2 := by
  let a : ZMod 29 → ZMod 3 := fun i => ([0, 0, 1, 0, 1, 2, 1, 2, 0, 2, 2, 1, 1, 2, 0, 2, 1, 1, 2, 2, 0, 2, 1, 2, 1, 0, 1, 0, 0] : List (ZMod 3))[i.val]!
  let b : ZMod 29 → ZMod 3 := fun i => ([1, 2, 1, 1, 2, 0, 0, 0, 2, 1, 1, 0, 2, 2, 0, 2, 2, 0, 1, 1, 2, 0, 0, 0, 2, 1, 1, 2, 1] : List (ZMod 3))[i.val]!
  apply certificate a b
  decide +revert

/-- Construct the two ternary words on an admissible prime-power cycle. -/
def H1 : Prop :=
  ∀ (L : ℕ) [NeZero L], 35 ≤ L → L % 3 = 2 → Odd L → IsPrimePow L →
  ∃ a b : ZMod L → ZMod 3, ∀ s ≠ 0, let c (r : ZMod 3) : ℕ :=
      (∑ i, if a i - a (i+s) = r then 1 else 0) +
      (∑ i, if b i - b (i+s) = r then 1 else 0)
    c 1 = c 0 + 2 ∧ c 2 = c 0 + 2

/-- Construct two ternary arrays on coprime cycles with complementary
ordered difference counts under every nonidentity simultaneous shift. -/
def H2 : Prop :=
  ∀ (m n : ℕ) [NeZero m] [NeZero n], 1 < m → 1 < n → m.Coprime n →
  35 ≤ m*n → (m*n) % 3 = 2 → Odd (m*n) →
  ∃ a b : ZMod m × ZMod n → ZMod 3, ∀ s ≠ 0, let c (r : ZMod 3) : ℕ :=
      (∑ i, if a i - a (i+s) = r then 1 else 0) +
      (∑ i, if b i - b (i+s) = r then 1 else 0)
    c 1 = c 0 + 2 ∧ c 2 = c 0 + 2

lemma largeCase (h1 : H1) (h2 : H2) (L : ℕ) [NeZero L]
    (hL : 35 ≤ L) (hr : L % 3 = 2) (ho : Odd L) :
    ∃ A B : ZMod L → ℂ, (∀ i, (A i)^3 = 1 ∧ (B i)^3 = 1) ∧
      ∀ s ≠ 0, periodicAutocorrelation A s + periodicAutocorrelation B s = -2 := by
  obtain hpp | ⟨m,n,hm,hn,hcop,rfl⟩ :
      IsPrimePow L ∨ ∃ m n, 1 < m ∧ 1 < n ∧ Nat.Coprime m n ∧ m*n = L := by
    induction L using Nat.recOnPosPrimePosCoprime with
    | prime_pow p k hp hk => exact Or.inl ((isPrimePow_nat_iff _).2 ⟨p,k,hp,hk,rfl⟩)
    | zero => omega
    | one => omega
    | coprime m n hm hn hc _ _ => exact Or.inr ⟨m,n,hm,hn,hc,rfl⟩
  · obtain ⟨a,b,h⟩ := h1 L hL hr ho hpp
    exact certificate a b h
  · let _ : NeZero m := ⟨by omega⟩
    let _ : NeZero n := ⟨by omega⟩
    obtain ⟨a,b,h⟩ := h2 m n hm hn hcop hL hr ho
    let e := ZMod.chineseRemainder hcop
    apply certificate (a ∘ e) (b ∘ e)
    intro s hs
    have hes : e s ≠ 0 := by simpa using hs
    have changeIndex (w : ZMod m × ZMod n → ZMod 3) (r : ZMod 3) :
        (∑ i, if (w ∘ e) i - (w ∘ e) (i+s) = r then 1 else 0 : ℕ) =
        ∑ j : ZMod m × ZMod n, if w j - w (j + e s) = r then (1:ℕ) else 0 := by
      simp only [Function.comp_apply, map_add]
      exact
        (e.toEquiv.sum_comp (fun j => if w j - w (j + e s) = r then (1:ℕ) else 0))
    simpa only [changeIndex] using (show
        (let c (r : ZMod 3) : ℕ :=
          (∑ i, if a i - a (i+e s) = r then 1 else 0) +
          (∑ i, if b i - b (i+e s) = r then 1 else 0)
         c 1 = c 0 + 2 ∧ c 2 = c 0 + 2) from h (e s) hes)

theorem main : H1 → H2 → OMA.R_arxiv_2611_31067_R1.H1 := by
  intro h1 h2 L _ hL hr ho
  by_cases h : 35 ≤ L
  · exact largeCase h1 h2 L h hr ho
  · have : L = 5 ∨ L = 11 ∨ L = 17 ∨ L = 23 ∨ L = 29 := by
      obtain ⟨k,hk⟩ := ho
      omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact length5
    · exact length11
    · exact length17
    · exact length23
    · exact length29

end OMA.R_arxiv_2611_31067_R1_H1_R1
