import OMAReductions.R_mo_55737_R1
import Mathlib

/-!
Arbitrary patches of faces may have holes. Charge each directed matching
a small penalty per maximal strip. Restriction to a patch keeps a whole
strip or removes it. Cutting a dual separator can cost at most twice its
size in normalized matched positions. The recursion below absorbs the
square-root cost at every scale above the fixed patch cutoff.
-/

namespace OMA.R_mo_55737_R1_H1_R2
open OMA.S_mo_55737 Classical Filter Finset

/-- Extract a separable matching profile from a shortest witness.
f k can be taken as the best score of a patch of k faces. -/
def H1 : Prop :=
  ∀ (δ : ℝ), 0 < δ → δ < 1 / 2 → ∀ n : ℕ, ∀ T : Finset F,
  (∀ w ∈ T, FreeGroup.norm w = n+1 ∧ FreeGroup.norm (w*w) = 2*(n+1)) →
  ¬ noShort (Subgroup.normalClosure (T : Set F)) n →
  ∃ (l : List F) (f : ℕ → ℝ), l.prod ≠ 1 ∧ FreeGroup.norm l.prod ≤ n ∧
    (∀ x ∈ l, ∃ r ∈ T, ∃ g : F, x = g*r*g⁻¹ ∨ x = g*r⁻¹*g⁻¹) ∧
    (1-δ/4) * l.length - 1 ≤ f l.length ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ l.length → ∃ a b : ℕ,
      a+b=k ∧ k ≤ 4*a ∧ k ≤ 4*b ∧ f k ≤ f a + f b + 12 * Real.sqrt k) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ l.length →
      ∃ (u : Fin k → F) (s : Fin k → Bool)
        (D : Finset ((Fin k × ℕ) × (Fin k × ℕ))),
        let z := fun x : Fin k × ℕ => (u x.1).toWord[x.2]?.getD (0,false)
        let B := D.filter fun (x,y) => ¬ ∃ t ∈ D, let a := t.1; let b := t.2;
          a.1 = x.1 ∧ b.1 = y.1 ∧ a.2 + 1 = x.2 ∧
          (if s x.1 = s y.1 then y.2 + 1 = b.2 else b.2 + 1 = y.2)
        (∀ i, u i ∈ T) ∧
        (∀ (x y : Fin k × ℕ), (x,y) ∈ D →
          x.2 ≤ n ∧ (y,x) ∈ D ∧ (∀ b, (x,b) ∈ D → y = b) ∧
          (u x.1,x.2) ≠ (u y.1,y.2) ∧
          z x = (if s x.1 = s y.1 then ((z y).1, !(z y).2) else z y)) ∧
        f k ≤ (D.card : ℝ) / (n + 1 : ℝ) - δ / 1000 * B.card

/-- Random samples avoid all high scores at bounded size. Only a
partial matching with local letter constraints is tested here. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∀ K : ℕ, ∀ᶠ n : ℕ in atTop,
    let pool := ((List.finite_length_eq (Fin 2 × Bool) (n + 1)).preimage
      FreeGroup.toWord_injective.injOn).toFinset.filter fun w : F =>
        FreeGroup.norm (w * w) = 2 * (n + 1)
    let samples := pool.powersetCard ⌈(3 : ℝ) ^ (((1 : ℝ) / 2 - δ) * n)⌉₊
    samples.card < 2 * (samples.filter fun R => ∀ k : ℕ, 1 ≤ k → k ≤ K →
      ∀ (u : Fin k → F) (s : Fin k → Bool)
        (D : Finset ((Fin k × ℕ) × (Fin k × ℕ))),
        let z := fun x : Fin k × ℕ => (u x.1).toWord[x.2]?.getD (0,false)
        let B := D.filter fun (x,y) => ¬ ∃ t ∈ D, let a := t.1; let b := t.2;
          a.1 = x.1 ∧ b.1 = y.1 ∧ a.2 + 1 = x.2 ∧
          (if s x.1 = s y.1 then y.2 + 1 = b.2 else b.2 + 1 = y.2)
        (∀ i, u i ∈ R) →
        (∀ (x y : Fin k × ℕ), (x,y) ∈ D →
          x.2 ≤ n ∧ (y,x) ∈ D ∧ (∀ b, (x,b) ∈ D → y = b) ∧
          (u x.1,x.2) ≠ (u y.1,y.2) ∧
          z x = (if s x.1 = s y.1 then ((z y).1, !(z y).2) else z y)) →
        (D.card : ℝ) / (n + 1 : ℝ) - δ / 1000 * B.card ≤ (1-δ) * k).card

lemma split_sqrt (a b k : ℕ) (e : a+b=k) (ha : k ≤ 4*a) (hb : k ≤ 4*b) :
    6 * Real.sqrt k ≤ 5 * (Real.sqrt a + Real.sqrt b) := by
  have ea : (k : ℝ) ≤ 4*a := by exact_mod_cast ha
  have eb : (k : ℝ) ≤ 4*b := by exact_mod_cast hb
  have ek : (a : ℝ) + b = k := by exact_mod_cast e
  have s (n : ℕ) := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have x : Real.sqrt k ≤ 2 * Real.sqrt a := by
    nlinarith [s k,s a,Real.sqrt_nonneg (a : ℝ)]
  have y : Real.sqrt k ≤ 2 * Real.sqrt b := by
    nlinarith [s k,s b,Real.sqrt_nonneg (b : ℝ)]
  have z := mul_le_mul x y (Real.sqrt_nonneg _) (by positivity)
  have z' : (6 * Real.sqrt k)^2 ≤ (5 * (Real.sqrt a + Real.sqrt b))^2 := by
    nlinarith [s k,s a,s b,Nat.cast_nonneg (α := ℝ) k]
  exact le_of_sq_le_sq z' (by positivity)

/-- The square-root reserve on the two children pays for the cut,
including a child as small as a quarter of its parent. -/
lemma patch_bound {δ : ℝ} (hd : 0 < δ) {K m : ℕ}
    (big : (320/δ)^2 ≤ K) (f : ℕ → ℝ)
    (split : ∀ k : ℕ, 2 ≤ k → k ≤ m → ∃ a b : ℕ,
      a+b=k ∧ k ≤ 4*a ∧ k ≤ 4*b ∧ f k ≤ f a + f b + 12 * Real.sqrt k)
    (small : ∀ k : ℕ, 1 ≤ k → k ≤ m → k ≤ K → f k ≤ (1-δ)*k)
    (k : ℕ) (pos : 1 ≤ k) (hm : k ≤ m) (hk : K ≤ 4*k) :
    f k ≤ (1-δ/2)*k - 80 * Real.sqrt k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k ≤ K
    · have h4 : (K : ℝ) ≤ 4*k := by exact_mod_cast hk
      have hδ : 320/δ ≤ 2 * Real.sqrt k := by
        apply le_of_sq_le_sq _ (by positivity)
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)]
      have hs := (div_le_iff₀ hd).mp hδ
      have hh := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg (k : ℝ))
      have he := congrArg (fun r : ℝ => δ*r) (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k))
      linarith [small k pos hm h]
    · have kp : 0 < K := by
        have hp : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) big
        exact_mod_cast hp
      obtain ⟨a,b,e,ha,hb,cost⟩ := split k (by omega) hm
      have A := ih a (by omega) (by omega) (by omega) (by omega)
      have B := ih b (by omega) (by omega) (by omega) (by omega)
      have ek : (a : ℝ) + b = k := by exact_mod_cast e
      have mul := congrArg (fun r : ℝ => (1-δ/2)*r) ek
      linarith [split_sqrt a b k e ha hb, Real.sqrt_nonneg (k : ℝ)]

theorem main : H1 → H2 → OMA.R_mo_55737_R1.H1 := by
  intro extract random δ hd hu
  let K := ⌈(320/δ)^2⌉₊
  let A := K + ⌈4/δ⌉₊
  refine ⟨A,?_⟩
  filter_upwards [random δ hd hu K] with n hn
  let pool := ((List.finite_length_eq (Fin 2 × Bool) (n + 1)).preimage
      FreeGroup.toWord_injective.injOn).toFinset.filter fun w : F =>
        FreeGroup.norm (w * w) = 2 * (n + 1)
  let samples := pool.powersetCard ⌈(3 : ℝ) ^ (((1 : ℝ) / 2 - δ) * n)⌉₊
  refine lt_of_lt_of_le hn (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_))
  intro R hR
  obtain ⟨sR,good⟩ := mem_filter.mp hR
  refine mem_filter.mpr ⟨sR,?_⟩
  intro T tr bad
  have sub : T ⊆ pool := tr.trans (mem_powersetCard.mp sR).1
  have all : ∀ w ∈ T, FreeGroup.norm w = n+1 ∧ FreeGroup.norm (w*w) = 2*(n+1) := by
    intro w hw
    obtain ⟨hw',hww⟩ := mem_filter.mp (sub hw)
    rw [Set.Finite.mem_toFinset] at hw'
    exact ⟨hw',hww⟩
  obtain ⟨l,f,nz,len,fac,lower,split,patch⟩ := extract δ hd hu n T all bad
  refine ⟨l,?_,nz,len,fac⟩
  by_contra tooLong
  have large : A < l.length := by omega
  have small : ∀ k : ℕ, 1 ≤ k → k ≤ l.length → k ≤ K → f k ≤ (1-δ)*k := by
    intro k hk hm hc
    obtain ⟨u,s,D,mem,matchD,score⟩ := patch k hk hm
    exact score.trans (good k hk hc u s D (fun i => tr (mem i)) matchD)
  have glob := patch_bound hd (show (320/δ)^2 ≤ (K : ℝ) from Nat.le_ceil _)
    f split small l.length (by omega) le_rfl (by dsimp [A] at large; omega)
  have gt : 4/δ < (l.length : ℝ) := by
    refine lt_of_le_of_lt (Nat.le_ceil _) ?_
    exact_mod_cast (show ⌈4/δ⌉₊ < l.length by dsimp [A] at large; omega)
  have := (div_lt_iff₀ hd).mp gt
  linarith [Real.sqrt_nonneg (l.length : ℝ)]

end OMA.R_mo_55737_R1_H1_R2

