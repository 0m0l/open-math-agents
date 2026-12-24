import OMAReductions.R_oeis_a085807_R1_H1_R1
import Mathlib

-- Reduction oeis-a085807.R1.H1.R1.H1.R1 of step oeis-a085807.R1.H1.R1.H1
-- Credit: @connoranderson

namespace OMA.R_oeis_a085807_R1_H1_R1_H1_R1

/-! # A switching estimate for weighted Toeplitz bands

A transposition of two assigned columns changes the band count by at most two.
The aggregate weight of all switches at a given row has a uniform lower
bound because each short positive label occurs at most twice in a row.
This gives a two-step bound on the entire upper tail under permanent weights.
-/

open Finset OMA.S_oeis_a085807
open scoped Classical

lemma deficit {n : ℕ} (f : Fin n → ℕ)
    (h : ∀ c : ℕ, #{i | f i ≤ c} ≤ 2*c+1) (b : ℕ) :
    (∑ i, (b - f i)) ≤ b*b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have eq (i : Fin n) :
        b+1 - f i = b - f i + if f i ≤ b then 1 else 0 := by
      split <;> omega
    simp_rw [eq]
    rw [sum_add_distrib, sum_boole, Nat.cast_id]
    nlinarith [h b]

lemma local_bound {n : ℕ} (f g : Fin n → ℕ)
    (hf : ∀ c : ℕ, #{i | f i ≤ c} ≤ 2*c+1)
    (hg : ∀ c : ℕ, #{i | g i ≤ c} ≤ 2*c+1) (hn : 3 ≤ n) :
    n*(n-1)^2 ≤ 27 * ∑ i, f i * g i := by
  let b := (n+1)/3
  have basic (x y : ℕ) : b*b ≤ x*y + b*(b-x) + b*(b-y) := by
    rcases le_total b x with hx|hx
    · nlinarith [Nat.mul_le_mul_left b (show b ≤ y + (b-y) by omega)]
    rcases le_total b y with hy|hy
    · nlinarith [Nat.mul_le_mul_left b (show b ≤ x + (b-x) by omega)]
    nlinarith [Nat.mul_sub_left_distrib b b x, Nat.mul_sub_left_distrib b b y,
      Nat.mul_le_mul_left b hx, Nat.mul_le_mul_left b hy, Nat.mul_le_mul_right y hx,
      Nat.sub_add_cancel hx, Nat.sub_add_cancel hy, Nat.sub_mul b x (b-y)]
  have prod := sum_le_sum (s := univ) (fun i _ => basic (f i) (g i))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum] at prod
  have tot : n*(b*b) ≤ (∑ i, f i * g i) + b*(b*b) + b*(b*b) := by
    exact prod.trans (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left b
      (deficit f hf b)) _) (Nat.mul_le_mul_left b (deficit g hg b)))
  have hb : n=3*b ∨ n=3*b+1 ∨ n+1=3*b := by dsimp [b]; omega
  generalize (∑ i, f i * g i) = t at tot ⊢
  rcases hb with h|h|h
  · rw [h] at tot ⊢
    nlinarith [Nat.mul_le_mul_left (3*b) (Nat.pow_le_pow_left (Nat.sub_le (3*b) 1) 2)]
  · rw [h] at tot ⊢
    rw [Nat.add_sub_cancel]
    nlinarith
  · have hb' : b = b-1+1 := by omega
    have h' : n = 3*(b-1)+2 := by omega
    generalize b-1 = c at h' hb'
    rw [hb',h'] at tot
    rw [h',show 3*c+2-1 = 3*c+1 by omega]
    nlinarith [show 1 ≤ c by omega]

lemma row_small {n : ℕ} (f : ℕ → ℕ)
    (h0 : f 0 = 0) (hi : ∀ {a b}, a < n → b < n → f a = f b → a = b)
    (i : Fin n) (c : ℕ) :
    #{j : Fin n | f (Int.natAbs ((i.val : ℤ) - j.val)) ≤ c} ≤ 2*c+1 := by
  let w := fun j : Fin n => f (Int.natAbs ((i.val : ℤ) - j.val))
  let code := fun j : Fin n => if i.val ≤ j.val then c+w j else c-w j
  suffices h : #{j : Fin n | w j ≤ c} ≤ #(range (2*c+1)) by simpa [w] using h
  apply card_le_card_of_injOn code
  · intro j hj
    have hj' : w j ≤ c := (mem_filter.mp hj).2
    change code j ∈ range (2*c+1)
    rw [mem_range]
    dsimp [code]
    split <;> omega
  · intro j hj k hk he
    have hj' : w j ≤ c := (mem_filter.mp hj).2
    have hk' : w k ≤ c := (mem_filter.mp hk).2
    dsimp [code] at he
    have hw : w j = w k := by split_ifs at he <;> omega
    have habs := hi (a := Int.natAbs ((i.val : ℤ) - j.val))
      (b := Int.natAbs ((i.val : ℤ) - k.val)) (by omega) (by omega) hw
    have hz : w j = 0 → i.val = j.val := by
      intro h
      have h' := hi (a := Int.natAbs ((i.val : ℤ) - j.val))
        (b := 0) (by omega) (by omega) (h.trans h0.symm)
      omega
    apply Fin.ext
    split_ifs at he <;> omega

lemma switch_identity {n : ℕ} (A : Fin n → Fin n → ℕ)
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    (∏ a, A a (σ a)) * (A i (σ j) * A j (σ i)) =
    (∏ a, A a (σ (Equiv.swap i j a))) * (A i (σ i) * A j (σ j)) := by
  by_cases h : i = j
  · subst j
    simp
  let D : Finset (Fin n) := {i,j}
  have eq : (∏ a ∈ Dᶜ, A a (σ (Equiv.swap i j a))) =
      ∏ a ∈ Dᶜ, A a (σ a) := by
    apply prod_congr rfl
    intro a ha
    simp only [D,mem_compl,mem_insert,mem_singleton,not_or] at ha
    rw [Equiv.swap_apply_of_ne_of_ne ha.1 ha.2]
  rw [← prod_mul_prod_compl D (fun a => A a (σ a)),
    ← prod_mul_prod_compl D (fun a => A a (σ (Equiv.swap i j a))),eq]
  simp only [D, prod_insert (show i ∉ ({j} : Finset (Fin n)) by simpa using h),
    prod_singleton,Equiv.swap_apply_left,Equiv.swap_apply_right]
  ring

lemma all_switches {n : ℕ} (hn : 3 ≤ n) (A : Fin n → Fin n → ℕ)
    (hs : ∀ i j, A i j = A j i)
    (hu : ∀ i j, A i j < n)
    (hl : ∀ i (c : ℕ), #{j | A i j ≤ c} ≤ 2*c+1)
    (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    n * (∏ a, A a (σ a)) ≤
      27 * ∑ j, ∏ a, A a (σ (Equiv.swap i j a)) := by
  let W := ∏ a, A a (σ a)
  have h₁ (c : ℕ) : #{j | A i (σ j) ≤ c} ≤ 2*c+1 := by
    refine le_trans ?_ (hl i c)
    exact card_le_card_of_injOn σ (fun j hj => mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp hj).2⟩) σ.injective.injOn
  have h₂ (c : ℕ) : #{j | A j (σ i) ≤ c} ≤ 2*c+1 := by
    simpa only [show ∀ j, A j (σ i) = A (σ i) j from fun j => hs _ _] using hl (σ i) c
  have h := local_bound (fun j => A i (σ j)) (fun j => A j (σ i)) h₁ h₂ (by omega)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (n-1)^2 by exact pow_pos (by omega) _)
  change n * W * (n-1)^2 ≤ _
  calc
    _ = n * (n-1)^2 * W := by ring
    _ ≤ 27 * (∑ j, A i (σ j) * A j (σ i)) * W := Nat.mul_le_mul_right W h
    _ = 27 * ∑ j, W * (A i (σ j) * A j (σ i)) := by rw [← mul_sum]; ring
    _ ≤ 27 * ∑ j, (∏ a, A a (σ (Equiv.swap i j a))) * (n-1)^2 := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro j _
      dsimp only [W]
      rw [switch_identity, sq]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by have := hu i (σ i); omega)
        (by have := hu j (σ j); omega))
    _ = _ := by rw [← sum_mul, mul_assoc]

lemma count_change {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    #{a | R a (σ a)} ≤ #{a | R a (σ (Equiv.swap i j a))} + 2 := by
  let U := ({i,j} : Finset (Fin n))
  have hc : U.card ≤ 2 := by
    by_cases h : i = j <;> simp [U,h]
  have sub : (univ.filter fun a => R a (σ a)) ⊆ (univ.filter fun a => R a (σ (Equiv.swap i j a))) ∪ U := by
    intro a ha
    by_cases h : a ∈ U
    · exact mem_union.mpr (Or.inr h)
    simp only [U,mem_insert,mem_singleton,not_or] at h
    apply mem_union.mpr
    left
    rw [mem_filter, Equiv.swap_apply_of_ne_of_ne h.1 h.2]
    exact mem_filter.mp ha
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left hc _))

lemma dilate_sum {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (hr : ∀ i, #{j | R i j} ≤ 2)
    (W : Equiv.Perm (Fin n) → ℕ) (i : Fin n) :
    (∑ σ : Equiv.Perm (Fin n), if R i (σ i) then
      ∑ j, W (σ * Equiv.swap i j) else 0) ≤ 2 * ∑ σ, W σ := by
  have step (j : Fin n) :
      (∑ σ : Equiv.Perm (Fin n), if R i (σ i) then W (σ * Equiv.swap i j) else 0) =
      ∑ σ : Equiv.Perm (Fin n), if R i (σ j) then W σ else 0 := by
    apply Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j))
    intro σ
    simp [Equiv.Perm.mul_apply]
  calc
    _ = ∑ j, ∑ σ : Equiv.Perm (Fin n), if R i (σ i) then
        W (σ * Equiv.swap i j) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro σ _
      by_cases h : R i (σ i) <;> simp [h]
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ j, if R i (σ j) then W σ else 0 := by
      simp_rw [step]
      rw [sum_comm]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro σ _
      have h : #{j | R i (σ j)} ≤ 2 := by
        refine le_trans ?_ (hr i)
        exact card_le_card_of_injOn σ (fun j hj => mem_filter.mpr
          ⟨mem_univ _,(mem_filter.mp hj).2⟩) σ.injective.injOn
      rw [← sum_filter, sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ h

/-- The entire tail at k+2 costs at most 54/(k+2) of the tail at k. -/
theorem two_step_tail {n : ℕ} (hn : 3 ≤ n) (A : Fin n → Fin n → ℕ)
    (hs : ∀ i j, A i j = A j i)
    (hu : ∀ i j, A i j < n)
    (hl : ∀ i (c : ℕ), #{j | A i j ≤ c} ≤ 2*c+1)
    (R : Fin n → Fin n → Prop) [DecidableRel R] (hr : ∀ i, #{j | R i j} ≤ 2) (k : ℕ) :
    let T := fun b : ℕ => ∑ σ : Equiv.Perm (Fin n),
      if b ≤ #{a | R a (σ a)} then (∏ a, A a (σ a)) else 0
    (k+2) * T (k+2) ≤ 54 * T k := by
  let W := fun σ : Equiv.Perm (Fin n) => ∏ a, A a (σ a)
  let L := fun σ : Equiv.Perm (Fin n) => #{a | R a (σ a)}
  let V := fun b (σ : Equiv.Perm (Fin n)) => if b ≤ L σ then W σ else 0
  let q := fun (σ : Equiv.Perm (Fin n)) (i : Fin n) =>
    if R i (σ i) then ∑ j, V k (σ * Equiv.swap i j) else 0
  have row (σ : Equiv.Perm (Fin n)) (i : Fin n) :
      (if R i (σ i) then n * V (k+2) σ else 0) ≤ 27 * q σ i := by
    dsimp only [q]
    by_cases h : R i (σ i)
    · rw [if_pos h, if_pos h]
      by_cases hc : k+2 ≤ L σ
      · have e (j : Fin n) : V k (σ * Equiv.swap i j) = W (σ * Equiv.swap i j) := by
          apply if_pos
          have hh : L σ ≤ L (σ * Equiv.swap i j) + 2 := count_change R σ i j
          omega
        simp_rw [e]
        rw [show V (k+2) σ = W σ from if_pos hc]
        exact all_switches hn A hs hu hl σ i
      · rw [show V (k+2) σ = 0 from if_neg hc,mul_zero]
        exact Nat.zero_le _
    · simp [h]
  have key (σ : Equiv.Perm (Fin n)) :
      n * ((k+2) * V (k+2) σ) ≤ 27 * ∑ i, q σ i := by
    have hh := sum_le_sum (s := univ) (fun i _ => row σ i)
    rw [← sum_filter, sum_const, smul_eq_mul, ← mul_sum] at hh
    refine le_trans ?_ hh
    change n * ((k+2) * V (k+2) σ) ≤ L σ * (n * V (k+2) σ)
    rw [mul_left_comm]
    by_cases h : k+2 ≤ L σ
    · exact Nat.mul_le_mul_right _ h
    · simp [V,h]
  have each (i : Fin n) : (∑ σ, q σ i) ≤ 2 * ∑ σ, V k σ := dilate_sum R hr (V k) i
  change (k+2) * (∑ σ, V (k+2) σ) ≤ 54 * ∑ σ, V k σ
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
  calc
    _ = ∑ σ, n * ((k+2) * V (k+2) σ) := by rw [← mul_sum,← mul_sum]
    _ ≤ ∑ σ, 27 * ∑ i, q σ i := sum_le_sum fun σ _ => key σ
    _ = 27 * ∑ i, ∑ σ, q σ i := by rw [← mul_sum,sum_comm]
    _ ≤ 27 * ∑ _i : Fin n, 2 * ∑ σ, V k σ :=
      Nat.mul_le_mul_left _ (sum_le_sum fun i _ => each i)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]; ring

lemma geometric_tail (T : ℕ → ℕ)
    (h : ∀ k, (k+2) * T (k+2) ≤ 54 * T k) (b : ℕ) :
    2^b * T (106+2*b) ≤ T 106 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have e : 106+2*(b+1) = 106+2*b+2 := by omega
    have hl : 2 * T (106+2*b+2) ≤ T (106+2*b) := by
      have := (Nat.mul_le_mul_right (T (106+2*b+2))
        (show 108 ≤ 106+2*b+2 by omega)).trans (h (106+2*b))
      omega
    rw [e,pow_succ,mul_assoc]
    exact (Nat.mul_le_mul_left _ hl).trans ih

lemma at_most_two {n : ℕ} (d : ℕ) (i : Fin n) :
    #{j : Fin n | Int.natAbs ((i.val : ℤ) - j.val) = d} ≤ 2 := by
  apply le_trans (b := (univ : Finset Bool).card) _ (by decide)
  apply card_le_card_of_injOn (fun j : Fin n => decide (i.val ≤ j.val))
  · exact fun _ _ => mem_univ _
  · intro j hj k hk he
    have hj' := (mem_filter.mp hj).2
    have hk' := (mem_filter.mp hk).2
    apply Fin.ext
    by_cases h : i.val ≤ j.val
    · have := of_decide_eq_true (he.symm.trans (decide_eq_true h))
      omega
    · have := of_decide_eq_false (he.symm.trans (decide_eq_false h))
      omega

theorem toeplitz_tail {n : ℕ} (hn : 3 ≤ n) (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) (d b : ℕ) :
    let L := fun σ : Equiv.Perm (Fin n) =>
      #{i : Fin n | Int.natAbs ((i.val : ℤ) - (σ i).val) = d}
    let W := fun σ : Equiv.Perm (Fin n) =>
      ∏ i, f (Int.natAbs ((i.val : ℤ) - (σ i).val))
    2^b * (∑ σ, if 106+2*b ≤ L σ then W σ else 0) ≤ ∑ σ, W σ := by
  intro L W
  let A (i j : Fin n) := f (Int.natAbs ((i.val : ℤ) - j.val))
  let T := fun k : ℕ => ∑ σ : Equiv.Perm (Fin n), if k ≤ L σ then W σ else 0
  have symm (i j) : A i j = A j i := by
    unfold A
    congr 1
    omega
  have hi : ∀ {a c}, a < n → c < n → f a = f c → a = c := by
    intro a c ha hc eq
    by_cases h : a = 0
    · by_contra ne
      have hcp : 1 ≤ f c := (hf.mapsTo (show c ∈ Set.Ico 1 n from ⟨by omega,hc⟩)).1
      rw [h,h0] at eq
      omega
    have ha' : a ∈ Set.Ico 1 n := ⟨by omega,ha⟩
    have hc' : 1 ≤ c := by
      have hpos : 1 ≤ f a := (hf.mapsTo ha').1
      by_contra! hlt
      rw [show c = 0 by omega,h0] at eq
      omega
    exact hf.injOn ha' ⟨hc',hc⟩ eq
  have hu (i j) : A i j < n := by
    let a := Int.natAbs ((i.val : ℤ) - j.val)
    change f a < n
    by_cases h : a = 0
    · rw [h,h0]
      omega
    exact (hf.mapsTo (show a ∈ Set.Ico 1 n from ⟨by omega,by dsimp [a]; omega⟩)).2
  have h (k : ℕ) : (k+2) * T (k+2) ≤ 54 * T k :=
    two_step_tail hn A symm hu (row_small f h0 hi)
      (fun i j => Int.natAbs ((i.val : ℤ) - j.val) = d) (at_most_two (n := n) d) k
  refine (geometric_tail T h b).trans ?_
  apply sum_le_sum
  intro σ _
  split <;> simp

lemma from_truncated {n : ℕ} (hn : 3 ≤ n) (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) (d b : ℕ) (hb : 1 ≤ b) (g : ℕ → ℕ) :
    let W := fun (g : ℕ → ℕ) (σ : Equiv.Perm (Fin n)) =>
      ∏ i, g (Int.natAbs ((i.val : ℤ) - (σ i).val))
    let P := fun (g : ℕ → ℕ) (e : ℕ) =>
      ∑ σ : Equiv.Perm (Fin n),
        if #{i : Fin n | Int.natAbs ((i.val : ℤ) - (σ i).val) = e} < 106+2*b
          then W g σ else 0
    let loss := if 106+2*b ≤ n then 1 else 0
    2^b * P f (d+1) ≤ (2^b-loss) * P g d →
    matrixPerm (toeplitzMatrix n f) ≤ matrixPerm (toeplitzMatrix n g) := by
  intro W P loss h
  let Q := 2^b-loss
  have hpos : 0 < Q := by
    have h2 : 2 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb
    have hl : loss ≤ 1 := by unfold loss; split <;> decide
    dsimp [Q]
    omega
  have low : Q * (∑ σ, W f σ) ≤ 2^b * P f (d+1) := by
    let L := fun σ : Equiv.Perm (Fin n) =>
      #{i : Fin n | Int.natAbs ((i.val : ℤ) - (σ i).val) = d+1}
    let T := ∑ σ : Equiv.Perm (Fin n), if 106+2*b ≤ L σ then W f σ else 0
    have ht : 2^b * T ≤ loss * ∑ σ, W f σ := by
      by_cases hcut : 106+2*b ≤ n
      · rw [show loss = 1 from if_pos hcut,one_mul]
        exact toeplitz_tail hn f h0 hf (d+1) b
      · have hz : T = 0 := by
          apply sum_eq_zero
          intro σ _
          have hL : L σ ≤ n := by
            unfold L
            exact (card_filter_le _ _).trans (by simp)
          exact if_neg (by omega)
        rw [hz,mul_zero]
        exact Nat.zero_le _
    have tot : P f (d+1) + T = ∑ σ, W f σ := by
      unfold P T L
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro σ _
      split_ifs <;> omega
    unfold Q
    rw [Nat.sub_mul]
    have := congrArg (fun t => 2^b * t) tot
    rw [mul_add] at this
    omega
  have high : P g d ≤ ∑ σ, W g σ := by
    apply sum_le_sum
    intro σ _
    split <;> simp
  have hN := Nat.le_of_mul_le_mul_left
    (low.trans (h.trans (Nat.mul_le_mul_left Q high))) hpos
  unfold matrixPerm toeplitzMatrix
  dsimp [W] at hN
  exact_mod_cast hN

lemma swap_bij {n d : ℕ} (hd : 1 ≤ d) (h : d+1 < n)
    (f : ℕ → ℕ) (hf : Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n)) :
    Set.BijOn (f ∘ Equiv.swap d (d+1)) (Set.Ico 1 n) (Set.Ico 1 n) := by
  have hm : Set.MapsTo (Equiv.swap d (d+1)) (Set.Ico 1 n) (Set.Ico 1 n) := by
    intro i hi
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp only [Set.mem_Ico] at * <;> omega
  refine hf.comp ⟨hm,(Equiv.swap _ _).injective.injOn,?_⟩
  intro i hi
  exact ⟨_,hm hi,Equiv.swap_apply_self _ _ _⟩

/-!
# Near-band exchange at order eight

The Ryser identities and weight encoding adapt the order-seven proof by
@i-kacba in `oeis-a085807.R1.H1.R1`. That proof in turn credits the
reduction `oeis-a085807.R1` and `proofs/mo-513259.lean`.
-/

namespace A085807Eight

open Finset OMA.S_oeis_a085807

private theorem matrixPerm_eq_ryser {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    matrixPerm A = ∑ s ∈ (univ : Finset (Fin n)).powerset,
      (-1 : ℤ) ^ (n - s.card) * ∏ i, ∑ j ∈ s, A i j := by
  classical
  let S (j : Fin n) : Finset (Fin n → Fin n) := univ.filter fun f => ∀ i, f i ≠ j
  let w (f : Fin n → Fin n) := ∏ i, A i (f i)
  have good (f : Fin n → Fin n) :
      f ∈ (univ.inf (fun j => (S j)ᶜ)) ↔ Function.Surjective f := by
    simp [S, Finset.mem_inf, Function.Surjective]
  have avoid (t : Finset (Fin n)) : t.inf S = Fintype.piFinset (fun _ : Fin n => tᶜ) := by
    ext f
    simp only [Finset.mem_inf, S, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_compl]
    constructor
    · intro h i hi
      exact h (f i) hi i rfl
    · intro h j hj i he
      exact h i (he ▸ hj)
  calc
    _ = ∑ f ∈ (univ.inf (fun j => (S j)ᶜ)), w f := by
      unfold matrixPerm
      apply sum_bij (fun (σ : Equiv.Perm (Fin n)) _ => (σ : Fin n → Fin n))
      · intro σ _; exact (good _).mpr σ.surjective
      · intro σ _ τ _ h; exact Equiv.ext (congrFun h)
      · intro f hf
        have hb := (Finite.surjective_iff_bijective).mp ((good _).mp hf)
        exact ⟨Equiv.ofBijective f hb, mem_univ _, rfl⟩
      · intros; rfl
    _ = ∑ t ∈ (univ : Finset (Fin n)).powerset,
        (-1 : ℤ) ^ t.card • ∑ f ∈ t.inf S, w f :=
      inclusion_exclusion_sum_inf_compl _ _ _
    _ = _ := by
      apply sum_bij (fun t _ => tᶜ)
      · intros; simp
      · intro t _ s _ h; simpa using congrArg (fun v : Finset (Fin n) => vᶜ) h
      · intro s _; exact ⟨sᶜ, by simp, compl_compl s⟩
      · intro t _
        have hc : t.card ≤ n := by simpa using card_le_univ t
        rw [avoid, show (∑ f ∈ Fintype.piFinset (fun _ : Fin n => tᶜ), w f) =
          ∏ i, ∑ j ∈ tᶜ, A i j from sum_prod_piFinset _ _]
        simp [Finset.card_compl, Nat.sub_sub_self hc]

private theorem matrixPerm_eq_ryserList {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    matrixPerm A =
      let rows := List.finRange n
      (rows.sublists.map fun s =>
        (-1 : ℤ) ^ (n - s.length) * (rows.map fun i => (s.map (A i)).sum).prod).sum := by
  classical
  rw [matrixPerm_eq_ryser]
  let rows := List.finRange n
  let subsets := rows.sublists
  have hn : rows.Nodup := List.nodup_finRange n
  have hp : subsets.Nodup := List.nodup_sublists.mpr hn
  have hu : rows.toFinset = univ := by ext i; simp [rows]
  change _ = (subsets.map (fun s =>
    (-1 : ℤ) ^ (n - s.length) * (rows.map fun i => (s.map (A i)).sum).prod)).sum
  rw [← List.sum_toFinset _ hp]
  symm
  apply sum_bij (fun s _ => s.toFinset)
  · intro s _
    exact mem_powerset.mpr (subset_univ _)
  · intro s hs t ht he
    have hs' := List.mem_sublists.mp (List.mem_toFinset.mp hs)
    have ht' := List.mem_sublists.mp (List.mem_toFinset.mp ht)
    exact (hn.perm_iff_eq_of_sublist hs' ht').mp
      (List.perm_of_nodup_nodup_toFinset_eq (hn.sublist hs') (hn.sublist ht') he)
  · intro s _
    refine ⟨rows.filter (· ∈ s), ?_, ?_⟩
    · exact List.mem_toFinset.mpr (List.mem_sublists.mpr List.filter_sublist)
    · ext i
      simp [rows]
  · intro s hs
    have hs' := List.mem_sublists.mp (List.mem_toFinset.mp hs)
    simp only [← hu, List.toFinset_card_of_nodup (hn.sublist hs'),
      List.prod_toFinset _ hn, List.sum_toFinset _ (hn.sublist hs')]

private theorem weight_encoding (f : ℕ → ℕ) (h0 : f 0 = 0)
    (hbij : Set.BijOn f (Set.Ico 1 8) (Set.Ico 1 8)) :
    ∃ ws ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ).permutations',
      ∀ k < 8, (0 :: ws).getD k 0 = f k := by
  let ws := List.ofFn fun i : Fin 7 => f (i.val + 1)
  have inside (i : Fin 7) : i.val + 1 ∈ Set.Ico 1 8 := by
    have hi := i.isLt
    exact ⟨by omega, by omega⟩
  refine ⟨ws, List.mem_permutations'.mpr ?_, ?_⟩
  · apply List.perm_of_nodup_nodup_toFinset_eq
    · apply List.nodup_ofFn_ofInjective
      intro i j hij
      exact Fin.ext (Nat.add_right_cancel (hbij.injOn (inside i) (inside j) hij))
    · decide
    · ext k
      have hw : k ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ) ↔ k ∈ Set.Ico 1 8 := by
        simp [Set.mem_Ico]
        omega
      rw [List.mem_toFinset, List.mem_toFinset, hw]
      simp only [ws, List.mem_ofFn]
      constructor
      · rintro ⟨i, rfl⟩
        exact hbij.mapsTo (inside i)
      · intro hk
        obtain ⟨j, hj, he⟩ := hbij.surjOn hk
        have hj' : 1 ≤ j ∧ j < 8 := hj
        refine ⟨⟨j - 1, by omega⟩, ?_⟩
        change f (j - 1 + 1) = k
        rwa [Nat.sub_add_cancel hj'.1]
  · intro k hk
    cases k with
    | zero => simpa using h0.symm
    | succ k =>
        have hin : k < ws.length := by simp [ws]; omega
        change ws.getD k 0 = f (k + 1)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hin]
        change (List.ofFn fun i : Fin 7 => f (i.val + 1))[k]'hin = f (k + 1)
        rw [List.getElem_ofFn]

private theorem recover (f g : ℕ → ℕ) (m : ℕ) (hm : 274877906944 ≤ m)
    (hf : ∀ i < 8, f i ≤ 7) (hg : ∀ i < 8, g i % m = f i) :
    matrixPerm (toeplitzMatrix 8 g) % (m : ℤ) = matrixPerm (toeplitzMatrix 8 f) := by
  have dist (i j : Fin 8) : Int.natAbs ((i.val : ℤ) - j.val) < 8 := by
    have hi := i.isLt
    have hj := j.isLt
    omega
  have cong : matrixPerm (toeplitzMatrix 8 g) ≡ matrixPerm (toeplitzMatrix 8 f) [ZMOD m] := by
    apply Int.ModEq.sum
    intro σ _
    apply Int.ModEq.prod
    intro i _
    apply Int.natCast_modEq_iff.mpr
    have hi := dist i (σ i)
    exact (hg _ hi).trans (Nat.mod_eq_of_lt (by have := hf _ hi; omega)).symm
  have hpos (i j : Fin 8) : 0 ≤ toeplitzMatrix 8 f i j := Int.natCast_nonneg _
  have hlim (i j : Fin 8) : toeplitzMatrix 8 f i j ≤ 7 := by
    unfold toeplitzMatrix
    exact_mod_cast hf _ (dist i j)
  have hp : 0 ≤ matrixPerm (toeplitzMatrix 8 f) :=
    sum_nonneg fun _ _ => prod_nonneg fun _ _ => hpos _ _
  have hu : matrixPerm (toeplitzMatrix 8 f) < (m : ℤ) := by
    calc
      _ ≤ ∑ _ : Equiv.Perm (Fin 8), ∏ _ : Fin 8, (7 : ℤ) :=
        sum_le_sum fun _ _ => prod_le_prod (fun _ _ => hpos _ _) fun _ _ => hlim _ _
      _ = 232436776320 := by
        simp only [prod_const, sum_const, card_univ, Fintype.card_fin, Fintype.card_perm]
        decide
      _ < (m : ℤ) := by omega
  exact Eq.trans cong (Int.emod_eq_of_lt hp hu)

/- A single Toeplitz matrix packs all 870 admissible assignments. For each
assignment, the certificate checks a modulus large enough to recover the exact
permanents, the eight entry congruences, and the comparison of the residues.
Each modulus exceeds 8! * 7^8, so no residue can wrap.

To regenerate the witnesses, traverse the filtered list in order. Choose
successive odd integers above 2^38, skipping any that have a common factor
with a previously chosen modulus. For each band, take the least nonnegative
solution of the simultaneous congruences for that band. The kernel checks
the witnesses directly and does not need primality or coprimality. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
private theorem packed :
    ∃ g : ℕ → ℕ, ∃ ms : List ℕ,
      let ws := ([1, 2, 3, 4, 5, 6, 7] : List ℕ).permutations'.filter fun w =>
        let f := fun i => (0 :: w).getD i 0
        3 < f 3 && f 4 < f 3 &&
          (List.range' (f 3 + 1) (7 - f 3)).all (fun k => f k == k)
      ws.length ≤ ms.length ∧
        (ws.zip ms).all (fun p =>
          274877906944 ≤ p.2 &&
          (List.range 8).all (fun i => g i % p.2 == (0 :: p.1).getD i 0) &&
          decide (matrixPerm (toeplitzMatrix 8 (g ∘ Equiv.swap 3 4)) % (p.2 : ℤ) ≤
            matrixPerm (toeplitzMatrix 8 g) % (p.2 : ℤ))) = true := by
  refine ⟨fun i => ([0, 0x74de71c81652e525428aee111aac0e95fd90b0df74d9795243fd331f824cb3888cd7bc1a58496de667a6ad6240195db5d3001572ed3603f594021b1f5205ac146e944340159a93cee1a8811ec5b42aabbd6b19f7b01e6ff45f67db8a306d96fe5f87bcc6efb248d5962b553f2549c7903a76d019c0b32d4ed3e91b3a358d75873cb086d619ae97e0599b9b662885f7ccfe0bd6ec79cffcb5e120877c837c8197e76e694561f4a7b25fe2d2f99cda5625206baf35efb8a14f81bfc101914b8b43ffb8b1ced82b37c8122b09c2845eb2c1b283896897f9bea8c57df6caa40197476ee3b7ea70db9b76e108a13cfc298c1b594cfbdb39f25b6c5b0bb94b03849a1db20bf8f9eb59cb3828b53d17d138910a79018b281ff97fd17831838eac52ca073cdf54c2bfdb474ae14e2b0ad4a7a0a2031f83b1bc652b0f0dfa8124039a11449fa380a5e5537551f777e5fd106d1c99575e8525bcc7748af790e80a16d87e2ba9ba79e5a6d94f2bff7f0f3424077ce2d298949b61144fc76a279e3ae94c0fd0b1e64d852b9c596c0d228649fd6cbdf527717f653feb3a7fe4a201c16ead18e09db558728fc51afe9829c15e8626d6b468ce63e574057e09e3b9a5220229cda794e4a98d0d19c04664593638deffb59b1bf802b90d702889ef5a484076bc727aa19db251ae61a98ca3b566ac36e97a7ed995774f88b605909e39af5910824beadedf95e51ba5cf1d7dbcd57c7e32f65bf1a698c2466aecd0b2b439a98190e42a191c19b0a9d09b3b6387c7108f9e3179f289cd1878dfa026593bba8c92d4171a5c3040a015ea5aa4c8d9cb35064614810938b8addd35eb88894cf183176b3c8203dc2e48dc1107dc809736ea65875f4f60c9feb51e4df5a44b4f7b7897b1d6f906747958c0ba604214f0c9a1e9059c488f354583ee2f6242c13c75ba0b3610854bb9710850831312f56a18d7222ee22b5f28342b4a25ba2d67ab105b9173d5a3aa498637706d4a4f5a057113a42cf578fd93439bb7470149f80a17e916f72930c7eed83b705986b6fda4f9864866a49bd1f019ca054a85d3c754a4c235f4fbbe296d79d066a44377b070ebc89b569407af8412ca630e840666d09dd080c79e931807cd61d16fdf407a7efea2dcbdf6de45d8b361175a48ac982cf68d14f5ac90a6a1e05f52aa523e9b14de08c9ad829bc1ac02a679edced0c634af88ab148f7312fb1f7113bcb0391762955d30150a90211364a8e2fe25d51d63562bd5b4b4167061dc1de87680320ddbf356d69255336cf91b72c4cb9f4cc68e09a08c9328a522638122b2f17049fa8672ea88391cda38610c74a63ff1912e0a1e96d16fee6edd51ba34ca0ccda3036358d4d046fb619deca9717e8ca8d438ecb5809a9dd89cf19e7bdf23c45e0dad15e401192641a5bda6eb9540d993cec112193d402067332bad5ef46afb916ad7df724fc3e5d037a3516b08530a99ccc365648c89508481dce364ae638ed735cc1779ad966bb34dabacd31c2598e7a571a3ae9a9302540150fee92e4cf152a7c1564e8b09cd702c852dba30776ba0b576eaa209596712ef1d4ecc0c0b352009282268fcd4afd51fa2b9602d849a9aa18392f5744146db3e6beb4b1e48c60cd4741b85dd959f695068a58349126b592c6f37c83e39665979397ebc204a7f0e30cb584ce61f2a19e80ff29a4f209f61c4295c258509825452b5d426c29ac55d93b6c4a62af6d09ff39f90682f17ea62afcee92ced7cf2884ecb983c05a96ed1515aedf1072708d57c5f4857a9a8eb2e46c9cec338ee898047f9e366f74a0dbfc7e746057932a056b44982e1575150ee15e1b9298d121d7a8f13ad435be3782fc017f928a79ad8aab69e7bb8e08b8d3c9e4bc2d2102e7516631747a5e8bbebf8b0ce8238ea769dd1c765e4024092ac5385e6e2b00abf4d079f0ec8d89e479592f804e4420f097b53602e7e87865befd4a68c67f29e6034c4ea0618411fb8b95aa429a11c9d3d41a18978926694e5760e2f90631021ad7907d26c2752aa53bd80e16cfc0d7189a44ee4fe5acbca574e4922bf6319e8475992f1ac305ec265e45a9968cc7a6b3e66d03e7de0e9d6ca99ab8da0d1a0a495ba9ec0e34a4cde724472eb4f41372b7132e05c3d4b7cff5cb754c75da0e7db1600db024b0a8e4bb330c87b56adf21c73dabf460376af155aa88a202954a9568739f077aeb3e08f0eef4fb110ebfd285cf848bf6c7138e5c54219f4946cd26cbad159e1382bc2d7a45bb6bd5875f08b92369ff7e62bb82bd3e187ca41d5fd039bcd1814a9f38e3babf44a000efaaf87777fddf820c47c158a85fa5ed16dde86eec5a1b39647c55bccd93ac41ae5fe7192ae20d3530f668ca11b0186bcc8543aa6f7f7d1b311a080e65e31ab126f43214326c0c78ec2b197a75ada2c1c23f79f317132ab79a6b65fcbc4066d14572be212ebaeae519b04151e9d9af717a80e8eb41f4f071dfdc6376018a422985bab497f3bb55b5867c9a063f4c7a9e9e03e58328fb9ee5db8ef5ff5675d9c65c3843b6066316b232514211c5e6dcdfcf8d55c15d037b45c8284872cc4e94b9504c5dbf4076db7112d2daa0739227f214e425d3c181e26c5a77b43b275ae226949af946ca469b10384841d025d69c1194108e2a65a1591d8fe1acfb53ec8ddc9a38ff044770461d0a14de8e84248c61b55949703f2a625b119b729c2476b1f442c487c90506d19e7d2a4727671e2505fe09ba7e5626650e3c890d86dbbd78cafa4facd3050586068c9a0371ecfdfd9c51d165d8c811eb4f010882878fa6f70ecf313b129a05fa23bc583168d9563005415f554782fe2ed4eff0674d27719f04a4e15e752f109d4ac598753c20317058caf34c50a817820a97568a5d1f6c368c29a42a7f5e180ffc6d205eeec4cfda8701a52081f7b62eeda7c22a613d1d1f9d7e3254433570c2ac1318a9eabc7d6d50195d1cd861be4ba1aa26614e08d31c8b9f1aa6464151eaeaf371577d3645fc28f7dee0570d7466cf2e16b3c827624271289a63f566e5e9ab10257c9646e077e8bd0040dc60ede7e2a174d8dc164f7323cddc45a3ff7c8bebe5937ff710bc824dd00f642ef948d508e8403c4b6aee0950cc4cd83d6274b38656c290cfafd4e70a67c8eb611142bf01eb9dc7247b1c96c029848252f898a1c3ca813ab1323541fe0317b91cd2c3017bef7ceccdf6244b537468a6b2f847eb25a2890eb1ec95b7be7178c60fc5ac425035aeb103022ddc74ba80f13da7701757901e7c80482d37f5fbff08eae1e1f38b0cbc80544e4674af45e7719f31a881dab7360645b7b51bea2a180004e1cb568da220bb3f84660a7a27327da77950276be9c3d0e61f23af5b3a31a79c6b81882ae128ca86fb59ec996afe0e50705bb7a8db78ebc938f201f5e61f70427c11c6678599fb06fb9d1e436481ad0792355a988e8f2b593fc1fb0214f300f1f4f0b9c823e6ee6a85435abe118bd9515ddb1726710861fb9c1cd0635d4f7d7dacdee0390282453e4dea39ba4866e195d13466233e3fe0fd554e8aa97bb0c176cd454f9613f53709f735f8dfa5b57dbf935965035393f88795767f211d193a92ce819616b90048bbb397ea28b6f224dbafe263c4473dd11ffbfd00be6a047e43c0dfa3efe6203d715239805ad90b2617f3e231ecfe83df4dc4a830f3c013f683f0161dd6c71a5529f63392f4226cda8a74d9b0a1f39fb0fbed7ae4285e0d7c179e834107d10497c0c711ff3647edccd67af83484a9153ab9b8066eb88986fd2f9b4062599f22084cbd02c8673f1275e40dde8f70236ef27ec8999e111a3d56d119909023af48616115da6ff5c4004a99ce72f57fd942136789596e75466c8e000d5162824ba64e58b1d30b70dfd5b22ebe15c064b2bf255c92944c0d5ce3bbf41d90f1e2b2aca2ad42d5f7b751e84723821aacad75c796668b8bed06fdc65651e23d76363fbca01d20dc03261f9c7804c632b1f550e42bdab06a69aeab80970e4ae2fac568756d6b787162b3eaa434ba08b78f3c9d81865edbe450546ced1bc9d4ac97d132ea81c9ec1e08f059f7ee978de47ffa22b3ffbf7d5bc83c0be25110df5c9773c1bb6f62c5a9c380a8d6ccfaaeddd67a26f816853244833c46b1be3c975fe926610d6ac411cfdbb0fa7304b6861e76b7b8352ecd26f5e9df296618c4674d52c623301461ccf06b9846acb37e3db7db4884f345cce864feba97e0a0565ab3dbea49a1157aa277808d99adda56b94e58638ecd264241d1cdb929ecd40f75cbe4b3d0f859ed0711a572b44b06727286a2b3bf32bb8896d37c9f4e9107ae37103c3cc30de4ed673ce819c0462bcd9ba58f7ca378053570263706d69f7e6c529cfae805392c22701decec55581bf0a6fda4fbd66f91ee7d1849433569ec34241d0ce1a0eb68d67956f70058191e7d1f0c71ec634592098a218c9fcc0859312f3a78559f25ab11834db884018cf21089cf37e51e1826522c2423e2170756ac1c40b59b70e70fae9b91e8591cb0fc3861e80dbd60e9996ffc9362e8314d6bc12bfa859b05da0346f3a10a3024411d3fcca59c64e2b3f93834ba9c717393c56045e4d63e97b256e4a82c4c78d0c1806b319606f408f04b1bdc369e434fb214ef0b4abd14c8f316588271987bec9feb42a77db1ce401e6c1622b3700e94eed61b13a169094040146bbf8c0cab58d18f3c75fd6b0f89fb0bd639576366b12d04877ba234fca6e8a3c5bda57523dc85bd4277d7d8235e3ca6c8537ced9e94d89cd7737f51e6b8e0164915006fd6f6ece28058a1dd32fb5c3fd272593af96552a94750d059e05e113b9fa58c5981b3207751f9d19c1bb2eb75eda416f34e0bbdb5ef31db515dd210d13a7538fb1eb4e6b01b9e57e7bb8cd26a8d7c387e07166a81cccf01f5e7dfbf12226fc967d45003fb8810e1be69f037d4f9b59ededa20cf0fbdc46ec6c789729c76012114f474880a66ee7c30a799654841723a16c9e9a3d409fa410e53161fed7c8a2927838bba23314d420e5ac5d355605600a5657372301e4922a69246a164cea7117bc0b3ad19888ca13c671d0e4df1eb39fb9136184a891742a8862320ab1bae82bc5b4a4242f299d5824fa5c73489a661ede84a5f46a4b1d7ed070d593c185ac315ef93b9aef706080f0807d93fed54b9616416273bf3ac70ae7dfacdf9eee7a4ca63ee2c3abc690d75ef14fd4d19223aa447080cd650200004278bffbe445508de4dd0f3771dd25990d7ef8b21b3298f6ea502b0f93da11ac072683f392b75189fe036051a1b14bd311de986343e826d8977e556c8ad5e782f119eb74183a75df1f0b8cf6a7f906fe9a5ed8c46b76ae997e808002fcf01d717c4c2de0aa020f48202cba0df9b8cb5471bf0174a31232f5119b345b29212878cc4dfed190c756be179ce572092bf8d0ffe1bd37cf5cc05e21553601be0c645f79f2cc3a1b610031df823ae4c6511ba00b1d48c14cb805e9ed204dda2d41775474d24b1a264044615c8fc5002f38fadf8f0318f2be439a052c55fee1c587dee585683961c597b54d390ffed8fd6f36bb9bde08e66b7ca92d9585425a5228685a2fbb67fadaf4d48c32500043fdbf5df4e8f77d5975fbfcf51d2dbc466bbe6297be0cef9e226946ef67f340dd8fa78805300318dda3e26c217c35b3ca04fab2454617816de3fa8419ffd535bfb674d9095e1cb1f96ff9a8453e57f9fdbfff10a5a3688359ffb08d591861d35d76a492fce3bca45aa3e5f8394a35e62a2c4dcd3354251752e23500e40a9bfc275bd568a82063168896ccdd27e878f90bf037cd455deb53d5b69,
    0x55541fb790bb2a097fbbaf07f89c6e198f1e219bfe048fff2c3db9dd75cf4ec2435ba52f833c9e851b4fc53c656100173aa3c0cb30cce33fea3011a328febf6c1ab11fdf3477cb5aa7b3b6ec9c0d2901e80ca469dcbf35fa8b59ccb1f97b212812d3b8cce69194bd5de7d14d1780e108fdb8ca2a77f0f59f62025b0c74e7414f9e56ab52ad86690759a823584b0cf8d6c30e3c8b32079fa9ac1fd7c3f67dd0cd5c8994fabb5f931b8f8bf5b3f7b2cf487121ab84f8777b5a9a8fcf699a1e610a986ec886a8367d70738fab8aad3114ff1de6186fad5560f38df9e4a618a2f873a81e5e97b8f881f0f73a2ca7a4236928e94db8203a5568c04d75938202a9d3103443240bbd84cf3beacd29fe0a83887f08d24cebfa38824f37cc8b979ff332ba10ca6198f2a475036aba9abd6a634ca3f97566afef87d5e162759136476329f238f0f5b9a2eb071555afffb72cf268c1e0c04fa2503bde5e07c399a2eec035f67c2a6d1bc41485f03fce06e24bc086e95cf6c3643da8242c107b661e5504742e9506068074523d0fa35eb03c3a102cef49b7228e5ee33820a078fd919a7e1a0ca848ac8f7b91d03433a2fea30b87f4693455f2e9976590a333fbc41bdff89abd85ac8a39d134024fac2f5cf29f74e46bfae252754d118448de8aaf30ba1ba3df60981dececa307adc5455be12d7d2c725a4bea38cd537a42f4a3ee7a1356e01cd392d572ffd7a2789f7ae72a986669023d6f22a813f8e1061ac90f77516edff062a1512ae07b55bcf00a02c993505c410804b3dfa039291975fbe0e44c6fcb4868dea5371ff2196f996dbadf3cef075c6e3f788029ae5763d28866b238b8842e60da9eae924ffe3e70ae60e86c5b3d56fff38dceb01c10285ef5311eb9807a582a13711aee5a30ad6670cd56a2040584013546983b3cab297ef0f50af4f6c41343963620fa8c8fb1c14b3367d2b20abb6c59780314e34a6f5064188ae1d6328d281b95723add71bc9c7a41c6fcb477d48a9545422a63fe12f3bcd5680682ad3c23b5570c0618efca3b82010472e21d02fcb3fe96cdd707eac9cf672a40520d1bacc201d95eee5347221d4f91debadc5069662a0c02b49c300a9e458b7e27daaefeab079fd512fdd25d8db067c92ac6674933b9f54bb976024ef3c6bcdfcaceb02be9db912ca69284a1d08df4c6b6025dfa7718a2e8608cd5ba09bff3a6da266428eaee9bef9cad48733ac31ac1beb1c2462dbe6921bb07f8ec888c55abc3ab35113e6d99d67d78fe00ee8017f9ac008a339ed75318b99a7a73246da9e9c3a7368ff4149580f17694793dcdfa1c82ae5f6330c07ffa572daf45414155ceeb9e946706e4e80bd8d329c6d74b65091c9e34028997cf3e66bcd234365e305e9b3d20006b5ba72d6b2541ec0bb61ec00ca00201aad8b31e8e916295ab0175a3bb4aa6ddc0ce3dbe6bd1a56a362cb68d099b7575851716342aa117d5894e5dac0c4d0dfe6e52d1f59b294fdbbb15322020af00677589f717de2fbf8b173432bc6933cba8447d25c0c341e55b3c8933be7dc19e97634476492ac66a460be29931609f72dc8b7f799ab22d4709eb4d68eba810a09f310de7290251007e96428ed5d3e31a06cefc64e151c7446f5935ed7f17e454c28e0cd1caf80d96627288f000378409de0a78e07b55ae249f7ceb2bc67911107d032506d591a5338a0403c41af1025eae610c9804f128ac1e06c4256ac88fc2652d35acec3479ebfef472155a5db86a1bd984ffafba683be82d0b5412f19b8ad4b127860fd50ed42f8380273ae12c204be4d14f7b33955ab32158356021db0b94819dfbfce171a001d76cdad8d48c5014a26ec82de41f47d2c10bfc66f57d3b674e902977286cc8e462c7ddfc5b72fc4c4cf6c0a51c8d5f6e2db456457acbc721fd88209a5865ed3b331fadc96f1e9b30dd4bbd81240ef85fe1f9b25d0bc1ef9ef4f04603bad55e91e82831e8e9361d23f510a1625658cc69bd72303fb1c38315e000ea2a6d51b35340b943985a64813d29e42db7886fcd4fee16cb478c3d1fd14c680f01f04681edbcdd3f53167efd4dae05fb80c0521555b4d34870c874b8eb2489f779046935e0512f99a0ff5e9f623cb1b7ca005d786373f6f47c214db2ed99b2d73d920e5fa2fd14d307dac2d9e3d60e838127ef6763f46c4ebf6a83a5ef778dfecb09c090d500a67eacad01fde636ac64e46ea487309f5f14dd5ebbacaa18381dc9c8eebe3853445539f54a159b835ed6e3d5f8651bc65239335e10d452ba694dcbb5952c41274a56b70aad090f904bf71b78b70c1c9957ba41cf3d2d4a80feabb36bb4d585c3a79c3ae23a60627a8e71b7c2593140b313e2c960a7d36752d497ea3b7587ae3ec10d2d20e20f93f593f0393f5a89698ed0717c9341c2ff4bd71af91fe8cc231f118cf76887e44b3444b2b513c02b1b98b009b151930f253fceb197dfd66503eeeb1a4c58ab6ae08dd55469480056d52882373e4ce2be4f70548b0666c96f771bbbca17a38572e33cec5ca3ba174b2c6b7171eb5929bba07afe0e32933250ea2c8e083c6b47980363a4d8627433e20b0bd7e2272979052d0ca98e16f769e37bded7e1ab931e746cb60101964b20783bed465b3c72e33ffddb3643a8e7875392d6a6e1fb69b262328f973c95249310d4f73dd0b478809a2f972130425bd4cb91cd79035ab0147b9ece19c62bec90b3c6453e2a99f9615f169bc9a7428393c62f0520c838df9bcb92baa82c470e4137e2ec0cae39ec9bda220ded8cc057ad24be74a9df58edfc9cb3daf536e82bd9b24a839664e017a0ef4272503cc7b797f5b1f1965daa12d81dcd4929d9b31d7cd96a4729951ceef35ed7b2685f2c33a3e3a4608503c368d036457879b38a248e59e012638c425b2c60f3cb6eb6163d6e48d8a475373d1761658c4f2667656347dd6a3abe758199fcd122d92f538e0e7908617378c382eeeb4913ecde2ec97d1ad40f7dea055cd95f790fc6725425706fb342901a521aa85c36219d4fefb992509e3fce09b496eeeb44ad8a16af7945107dcfb1b50907af54b79b0c3832e6737a436817b4a5cf1acab33ef13dc27c7088872f9dfaef5bd89775dd4ad4cf5aa6a7baa0de0fac9ea7141436953f980eb6edf1b93359af177b3d461e2b8813c0f9ab3b571007568801e6f0b383548da239bdd4ef89362b1bf53b1ea3f9078762bd1288254cc9879bd6e75c4509e7eb23d6d013d1536bc341d3b650fbb046557aab0e4165cf7b3d28d62f36db9808cf860c5a156fb1f05723d4870534e3c193ac83693cbb2fb30d9ca8c6afea619affe338e5ba5a0fdf64a02dd50d9ea9e8a5ffed4e0735236ee63a8cbf3d7ae64eaeddd77120f21227ac2f3c32ba4fc858391b807779053ecf7b583fdc296a30e796353f113e98541518b5dd55b6eb5dd7c5ce850429b8c4c9c06981dfc277146116f84bb9344c43392faecf929b17b2976bb5dbe471624a71ee4e3e3c2cf79a26653b0cd701f1bac58a59761654ed9678925b1d5e01c9affd32be2126d71d63bbe3187c2dd26ab39cf0b41bcf898399aa81aff2bdcf8fddec2533d45b3b80b1f7236cd4c368671b60e9943ed752315fcdd0c1679c62b8c3c14c8c59bc3a9702df8a9a89063cdd93333aacbef300bb7fdf41495189c1ee735776c7393f340ebc6fdce86fd0c09768646cbd7488cc38e626b31117b9cfcd6626fb9c6af58e14583adab900471efe5d25700a8c900aa2024bd966370c75f79cb961b5a28542fea579c2fbad62ed3ca034d76dd690adb8e67eda237f84288348f20607655594bb458ea505cfced4b71ca01a4b72b1285f8cb45f591d1185e4257a35eb8bd1fcc93bfe2218118e009e632ce2e8c0c22b877779a26233bc6bb48c8f0163e962bd813aa34a3017f48d15a426457f72b4fea612fbec21a4cdcc86753a1f8c0d2c85dcfe1a442415d026f937d3f7b840d7fa5e6ecb1336ea7e89011c3482fad4697b4622b0b3fa774684472e573f032e69c304355e08f90e6197492586ecc3defaabab57406ae655e319553ebbbd77e8c6aca9b7852fb3f3f5770a7b945ac5de9ad899a23649fb2cf30d3e65479f1b494b3907d818024b93c252a497c1d33ed530d64634a4a2e5545bf2af44bdaf44f2fb5cee191136f34abe52f1ae2dcb14aa18207dc1c79f46197328d2d5474c10288a27bed4a367bc1015cfc3ccf6293fb51a52687a3ae6c119aff087ccb49a51267ea70d2dabe0a17ffe96ff8c1020b116708a10b2c6f80f66c2ac732878abe5583bb66a3e18be42235636c583f58a075b5105dbcd654168e0c4b33488d08f4fad59aa2925ae275d5dbd7a368fe4ce0cbe2dfa5bff32091be5aa30da9591b0122019b0fb94fdf5969a9a625054d4d03d6a38c6093f62935f23f8504354ed734da9136173adfbae4babcef6ab115a098d30c5f8847eb957f91a90699a295cadbda3d119a927b72ea8d3e8066e9690ae8449a34c3c0a6be6f6a9887f04aa424a9f55bbd05c761bd265ee47a8dda4d24bf8ae4bc2f1b4d8869dabbc18d218b5465f20459f578d909efce35e6a2324ee2acf95bc59714ab163c73684d188160c809323c8f76f520383cbcdbd8a8c008780bd0e20b12638ac47f35cc4928c024c9cc7471f74c05f87f8c1237f8e4ea2eed13ef1c77adad54111ff525787bb3ee17113d51fe1c8b42e066f48bac56adbd87bcbea02eae4625a940b865b9ace1a1f8a2d886086b531fecff8b40306a10f14883a9491d2b972e0cc69fa7777c16ed48671d6a87c55a7065f586519afd51913193ffab1cb254e7f50cb2c8ff1cbed69521dd479c9af8ef279a2a7655b403a105c5c8601ad547509fee4123ffcb935ae22e03a47c376d873f1c8437344a3ff01ee3a6ac3eeefb3c7e8af374250664bac236f6d2c3e326873b3a9be27d50337600f684112b0658567c12e29b8b260cfe5173f2f7f6b73b5ce183a7d939954c4fcef99eef578b16b344e6fd093f6379f91cf45ac3812a70664a8f690f7d664975eb3b415e237644241e5258a87566d94b2b923327d24fe1f766d9588df5a01f0dd6b8f3b56fff757be6e28185148861794db3fb320591d05a969c7efc78ffcc107edf236caf4870eed45a17397c35ba0c3df56d54cdc634ba5f3e4c1f40c5aafb7cc82c6d0011526e8b36f04ad3dfae71d2c26f05ca1cbdb7226e15c58466edaee5bbace2d3e58281c79b498ca39fe440166647a56598a9af3c2e2f60a807e82a0b75a8662f423ec325b2e0819f7f4b833d71ed3fa59c5235a7bc81a246ffe5ff2c1a3c3469ac7cfc79f6e18b3653ec275b8833700d2f5f9818484ddbb759f194482da5617851a426ae341cc16e83ba91ddf2e046ed9a65bfc6e1ec748db13affd866a05478b8c775995a8c596c1c57fd7ba403f04c30a1f468edbac50cc1e8898fe37dc7c66dfa7a878ec1c222fbe2deabde72c6a399bac10c7e870fa6303bbe330e47c796952f41981a7a17836455eb470f7e75fdb7117efe8f1f5d4e3a1d3eb3afdb4a28444f191a008a3712f59ca44f21fd53f2440ea900f46a69c214abff858dd491541d97b014238b792c83b3bf10520b628cf87c110192612f332d23d25fd9cab4c295bb40731e9440463e1a6cc500176bbc35fca2383402efc50383a0e0c054c548ddd9e2473352bcb40600b7b98bb3ca1049215437bf2a3b610fd7422760710eebbafec52ae7028211d2813c0a953b5f389debb70a32b8885d94dcca3c96656da980ad80acbf16b474a90630754f1af49b89cdc6557d7af50f768dbc0ff9efd10e528d45fb2bc67dcc39f358682a640c9bb74022b1cb,
    0xf7333816e5ab89586ecbccfd76b3c66beb2b6e7f72fb97d327c22f523fe0078f732e234c23fb2156d329d9f9e67b295aae69061f7de485566ef01a3108015819f3c68ab62b63ccfff4e10047ad1bb39d142335195d046364563d6db3fbb82f6ffd20179a7b9b0d080bf3cda07d712c732baef70acc5aa0f2159cd92fd244b67599fe639388205588513733647c6d0cea7a6a25f12bd46f37b1d7139dc9e21686da25e036c7825243843670557639eed9b3ad9ca68f41f50b1eebd9b29bac82a0df726de5c756b16bd0005970c4b35ef9f3e83a134ddf2658f5f410be403bfec52e9382c31acfd28ab2a764b3b9e5c785a64e935a324e0c6dce87ffd03870ebb06d66e3a3b82efe0611a8e0bf1d3024498e6d31abd2aa473c0eb3e6b07ab8445695aff4134b7cbec8e211ce81f705cc2d81cb5239497558acf4b8779c66183ef16e5b71968397148e1e9e430edc2bf689f14cb51fa30d004f34303a36aa76d7a66269370e6656f72522f927d2bb03eed1766ce1b811aced3a43fafb98911cc72f1ff5e7dc19f3ae32a05949628493d6617cea2a481ebf215c4ad2890fd9c72c2205cdf176aea62855c871efa1055fb674f87a405d94e8908c75ac5af7a7f177a72836a254def3b6e89e87f8a6d3b63937d4251149a5f509bdafeb3b730ae7f1f9b75915d3e6e5e769e49017616fc27cb7cc04e20ada97d070bf9d5137cb3536d01ac5371e9311109176b2e19288b319962c797dbfee0572c7996bb9d9fbe0048145fa12fc2b8eae52a4530028129c5374722d19aa693f4af17b68fc8f5988bef3ce044de51883d727869ad6f499a253097bd78cf0ca2076b57954fe70d8e8c26cd652198cefddc872abdf17868c145471f1b6dced214f240b1c250b4f7338afef04666b34532634638404c0822c03c8db12feaf73a6fa98ff4f62b592c91e65aa928945165d47e3df34d45bef19bdb2698955bd7e0f1966f71c4e64349573bbf57fe51e81d4c208c85b7428fcae5e9ff5d5c33b7e612ccdf19205451fce9723bc349c70356bf05d2bd067aaa12b9df6af3760d222962f54979dc09e77d1e016b74c5cb4d91e055a8757e4c43d15d2808079885a08c4da74b43774fbba75c83a1feff5cd02255cc9710773104c88b013a4ab5b5de9a3648ad4e7ba39f38e0647b69098f119e92587b4c4a248206995341bde0b110924f4b78c44bf528eba64f67672990a00d8d7b6bc0bbdf9d88368307a76db216a8aa9c85cd5eb5164cda903926e70a644f204ed64ddb6569223b17b8e4d2f6d12a58f8df64b31db3c96ac05f9f3a69d21845c975ce34e7a9c7c0c77409c8c7c6343185561de9584a4901686deea8daf06788c442ff9adceaf91d7cb1f83a8d109fb4636cedd267769f70ccc22e1482ea203966474ca9bb709a3e256f765e9a7d13bad8f44ffcbfeafe57701df098fb0f8c2c0484f8024c09bf0075c78aaf9d7fadec9e371d4faf82c1585ee62c8a462fb03bfff4143b457b50c790e45805f7939a77e3fff293238582692079018d75fbadf729a7fccb373e95244625ba531c04e52526a42cb67a643d792c1181abda6504e6d12508cd7ff738cea32d991fac72ad2c6b424138fc026fe9d6ab1ab9cba226768243c31ca2a0811c85c32f47417e6f7afdc6063e8dc78b4d4a92bf2e03aaa43180737c6c288a38462ca4e22359bc70e0b332cce88ed0e2bb4b93cc6fa234bd4779ab318cc29c9507196e487022f710094aeda4a58b9f802221cdba165e69d7ba89951926ec5e16f7ead46ff9d260c8f9b8bdf79fd45c0912ad46071c7c3d0404eb9c682c7752cb606a71e15c5b36695422395a1ffa1d1cf0ccf1860961297fe0fd035d96dfa04b386f35799099559824421f4ec0ca0d5645aef19614bdc7ac52c2f58912b70f746f8fee6a633a99d13f0218217df218aa491ffdc5dccf47f2d6d51cb4934908b4fd80230a191cfd819f7005dc0048f8ba9c4d1df8681e3aa096b3a6c6dcfa68708ae30f650c5817249373fbf9579ab82b2dd772ec2ca7a96837794b463b7bf69392cd6b4a1eb2f1c980f213a1d3ea826a6746511444232340b3e920d93bd42d97effb1d7f53f5862f67f2bc67f0bce12eef113a0994f051a4237884b47c8a493289e17bc3fb20c587fb757e8aff0ff35a90cbe6e8b5de832f88fd43fc0e899257676cd629f435beb13e087f56c96cbfd964c0ab65496ff878138b1bc93e555d69ea4fc1092552e7bd19e8302161cd90c1d45b9c1bab32349f0527b13d7452df2d29a58e15ea75146587efb1de31981163277145e81f6c54af5a844ddafa5d45e12559d5177e8cfa35629b4ebe29f4f5e58672bbe424613bfc9877d2da55dafd23dba60adb68227fd3898d4b94b807b24922476b054f8c14360fa01fbb45718609eb2d0aeb674a2087603aa39da92c6e78077551465630555a84fd459d189828a0a4ee1acc64f77cd2f4e14d8b816a6571cb5ffc6437ea4ac6aaf9926cb353f050e3f6ef8eecb2f93b957da03edb825f136ad44637522dc3346816fb25f93036e8f9fdd243fba08ab98f134d799368c3020dc2f3ff37c8215089ee91e4bf005498c719441629f31be166d6adfc46fe7f4b4b292389e49c235cae3144687c3d3df096ca41c52759952db0ffeb53a49b19472d37d4ee83fb6aa969715b8ada8b5d0915f290372f9028087f3cebacee1c1a368c4031200b89d9d5693c4aec224c4de9b5996e8d8e60eb77333a3b8c0c7a2b9723c51efe15b2b590bd0c194100db46218eced2d16b72b46c4f0bb203f81283d36c1f868bfbed57940c3dd9e5a08ce0f81353f1775375f8b15e7d321a320fcf9f810fa9255fb4ca8319c7a8aac42e2e564b9f25f5893e1f2a03b671b02cfebddef488350b2a777e7c2e13b7add07b1a4861dab8e629b2749a10398bda1212272cb3f18a79b08a06fef04f74c61671e1d352b0ea347b9060b6bcd85ad02041a9b86eb301db5026dba99bcb2b33bde1371144dec0298bfbbac09af2b4a8a987390ba69404a6d183894dff351a395c552f328d6c1681ce274a518de24f9957321482c673437aebe4805bfb3fcc0bafda10dbd0ad143544d3f14c88e14fc393b8dc90feb180445026f78800f519e23f9fff31a27ec01d48029c739add8e53c3895933061dc1698161523fb13cdbd63ebcf3adfc36d9ba82fb1a34478ab3ab6f45fcc8fc3e68bb33a10beb2b234a10ad9f26e2bad01056e4b40c30273ea2bacae77ee2aa9500c028cb3b6bd2f791ab3ca466fe9ed8715aeca34407f5d85657c7be2a11a99f6e4d69b6d1b4341fc77b00befc3f8dd1eee9039d43dcea8ee6f6c9e0332878e7ea81ddcf3dfb06ef0e74540befe1bac8cb22b5bf279791c85b9a0c7fcfea57f5a629eacd9104c54652fca2d7cef005324104a8dbfc1eb5a9a861a669886fdd51c93082825f69dae45c6381807e2d4798addac7475832407432f79180a782b663b75cb855719e945319f5a31a16fea58a5a2c9d4fd7e3d38ba446c813ce6689827cc39fe98132df85d67ee1b9d9bf64f575435ef7206dd76becb7a9b75defe8b0077664799866fd0c1d368471a8667d4991f25c129b8b398adbfeb8deb32684d8a825a34954eb7672cc2ba068ce06475d320a42c4b684b9eb1d109383d93aac56af7438dbf2ac5a784dd948a27c1ee9abad8f9896e4abd87d9e98872ad1ef9c0c5ecdff464a842e0c4b2f5517141498299ce208c12b472c3d6a303653b3cacdc797d60928566260ebc51a339387335719c7d8a8ced82129ca28704243751c0f654dc34630f186c7bff7ea8a87730f1d347a245f6d4dfd0e02fefbbc3a58d3e31c0d4141d39b7f908abc1564820354ec56744c34002eb4944a63052de23a67347bd39d919dd3ecf0a2190b644bfa69ac15ae851de7fdf8b78fc04edebba4510bafa20db9f2e3cf457058ea3fcd8a65ea0bb6c239c0fc0f6a180794065384c2e1c978c9966d760ad3b49b557cd9c7f88dfff6f741ecb070383b01f56d90053b154406091333d9bcad555ea6895677a9b092a9127611a4172c7607a37c5339eb7db63f67403d68b97c3ac1541339ec213453bfa8f265182fff0f43ed9340e8ca80bcdaad90f4c4d0e92ee68725084dd2a4d2a168c564fd58d069b12e76bf57ff792fc15982f3df80b26ccf5082c55a646a7471817b7b626281bf96d759594d9162ba8b8546aa24c36b005c2d0f65f51fbe3602e3cbb9460f67b1f4e7a6c904ca2b6953468ed8e04bc0e11bce4d95d53f6638a8b1bc27c2880e17d515111131be8d6165b296abc20fa62cc437ebf4476706b1bc920f8bc429f3b817bba9c9f1a6cc75a72ddd2356a02f9911e85a158f040fba531cfe42cd99755e89926edb7374fc399dc9f0dcab14b9c96e7a7df8ee26ba681dacf8bc3afc5b7ea2d7330b1b97947d6f9b1c61347bcef8662c27187a85a525d3b130ba110c6611840bb58f14f259fa2cabf0089123125be137da74ff90291d309c7ef01d84b2bcbc2442ec14e90336d3b0883d259dd484b489f792b29bfb9c4bfc25d8b7280cc27280bd5d46ea484b247141ad43be28d777ea96b8e6dd6acd05088c89345efd9a33d4b966a6449874516e9e14544afc8a91952f896ea307c40d9ac887eacb668bd06c45b6c1f108340f4a60bd6efe0bb40c42a334e4682579bb04fe3ead5dc5773900052bbf647e96fe1a764d9c2d13230405dbce1c08263db473cdd6d1bd89cacb2f0eb5a7c66128e77117edce9c2f4371a9b8f8493ec939f643eb2ef4b67fb4bc4ea524a9c823135c108569e84ffb072d0a75e991f7f6726c8a734552bfbdfef5abd8ad0da52f1b071cc84f98fc56b3e72b16cc7de4082d3a62d70b26a704cb6c7542a7f81d6f451c5db098987d2046eccba42edac4447a89866734c841d32d0d3c19636acfd4a597e70b939c2f9c1fa85709ca6025b6102aaab67f249fa7f71f91f4751b180354b3745ffb97b244c96fe43c2f7419713abccb1e6e03f9394e46671945e70a8bef00d977326617ec3a8d3f78d29ea0469c7ac77aebb369c1563e1b20e2b5aa427da3763eac35af8793bab72184dae463e260da4114234516a35067f1ed790e17b9231b604712db4c79c6b19d82a07583f332350a9d443a64449c5b4ace25fbcbe02df872182d918c8e5c0b2829163a33b874b6033fbb2ff2d58c93f2f22608487368c098f7281f6f8dc13d94c7db15eb34a62ada77c28628495e636c9d0a36d275770131c8f116ce59d3a01eadfd6adf270bdfaf6cd0a10b55f9f090df6e6a14e82892a64f582435a14fa25406f5c0cba407234cb0005794842711590995090930c7be757b81528c74432e3255b096232f087026bff3471644122384e387c7c2ae6a1730fab709b7a010ae62292d11e0349e65970c91d1f6b83194df81878a2e42d34b430aca5c3e3535695f25fcfe5ab10c6f5781f10f5ec31928821e77ab786a365ef3ab9d16c8f9257e22472ddfe9eda6b9d1edc2fd2cb8edb50eab6c607bd45a14d07debc210f562dba26286c1aaf0630e50272308829abb8b082f3d6353297939bfd4c7119a3603a8ac4f7b863b86d9e834671a890fd247ffd823e17b497fd28fe022b4290fd372d636658a8384c8b27ceb0b4517ef534b16ae7541d97cef49a6799b31d88570ac3718fbbe0abeeb91b198c93fa67b3a4ce57348be520a7cc711829c819a052431c4c98d3863738ef7bc59f28ee24b874adbe78dbac0967dad0cc43ca775c048b37e996f4e855ba1ca4945a37dd1a40fbe7cd779b035bf80fcfc24260abf632655152e4ba69f84e52596114337f770ba98d780c6007e54b198631840a194,
    0x9528dbad0416a14151f27c327f4fa7df9029c78aec9e1c47ae50f07d6a946ad790d30007ffdc729d5bf50a58edd9a6be35e6bc0dec6a44acccf82cb265be320405d35f596807297a27716d681b99146278745f3856e4838b2661b1e735b349cf87435f72c3230f570de12d745b7a25c2272ebd437f83a16a301156892e8df6099383ad6e45d862e4adc382030388e976fe64fd9cfe2ebd16aa4b5e553cdde3e321f9f3530a994a3ac3a7384dbbbab3442d5187cfc54ebc61bcf4901282ee8d2c8bce00179b87946d3e593b5d2b23835437c9038041b65f5f9cf05c5f30ea37bbf213cec3bb9f27b60a448c1fa0c3ffb859d28d3414ed0c0c6eb462621d13fb0968037abb221a8bf569206f6df7ed6be40679196ecc489100c233306e2e9fe9e6562a20a663591a8c28e8dc46ae88ad4007d3fd59137166651adbeadaa875be4d30c4f110e21c296442c582dbf09670588f901e73ab3fc51c957af5a6fa99a45f274015865465a97ecb8fd98413f45fb42d3805adc25db5fa38b599dda5cdeff2c3c7f7997ca2e54824a9496cb9a09e7c2e9feb4d70110e29e3bb847ec9511226e212e26a12b1b6bacb4eba30f80beb00bac89bacf3615dbf2eaed2ee8f8650f12edd483949a374e32fa918be094638da24f26854e3808455d9e938073d3c3ef419a3e2f503e48287e4df2e854f10e8e19fc98ca6e8a25d5d6f56f83e78366bb79ddc9961b33df796544f9df352cd781c084f67be78c3ea71884c54be241ac67c629ee0fa33afbf6e011546efc93b55b4d55978034e0465eef749f35c79972aa8dc073f1b72fc4c3b82823a5381b7ff9d8d857ca1c679ec0b40164ceb804c51f5dfc3af5de87fa4ef95327a052793b543704dbbff12df90737a6fb411b7c456d453ffb8471814108916c72587778a9e7053c915de50e7dcb98ad8e7c0482911989f8b53af13ba903fc4fb7622a3dd1c81fc7d0c8b3becc087a58bb8d1a2a7c70a4d90301625b02345c3ab0429b44199240e3febee71192f4952ee7ef4ad23c6cb4719152f22d3f003e3d85778d9af295f2c116ac89063ba9ab0b3ae1236cac837428f207681c30b57c46a35cd59bbb2d04c8965b59bc6609ac5de6bd4a0306000d35ae9dc2d4d3b1fa249a5f6c86bdd8398acd7dc66537cc1bfe63956650d0239f1bc8f1ad68d2e7881329b13094c64e6df94ae9a1b73e19bb8ca3ec340c5314a61d11f17d18e55d111766bdfd85932c4dd9b18d33dc1da899ccb7f3b3c925126eb0d37a8df0e36ab84bc9af037f2f87f5f6ea5be1554b465d9a10d29fdadf73864953a6551e9b391bfc0e6a3231ab138b14067d98312bf5d4ae854d82ca70910d0f20bea88f6a5d31c710b39108168a9e0cefd47cc99b7a92e35c9a84ffb882ff65c3943bbc46246bf26c9e5a178a1fcc29d258e811d7b92160702f86ced3eec08a840d00cb08fcf629d6c46ba53d36e6e5d8298e5fd7534fde034ae09372f2ce5617fea7dbb4e6ee4c45d39c9b87eb0873d61057855df75e12e2b7064e521ec72f297f5df1b4821fcb449afb9a23bb5c510ee0bc98a94048731f83020e130e58d1d9a7813a24ee29b60fd90776a654a962541d242c42bfe72aa059dd09d6b33a14c348200822452c334433542d1cab1434944855b980f28d7b4dbd06c555e02fe40c5679d304f0993f7c435701dd98bc4ed9fb72e6dec8fc339d5aea60e2d0ff425e782ec128439b161f5e18ece5e4f7ac8bc1b66678856a44ecd459987a6b18723baecc3251d3a302688fb54d9e9d5a9911757947bb9220193341f6e29afcad9b0a6d56b37c9dc6d45013a61456a297bdf681ae2123fa06a2f7bc813bf01dd11d328ce22c6c6c15db988935b8b021cbbd79d7be102bb77e27e5bb479e21b11fb51f833173e113057bc96a9cbf8ae9be20bbf954137b6d18d6be598656dc4b6c44bf8eab87fbdbd5f97c43ec3bceeb529c6b02abb337caf048b89a84e42f3d7f40595e0bfe89fce728c097706042057a148cd2788ced0521bd0e480307456f303b19adbe21c586d2884367bcdbdb4331ee10fa26d1b1b2f3f80cba0c55b7ca85994c4d5b3ad773bbf567562bf99719f0fb866373c24e4f84ef64a5538a7e855d7980251fad970628cedfe99ce592ef98ae06c8113d2792fe53c1d5d76c3ffb80728d16878964bbe7e073a7e84d81ec299875427c880dcb7f1d68a57966ba678712a801cd47cb383d3cf5584f0d5c5c950427b0339454339f220ea7bb08ca8c566dad5cd29ab7dfe1e1859f3c546f44a3da8d3db7f0843f7fbb6063dcc8865129764ff15bbadb6736c7b3af32ef548c07d88925453e7a1a4de00888deaa646c05be3032a5a8c706c503abc7849d04e0dce1f7559b3dfb0a95bac3d41bb37ed281751ea1367c8e6b996db9aa2aea3dbd3d55108f02d408998026dda1bfe6ce0f213df573038c8ce03e14816a564a79256f4388897edcd0b9852b617f617c9e49469cca6c6abbe65d10abfcca42259988b02eb30a4755dfddd7f29185d16b09d618aaf667931ceef8bc2aff8c06440bf7328c3918afd0daec7ac4d588b5fe339c6dddf2f8b77554119e44ecc305c6bde3925b3570a33503d8c261a3f13d171deb77a5b7c098082580e392a90b246ac2f53c8c0482c67e1a9869deba8ae95081f51d309f944d31b97e4f247bb1c259a86e7967155f0fecc294af6a10d9dff68db95ea88b3ad05858bd518af1942443562b7704c4979724fe192fa6ec761bd0bd409ca01b28995bc81f59a2b090c56ca5f622df2fa73645e3e996bfdf8c2fd2cf9210e2d5ba98f8286f24e341b4410d118a0f7c21d48b50ab836e9a476f3511b43c45d9aaea08971b71c7a47cf4c8a708bd21bf9938dec4011c1afecd8a1b4f3a401b311c1e1e4d989e813bd292ad6767d8628909be9cca4e758c692ba63fc343e58b68aa5849e283316ab84b33d64c96a228e04f47a763c3bb8dc9eea5eeeb66dbc345a1b98e55f2b2b544f43a5a91c19a15f37e2b8e9217674b2093492345b8d26282c135fb4b837803403b54fb2ed1a8f8b68a576277b704d90cc01f2ea7edce94b0c043a13b9e68a9a0ed2f9340f1b7e5e1138ec6ee65168d4880492d7cdbf1f59a179ffb72415601f4a4e9ce33d256f975f706b52840ae4c68508edf39c25523edb2e5ed8e9f5a8318f270085932d9f4bd208c9c86c798d6de6b69674c65313102878fdd5fca08738419b71214377982d3f2412077b2cd403009a970d216cffa9b1d556da69e2b5b4baada04ea765f8a5370fe5219972b5fe08392bd8c33b53b0f97fb49b8cb301e740851254519aa25ccb55233641fc928e44e11912d796fa35861aeee1e7b3032683369a42d460aefb8313f1ae17fc47cdb3e07db2ed13497ce3532d84fb0ea5d9743e4dc25495f8a2d36726b26da92bfc04dd9364a715182f85cc66d41481f81c1e376b6c24ef857fd4f03e1e33bb637e71c70c4ce6d1501c30b11d1711c961d4749e66cd9c33d4238ca7799d27143a5163c34e81370043c30ad2c6d9ed3e2cd1aff10bb0baa254c7febbf6c68ac2f9e4990386db89322f4a4ef13ec0bf36799d20e2d81fa45623a2b98d1be2cfa99bbc404fe35752c024c50e9049af404bfceb3f13d4862a7fce2adffb21b7f132398ff3105013fea019ae845ad6c60ffa328f7f853fa92ad5b101aed8f84c514c9df1957be573c707f6ab6febebca45d9ce78170e70d9dbc0f32dd6a07a9d23f888feb69c5120c2e2c92b71b10e1bb639877f2118d64b6f319fb1d627405fd4646bcd5b6398f049d5286bf59df59c1a642a07aec6b54f89801717f1d67debd16b49ceda5827f7810c36f10804c45a40e59c57dd6eae59bac5a85b08106055837d9b900de35d92e1f287741e2d996dffbea079113e35385b2ffb53a0f8eb3df09ed7471b0b20dfcafacfa075e20a42743492d12d7886c0b8de0da475a571ecbe5000a006849976da3758de22ab806043faee06691730390369049e1c4361ca6b7e2a370f228967df150103a6de0b5389030bb52fba594a9d69e942158cfa369d917ad458595a64a843e56b008dd5fbb3d0632770914b14919300a065d8916aee35389c3bf455df0b75edc3181d4fbc4048ff63525873ad7a8233ead31827a7ff442930e1378c4fd6433cdc0b3f65efe0738d88385ab5c31595df5b1040c17f92767c4f5f623ed0e21e8759950be67eedf44e31e50b0138e5289d07aa82e07c2729a14985da6e9fc8c076d418fbc3d76a0c493fc962291ae452f49df1ad3d5e1789120f6bbc9661cb6b9fef79589502df77c03b4e62c1cbca8db63ac8cd70008d7167bcbb3e743f0cf8acfc110379a8d78af403da1afb0949dd3bbaf92f50ade50bd004eec5b075d0377ff283f016864db5d80298e3962fd91e091db253e089b9c64385552f61673ce7b63f0093a92499ae393f8e4aa42158010aaed5157ca30d4cb47f12a7f5c886a34e047840ed4fe58c4258c25451437fa19e502c2057f813bf7f391f3ebd37bd89f2df2574f53db2bde6f0d171bb5265a85c78e9cfd55290654c90ea4680480f102bbffb59e7d70e5be1e29a14d77dde653882418d0c689c8d18ceb325a8582db8e2e9dcb17ad8a57dea5dd72343c251c3ecaf5ff9fe5ff918890b126be6249e063c46fde95e011a8c55f9b0b9afc1201770271b0a73134ffac0105ebcc8103bbb581aacc7a2cba99d82b7f06dd701c8deb5d1d3e2bd896f737c7bb36d5e67e1b7547b862e0dfdee305a08231d581b4a786b7ea90a375cc9ce65bbe8bc5d89826f02da4a96bc5ac2a2a4834d304a3c9bb3417fc492e242f4a30d9832b49e6c9961cf93e90b5853ffa99d3ffabb2892dc665f50e7ef879fadd283e6c15b76b730484c1ef7aee46347af9c57074d5a7bc75d860761df9b42a1c1a0b66bac74140bbbe52d2285ec8c34da728cca058f690524f21a04d7e1639b175567a94b4ea0fcb80fe41d8252b437bbfa474ee25da9d520b42b3c7d0098c08225a917f3aaa9ce1ccf8498a62d250d8aaa71ec120e8963cf15b98d1b0c845fcd967e4fb48f0c8ca37586d0d998a60973bec513c817b1c6f52b9daf738e85bbea887e92295f00afe82366b0a1eb913182c1f9a08c5c13bf0b4c38f252a18d33a75a4dcfd5da6d4fe407e5b36c2bfbc95d3903d3bf2a604df30862cb3ca6cdab8b5d7610ce20bb80dc7c1890d6b21325ce74ab9173778b04f43cde7cdf03565d6289cfc0f8c811f96a511596429632d3dc3e2fe1069e22bc4dadd2d96c2872dd3149c62f542f71e1ff1dacbf1cb38d4d8ef82ef06b7edf76b11b038df740e9ac2b43765fa3b92791c3517a6a76bccb99e112a250779f2bded1267279961676a34618922657b7006dd312c7cfecff8fa0516b14bab6b2275bffede7ca640608beb46ca3ed3bebcabdabc7bdfbd6fe8f8f91c971d6288ba7b8a26fb4a54a219ad57cc16bcfd954558de5a93b929d25ecf824eb975d3fe25c8f0655bf3a59200afd3a6c26a0cb711e168e48c4fadf32a0b59bbf4b5e4b53813bc3bb003193a7adde6d0adf341bd4b7cb34596a45445db66ffd22ed5d97142c2593fa618b6b350127170dafdf117fc02fb3d71e0d888d2c8d2e89bbd3cfacf425d0e4a304992e759d2b52cd1253d9dcd0b7d410ffe27f00b4c7c69d28ce7a3139d22aca29bf07228e624b5c2470f0446971936ed9de63072765097c4193c31587ce1738719e2ce7a839484d60345e2be758b1b843663eaad2ce83f96b763c719065b5926c9b5f69c64cab960a2b8c03f292b9482eb6a89434247f3616cf1010a61134853758a243ba83badbdf48a0b8dce4551b9f61e0b,
    0xac848fff84cd171ee97ced66b235f5253c2b8dd68c1347ee6fb24c531dd02521a9996970f1022fb96b038b376753d4138db896749744754ff6c5dee4566dda3868fd68062d6697032e63e650ef386b7fd4c94471aeb372816107154118839cd9d98d5ffec36dcbf7ee741f881044db8e6585dce89583f448b0ff3dd6aeb2c9e2432876a6ca8bc1397badb8fb0aa001d57d0c40a77079e20902304f7999e69d83593a133a34e753598c23d2348ec3aeef1fa9073c40ef70e9563246b05f1f0e36c0e50160b1915dfa9ce8bf8b147d90336df53667fdbd170de572042b14ac53c8fbc2adbe14771c0749943b915d93224e203a6aa583e1c0eb2033537c3516e6d3d0374c95c9f643280982e0bb7864435b6c7eb99089e9c3e5c1231492defded107750f449622fe7fac3be530d622204b19c8a52a89a92832249ade79e0bfb0d9884ea6aae7312dda92c35c55e2e398132f2333016f05767b09679ba591bf4ae8a30a6dd63a3b248ecb6c7534b86d5f9da67e721aca9e96e6c369f1f8f2e63aa4a6d580bb4f91308d23b13733fd9d245a2c1438a4696f0617955c27e130ecb3dfa07bae11ccd1e24ef422ac81a0d65540039c5773ce4c0a3c7e9758b50af5bf38ec3973a634df66934420c6e50eb88a0b5c16e8b6af527dd8ce011d55679494206226ca0a0703d01f6a5f3536377fb6b2b207efd5c950d16e8e4a4a4651af48919aeaa20c31d7a7e4dc65383dcd99e640f70735924bbd6d4ce10fd4e21466467a8796647dc565f2eb6d8d2ac6592fd08cfba6ac0510621dc65109683a34616f10b34cc508bd6776946a16487fdc8d0a231a594127ca96fedf6944c228bbd8d05ffaa54822e6cb5bfce91e470e0765b94a7a5b598d7bec63a2c5514c8ff1202b1c3682271b224ecf81bf3439c01882ba938e3624378700c760efc01128ea94fd852b5d0af68c14dbba53fe094c3893b3bad84d96d7c4ce06b9ace47fd0c06fc745c4201a5919bf8c74ab11881445fadff178f38b9edb2f702a5c84bc42e08c3cec46747da900c83792c0e3ea79a18c726339cf40eb8bf3845df602ba59ffab0a8c6179f4397a17210050b2d09cec087105c930d3f956fa287e6d7150fe1b20bf015418c187ff4c44e5f558c7f79e36bddc4e749d7b609edf2131c36178ee667f93b9ff3b1eb009d7c8ab8d8c45fee362512a6ffab6f87f6732d865061a0697a01d2d094a861768e60131872072ce2485cee97532262e135b703c392596620117982274298400208a378842d92df2859d4932df11404f725de6931ae5c0169f526e8f37b194bb287a2f63b4b4f97ba3fec4e5b21a68794c2d8e0aefb23d05d314e6b6a4cdae6690e435b957ba97addd62549d0c3ffd0a85984c34212a7b1566d6a4442092d93414b63e4aadcbcabb35433a19d8202b7677499a6204c5d844485cd70f2f4d6eb93185e1187831aa864076c90074929691d1be2f542e9432589777fff6847afec7830c4dd5adeead726fe3c870a2203dbe9814211e46113ef6dc83d58ee4a294b88221e846af4d9ad60c2077dbad2c0fe1aeb8a0147988989366368e6e6f3d7f0b4a78cb019222ffb78304c5bcf2a803381619909e430a9dd75f5ea788798fede59135da323143b9040eef1ea9a95949dde0df4ba0cc6807d931933759a248475afed832dfd5dbb36644a0b7f8a96dfd90aad424c0b12300e7910003823dbab4f13d68d119b4437123608c730d04922766cbb0dda1fc99ea833ee0ee48604b9644ff6674b82bba215eb9a3b2af25c3fae1ee38370165d444c894439bac722cb6da835d5ddd5136cf3b615fe8dfc2508316cd0ac77cd46aae9b779e180d571f9d35e97b4c14964422a1c1f023cc6adffc48cd10a88790c1f2852eb33609ac41d5547613fd0d8ce2256c9b3f3f9555ce707a58ee584f344512139a0872be5b620d7eb979422f3b64b28edc998b3f0e1d20bbc97ee52929d131c0cdbcf92354f7b808faecca8aad5c8901bfce35d394b23a8b3882163802f1c3085837a04f36e4aacc78dfc84f1ae8ca929feebf26ed26a33b41b1020e3e9515dee2c941f20acd47e6a341886942a164a4c2ec9828b92d315354cb066d60e475a82edda5d9cbf84b182a9a2e09bfb37b3d82b9f481edc0bbfa614d3813312f0a15601475bea471e86ee5a265d914d4178ace7f1e205fc34ab7febad8591fbc3a558a1011106aafcad559e41ca82f42a4f57dc8f8dd6e0f757e83fbf2a5a38a615a1acebff2c66f91bd764d7c095170a6ea094183d151b699f88d13af2e2e5d85df4d5a6d5146d802f5fc9b3d9965bb1834c25a5bf3f3a9f9ee126efc8852d3a65fad2adc80da151e981ba8561c793cbe1a9054c49a08a09e458262434a36a45838a149e5f5782c95bc7f6eb8e49bf3965628aba4275423ee4a8b6a051c109b5138a95decf1b3f714a2f648a46f9e002219162f5be46b9eb462efe86e1825a3e0e4aa14858ddc2499331163db82f2ccf3584f90c6c4c1dd7884c70af3dcc1e9cd1cc36f8f8119326cb93b4c263ed53c6a9930b1321c3f21fc6a5b0488705c318cf4b2c4bb1800b870d219e7cf177580ad724d2178727238821caa314620a856bb7ac0a64c82f30c46785fc5607fca50a009b9adbe3497ead60da43e1f22ad641e4d717679b00f18ec8c202ebaa2c9bea48ed9ed6e9c8fd86e51317abb7b7b3820eaf926b0c2f5c44aec459a51b067f8fd7f561175cd421823653d0af23bcfee24c1b04a993a6ae731f6be1be6da76836dc48ff40ae702c98f076510950eb2ab77615cd5d7f128448a4ef4edee3fded35d2f02a923a494e932f964016b119a57ccf79e3b25c22fd2557cc873682e581da6168ed37d8e9548957815cc226ae928907b40662e43636ea7ee7e7368e4d29ef033ee11ecb364a8b246a961696ac77bd8c89a8def83cf546f5bf98d932f8df3a833f8af5c6ba60b2d996d714c06d9a7b9350c061fb9e4629cb7745866df4ff2daab61a1804c52349919d9a6164304674cbc2b5ee4730a5a09e17b1dcc27040e5a5d6ea45e974e369927be8bb6d2f64ec40b13c9642ddb84cb891981cf085be89bb92e4833527d3c46dad55e89c8f38a34defb07b30679bb0339cca264320d4e6e65f95f2303478e56f9496db9b3ba21e11c6056a378d1152c099bf4c8ee6ace92cfca1b3126273246db83312684babded2968378d170add81a7ccd4b1a31ff69b8557ffd25e9824807224894838c958cb807cec181e34c9c88242a87bf28685f720ddfdb2796a4dcdfc2b4245e85fe5f7e76f72553942f90c89750bd5969c7b1e6ecf678982a4a3b513947267f0ce8649180a8bc887184acf9ff4994dca16daf092f92284e7c35ebfd0687fc82c8fb94a239fac3e0cd375f2e9573258976fe34dac081b27032a05b533c66385381e10142c69da9e1ae52a06d8469254245057b1f527d079290b3716f7521f5fc2035ff270494e96cd0ec97e53fa814335919747bbcc22de5bf40dcb203f5d243f98199a7b1479f25e9e3e26e8c3084d56c9eaf008facb7912e3c0902d4ee29bdc44728c60fdf05f8cc3450f02d6cd7cb2cc08444bdc8bb51d36be2653e63b50138946b850f45c93e37b02a4d76cb661147298c079c78aac1ca7dd78ccd66be578b0f0cb1b8092638eab9666c9a80d36a5a5574694b73ec91efb5050175cb85f075604f7ad6a5c3c689069a7b8787981efd49bf2bddabb1863a7673788122b78460de8a09b1e30480b50cba5affadac19dc63f9c603dfef8adcf7be8bb4dc160925e4ce036c13dad9c927ebb9e950bd80d4fe91a906e22ba51946864d00427afbae0830337a484c30f2ffb5b654601a499e1ef90c91acf14413e51f1bc0b5c96716c50a1af7f6ac0d09be33be0d337357595e42eca2564fb04fc66c8f821144da6694e1d71bf6e672c99247bccb6cb1c79c3858568f32c820293abd50793afc9373caf7ceb81a89d10eff87e93ab24989fa00bce0f3c290c67b0c4a1c50d3136ff2bb69ff2324e021eda2a1feebdcc7bd5e1f0ec494234767d92e5cd210f3d80e5ccf96b35baf36abaadec2572d1c93bec796e8c91c2ac9bf6ad9b435ba660f494db1cc7dd63211ee1aec717cddc0905e3d7141f94a86d407379428b82ea8d1112803346dc5466a62db75846d8a1ca0c6df669aa6c5b89f92dbd5bf83caadbf8c0d2d366f2cfd1ec46768633a4bbe71109dc781695397bc6e2f7ca60cd1d52ea30ee63b2b7228fcb1d7c7ba07b57c9702c5c4b2d4da8ebc2bf6707968dbf78950672b4b9aa0312d65d39b2da6579deb43c003c31013298e021801545b90bc0c6017869e0f298e5c0a9ea163d720744e91ef7b9c153733a37a8eb6d918815a03962c551eda807504f657ff4976396883632384ef842864eee55b152b830c9a8489f0da21cf7a8d624b9661bd1b8db993fa71456395db5c515fd05fdb0f7e3e56613869f365d87ec8ce5d41160a9a12c50d938107786141835bcd4092403345458dbebbc4097e4ef449fdde2733e2577ca3212badef2a5bc0684e15a1411a12fbb4ae0c9cd6fac617397d0e8853e810a85e14a5e858b6de5a72103333d843dcb966b386ad3260713858e3cc971dd1b60b28b2da417e3fa888f66f37019864a3118f8318c4105df664508218edb33547f54f8dc28fa45472c8ac7fd250e14a1d0609b34b0a4676a24db3bc1ba0664d625131895a2d66560cddac30d0ba0bfe276593a068350a9ead101ab71cdcf503e9329e708a80ea5f7418f46dcd1ab3abae9d6a099903a05b50f2936e2529fb125babdf758e711083bda262066dd646292e228ff1db3ce174cc73edd26b9e10dcfb5c92b94ba08786131f967a0d8ce141ab8130da6e68819a0ddcffa7f709b97137aaf6cf3427c7fa345414e405d5ccb295c1c7c70361293181646f6471d7446e95dab502a855a5e092e9bca9e6848fc7090f47bb42b9886387c2ecbbdd3ee0c5320581ec399dc2019d7e32c418d79866c7a4fe257e724ee004582f540304e595099c8af4c7ce621738e5369f327dff5ee0131584ca48f644e93b585ca86db1dfb6ce8885b73085634ec9fa610eea7b7115fcd3526b3106ffbc7de2195cccd70f85caf001891f0644eb8bd72687ea059e7b6789f7d935ee79fff45ccbfb584e7d055739e4537a60bb9dafd38b9c0f0664731d218614a2977587670ee78966addf5d8f48c4d3057a07907a223a150892013c2fbee0001afae19fb99b78593f4abe0d0be508c54b00c7e6cc2014938cd66b0caaf3685bd1342ac4bbfb888b5fadcd8da958a656d52f3f58d3f4b3e08747ef5bf640fa784cfcafc0d48d9867206027dc0e925695f384576d6db372eef0b3ed6472f6cfe8a67cfc25d6523f11f25ea014a7c35dc7c78841ee2c196789e7cce3776ea4056d0d486856c70dbe82e7588a142773ae2952689687fbc9337301a3fec0b07d8c8070a49f3f318c9139b3071ecc7a16355a1d14223e9e16960ece8a83c5a6aba887f5075379ecc0876cfa968f4f2e52c7522aba7ffb7092a5a3c5a5084aad16dd943c2107ce3932a3ec61f945dfcef1bf9bbf0c1089296f972496458dce2f0d9290ef8b40657b3561c66f6f4c703ba26289887c0c9180678a549dc7cfa8f62705b00b9c9e4976342e577b22e2d5bb0a7028a985a6cfab8ac2261e275a17b9755df103e8b134c71dab33999c62d55d3764f1dd16f2c0ae3bb84435ba069fae29ec6c86a645fffa9b8c6db724fcae34832bec7e9729e37fc013fed4a193ea1701df6d471b5c4d1a828fa10748ecbb7967be95f5abbed734d799559798753855037932a5d5bc4df63671be4c7fc,
    0x23c065e65eef6d3eadaa4536deb3d470aa245d388f63b27e933de0d65781ebf1ebdee359c3c41a946b0c834a309e5511ade48109279a24f0909e3dce0a7fe14e0408e8402a6f554bf35a72d589a20fe1b71c2503b3c3ec9b93049c6be445831da7968a7b1b6dad9b24711bfb2f9f0c58a45a771c631314789355bbf024f58b835d805a2f91ea0b2d1fe7c0bf5667b0a06cecb91ce47e20e3756953e127cef5866e71f6c1113a372290295dbbb88fe7b3eedabcd102ac5aff7d3aa65a02eb284e69e308e66e34a94deffd856c5dfa0b4f4e3ebaef4734c554be21ecf8e3c7871c3eebcc07e0742e1c36e1c57feb644370050f84a8a0b8afc66081a66c639e514dbef74dd45481fdfd1091fc317f0c5c20df21864cee49b63ec4d9caec7f6f80ffd903c893dfb96a4db06a1c372a1ab5b720e6e78e5d54f818120adefb7919936aad45773d7514e277c18e129dbe7f5d6720c0a129cb094ce41679b3e54b8c46f93d4f96fc91c7e63cbf4c8eb7199367b17ddd74ef448fff72580dfdeea0c992156ce4664f92845cdcf59cb38565c42bc75440c31740d189034b7f4774cd4aa80b63069a78987b9bc1b2208ccb62b200daf1519d44f5bf617c3d146f57c64ea6694c8292d1640a01d2eb9d2f256a315f3d65d726b6dcaebe3e3ba783440f8a31f62d2b8fd2855717fa136facedf8de1cafb3c0ad295bd9298f99b00a63c1601c71d534c04844d939c9595764ec39d4d85b8584be7bdf65dabee89fc76897bf2f94ff638c25e5e1ebbba0afc55e2b6859c53a47bc0e955c9754015d625bbb796cdeca858e6995a0db9ac616a4ee5673b93d3fa3f3c614081854ff9c539c577e4a1a020c3e9cd93d0de3c5983ef9b22400aa71a4784f33056d673e143464fbcbc8c8d79041821f1ee4547eda77b68dbe4d925df1a443165c7bb833c227289f9b9e1d2c187fb5f3a8a7a992bcb00e2fc56b1f76840e5ab05c10950ed7aa34b0c6e1a7a814a2b3c6edce29694d7edeb6924532864f52419b3553eea6dd7cb462e0d90e1157296e48e2c72dae6e969cf846a4ecd094d80b01090849c0366022a14843b7aa88eb1112a96d9697fa73235edd5fa25384573544b058f6ab5bdf1101d57cc56d48eb6fc8ee260b762c735b654ecf0d4955d2a647ccc5b92667a9151b563ea42e3f34c85dee4c0ce9062dbd214c0f60e89f2c14d875d31205ba1d7d247ace7cca7570d8f0eade9daa2c87a97390a2d130bffe01406119b7306b7f7e9a1b5f130a4e924199684e84a59ce119d1ba8d2ff4b08272b857b9439c3d0acbad375df7f944171f5287e7c35b9fe1029369c3574bd17a449a2cf8b1cbf6df5bcc6b323e019466cb741cc8debc12c2c4bbb2ce2ea972ac7b71b3846040a0adc5d2bcb02aac56167bd9caaeb630691438138a065f1fbe248476eb79aa52ecbd4ed9ce1f5a291e9ab695f99f97915be81af51cc6b95aeade58b73d658ad70d2c6cdd514fc9c519ad4e678e1c93d12fe62fceeb4e21b0ceee15cdc0421ebeb3e7ffa143924e4e57beedbf28ea47e429bbf097fc5dd1e6512d621384c5c282e316e3628b21cd44c2421fe8a6dca43408f9205572914ce676dec845ff66ace68010cc3d0dbbd25856f4c1566ddc5543692502325428b0186e6bfb084efa41e798a745f69baf0bde9f900b02633341652f01e0a360c140a23f100107ed5c472c92f68439a5578423fe1716973b13fb2bc2659e2ddc3e62f25ea1189d24e6e397e7e554c5f8576902974c97049feee496a06d201d244ccd8a980dcc83e46e0137006d767015040ac0c9665c50f510078db60cf79d162e3adfe310bfa12b6b838cbb6d3daa3f8b8fdb7e5d13729f36e7786bafd8bbedeb90a4701c007cf40334f897e725ee699825f3bc4457f5c4cea86bdae0a6b2c45bac1c4f73034b50a8bf054de0eb78768c26ed4de657fee7f8f9ebe7f2b57ad0207a9dcb0dc454211a9406c2de914e5046b1ca0c2b68f032d1d74f338f9dde2ff8443dcb2e61ac2f2b6cfcf5407a04160035404d0738e66f37cf8cb4bd9a0cd9bb87483fcbfc500c0b709f947996f6b4eb5eb2e10a1a6f63a123cf11224f1cdb82db22b22fb568edba9fab91751f00867ba894725eb5d8e549541486513ea7b34c2624af207361d1a3166f560fbae923cbbee8f99b6538202722bdf4250c262169a572e6d3bb1856ec722e17da30d6822da455b6d0b7b00a39bd9de46df742e81ec0d982d95f8ee90f678e920e0d71b7512601c24039529512bf7304c3b9cba0834a7902d53ed20634c68ab049aafa6bce960ca465105625e34f8108f1210581e67c7abd2d5b6ca7956f2414f744bc2396866b6c890aa3b09e8d9a8be4f679491f27b4733913d783affa0da39abb82df9b051529eb1b7ef9c539ff7370f10652a6966f2a14cfb3d6767ff77973208650de08e8e64c7a8adf4f2554fb192f039fbdf21e603a5f4fbeb1a582a8d837c49ca5bde6b0993f32ae4684c8d64490a06d17518ecd825d2f5ce07012dcda8b07e34aafe6d5211fd99ce2fd7af909729a231ec1766c00e838fbcc0d0c8ed90e05dff702a979130d47ed4f99d177172ac9a6788974324051e94f8ba820d7b503283d6b8f5c1a972cc43e6fb4218ae60b0538356e3ec80b312e0bf871be2e5457aa97c14157b3653c0cee6fc59c64f2edc89e3c67df89519f581116646809223ec00c90334f35350223426ce8d122f59b455ec78e9b3a86cc9b49eaf8b41a5cb2eb2f6a535b64039fc7da2486ba1477872673128d34c451d5dc0b2812b74c8f500c22da88e2c63d0a048b2e48580277c2195a8a5c290a0b39341b757f964c8cb7c7a26cdd08e4429475334c42a2d1b81b91cceefbece44eb9526f6ce114cf9e4304c252c8e9a21a78a94293625bdc834ebce8e7370780014e720f5d804102a343ad6f60a458fdf0de246428b4bf0521af29236e7e5bb986f3f0706be726b0f66bad24a96110adc7c19b09d6d1522728720e99c32b9b689295074f9ae1fe5f6c8c647f3ae2dbe9809cafe4e3f265bae73b66e831075b9b9a9bfbcd11f40edecb714dd5bbee7d9adcb9ba977cb252f833fa8586da0f0b03f4f58c7bf6d2bd31cbff5d525afe55ecbce4b3467d6fa157b0a0fbef80cd689296d514d067527b9c210c1bfe718e460d543fff3e26d12cf110e10b6f4ef465e646ff858b78b9e00efee88727a164895d5142089d37a246099c4d34518da85338b58cd300cd5ad32daa296771a17a6b16cf772d14bd54a617e804f4fde8b9ee9248ccb9d1712b694abc1be950370c648a48fe7339ede9e7a918df8169314fc6b47c053dd2d06a751c4204f868f9ad8ece9436095395cebe01e6a31cd181eb061d6c5dc90772ea57d91e9ace7735849db175b0c75b07e155a8ea61b8c9af26eaad55977a01d99677023c3b265ae4ae9a1c7147686c85616ccb9779671fd4f3bc6312a1a653faef1a36e6f46b7351bc857b406df84cd0fdf82991c0704c36b06a73a4ed8dc86cbaf74f0a267ae5002bc19ca4a24d640b475d432425bb263ce94133eacba9a29b7dc371e28cd5ca295010c2b2dbd079cbb5bbbf7b5ac18925214fba852c16f7be49deca02a4529768190e53992f1568218b26f0927eb99e81a571a7a8069096e473cee0ca2172990735fd07aab084ac42b8d51c81f500d17e3374661995f29c08a84e1a2fd8ad7a7c1637be24622cc0bf75017744bc9f6d2016114e6b88b1dda9764913a2e4633afbbdb752ff449bbeaeddfd5a4943158e2635d4be4dc833e3fe8985a50e621ecc17193e648e0070469bf149a861ef3c733d7c16d55d20fdba3c192ac35f8653f04461b0303493ddbed22ad3f28b6f38c5b1113345c0e799b5e0d327c999d45f2dd5e72c42deac0553c410a3a9564a05332b3e3183c2aec9a0b397c76e7454b8bc1430ccce0ba5e32dbf6d8e364b66b3129c2b751dbf14a092ff9ce49f7c6a1d9ff68f15194b3fdd64e18083a099486af01c974acfd2743acf6f1b1705cb66f1d960eac6d977933f42c4977985e11b658465efc5ad1ffe1eadc3277a25c8df82521757c4894b2cd6f578c90c099ff6b7ef5fb81219ca4437a207edf6ceb7750d03371b47994405a11945813d36b2d2ded4a5697bc6252be352fccf062623a088f82d49062faea01d84f1627abf13838e534e276f6bd9be35b8f1e20a997f2fcd1cdf7906006a66fefc1488466f096405c18d9fc0f33da6a38c018caf4a2a8d14788c11f4096a08d4aa1681be323e62c70a00080003dc02e5a2698d8485c16c64703eac3b5536a4fa37f3268656d75fa7c2ea5526ae0e4b77c50211dff7538fbe42381adad9d70f5b5276286cd61b6a9c240f054806effe3f5e4096f7eced67664eefaeb5ecdf7a77f5a6639b7c7f6c6dff835fe7b2fc51921d2e5273af2a7378a54d8104dfadbd4079d1816da7e2943975aaac6f8c2c99dd5cccdc894fb53f5830c64dfd973a291502e7d5ec032bc9a19034ce1a5f75a55fc705b22cf2443c3c0e276d48e6469fe15c1dc7775f8fbe50dfa8b7b0b33bbdbe0a006da106a25e5a0da4ac35facab08bd057b7ee452db43dac551f65020eb457993ae380290d0203b91f225a13bd91aafe81d1dd25e0dd5a037859a7ed420ad76c7dd7f6951ccad7369781957b3bafd0952e93c135dff70370603dbd99702bcaf3eac8d55adb1952f6d986573d0fe2940c61e3580e44c34f76d1c1f19a53fabde0d9adcd1caf467eb610ddda721ba28a288dd3714fbe2bb41a3da46e04f6dd954db4bf35e60d135ee2bd0dfc0a338514dc00513a55df796a8150f025fe7b2f0ea995d3d596e9270db484b2c76daf7058447d0131fc5cd5b1b06fae0d1e59fdf55cec6cab1e4ffb31335c78fadf2560633e18cab7b965ff1bcdeddbbac05aa6413aa3cd35ec12df7dd8443d74bc64f83d672f2c2a7a684d05a9d2e1285345a1efbf3a363e5ce01c7790d7bfb4f7e4ded817627a7af8447a39f66082c9c93acd289cd20990f3a9833ce93d967d6a7907d89cb74eab9eb623bb989726a5bc5e69297a0565308065f70327d98532a830a106a31d915d0a799c9619b2b7672d71edf191b9ca1d8bd202a332e0346991d7ea45523441e6d79b1eb300e8a86a9933c743c1589e2c4ee4366c3af80cfbee104a6018bdb783115dac00590c0b0adad931753c26946787d777467819d1784c32d613abb6c21ebab4f293e631e9faf3d24db5c031d97a519db46a81366386d423e09bbfaa2c29a6bc701814922dbe0d3947ad876172b92e1c6fe3e9a1e67ab557d348e8b70a1b20436d6c9a61ffc68b85b78ddfb4255919814e80e9cc9b814bb6accf97a85e16923bd5dfef3490a68d5214ed349c2191497c1ffe602a4d9449bf71f606a750cc312b7d6df295f86409ebcb780116447770e253ebd52c14a3ce75aa767f2942828b3a471c6c3ef490c1642909799fab6883494da191a544efff0f7406334f324a8265b5bd39ff8dba89bb8b3ff6e5710c7561e15e1a4523b97018fe48b207eb8a15c323664eee6564c3c2ab878fcce2b06a79cd9d563bde10446426e8453c944dac784ffe41e1375b573d342a55e2a5d5e850c1b93de9bb246a8340d7668462a3406ec736492b05cc5e2f57ea5aab71cbec53fd51511fa40ba7b359af449b218f9a09ae5731abc646a0c478b1983a4e48b690a2956b8362e95fc57e53cf20d47f68ce76feb50f10c8c1b39ca35e10135dbee1d0d257f85b1612425df896c857dddd75ad79da6bdbd392ee42f87738af4c5b5a6a5d273b320ff03e52ca80f811fe93cbc532d4a8d0e4ee010e4f1c521f28ef7f9e7c53cd163d67d43db,
    0xd9300e59f7e9e30d8f3844a44bc1d25eee13af01095c88743398976e60557f73f870e8d04fbf58a426515c1ffad151c5f49371f05fec7a749c3032b3243ace85bcee39a71887d2aeb249e022f4f5c68ce2dbde8230b8073db82ddf57ccca27e85af3fd099d8d52addfbb7ef3b03f3df53c79389f0ed1fd13b7d60c089ef9f93582b873717fe3bb1d8dc95ba975b19532ecd5235719443f90c448bde70c368978fd16472d3283dbb005e93597a1e317c86e561e9c878f62caaa55479a926ea46e645eee8d884238daa027625109ea84ed80bae714719bde96dd42771281229b99ad59e6d8eedbf17389e0edbb391512f22d01608eaea3e8321b3e3dfa7059dd9ce6cff1720ef859a9e51028b0930a7365434464bcdfaa9552182ecd1ef2eff77e8c34e543c7101b0783ca38d24a80036ffc3de840c8dce0053984b3f8c6e0c1e71cbd0e386700b0c08ec1bcb082ae3c0b2d22533930234890945103f269decc2e239c9023e6c378bace59141e1b1852e773f50802ba89bb90c67c806015d564eb15fe50d253c2f93a8612b0986f1ef4e8c5da0e45c4ff1a1962e1ca4e77d3092dede24ac693b571c5eb8edfdd6df5688318afef7e860aab137c775df44824546db976a54fcdb1466926ad0bf0a19a1ab16681f7e326867a81eb9b671515c8a32f235594899e6c28e8f170327622fc2c10441b4db8ba5bc748ed7d2ff23910400d2293bc975324ad201a64fd475d449cf5c91c02ad91868fce6d7a85d98f594f84ec35870a4d6733553e9d5336e5e9098529752a260f779d84d05ebf4e45d98667ef0ea80249007bd3a369df3157b29c7a698b501c7fe1ee20d54271b4b73ea9f94006293262763e7a4d46250857adf91dd66ccb87d1255697b5ab0833b79a01bb4a560c83b51eefb647f8a683b0801b76b2e9d036639cfaff6938abea3a133b29b410e13502fd6f11b6172df1a74b99dbee15085e52c159f262d3f8324e642dcc431e3b011aa1aa762be6c10a7791d485302b2b459c944fe991309fe8bf40a5092eefec8e5cd89b8c145133c58516a06827ff1fe4d48d03f556d610c2e717b199ec1fa9de73851799a18f6ca81df7eaeeff79dde825aa057d85dea5630410efdcf776b3a2ab262fb79bbf4e70ffbe1cb8a69a121debbcc12837f31739121fad153cbc6063200defeb00208118bdadc48ace94e790d9496ad8df893452080e3429476558e05e1aaa962827a3824169ae0a69b00acec97b4a28b5c6532b60d23b87c90033a98fe4735ca1ce9a4b0614359787db7f78d9323bca9835fdc635421b73d2cdbb58f5ab7eafe4fd344b59e95ed92cb1d54fa6c3580aa73daf317af5da1ae3f7c7e4c2ecbacd5de7bb0290b3e6346843d10e582f3747eed26fe18a58dc090ebf4811b4fcc2dff362e29a2ebb1cc0be3367e8ed121cee54459411da72c69eedaa467fbf2b3b87998ccc68c0ce8040934f1a04ae308dd348d29c37598f439ae4be3e27f7bcf7734cc57c80e7fcdf015b5e716675a3602fb1ff6e9002da250e1be34408a0d68f635b6d0985e96c4ef3dda1635dafedb7f5a004d809533b0837dd066d2453b4b98f3a73c7874bc425fbb8991d36418d07cab581c5ffe31f014ac9969eb0d02bf8c6926849cbca6bf31a5da73ccdb08b35e5f940da6d01a4a057f8af9400410c08fe3cf82f5129b7f257ee37d1627d5a22feeb7836a344c1fe28ad61d04beec1a77be25a294927aa851e0291eba0732f536afb75880f732a6824641797d4a322f459ceda0e5e223b5b5248bb9d75a60aa5e217aaebd3da0d4128e388b7a78f96ab58978f264fb2bcaeff0e726a54cdb6ff3a92ccee5004071b8254b68b4d16b0dc939f2d21777229cd8b8f311f76844a216201343fd921a253179a7696f3db722f5c5b0c966233b4bd6726af1250049d3b132e41fb3bf5d4a14218f606814b628c61289f9082730415617a5771963fb6aacfa9035094b95904a953499e247e58169e355ead056e276ae1d3cf151e0cafe25aced8ff99c46af6562b2633591901dbc7206313ebd4aff99c36a2a13bb340707cab8abee5c1336e02274426d518cdb39ad1584d8dfe12a222b6deceb64044fb3459a48f20a60331f14add0169bf6b50c823cdb3b81bbcd620beb6680daf480ea38eb1e38540c3c19fbdc6d53882943fe9603faaddd1af997307f9b89d4880d280f04522f1988a77c4762eeef0ed61cc965a46cd3a026b8b5ddfd9161f4b6bcf09b1a7a78516a03452e3d3ca9fd3de7840ec66767763d4d49c1e088f6c60c6ff87485d8c2347f1da485bdbbbd96dd151787abedce2854eac458992bba94897e1828bfff121e0566e574fd1b7674f4315927b2c8a316b83a4c860063a5d877d1aaabe807b2ce1be2ca5ded900835d9f259bdd7174f9cd4ab3d2c1503233a089ecff091f7d69692f1040e9946caff493a0ba5117e2bb4385c7cbcffe9b8b2ca6c023671a08efde8d4ba4261f54ab9f4625ceb48db25e06757cd584e516261ba5ba87e1279e9237323fc452296b1d060f883260f3a3da6768dde25272f02fad7058df0487f01786af26baa86d252246c94632252bde37d91bc1da145d59dcf8cf7927afbf18be1e290d7b1605100fc1422296779fc713de2103980fe2943aceec48910a1ad7b1f002ea9b9fd42a6ff502896d9e995c5506a10493f513a5afb1ee5280bd2985e524e5e42f71422c1c664f7c91b7597f666cbe4b6234d9f4a3bf36ac8b28a134900943954ead3fd3d3c0da2cea24bb537fa1b3f6a238c72c66826a358f9687bcbbe2f45fcc58571e235218bf9b30762642ee78c892cdca65f53678705164a8a8f560a29cc194d6a6ddef0c344f821d31f692e3eb149606f41b65c672be169621475735c236888bd0be8770bbcabef71e398b908cc50d10f6ef447de5c2ded192c4741b6f042804f97d105db2e298ce50cf25aa50b29a1c578de769369e0e66d8fecc76558fe8ef891af20d865c8da324b9704d56405694cde2da37e89448d716b8f6f2494429985a5efe5df3f1025371d944edf8440c835c0973d6b5079ce387df9f2e3dde73feaeec4269d1de78402b682f8ff4bf3c08a53b14f65fd14217e8dc527c538d895862f6e4be7cf3013f039ce8c5f4db834d026ad4ebd647d09e4ec9927d3dcca8dea802378138258aa6f5c70641da64aed1733a1aa524b2e34eb4141d828e22b61c818271373c7aca24e5f745e358a111b2eda485c2c0cd87b5c8b39db2cbf008de8b059d749bf7b83e0ebfe8d9bd6dc1719563d6f6ddb4f0dc6425192604d7fa54f16bc5af0aa10c35e84d719875b414687e523e4c365706472760866703cd5849b26221d2b5dfdd6043bcf63b512b0fa947579469e158df42d13f1e515e13d876fa8179a189791ea96d78b4704f0ed942e765fcdba3b85002265c4251882e6548eea4e67a5066ec31ea1d32127975b267fcd04afb74fd46c742dc0284a523d1334913cccd44b8ae553f4e120542b7baa78b42455f7c723ddfbdb6d95178723bf094070756e406b25311fa18f5ed30cf406ccb68c5a7dcfeb07a0e3aae6100a91a117ce591944f397a4f2df467c0e0f5302380dfb20d7572fddc7ac9ad1570d6e668d888db898a463a2460b4a244d18f948921b694c5aa1b9b7eaeec00199898f1d43d9c772e7d09f675f2866569b7246ee53179190f6df27b02870ea1f0038af56ef72a78baf60ccf9639130758975048f9acb449679447d59a63d478df011f6231686420f7659cb696467c4030f1e98934dd8a050117547f95bfa6487deaad0ef27a99dabefc176103da4019a5f781db12e160b4ec71927fdfa170fc9f80905ce58590057e557196bb63a3f8ad425360109260d86b48ca2dbf05c9c9973f2ad05cea8971243434a356ca6fa38c63f34231d5332f4c107ff83c25746ebc04e74055236c7a68ab86c8da8149b377ebb514cbf9c9d0c0c73bbf6cbe6e092cbfe14ef09e72b011be6bed032123d85813522451537da636de90da2de2936e3c776f0d10882383a583e8423f1a64ca7301083e4b930e1ad9a824c8c54e653a2442eb4b9aad70a6c399c41cbda877628fab89522bcf137219c9c8a5af624a8a7a7ee765e182279fca08da00fe3f505211ccb0f3c2f6ac4cf766a3820bcdeeb14c880b3e7e278fca6e7f9643ef75b17362bbf315824135a1f2b1a78fed4860f03a5d422c308dc467a82d529f8a93491682446766c8c07500a3bffdbe1aefca5fb9763841e70e1065eccd5ef9b307ad929db6dbc1fba8000e1017ed05860f8eba9ddea8a608d8206e4ebc02db474159f865af1a7739b72555c0521913ceb8e5fd78223ccd7cc4f3794cf0ad7c90e0db87fac44815ea260da9015d7600b56dff120f9d715c1101ca80ba18eb95d0c4658591cee6a2cede395e472d566d453dbb8bde71669cf09c67bf1f4e7ee76d2e678879e99b97b81a07a9d2d2f142fee854e2f8e8be3a7683c8289bcbf317b5d9e50b8ef7d285bd1bbdf4ad0490be2591c623b734d0d6ccd0f715da42d3510608de0b180c6b303e56ca92cf3b4c46b67fa2a143a989cb4ad5bac3bb69376545804fb9b352849ca388f08bac8e9fba501ce1184cd46fea9763a2d944f995ebdb8c0507329bf28302d25521c565fda1357567fd22a68b592372b29633c0b7938fb54f1f4b75961e1854306d86181f76e6207daf2c1d9f39bd44c6216232ba39d8f83a1a92deaa50eb8cfcdb391f187f054d75f35b81b0a89838a88a1b1c0ef5004631a2396f685bf520d709ac0e0f8142183b5a2cfaaa0967fa7e40dd2b0ef79dc5eecddcdb90708bee402a20a8183b9c1e9d54b2d92950b947aab019fa1174d777ad7a9428816ae565a77663d39ee4c6f3e9431d7c66582b273e1cde8bdc4cd9477c858ced265de571d46be7edb84c926d69665f2072e639e4a32f947d423cedba31b30ab441383ca7b656fdb74da55ca93c9ab31f68f868f22f37011835dbe6d04f78ad7be632c6f4ff5071a53b766042ebca4323da03239b57f791e6aeb33ecf910e56fbd758baa3435ddb4c051f552344698e78b54fce4ce1b7e14c24a2d63efc955ab814ac155b92b3fae42ced84d2c85c6c4cfbc603f382063bb24f909330edf9cba1dd444b77b4426389e69d7f085a3a223e1e79f6a1958906b5b0acaf7b842fb1ec163e766bca5d1869427e536d5e781def0561b4038f474a2240240247fb75f2bf854c593eb56784af8dea9625a160bf26c1f43268181ba29488922475c60c54f23bb21d13bc5d9a0463aedebf98ec8eb164d5bf45384c2831aa3c433827c65f32346ef05f702c0a889be225f3d4dccd9c21fe853e49e7896325b32b34c27ce9cd41586a00efc95ed1c148c1d04ff888c8cb663759262537b9ee8c5acd13d6aa48e4f20e3b067eaf3058541339a2fbd279138460ee173344986a6394873ce46db607a2457e52ae463296d1b2f191640e5daa6e1ccc7ba7af114e55a88bd845a1c4d78595b47e61a32819746bea1efce21af79303ab4418543e13d94a696e1164de3304c9a754217216ddf5c44350e8c9bcbdb24fca456a0c5ef514f6602a1c9e941f73cf94f82a0605b36aed5c95c57e3677c9a6fda19c9b81aeab71d977a81bf36f068aae9281cdbcd0e0d8049030e45937bfdaa572a5a6b0081e7a75476c0778d8907ef88060bfee2490ddf1b4dcf536110557f2ee0b77a203e1ec4f914b7eaba1be996c0af490cd57a8bef382637a0309372d3b826a4d91a86b005b562605745fb6b57db5d3a9f9827db38deb9d59d00f84957186f54e8ac6ce7bef77cc9361bffe84dcd11ca3f722529d54976c32db8e3a8f4ae] : List ℕ).getD i 0, [
    274877906945, 274877906947, 274877906949, 274877906951, 274877906953, 274877906957,
    274877906959, 274877906963, 274877906969, 274877906971, 274877906977, 274877906981,
    274877906983, 274877906987, 274877906993, 274877906999, 274877907001, 274877907011,
    274877907013, 274877907019, 274877907023, 274877907037, 274877907041, 274877907043,
    274877907047, 274877907049, 274877907053, 274877907061, 274877907071, 274877907077,
    274877907079, 274877907089, 274877907091, 274877907097, 274877907103, 274877907107,
    274877907113, 274877907121, 274877907127, 274877907131, 274877907133, 274877907137,
    274877907151, 274877907163, 274877907173, 274877907181, 274877907191, 274877907193,
    274877907197, 274877907209, 274877907217, 274877907221, 274877907223, 274877907229,
    274877907233, 274877907247, 274877907251, 274877907253, 274877907259, 274877907281,
    274877907287, 274877907289, 274877907307, 274877907313, 274877907319, 274877907329,
    274877907331, 274877907361, 274877907379, 274877907391, 274877907413, 274877907419,
    274877907427, 274877907431, 274877907433, 274877907439, 274877907443, 274877907449,
    274877907461, 274877907467, 274877907481, 274877907497, 274877907503, 274877907517,
    274877907523, 274877907527, 274877907539, 274877907547, 274877907553, 274877907571,
    274877907581, 274877907583, 274877907589, 274877907599, 274877907607, 274877907617,
    274877907637, 274877907641, 274877907653, 274877907659, 274877907673, 274877907677,
    274877907691, 274877907697, 274877907709, 274877907721, 274877907727, 274877907737,
    274877907739, 274877907749, 274877907761, 274877907767, 274877907779, 274877907793,
    274877907797, 274877907803, 274877907817, 274877907823, 274877907827, 274877907839,
    274877907851, 274877907853, 274877907877, 274877907881, 274877907907, 274877907911,
    274877907923, 274877907929, 274877907937, 274877907949, 274877907961, 274877907973,
    274877907989, 274877907991, 274877908003, 274877908007, 274877908009, 274877908031,
    274877908033, 274877908043, 274877908049, 274877908051, 274877908057, 274877908091,
    274877908093, 274877908103, 274877908111, 274877908117, 274877908127, 274877908133,
    274877908141, 274877908159, 274877908163, 274877908169, 274877908171, 274877908183,
    274877908187, 274877908219, 274877908229, 274877908243, 274877908259, 274877908267,
    274877908271, 274877908273, 274877908297, 274877908301, 274877908303, 274877908313,
    274877908321, 274877908339, 274877908363, 274877908369, 274877908379, 274877908381,
    274877908387, 274877908391, 274877908397, 274877908399, 274877908411, 274877908421,
    274877908429, 274877908447, 274877908451, 274877908463, 274877908469, 274877908477,
    274877908483, 274877908489, 274877908493, 274877908507, 274877908511, 274877908523,
    274877908537, 274877908541, 274877908561, 274877908567, 274877908583, 274877908589,
    274877908607, 274877908609, 274877908621, 274877908633, 274877908639, 274877908649,
    274877908661, 274877908663, 274877908673, 274877908687, 274877908691, 274877908693,
    274877908709, 274877908727, 274877908751, 274877908759, 274877908763, 274877908769,
    274877908787, 274877908807, 274877908819, 274877908829, 274877908831, 274877908843,
    274877908861, 274877908871, 274877908873, 274877908883, 274877908891, 274877908927,
    274877908933, 274877908939, 274877908957, 274877908961, 274877908979, 274877908993,
    274877908997, 274877909017, 274877909021, 274877909027, 274877909029, 274877909041,
    274877909063, 274877909077, 274877909093, 274877909099, 274877909101, 274877909113,
    274877909129, 274877909147, 274877909149, 274877909153, 274877909161, 274877909171,
    274877909177, 274877909179, 274877909219, 274877909221, 274877909227, 274877909233,
    274877909249, 274877909269, 274877909287, 274877909297, 274877909303, 274877909309,
    274877909329, 274877909333, 274877909347, 274877909351, 274877909357, 274877909387,
    274877909399, 274877909407, 274877909417, 274877909431, 274877909437, 274877909443,
    274877909459, 274877909477, 274877909479, 274877909483, 274877909497, 274877909507,
    274877909513, 274877909519, 274877909531, 274877909533, 274877909539, 274877909573,
    274877909587, 274877909591, 274877909597, 274877909599, 274877909611, 274877909629,
    274877909653, 274877909659, 274877909681, 274877909699, 274877909711, 274877909717,
    274877909729, 274877909731, 274877909737, 274877909743, 274877909749, 274877909759,
    274877909767, 274877909773, 274877909791, 274877909797, 274877909807, 274877909843,
    274877909851, 274877909861, 274877909869, 274877909897, 274877909899, 274877909909,
    274877909921, 274877909953, 274877909959, 274877909963, 274877909981, 274877909983,
    274877909987, 274877910007, 274877910023, 274877910031, 274877910049, 274877910053,
    274877910061, 274877910089, 274877910103, 274877910107, 274877910119, 274877910121,
    274877910133, 274877910149, 274877910163, 274877910169, 274877910173, 274877910179,
    274877910187, 274877910199, 274877910211, 274877910217, 274877910239, 274877910257,
    274877910269, 274877910271, 274877910277, 274877910283, 274877910289, 274877910313,
    274877910317, 274877910323, 274877910343, 274877910353, 274877910389, 274877910401,
    274877910403, 274877910407, 274877910409, 274877910421, 274877910443, 274877910449,
    274877910451, 274877910469, 274877910481, 274877910497, 274877910499, 274877910511,
    274877910533, 274877910539, 274877910547, 274877910551, 274877910577, 274877910581,
    274877910599, 274877910611, 274877910613, 274877910623, 274877910631, 274877910641,
    274877910649, 274877910653, 274877910667, 274877910673, 274877910679, 274877910689,
    274877910691, 274877910709, 274877910719, 274877910737, 274877910743, 274877910761,
    274877910781, 274877910787, 274877910793, 274877910823, 274877910829, 274877910833,
    274877910847, 274877910851, 274877910863, 274877910877, 274877910887, 274877910893,
    274877910907, 274877910919, 274877910941, 274877910947, 274877910953, 274877910959,
    274877910971, 274877911001, 274877911003, 274877911019, 274877911027, 274877911039,
    274877911051, 274877911057, 274877911069, 274877911073, 274877911081, 274877911103,
    274877911109, 274877911117, 274877911129, 274877911141, 274877911151, 274877911153,
    274877911157, 274877911163, 274877911171, 274877911193, 274877911201, 274877911211,
    274877911219, 274877911237, 274877911261, 274877911271, 274877911277, 274877911279,
    274877911289, 274877911313, 274877911327, 274877911333, 274877911337, 274877911349,
    274877911361, 274877911387, 274877911391, 274877911403, 274877911421, 274877911463,
    274877911471, 274877911499, 274877911501, 274877911507, 274877911513, 274877911537,
    274877911543, 274877911547, 274877911549, 274877911559, 274877911571, 274877911573,
    274877911577, 274877911579, 274877911597, 274877911601, 274877911613, 274877911619,
    274877911621, 274877911631, 274877911643, 274877911661, 274877911663, 274877911681,
    274877911697, 274877911703, 274877911717, 274877911769, 274877911799, 274877911801,
    274877911813, 274877911817, 274877911843, 274877911849, 274877911853, 274877911859,
    274877911871, 274877911877, 274877911879, 274877911883, 274877911907, 274877911921,
    274877911933, 274877911939, 274877911943, 274877911951, 274877911967, 274877911969,
    274877911991, 274877911993, 274877912003, 274877912017, 274877912021, 274877912027,
    274877912033, 274877912053, 274877912077, 274877912081, 274877912107, 274877912131,
    274877912137, 274877912149, 274877912171, 274877912189, 274877912207, 274877912227,
    274877912249, 274877912273, 274877912297, 274877912311, 274877912321, 274877912333,
    274877912339, 274877912347, 274877912359, 274877912369, 274877912377, 274877912381,
    274877912383, 274877912399, 274877912401, 274877912411, 274877912417, 274877912437,
    274877912447, 274877912459, 274877912461, 274877912467, 274877912479, 274877912483,
    274877912497, 274877912531, 274877912549, 274877912563, 274877912567, 274877912579,
    274877912581, 274877912611, 274877912623, 274877912627, 274877912633, 274877912641,
    274877912657, 274877912689, 274877912719, 274877912741, 274877912747, 274877912759,
    274877912761, 274877912783, 274877912801, 274877912807, 274877912809, 274877912819,
    274877912821, 274877912831, 274877912833, 274877912839, 274877912861, 274877912863,
    274877912867, 274877912891, 274877912893, 274877912917, 274877912923, 274877912927,
    274877912941, 274877912957, 274877912989, 274877912993, 274877913019, 274877913029,
    274877913041, 274877913059, 274877913067, 274877913091, 274877913097, 274877913103,
    274877913127, 274877913131, 274877913133, 274877913137, 274877913151, 274877913157,
    274877913161, 274877913169, 274877913203, 274877913209, 274877913217, 274877913223,
    274877913241, 274877913251, 274877913259, 274877913263, 274877913269, 274877913287,
    274877913293, 274877913307, 274877913311, 274877913313, 274877913347, 274877913367,
    274877913377, 274877913383, 274877913403, 274877913407, 274877913433, 274877913449,
    274877913451, 274877913463, 274877913509, 274877913511, 274877913517, 274877913529,
    274877913551, 274877913577, 274877913581, 274877913593, 274877913599, 274877913623,
    274877913631, 274877913641, 274877913643, 274877913649, 274877913659, 274877913671,
    274877913683, 274877913691, 274877913701, 274877913707, 274877913749, 274877913763,
    274877913773, 274877913781, 274877913809, 274877913811, 274877913829, 274877913839,
    274877913841, 274877913847, 274877913853, 274877913899, 274877913907, 274877913917,
    274877913923, 274877913929, 274877913931, 274877913941, 274877913967, 274877913979,
    274877913983, 274877913991, 274877914001, 274877914009, 274877914013, 274877914033,
    274877914043, 274877914049, 274877914057, 274877914063, 274877914099, 274877914109,
    274877914147, 274877914151, 274877914163, 274877914177, 274877914193, 274877914237,
    274877914247, 274877914253, 274877914261, 274877914271, 274877914277, 274877914291,
    274877914319, 274877914321, 274877914327, 274877914349, 274877914351, 274877914373,
    274877914393, 274877914403, 274877914439, 274877914447, 274877914463, 274877914471,
    274877914517, 274877914523, 274877914529, 274877914537, 274877914543, 274877914561,
    274877914573, 274877914579, 274877914583, 274877914589, 274877914601, 274877914607,
    274877914609, 274877914613, 274877914627, 274877914637, 274877914639, 274877914667,
    274877914693, 274877914699, 274877914721, 274877914723, 274877914733, 274877914739,
    274877914741, 274877914763, 274877914771, 274877914777, 274877914781, 274877914789,
    274877914793, 274877914799, 274877914849, 274877914873, 274877914877, 274877914891,
    274877914919, 274877914931, 274877914933, 274877914943, 274877914951, 274877914957,
    274877914967, 274877914981, 274877914991, 274877915003, 274877915009, 274877915017,
    274877915029, 274877915033, 274877915063, 274877915071, 274877915093, 274877915099,
    274877915107, 274877915119, 274877915131, 274877915149, 274877915153, 274877915161,
    274877915173, 274877915177, 274877915183, 274877915197, 274877915201, 274877915203,
    274877915209, 274877915219, 274877915231, 274877915233, 274877915239, 274877915269,
    274877915293, 274877915297, 274877915309, 274877915311, 274877915321, 274877915341,
    274877915369, 274877915371, 274877915401, 274877915407, 274877915437, 274877915443,
    274877915447, 274877915449, 274877915453, 274877915479, 274877915483, 274877915513,
    274877915531, 274877915549, 274877915563, 274877915573, 274877915603, 274877915617,
    274877915633, 274877915659, 274877915671, 274877915713, 274877915717, 274877915729,
    274877915731, 274877915743, 274877915747, 274877915749, 274877915759, 274877915761,
    274877915777, 274877915779, 274877915791, 274877915797, 274877915803, 274877915821,
    274877915843, 274877915861, 274877915881, 274877915891, 274877915903, 274877915909,
    274877915911, 274877915929, 274877915947, 274877915999, 274877916007, 274877916013,
    274877916017, 274877916023, 274877916031, 274877916037, 274877916059, 274877916067,
    274877916073, 274877916083, 274877916091, 274877916107, 274877916113, 274877916119,
    274877916127, 274877916133, 274877916151, 274877916161, 274877916163, 274877916169,
    274877916191, 274877916217, 274877916223, 274877916233, 274877916239, 274877916251,
    274877916253, 274877916259, 274877916263, 274877916277, 274877916311, 274877916317,
    274877916353, 274877916359, 274877916361, 274877916367, 274877916371, 274877916373,
    274877916377, 274877916403, 274877916407, 274877916409, 274877916427, 274877916431], ?_⟩
  simp only [matrixPerm_eq_ryserList]
  decide +kernel

/-- At order eight, moving the maximal free weight from band three to
band four does not increase the permanent. -/
theorem swap_at_eight
    (r : ℕ) (f : ℕ → ℕ) (hdr : 3 < r) (hr : r < 8) (h0 : f 0 = 0)
    (hbij : Set.BijOn f (Set.Ico 1 8) (Set.Ico 1 8))
    (hfixed : ∀ i, r < i → i < 8 → f i = i) (hfd : f 3 = r)
    (hfdNext : f 4 < r) :
    matrixPerm (toeplitzMatrix 8 (f ∘ Equiv.swap 3 4)) ≤
      matrixPerm (toeplitzMatrix 8 f) := by
  obtain ⟨g,ms,hl,hall⟩ := packed
  obtain ⟨ws, hmem, hws⟩ := weight_encoding f h0 hbij
  let w := fun i => (0 :: ws).getD i 0
  have hfix : (List.range' (w 3 + 1) (7 - w 3)).all (fun k => w k == k) = true := by
    apply List.all_eq_true.mpr
    intro k hk
    have hk' := List.mem_range'_1.mp hk
    have hw3 : w 3 = r := (hws 3 (by decide)).trans hfd
    have hk8 : k < 8 := by omega
    exact beq_iff_eq.mpr ((hws k hk8).trans (hfixed k (by omega) hk8))
  have hw : ws ∈ ([1, 2, 3, 4, 5, 6, 7] : List ℕ).permutations'.filter (fun z =>
        let b := fun i => (0 :: z).getD i 0
        3 < b 3 && b 4 < b 3 &&
          (List.range' (b 3 + 1) (7 - b 3)).all (fun k => b k == k)) := by
    refine List.mem_filter.mpr ⟨hmem, ?_⟩
    change (3 < w 3 && w 4 < w 3 &&
      (List.range' (w 3 + 1) (7 - w 3)).all (fun k => w k == k)) = true
    have hw3 : w 3 = r := (hws 3 (by decide)).trans hfd
    have hw4 : w 4 < r := (hws 4 (by decide)).trans_lt hfdNext
    rw [hfix, hw3]
    simp [hdr,hw4]
  rw [← List.map_fst_zip hl] at hw
  obtain ⟨⟨_,m⟩,hp,rfl⟩ := List.mem_map.mp hw
  have hcheck := List.all_eq_true.mp hall _ hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at hcheck
  obtain ⟨⟨hm,hg⟩,hle⟩ := hcheck
  have hgf (i : ℕ) (hi : i < 8) : g i % m = f i := (hg i hi).trans (hws i hi)
  have hf (i : ℕ) (hi : i < 8) : f i ≤ 7 := by
    by_cases h : i = 0
    · simp [h,h0]
    · have hv : 1 ≤ f i ∧ f i < 8 := hbij.mapsTo (show i ∈ Set.Ico 1 8 from ⟨by omega,hi⟩)
      omega
  have hswap (i : ℕ) (hi : i < 8) : Equiv.swap 3 4 i < 8 := by
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  rw [← recover f g m hm hf hgf,
    ← recover (f ∘ Equiv.swap 3 4) (g ∘ Equiv.swap 3 4) m hm
      (fun i hi => hf _ (hswap i hi)) (fun i hi => hgf _ (hswap i hi))]
  exact hle

end A085807Eight


/-- Single matching. The longer band pairs two halves of the vertex set. -/
def H1 : Prop :=
  ∀ (n r d : ℕ) (f : ℕ → ℕ), 10 ≤ n → 1 ≤ d → d < r → r < n →
    f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    (∀ i, r < i → i < n → f i = i) → f d = r → f (d+1) < r →
    2*(d+1) ∣ n → ¬ 2*d ∣ n → n = 2*(d+1) →
    let b := 4*(Nat.log 2 n+1)
    let W := fun (g : ℕ → ℕ) (σ : Equiv.Perm (Fin n)) =>
      ∏ i, g (Int.natAbs ((i.val : ℤ) - (σ i).val))
    let P := fun (g : ℕ → ℕ) (e : ℕ) =>
      ∑ σ : Equiv.Perm (Fin n),
        if #{i : Fin n | Int.natAbs ((i.val : ℤ) - (σ i).val) = e} < 106+2*b
          then W g σ else 0
    let loss := if 106+2*b ≤ n then 1 else 0
    2^b * P (f ∘ Equiv.swap d (d+1)) (d+1) ≤ (2^b-loss) * P f d

/-- Multiple blocks. Interior rows can contribute two entries on the longer band. -/
def H2 : Prop :=
  ∀ (n r d : ℕ) (f : ℕ → ℕ), 10 ≤ n → 1 ≤ d → d < r → r < n →
    f 0 = 0 → Set.BijOn f (Set.Ico 1 n) (Set.Ico 1 n) →
    (∀ i, r < i → i < n → f i = i) → f d = r → f (d+1) < r →
    2*(d+1) ∣ n → ¬ 2*d ∣ n → 4*(d+1) ≤ n →
    let b := 4*(Nat.log 2 n+1)
    let W := fun (g : ℕ → ℕ) (σ : Equiv.Perm (Fin n)) =>
      ∏ i, g (Int.natAbs ((i.val : ℤ) - (σ i).val))
    let P := fun (g : ℕ → ℕ) (e : ℕ) =>
      ∑ σ : Equiv.Perm (Fin n),
        if #{i : Fin n | Int.natAbs ((i.val : ℤ) - (σ i).val) = e} < 106+2*b
          then W g σ else 0
    let loss := if 106+2*b ≤ n then 1 else 0
    2^b * P (f ∘ Equiv.swap d (d+1)) (d+1) ≤ (2^b-loss) * P f d

theorem main : H1 → H2 → OMA.R_oeis_a085807_R1_H1_R1.H1 := by
  intro h₁ h₂ m r d f hn hd hdr hr hnear h0 hf hfix hfd he hdiv hnd
  have hex : matrixPerm (toeplitzMatrix (m+1) (f ∘ Equiv.swap d (d+1))) ≤
      matrixPerm (toeplitzMatrix (m+1) f) := by
    by_cases h8 : m+1 = 8
    · have hm : m = 7 := by omega
      have hd3 : d = 3 := by
        have hd4 : d ≤ 3 := by omega
        have hd1 : d ≠ 1 := by
          intro h
          apply hnd
          rw [h,h8]
          decide
        have hd2 : d ≠ 2 := by
          intro h
          apply hnd
          rw [h,h8]
          decide
        omega
      subst m d
      exact A085807Eight.swap_at_eight r f hdr hr h0 hf hfix hfd he
    have h10 : 10 ≤ m+1 := by
      have ht : 2 ∣ m+1 := dvd_trans (dvd_mul_right _ _) hdiv
      omega
    have hz : (f ∘ Equiv.swap d (d+1)) 0 = 0 := by
      rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),h0]
    let b := 4*(Nat.log 2 (m+1)+1)
    apply from_truncated (n := m+1) (by omega) _ hz (swap_bij hd (by omega) f hf)
      d b (by unfold b; omega) f
    by_cases single : m+1 = 2*(d+1)
    · exact h₁ _ r d f h10 hd hdr hr h0 hf hfix hfd he hdiv hnd single
    have many : 4*(d+1) ≤ m+1 := by
      obtain ⟨t,ht⟩ := hdiv
      have ht2 : 2 ≤ t := by
        by_contra! h
        interval_cases t <;> simp at ht <;> omega
      nlinarith
    exact h₂ _ r d f h10 hd hdr hr h0 hf hfix hfd he hdiv hnd many
  have c := (OMA.R_oeis_a085807_R1_H1_R1.exchange_lower_criterion
    m d (d+1) f hd (by omega) (by omega) (by omega)).mp hex
  dsimp only at c ⊢
  rw [if_pos hdiv, if_neg hnd, add_zero] at c
  exact c

end OMA.R_oeis_a085807_R1_H1_R1_H1_R1
