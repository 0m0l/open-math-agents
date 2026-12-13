import OMAReductions.R_Gilbreath_gilbreath_conjecture_R1_H2_R1

-- Reduction Gilbreath.gilbreath_conjecture.R1.H2.R1.H3.R2
-- Credit: @ProofLark
-- An exact zero triangle at the first crossing of a linear upper bound.
-- Motivation: Chase, Hunter and Tao, arXiv:2607.08712, Lemma 5.2.
-- The cutoff uses the computation reported in arXiv:2510.06688.
namespace OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H3_R2

open Gilbreath

/-- A finite initial interval, below the cutoff row. -/
def H1 : Prop :=
  ∀ i : ℕ, 500 ≤ i → i < 693 → Gilbreath.d i 2 ≤ 4

/-- A single row, with a linearly growing allowance for larger columns. -/
def H2 : Prop :=
  ∀ h, 2 ≤ h → 6 ≤ Gilbreath.d 693 h → Gilbreath.d 693 h * 1850000 ≤ 2*(h-2) + 4*1850000

/-- Exclude a long exact zero triangle, with the hit at the prescribed
height and the earlier part of the cone below the sloping bound. -/
def H3 : Prop :=
  let L := 693
  let Q := 1850000
  ∀ t j b : ℕ, ¬ (
    L ≤ t ∧ 2 ≤ j ∧ Q ≤ b ∧
    6 ≤ Gilbreath.d t (j+b) ∧
    2*(j-2) + 6*Q = Gilbreath.d t (j+b)*Q ∧
    (∀ k, k < b → Gilbreath.d t (j+k) = 0) ∧
    (∀ k, k < b → Gilbreath.d (t+k) j = 0) ∧
    Gilbreath.d (t+b) j = Gilbreath.d t (j+b) ∧
    (L < t →
      2 ≤ Gilbreath.d (t-1) j ∧ Gilbreath.d (t-1) j < Gilbreath.d t (j+b) ∧
      (∀ k, k ≤ b → Gilbreath.d (t-1) (j+k) = Gilbreath.d (t-1) j) ∧
      Gilbreath.d (t-1) (j+b+1) = Gilbreath.d t (j+b) + Gilbreath.d (t-1) j ∧
      Gilbreath.d (t-1) j * Q ≤ 2*b) ∧
    (∀ i k, L ≤ i → i < t+b → 2 ≤ k → i+k ≤ t+b+j →
        Gilbreath.d i k * Q < 2*(k-2) + 6*Q))

lemma step (s j : ℕ) : d (s + 1) j = Int.natAbs ((d s (j + 1) : ℤ) - d s j) := rfl

-- Parity argument adapted from @Alewawa
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Gilbreath.gilbreath_conjecture.R1.H2.R1.lean#L23-L47 (via LTS Wiki)
lemma odd_prime (j : ℕ) (hj : 0 < j) : Odd (Nat.nth Nat.Prime j) := by
  have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  apply hp.odd_of_ne_two
  have hlt := Nat.nth_strictMono Nat.infinite_setOfPred_prime hj
  rw [Nat.nth_prime_zero_eq_two] at hlt
  omega

lemma parity (s j : ℕ) (hs : 0 < s) (hj : 0 < j) : d s j % 2 = 0 := by
  cases s with
  | zero => omega
  | succ s =>
    clear hs
    induction s generalizing j with
    | zero =>
      rw [step]
      change Int.natAbs ((Nat.nth Nat.Prime (j + 1) : ℤ) - Nat.nth Nat.Prime j) % 2 = 0
      have h := Nat.odd_iff.mp (odd_prime j hj)
      have h' := Nat.odd_iff.mp (odd_prime (j + 1) (by omega))
      omega
    | succ s ih =>
      have h := ih j hj
      have h' := ih (j + 1) (by omega)
      rw [step]
      omega

variable {L R j t u : ℕ}

lemma rotate (hu : u ≤ t) (h : ∀ i, u ≤ i → i < t → d i j = 0) :
    (∀ b, b < t-u → d u (j+b) = 0) ∧ d u (j+(t-u)) = d t j := by
  have transfer (b i : ℕ) (hi : u ≤ i) (endp : i+b ≤ t) :
      d i (j+b) = d (i+b) j := by
    induction b generalizing i with
    | zero => rfl
    | succ b ih =>
      have left := ih i hi (by omega)
      have right := ih (i+1) (by omega) (by omega)
      rw [step, left, h (i+b) (by omega) (by omega), show i+1+b=i+(b+1) by omega] at right
      rw [← Nat.add_assoc]
      omega
  constructor
  · intro b hb
    rw [transfer b u le_rfl (by omega)]
    exact h _ (by omega) (by omega)
  · rw [transfer (t-u) u le_rfl (by omega), show u+(t-u)=t by omega]

lemma first_zero (ht : L ≤ t) (j : ℕ) :
    ∃ u, L ≤ u ∧ u ≤ t ∧ (∀ i, u ≤ i → i < t → d i j = 0) ∧
      (L < u → 0 < d (u-1) j) := by
  classical
  have ex : ∃ u, L ≤ u ∧ ∀ i, u ≤ i → i < t → d i j = 0 :=
    ⟨t,ht,fun i a b => by omega⟩
  let u := Nat.find ex
  have hu : L ≤ u ∧ ∀ i, u ≤ i → i < t → d i j = 0 := Nat.find_spec ex
  have ut : u ≤ t := Nat.find_min' ex ⟨ht, fun i a b => by omega⟩
  refine ⟨u, hu.1, ut, hu.2, ?_⟩
  intro hl
  by_contra hn
  have le : u ≤ u-1 := by
    apply Nat.find_min' ex
    refine ⟨by omega,?_⟩
    intro i hi hi'
    by_cases he : i = u-1
    · rw [he]; omega
    · exact hu.2 i (by omega) hi'
  omega

lemma climb_exact (hl : 1 < u) (hu : u ≤ t)
    (h : ∀ i, u ≤ i → i < t → d i j = 0)
    (small : d (u-1) j < d t j) :
    (∀ k, k ≤ t-u → d (u-1) (j+k) = d (u-1) j) ∧
      d (u-1) (j+(t-u)+1) = d t j + d (u-1) j := by
  obtain ⟨zero,hit⟩ := rotate hu h
  have same (k : ℕ) (hk : k ≤ t-u) : d (u-1) (j+k) = d (u-1) j := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have a := ih (by omega)
      have b := zero k hk
      have step' := step (u-1) (j+k)
      rw [show u-1+1=u by omega,b] at step'
      rw [← Nat.add_assoc]
      omega
  refine ⟨same, ?_⟩
  have a := same (t-u) le_rfl
  have c := step (u-1) (j+(t-u))
  rw [show u-1+1=u by omega, hit] at c
  omega


theorem critical {r Q : ℕ} (hL : 1 ≤ L) (hQ : 1 ≤ Q)
    (cap : ∀ h, 2 ≤ h → 6 ≤ d L h → d L h * Q ≤ 2*(h-2) + 4*Q)
    (hr : L ≤ r) (bad : 4 < d r 2) :
    ∃ t j b, t+j+b ≤ r+2 ∧
      L ≤ t ∧ 2 ≤ j ∧ Q ≤ b ∧
      6 ≤ d t (j+b) ∧
      2*(j-2) + 6*Q = d t (j+b)*Q ∧
      (∀ k, k < b → d t (j+k) = 0) ∧
      (∀ k, k < b → d (t+k) j = 0) ∧
      d (t+b) j = d t (j+b) ∧
      (L < t →
        2 ≤ d (t-1) j ∧ d (t-1) j < d t (j+b) ∧
        (∀ k, k ≤ b → d (t-1) (j+k) = d (t-1) j) ∧
        d (t-1) (j+b+1) = d t (j+b) + d (t-1) j ∧
        d (t-1) j * Q ≤ 2*b) ∧
      (∀ i k, L ≤ i → i < t+b → 2 ≤ k → i+k ≤ t+b+j →
          d i k * Q < 2*(k-2) + 6*Q) := by
  classical
  have ev := parity r 2 (by omega) (by omega)
  have ex : ∃ t, L ≤ t ∧ ∃ j, 2 ≤ j ∧ t+j ≤ r+2 ∧ 2*(j-2)+6*Q ≤ d t j*Q := by
    refine ⟨r,hr,2,le_rfl,le_rfl,?_⟩
    have := Nat.mul_le_mul_right Q (show 6 ≤ d r 2 by omega)
    omega
  let t := Nat.find ex
  obtain ⟨ht,j,hj,inside,hit⟩ : L ≤ t ∧ ∃ j, 2 ≤ j ∧ t+j ≤ r+2 ∧
      2*(j-2)+6*Q ≤ d t j*Q := Nat.find_spec ex
  have before (i k : ℕ) (hi : L ≤ i) (hi' : i < t) (hk : 2 ≤ k) (hk' : i+k ≤ r+2) :
      d i k * Q < 2*(k-2) + 6*Q := by
    by_contra hn
    have : t ≤ i := Nat.find_min' ex ⟨hi,k,hk,hk',by omega⟩
    omega
  have big : 6 ≤ d t j := by
    by_contra hn
    have := Nat.mul_le_mul_right Q (show d t j ≤ 5 by omega)
    omega
  obtain ⟨u,lu,ut,zeros,prior⟩ := first_zero ht j
  obtain ⟨zero,v⟩ := rotate ut zeros
  have side (hl : L < u) :
      2 ≤ d (u-1) j ∧ d (u-1) j < d t j ∧
      (∀ k, k ≤ t-u → d (u-1) (j+k) = d (u-1) j) ∧
      d (u-1) (j+(t-u)+1) = d t j + d (u-1) j ∧
      d (u-1) j * Q ≤ 2*(t-u) := by
    have low : d (u-1) j < d t j := by
      by_contra hn
      have := Nat.mul_le_mul_right Q (show d t j ≤ d (u-1) j by omega)
      have := before (u-1) j (by omega) (by omega) hj (by omega)
      omega
    obtain ⟨same,eq⟩ := climb_exact (by omega) ut zeros low
    have a := before (u-1) (j+(t-u)+1) (by omega) (by omega) (by omega) (by omega)
    rw [eq,Nat.add_mul] at a
    have := prior hl
    have := parity (u-1) j (by omega) (by omega)
    have even : d (u-1) j * Q % 2 = 0 := by
      rw [Nat.mul_mod, this, Nat.zero_mul]
    exact ⟨by omega,low,same,eq,by omega⟩
  have long : Q ≤ t-u := by
    by_cases e : L < u
    · obtain ⟨a,_,_,_,b⟩ := side e
      have := Nat.mul_le_mul_right Q a
      omega
    · have eq : u = L := by omega
      have b := cap (j+(t-u)) (by omega) (by rw [← eq, v]; exact big)
      rw [← eq,v] at b
      omega
  have exact_hit : 2*(j-2) + 6*Q = d t j*Q := by
    have a := before (t-1) (j+1) (by omega) (by omega) (by omega) (by omega)
    have b := step (t-1) j
    rw [show t-1+1=t by omega,zeros (t-1) (by omega) (by omega)] at b
    have eq : d (t-1) (j+1) = d t j := by omega
    rw [eq] at a
    have even : d t j * Q % 2 = 0 := by
      rw [Nat.mul_mod, parity t j (by omega) (by omega), Nat.zero_mul]
    omega
  refine ⟨u,j,t-u,by omega,lu,hj,long,by omega,?_,zero,?_,?_,?_,?_⟩
  · rwa [v]
  · intro k hk
    exact zeros _ (by omega) (by omega)
  · rw [show u+(t-u)=t by omega,v]
  · rw [v]
    exact side
  · intro i k hi hi' hk hk'
    exact before i k hi (by omega) hk (by omega)

theorem main : H1 → H2 → H3 → OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1.H3 := by
  intro early cap stop r hr _
  by_cases h : r < 693
  · exact early r hr h
  by_contra hn
  obtain ⟨t,j,b,_,event⟩ := critical (by decide : 1 ≤ 693)
    (by decide : 1 ≤ 1850000) cap (by omega : 693 ≤ r) (by omega)
  exact stop t j b event

end OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R1_H3_R2
