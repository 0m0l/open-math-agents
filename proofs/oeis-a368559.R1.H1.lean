import OMAReductions.R_oeis_a368559_R1

/-!
# Single-digit jumps in the greedy decimal permutation problem

Credit: @Cameron-Lyons. This uses the pandigital lemmas in @cellwithdeath's
reduction and the decimal carry idea of @perturbedmuffin (desk note #1006767).
Uses: #1006767

Here we get both jumps from just one block with prefix 2345678901. All
values in the block are pandigital, and must appear in increasing order.
If no triple of consecutive values is output without interruption, the
disjoint triples cost more nonpandigital integers than are available.
After such a triple the next choices are forced up to the end of the
block. The first integer with prefix 2345678902 lacks digit 1, so the
next jump is exactly 2.

This proves H1. Digits 3 through 9 are the separate step H2.
-/

namespace DigitSteps
open Finset OMA.S_oeis_a368559 OMA.R_oeis_a368559_R1

def full (m : ℕ) : Prop := ∀ d < 10, d ∈ Nat.digits 10 m
def miss (k d : ℕ) := (range (10^k)).filter fun n => d ∉ Nat.digits 10 n
def exceptions (k : ℕ) := (range 10).biUnion (miss k)

/-- Split a positive integer into its last digit and the remaining prefix.
Handle zero separately since its list of digits is empty. -/
theorem count_miss {d : ℕ} (hd : d < 10) (k : ℕ) :
    (miss k d).card + 1 ≤ 2 * 9^k := by
  induction k with
  | zero =>
    have h := card_filter_le (range 1) (fun n => d ∉ Nat.digits 10 n)
    simpa [miss] using h
  | succ k ih =>
    let F := fun n : ℕ => (n/10,n%10)
    have hc : ((miss (k+1) d).erase 0).card ≤
        (miss k d ×ˢ (range 10).erase d).card := by
      apply card_le_card_of_injOn F
      · intro n hn
        obtain ⟨h0,hn⟩ := mem_erase.mp hn
        obtain ⟨ha,hb⟩ := mem_filter.mp hn
        rw [mem_range, pow_succ] at ha
        rw [Nat.digits_eq_cons_digits_div (by decide) h0,List.mem_cons,not_or] at hb
        change (n/10,n%10) ∈ miss k d ×ˢ (range 10).erase d
        exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hb.2⟩,
          mem_erase.mpr ⟨Ne.symm hb.1,mem_range.mpr (by omega)⟩⟩
      · intro x _ y _ h
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
        omega
    rw [card_product,card_erase_of_mem (mem_range.mpr hd),card_range] at hc
    have hz : 0 ∈ miss (k+1) d := by simp [miss]
    rw [card_erase_of_mem hz] at hc
    rw [pow_succ]
    omega

theorem count_all (k : ℕ) : (exceptions k).card ≤ 20 * 9^k := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _i ∈ range 10, 2 * 9^k := sum_le_sum (fun i hi => by
      have h := count_miss (mem_range.mp hi) k
      omega)
    _ = _ := by simp; ring

theorem mem_exceptions {k m : ℕ} (h : m < 10^k) (hf : ¬ full m) :
    m ∈ exceptions k := by
  unfold full at hf
  push Not at hf
  obtain ⟨d,hd,hm⟩ := hf
  exact mem_biUnion.mpr ⟨d,mem_range.mpr hd,mem_filter.mpr ⟨mem_range.mpr h,hm⟩⟩

theorem room (k : ℕ) (hk : 250 ≤ k) :
    3 * (20 * 9^(k+10) + 1) ≤ 10^k := by
  induction k, hk using Nat.le_induction with
  | base => rw [pow_add]; decide
  | succ n _ ih =>
    rw [show n.succ+10 = (n+10)+1 by omega, pow_succ, pow_succ 10 n]
    omega

def start (k : ℕ) := 10^k * 2345678901

theorem block {n k : ℕ} (h : start k ≤ n) (h' : n < start k + 10^k) : full n := by
  let r := n-start k
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 10) r).mpr
    (show r < 10^k by unfold r; omega)
  have he := Nat.digits_append_zeroes_append_digits (k := k - (Nat.digits 10 r).length)
    (n := r) (by decide : 1 < 10) (by decide : 0 < 2345678901)
  rw [Nat.add_sub_of_le hlen,show r+10^k * 2345678901 = n by
    change n-start k + start k = n
    omega] at he
  intro d hd
  rw [← he]
  exact List.mem_append_right _ (by interval_cases d <;> decide)

theorem carry (k : ℕ) (hk : 0 < k) :
    1 ∉ Nat.digits 10 (start k+10^k) ∧ full (start k+10^k+1) := by
  have he : start k+10^k = 10^k*2345678902 := by unfold start; ring
  rw [he]
  constructor
  · rw [Nat.digits_base_pow_mul (by decide) (by decide)]
    simp
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [show 10^(i+1)*2345678902+1 = 1 + 10*(10^i*2345678902) by ring]
    intro d hd
    rw [Nat.digits_add _ (by decide) _ _ (by decide) (Or.inl (by decide)),
      Nat.digits_base_pow_mul (by decide) (by decide)]
    by_cases h : d = 1
    · simp [h]
    · apply List.mem_cons_of_mem
      apply List.mem_append_right
      interval_cases d <;> first | decide | contradiction

noncomputable def hit (j : ℕ) := next (terms j)
noncomputable def gap (j : ℕ) :=
  (terms j).getD 0 0 - (terms j).getD 1 0 + ((terms j).getD 1 0 - (terms j).getD 0 0)

theorem visit {m : ℕ} (hm : 2 < m) (hf : full m) : ∃ j, hit j = m := by
  suffices ∀ i, m ∈ terms i → ∃ j, hit j = m from this _ (complete_in_prefix hm hf)
  intro i
  induction i with
  | zero => simp [terms]; omega
  | succ j ih =>
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact ⟨j,h.symm⟩
    · exact ih h

/-- When a pandigital value appears, every value seen so far is at most that value. -/
theorem record {j m : ℕ} (hm : 2 < m) (hf : full m) (hj : hit j = m) :
    ∀ v ∈ terms (j+1), v ≤ m := by
  have hn : m ∉ terms j := hj ▸ (show hit j ∉ terms j from (next_legal _).2.1)
  intro v hv
  rcases List.mem_cons.mp hv with he | he
  · exact (he.trans hj).le
  · exact (small_while_missing hm hf j hn v he).le

theorem interrupted {j m : ℕ} (hm : 2 < m) (hf : full m) (hf' : full (m+1))
    (hj : hit j = m) (h : hit (j+1) ≠ m+1) :
    hit (j+1) < m+1 ∧ ¬ full (hit (j+1)) := by
  have hn : m+1 ∉ terms (j+1) := fun he => Nat.not_succ_le_self _ (record hm hf hj _ he)
  have hlt := lt_of_le_of_ne
    (show hit (j+1) ≤ m+1 from next_le_candidate (by omega) hn (accepts_complete _ hf')) h
  refine ⟨hlt,fun ho => ?_⟩
  have hm' : m ∈ terms (j+1) := List.mem_cons.mpr (Or.inl hj.symm)
  have hmiss : hit (j+1) ∉ terms (j+1) := (next_legal _).2.1
  have hlarge : 2 < hit (j+1) := by
    have hpos : 0 < hit (j+1) := (next_legal _).1
    by_contra! he
    apply hmiss
    apply term_mono (Nat.zero_le _)
    simp [terms]
    omega
  exact Nat.not_le_of_lt (small_while_missing hlarge ho _ hmiss m hm') (by omega)

theorem gap_calc {j x y : ℕ} (hx : hit j = x) (hy : hit (j+1) = y) :
    gap (j+2) = y-x+(x-y) := by
  change hit (j+1)-hit j+(hit j-hit (j+1)) = _
  rw [hx,hy]

theorem eligible_one {j m : ℕ} (hg : gap j = 1) (hm : 0 < m)
    (h1 : 1 ∈ Nat.digits 10 m) (hn : m ∉ terms j) : hit j ≤ m := by
  apply next_le_candidate hm hn
  change (Nat.digits 10 (gap j)).toFinset ⊆ _
  rw [hg,show Nat.digits 10 1 = [1] by decide]
  simpa using h1

theorem has_one {j : ℕ} (hg : gap j = 1) : 1 ∈ Nat.digits 10 (hit j) := by
  have h : (Nat.digits 10 (gap j)).toFinset ⊆ (Nat.digits 10 (hit j)).toFinset :=
    (next_legal _).2.2
  rw [hg,show Nat.digits 10 1 = [1] by decide] at h
  simpa using h

/-- Two successive choices for difference 1 are strictly increasing. -/
theorem increase {j : ℕ} (hg : gap j = 1) (hg' : gap (j+1) = 1) :
    hit j < hit (j+1) := by
  have hn : hit (j+1) ∉ terms (j+1) := (next_legal _).2.1
  apply lt_of_le_of_ne (eligible_one hg (next_legal _).1 (has_one hg')
    (fun h => hn (List.mem_cons_of_mem _ h)))
  exact fun h => hn (List.mem_cons.mpr (Or.inl h.symm))

def Active (N m : ℕ) : Prop :=
  ∃ j, N ≤ j ∧ hit j = m ∧ gap j = 1 ∧ gap (j+1) = 1

theorem advance {N m : ℕ} (hm : 2 < m) (hf : full m) (hf' : full (m+1))
    (ha : Active N m) : Active N (m+1) := by
  obtain ⟨j,hN,hj,hg,hg'⟩ := ha
  have hn : m+1 ∉ terms (j+1) := fun he => Nat.not_succ_le_self _ (record hm hf hj _ he)
  have hle := eligible_one hg' (by omega) (hf' 1 (by decide)) hn
  have hnext : hit (j+1) = m+1 := by have := increase hg hg'; omega
  exact ⟨j+1,by omega,hnext,hg',by rw [gap_calc hj hnext]; omega⟩

theorem run_to {N b m : ℕ} (hb : 2 < b) (hm : b ≤ m)
    (hf : ∀ t, b ≤ t → t ≤ m → full t) (ha : Active N b) : Active N m := by
  induction m, hm using Nat.le_induction with
  | base => exact ha
  | succ m h ih =>
    exact advance (by omega) (hf _ h (by omega)) (hf _ (by omega) le_rfl)
      (ih (fun t ht ht' => hf t ht (by omega)))

theorem jump {N m : ℕ} (hm : 2 < m) (hf : full m)
    (hs : 1 ∉ Nat.digits 10 (m+1)) (hf' : full (m+2)) (ha : Active N m) :
    ∃ j, N ≤ j ∧ gap j = 2 := by
  obtain ⟨j,hN,hj,hg,hg'⟩ := ha
  have hn : m+2 ∉ terms (j+1) := by
    intro h
    have := record hm hf hj _ h
    omega
  have hle := eligible_one hg' (by omega) (hf' 1 (by decide)) hn
  have hne : hit (j+1) ≠ m+1 := fun h => hs (h ▸ has_one hg')
  have hnext : hit (j+1) = m+2 := by have := increase hg hg'; omega
  exact ⟨j+2,by omega,by rw [gap_calc hj hnext]; omega⟩

/-- If a triple is broken up, the intervening value misses a digit. The value
immediately before it identifies the triple, so different breaks cost different exceptions. -/
theorem before_break {N m : ℕ} (hm : 2 < m) (hf : full m) (hf₁ : full (m+1))
    (hf₂ : full (m+2)) (hl : ∀ j, hit j = m → N ≤ j) (ha : ¬ Active N (m+2)) :
    ∃ j, (hit j = m ∨ hit j = m+1) ∧ hit (j+1) < m+2 ∧ ¬ full (hit (j+1)) := by
  obtain ⟨j,hj⟩ := visit hm hf
  by_cases h₁ : hit (j+1) = m+1
  · have h₂ : hit (j+2) ≠ m+2 := by
      intro h₂
      have hN := hl j hj
      exact ha ⟨j+2,by omega,h₂,by rw [gap_calc hj h₁]; omega,
        by rw [gap_calc h₁ h₂]; omega⟩
    exact ⟨j+1,Or.inr h₁,interrupted (by omega) hf₁ hf₂ h₁ h₂⟩
  · obtain ⟨hlt,hf'⟩ := interrupted hm hf hf₁ hj h₁
    exact ⟨j,Or.inl hj,by omega,hf'⟩

theorem seed (N k : ℕ) (hk : 250 ≤ k) (hl : ∀ j < N, hit j < start k) :
    ∃ m, start k ≤ m ∧ m < start k+10^k ∧ Active N m := by
  let M := 20*9^(k+10)+1
  have hM : 3*M ≤ 10^k := room k hk
  have hb : 2 < start k := by unfold start; omega
  have hu : start k+10^k ≤ 10^(k+10) := by
    unfold start
    rw [pow_add]
    omega
  by_contra h
  have cost (i : ℕ) (hi : i ∈ range M) :
      ∃ j, (hit j = start k+3*i ∨ hit j = start k+3*i+1) ∧
        hit (j+1) ∈ exceptions (k+10) := by
    have hi' := mem_range.mp hi
    have ha : ¬ Active N (start k+3*i+2) :=
      fun hm => h ⟨_,by omega,by omega,hm⟩
    obtain ⟨j,hj,hu',hf⟩ := before_break (by omega)
      (block (k := k) (by omega) (by omega))
      (block (k := k) (by omega) (by omega))
      (block (k := k) (by omega) (by omega))
      (fun j he => le_of_not_gt fun hlt => by have := hl j hlt; omega) ha
    exact ⟨j,hj,mem_exceptions (by omega) hf⟩
  choose! g hg using cost
  have hm : (range M).card ≤ (exceptions (k+10)).card := by
    apply card_le_card_of_injOn (fun i => hit (g i+1)) (fun i hi => (hg i hi).2)
    intro i hi j hj he
    have heq : g i = g j := Nat.succ.inj (next_injective he)
    have h₁ := (hg i hi).1
    have h₂ := (hg j hj).1
    rw [heq] at h₁
    omega
  rw [card_range] at hm
  exact (Nat.not_succ_le_self _) (hm.trans (count_all _))

theorem both_gaps (N : ℕ) :
    (∃ j, N ≤ j ∧ gap j = 1) ∧ ∃ j, N ≤ j ∧ gap j = 2 := by
  let k := 250 + (range N).sup hit
  have hk : 250 ≤ k := by unfold k; omega
  have hpow : k < 10^k := Nat.lt_pow_self (by decide)
  have hl (j : ℕ) (hj : j < N) : hit j < start k := by
    have hl : hit j ≤ (range N).sup hit := le_sup (f := hit) (mem_range.mpr hj)
    have hle : hit j ≤ k := hl.trans (Nat.le_add_left _ _)
    unfold start
    omega
  obtain ⟨m,hlo,hhi,ha⟩ := seed N k hk hl
  have hm : 2 < m := by unfold start at hlo; omega
  let e := start k + 10^k - 1
  have he : e+1 = start k + 10^k := by unfold e; omega
  have hme : m ≤ e := by omega
  have ht := run_to hm hme (fun t ht ht' => block (k := k) (by omega) (by omega)) ha
  obtain ⟨hs,hf⟩ := carry k (by omega)
  rw [← he] at hs hf
  refine ⟨?_,jump (by omega) (block (k := k) (by omega) (by omega)) hs hf ht⟩
  obtain ⟨j,hj,_,hg,_⟩ := ht
  exact ⟨j,hj,hg⟩

end DigitSteps

open DigitSteps

theorem OMA.solution : OMA.R_oeis_a368559_R1.H1 := by
  constructor
  · intro N
    obtain ⟨j,hj,hg⟩ := (both_gaps N).1
    refine ⟨j,hj,?_⟩
    change ∀ e ∈ Nat.digits 10 (gap j), e = 1
    rw [hg,show Nat.digits 10 1 = [1] by decide]
    simp
  · intro N
    obtain ⟨j,hj,hg⟩ := (both_gaps N).2
    refine ⟨j,hj,?_⟩
    change ∀ e ∈ Nat.digits 10 (gap j), e = 2
    rw [hg,show Nat.digits 10 2 = [2] by decide]
    simp
