import OMAStatements.S_oeis_a006667

/-!
# A logarithmic time window for a fixed point of A006667

Before the first hit of 1 all visited values are distinct. Each odd x
contributes a factor 1+1/(3x) on top of the multiplicative trajectory.
Its fourth power is at most (x+2)/x. Multiplication over distinct odd
values >= 3 bounds the accumulated correction by (t+1)^(1/4), where
t counts the odd steps. No assumption on the maximum excursion is needed.

The two remaining questions concern the inverse branches through 5 and 32.
Neither uses the odd-step count, a first-hit test or a termination assumption.
For a given n only a logarithmic window of indices j needs to be checked.
-/

namespace OMA.R_oeis_a006667_R1
open OMA.S_oeis_a006667 Finset

/-- The branch entering 16 from 5 by an odd step. -/
def H1 : Prop :=
  ∀ n j : ℕ, 2 ≤ n → n * 6^n ≤ 2^(j+5) →
    (2^(j+5))^4 ≤ (n * 6^n)^4 * (n+1) → T^[j] n ≠ 5

/-- The branch entering 16 from 32 by a halving step. -/
def H2 : Prop :=
  ∀ n j : ℕ, 2 ≤ n → n * 6^n ≤ 2^(j+5) →
    (2^(j+5))^4 ≤ (n * 6^n)^4 * (n+1) → T^[j] n ≠ 32

lemma correction (S : Finset ℕ) (good : ∀ x ∈ S, 3 ≤ x ∧ x % 2 = 1) :
    (∏ x ∈ S, (x+2)) ≤ (S.card+1) * ∏ x ∈ S, x := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S lt ih =>
    have ha := good a (mem_insert_self _ _)
    have gs : ∀ x ∈ S, 3 ≤ x ∧ x % 2 = 1 :=
      fun x hx => good x (mem_insert_of_mem hx)
    have bound : S.card ≤ a / 2 - 1 := by
      have sub : S.image (fun x => x/2-1) ⊆ range (a/2-1) := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        have := gs x hx
        have := lt x hx
        rw [mem_range]
        omega
      have inj : Set.InjOn (fun x : ℕ => x/2-1) S := by
        intro x hx y hy eq
        have := gs x hx
        have := gs y hy
        dsimp at eq
        omega
      simpa [card_image_of_injOn inj] using card_le_card sub
    have na : a ∉ S := fun h => (lt a h).false
    rw [prod_insert na, card_insert_of_notMem na, prod_insert na]
    calc
      _ ≤ (a+2) * ((S.card+1) * ∏ x ∈ S, x) := Nat.mul_le_mul_left _ (ih gs)
      _ = ((a+2)*(S.card+1)) * ∏ x ∈ S, x := by ring
      _ ≤ ((S.card+1+1)*a) * ∏ x ∈ S, x :=
        Nat.mul_le_mul_right _ (by nlinarith [show 2*S.card+2 ≤ a by omega])
      _ = _ := by ring

lemma odd_bound (x : ℕ) (hx : 3 ≤ x) :
    (2*(3*x+1))^4 * x ≤ 6^4 * x^4 * (x+2) := by
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hx
  ring_nf
  gcongr <;> omega

lemma distinct {n s : ℕ} (hit : T^[s] n = 1) (first : ∀ i < s, T^[i] n ≠ 1)
    {i j : ℕ} (ij : i < j) (js : j ≤ s) : T^[i] n ≠ T^[j] n := by
  intro h
  apply first (s-j+i) (by omega)
  rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply, Nat.sub_add_cancel js, hit]

lemma bounds {n s : ℕ} (hit : T^[s] n = 1) (first : ∀ i < s, T^[i] n ≠ 1) :
    n * 6^(tripl n s) ≤ 2^s ∧ (2^s)^4 ≤ (n * 6^(tripl n s))^4 * (tripl n s + 1) := by
  let f := fun i : ℕ => T^[i] n
  let I := fun i : ℕ => (range i).filter (fun j => f j % 2 = 1)
  let S := fun i : ℕ => (I i).image f
  have step : ∀ i ≤ s, n * 6^(I i).card ≤ 2^i * f i ∧
      (2^i * f i)^4 * (∏ x ∈ S i, x) ≤ (n * 6^(I i).card)^4 * ∏ x ∈ S i, (x+2) := by
    intro i hi
    induction i with
    | zero => simp [S,I,f]
    | succ i ih =>
      obtain ⟨lo, up⟩ := ih (by omega)
      have next : f (i+1) = T (f i) := Function.iterate_succ_apply' T i n
      by_cases even : f i % 2 = 0
      · have e : I (i+1) = I i := by simp [I, range_add_one, filter_insert, even]
        have ee : S (i+1) = S i := by simp only [S, e]
        have sc : 2^(i+1) * f (i+1) = 2^i * f i := by
          rw [next, T, if_pos even, pow_succ, mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero even)]
        rw [e, ee, sc]
        exact ⟨lo, up⟩
      · have odd : f i % 2 = 1 := by omega
        have large : 3 ≤ f i := by
          have : f i ≠ 1 := first i hi
          omega
        have fresh : f i ∉ S i := by
          intro mem
          obtain ⟨j,hj,eq⟩ := mem_image.mp mem
          exact distinct hit first (mem_range.mp (mem_filter.mp hj).1) (by omega) eq
        have ic : (I (i+1)).card = (I i).card+1 := by
          have ni : i ∉ I i := by simp [I]
          simp [I, range_add_one, filter_insert, odd, card_insert_of_notMem, show i ∉ (range i).filter (fun j => f j % 2 = 1) from ni]
        have si : S (i+1) = insert (f i) (S i) := by simp [S,I,range_add_one,filter_insert,odd]
        rw [ic, si, prod_insert fresh, prod_insert fresh, next, T, if_neg even, pow_succ, pow_succ]
        constructor
        · rw [← mul_assoc n]
          apply (Nat.mul_le_mul_right 6 lo).trans
          rw [show 2^i * f i * 6 = 2^i * 2 * (3 * f i) by ring]
          exact Nat.mul_le_mul_left _ (Nat.le_succ _)
        · calc
            _ = ((2*(3*f i+1))^4 * f i) * ((2^i)^4 * ∏ x ∈ S i, x) := by ring
            _ ≤ (6^4 * (f i)^4 * (f i+2)) * ((2^i)^4 * ∏ x ∈ S i, x) :=
              Nat.mul_le_mul_right _ (odd_bound _ large)
            _ = (6^4 * (f i+2)) * ((2^i * f i)^4 * ∏ x ∈ S i, x) := by ring
            _ ≤ (6^4 * (f i+2)) * ((n * 6^(I i).card)^4 * ∏ x ∈ S i, (x+2)) :=
              Nat.mul_le_mul_left _ up
            _ = _ := by ring
  have good : ∀ x ∈ S s, 3 ≤ x ∧ x % 2 = 1 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,odd⟩ := mem_filter.mp hi
    have : f i ≠ 1 := first i (mem_range.mp hi)
    exact ⟨by omega, odd⟩
  have pos : 0 < ∏ x ∈ S s, x := Finset.prod_pos (fun x hx => by have := good x hx; omega)
  obtain ⟨lo,up⟩ := step s le_rfl
  rw [show f s = 1 from hit, mul_one] at lo up
  refine ⟨lo, Nat.le_of_mul_le_mul_right ?_ pos⟩
  have cs : (S s).card ≤ (I s).card := card_image_le
  refine up.trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ ((correction _ good).trans
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ cs)))

lemma branches (n j : ℕ) (hit : T^[j+5] n = 1) (early : T^[j+2] n ≠ 1) :
    T^[j] n = 5 ∨ T^[j] n = 32 := by
  have b4 : T^[j+4] n = 2 := by
    rw [Function.iterate_succ_apply', T] at hit
    split at hit <;> omega
  have b3 : T^[j+3] n = 4 := by
    rw [Function.iterate_succ_apply', T] at b4
    split at b4 <;> omega
  have b2 : T^[j+2] n = 8 := by
    rw [Function.iterate_succ_apply', T] at b3
    split at b3 <;> omega
  have b1 : T^[j+1] n = 16 := by
    rw [Function.iterate_succ_apply', T] at b2
    split at b2 <;> omega
  rw [Function.iterate_succ_apply', T] at b1
  split at b1 <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006667.main := by
  intro left right n s hn hit first fixed
  have hn2 : 2 ≤ n := by
    by_contra! h
    have en : n = 1 := by omega
    have hs : s = 0 := by
      by_contra! nz
      exact first 0 (by omega) en
    simp [tripl,hs,en] at fixed
  have b := bounds hit first
  rw [fixed] at b
  have hs : 5 ≤ s := by
    by_contra! h
    have l := Nat.mul_le_mul hn2 (Nat.pow_le_pow_right (by decide : 0 < 6) hn2)
    have u := Nat.pow_le_pow_right (by decide : 0 < 2) (show s ≤ 4 by omega)
    omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hs
  rcases branches n j hit (first (j+2) (by omega)) with h | h
  · exact left n j hn2 b.1 b.2 h
  · exact right n j hn2 b.1 b.2 h

end OMA.R_oeis_a006667_R1
