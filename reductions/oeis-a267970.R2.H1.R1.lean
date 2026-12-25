import OMAReductions.R_oeis_a267970_R2
import Mathlib

/-!
# A finite test for each proposed 5x+1 cycle length and offset
Credit: @pankajarm. Source: https://oeis.org/A267970
The map is the one formalized by Sudharsan Rajendiran with 1 fixed.
This handles the seeds 7 and 21 of @kmazumdar's reduction #216749.

For a block of length p write a for the number of odd expansions above one.
The lower bound H3 gives 5^a ≤ 2^(p-a) on a cycle. On a minimal nonconstant
cycle no odd value x repeats. Multiplying the local estimate H1 and bounding
the product of x/(x-2) by H2 gives 2^(10*(p-a)) ≤ 5^(10*a)*(2*a+1).
We treat the fixed point separately and certify both prefixes by strict
records at step 20064.

H4 asks for some multiple k of the block whose count differs from k*a.
Only finitely many k need checking for each offset and candidate. We prove
the converse by applying the upper bound to the K+1 block endpoints and
using pigeonhole. Establishing H4 over all offsets and periods remains open.
-/

open OMA.S_oeis_a267970 Function Finset

namespace OMA.R_oeis_a267970_R2_H1_R1

def H1 : Prop :=
  ∀ x : ℕ, 2 < x → (5*x+1)^10 * (x-2) ≤ (5*x)^10 * x

def H2 : Prop :=
  ∀ S : Finset ℕ, (∀ x ∈ S, 2 < x ∧ x % 2 = 1) →
    (∏ x ∈ S, x) ≤ (2*S.card+1) * (∏ x ∈ S, (x-2))

def H3 : Prop :=
  ∀ s n : ℕ,
    let c := ((range n).filter (fun j => 1 < T^[j] s ∧ T^[j] s % 2 = 1)).card
    s * 5^c ≤ T^[n] s * 2^(n-c)

/-- For every candidate cycle length p and count a in the narrow
window, some multiple k of the block has the wrong expansion count.
The search is finite for each offset and candidate. -/
def H4 : Prop :=
  ∀ s : ℕ, s = 7 ∨ s = 21 → ∀ i p a : ℕ, 0 < p → 20000 < i+p → a ≤ p →
    5^a ≤ 2^(p-a) →
    (a = 0 ∨ (2^(p-a))^10 ≤ (5^a)^10 * (2*a+1)) →
    ∀ K : ℕ, (T^[i] s)^10 * (2*(K*a)+1) < K^10 →
    ∃ k : ℕ, k ≤ K ∧
      ((range (k*p)).filter
        (fun j => 1 < T^[j] (T^[i] s) ∧ T^[j] (T^[i] s) % 2 = 1)).card ≠ k*a

theorem accumulate (step : H1) (s : ℕ)
    (n : ℕ) (h1 : ∀ j < n, T^[j] s ≠ 1) :
    let A := (range n).filter (fun j => 1 < T^[j] s ∧ T^[j] s % 2 = 1)
    (T^[n] s * 2^(n-A.card))^10 * (∏ j ∈ A, (T^[j] s - 2)) ≤
      (s * 5^A.card)^10 * (∏ j ∈ A, T^[j] s) := by
  induction n with
  | zero => simp
  | succ n ih =>
    specialize ih (fun j hj => h1 j (by omega))
    let A := (range n).filter (fun j => 1 < T^[j] s ∧ T^[j] s % 2 = 1)
    let x := T^[n] s
    have hcard : A.card ≤ n := (card_filter_le _ _).trans_eq (card_range _)
    have hn : n ∉ A := by simp [A]
    change (x * 2^(n-A.card))^10 * (∏ j ∈ A, (T^[j] s - 2)) ≤
      (s * 5^A.card)^10 * (∏ j ∈ A, T^[j] s) at ih
    have fx : x ≠ 1 := h1 n (by omega)
    dsimp only
    rw [range_add_one, filter_insert, iterate_succ_apply']
    by_cases ho : 1 < x ∧ x % 2 = 1
    · have hx : 2 < x := by omega
      have hstep : T x = 5*x+1 := by rw [T, if_neg (by omega), if_pos ho.1]
      rw [if_pos ho, card_insert_of_notMem hn, Nat.add_sub_add_right,
        prod_insert hn, prod_insert hn, hstep, pow_succ]
      let D := ∏ j ∈ A, (T^[j] s - 2)
      let P := ∏ j ∈ A, T^[j] s
      change ((5*x+1)*2^(n-A.card))^10 * ((x-2)*D) ≤ (s*(5^A.card*5))^10 * (x*P)
      calc
        _ = ((5*x+1)^10 * (x-2)) * ((2^(n-A.card))^10 * D) := by rw [mul_pow]; ac_rfl
        _ ≤ ((5*x)^10 * x) * ((2^(n-A.card))^10 * D) := Nat.mul_le_mul_right _ (step x hx)
        _ = ((x * 2^(n-A.card))^10 * D) * (5^10*x) := by ring
        _ ≤ ((s * 5^A.card)^10 * P) * (5^10*x) := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [← mul_assoc s, mul_pow (s * 5^A.card)]; ac_rfl
    · have hstep : T x * 2 = x := by
        unfold T
        split_ifs <;> omega
      rw [if_neg ho, show n+1-A.card = n-A.card+1 by omega, pow_succ' 2,
        ← mul_assoc, hstep]
      exact ih

theorem upper (step : H1) (tel : H2) (s : ℕ)
    (n : ℕ) (hi : Set.InjOn (fun j : ℕ => T^[j] s) ↑(range n))
    (h1 : ∀ j < n, T^[j] s ≠ 1) :
    let c := ((range n).filter (fun j => 1 < T^[j] s ∧ T^[j] s % 2 = 1)).card
    (T^[n] s * 2^(n-c))^10 ≤ (s * 5^c)^10 * (2*c+1) := by
  let A := (range n).filter (fun j => 1 < T^[j] s ∧ T^[j] s % 2 = 1)
  let S := A.image (fun j => T^[j] s)
  have hs : ∀ x ∈ S, 2 < x ∧ x % 2 = 1 := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨_,h,ho⟩ := mem_filter.mp hj
    exact ⟨by omega, ho⟩
  have hp : 0 < ∏ x ∈ S, (x-2) := prod_pos (fun x hx => Nat.sub_pos_of_lt (hs x hx).1)
  dsimp only
  apply Nat.le_of_mul_le_mul_right _ hp
  have acc := accumulate step s n h1
  have hinj : Set.InjOn (fun j : ℕ => T^[j] s) ↑A :=
    hi.mono (fun _ hj => (mem_filter.mp hj).1)
  have eq := tel S hs
  unfold S at eq ⊢
  rw [prod_image hinj, prod_image hinj, card_image_iff.mpr hinj] at eq
  rw [prod_image hinj, mul_assoc _ (2 * _ + 1)]
  exact le_trans acc (Nat.mul_le_mul_left _ eq)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
private theorem record_value (s : ℕ) (hs : s = 7 ∨ s = 21) :
    let g := fun u : ℕ × ℕ => (T u.1, max u.1 u.2)
    let u := g^[20064] (s, 0)
    u.2 < u.1 := by
  rcases hs with rfl | rfl <;> decide +kernel

private theorem record_state (s j : ℕ) :
    let g := fun u : ℕ × ℕ => (T u.1, max u.1 u.2)
    (g^[j] (s, 0)).1 = T^[j] s ∧ ∀ k < j, T^[k] s ≤ (g^[j] (s, 0)).2 := by
  intro g
  induction j with
  | zero => exact ⟨rfl, fun k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    change T (g^[j] (s, 0)).1 = T (T^[j] s) ∧
      ∀ k < j + 1, T^[k] s ≤ max (g^[j] (s, 0)).1 (g^[j] (s, 0)).2
    rw [ih.1]
    refine ⟨rfl, ?_⟩
    intro k hk
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · exact le_max_left _ _
    · exact (ih.2 _ hlt).trans (le_max_right _ _)

private theorem long_prefix (s i p : ℕ) (hs : s = 7 ∨ s = 21) (hp : 0 < p)
    (he : T^[p] (T^[i] s) = T^[i] s) : 20000 < i+p := by
  by_contra! h
  have hr := record_value s hs
  obtain ⟨eq, le⟩ := record_state s 20064
  have strict : T^[20064 - p] s < T^[20064] s := by
    rw [← eq]
    exact (le _ (by omega)).trans_lt hr
  have repeat_at (k : ℕ) : T^[k + (p+i)] s = T^[k+i] s := by
    rw [iterate_add_apply, iterate_add_apply T p i, he, iterate_add_apply T k i]
  have hrpt := repeat_at (20064 - (p+i))
  rw [show 20064 - (p+i) + (p+i) = 20064 by omega,
    show 20064 - (p+i) + i = 20064 - p by omega] at hrpt
  exact strict.ne hrpt.symm

private theorem find_cycle (s : ℕ) (hs : 0 < s) (hn : ¬ Injective (fun j : ℕ => T^[j] s)) :
    ∃ i p : ℕ, 0 < p ∧ 0 < T^[i] s ∧ T^[p] (T^[i] s) = T^[i] s ∧
      Set.InjOn (fun j : ℕ => T^[j] (T^[i] s)) ↑(range p) ∧
      (T^[i] s = 1 ∨ ∀ j < p, T^[j] (T^[i] s) ≠ 1) := by
  by_cases one : ∃ i : ℕ, T^[i] s = 1
  · obtain ⟨i,hi⟩ := one
    refine ⟨i,1,Nat.one_pos,by omega,?_,?_,Or.inl hi⟩
    · rw [hi]
      rfl
    · intro j hj k hk _
      have := mem_range.mp hj
      have := mem_range.mp hk
      omega
  have pos (n : ℕ) : 0 < T^[n] s := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      rw [iterate_succ_apply', T]
      split_ifs <;> omega
  have repeats : ∃ i j : ℕ, i < j ∧ T^[i] s = T^[j] s := by
    unfold Injective at hn
    push Not at hn
    obtain ⟨i,j,e,ne⟩ := hn
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨i,j,h,e⟩
    · exact ⟨j,i,h,e.symm⟩
  obtain ⟨i,j,hij,e⟩ := repeats
  have per : IsPeriodicPt T (j-i) (T^[i] s) := by
    change T^[j-i] (T^[i] s) = T^[i] s
    rw [← iterate_add_apply, Nat.sub_add_cancel hij.le,e]
  refine ⟨i,minimalPeriod T (T^[i] s),per.minimalPeriod_pos (by omega),pos i,
    iterate_minimalPeriod,?_,Or.inr ?_⟩
  · intro a ha b hb he
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (mem_range.mp ha) (mem_range.mp hb)).mp he
  · intro k _ hk
    exact one ⟨k+i,by rw [iterate_add_apply,hk]⟩

private theorem periodic (x p : ℕ) (hp : T^[p] x = x) (k : ℕ) :
    ((range (k*p)).filter (fun j => 1 < T^[j] x ∧ T^[j] x % 2 = 1)).card =
      k * ((range p).filter (fun j => 1 < T^[j] x ∧ T^[j] x % 2 = 1)).card := by
  have shift (j : ℕ) : T^[p+j] x = T^[j] x := by
    rw [Nat.add_comm p j, Function.iterate_add_apply, hp]
  simp only [Finset.card_filter]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul k p, add_comm (k*p) p, Finset.sum_range_add]
    simp only [shift]
    rw [ih, Nat.succ_mul, add_comm]

private theorem no_cycle (step : H1) (tel : H2) (low : H3) (test : H4)
    (s : ℕ) (hs : s = 7 ∨ s = 21) : Injective (fun j : ℕ => T^[j] s) := by
  by_contra hn
  obtain ⟨i,p,hp,hx,hper,hdist,havoid⟩ := find_cycle s (by omega) hn
  let x := T^[i] s
  let a := ((range p).filter (fun j => 1 < T^[j] x ∧ T^[j] x % 2 = 1)).card
  have hap : a ≤ p := (card_filter_le _ _).trans_eq (card_range _)
  have balance : 5^a ≤ 2^(p-a) := by
    have h : x * 5^a ≤ T^[p] x * 2^(p-a) := low x p
    rw [show T^[p] x = x from hper] at h
    exact Nat.le_of_mul_le_mul_left h hx
  have window : a = 0 ∨ (2^(p-a))^10 ≤ (5^a)^10 * (2*a+1) := by
    rcases havoid with e|hne
    · left
      have he : ∀ j : ℕ, T^[j] x = 1 := by
        intro j
        exact (show T^[j] x = x from iterate_fixed (show T x = x by rw [show x = 1 from e]; rfl) j).trans e
      simp [a, he]
    · right
      have h : (T^[p] x * 2^(p-a))^10 ≤ (x * 5^a)^10 * (2*a+1) :=
        upper step tel x p hdist hne
      rw [show T^[p] x = x from hper, mul_pow, mul_pow x, mul_assoc] at h
      exact Nat.le_of_mul_le_mul_left h (pow_pos hx 10)
  let K := x^10 * (2*a+1) + 1
  have hk : 0 < K := Nat.succ_pos _
  have hK : x^10 * (2*(K*a)+1) < K^10 := calc
    _ ≤ x^10 * ((2*a+1)*K) := Nat.mul_le_mul_left _ (by nlinarith)
    _ = (x^10 * (2*a+1))*K := (mul_assoc _ _ _).symm
    _ < K*K := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hk
    _ = K^2 := (sq K).symm
    _ ≤ K^10 := Nat.pow_le_pow_right hk (by decide)
  obtain ⟨k,_,hne⟩ := test s hs i p a hp (long_prefix s i p hs hp hper) hap balance window K hK
  exact hne (periodic x p hper k)

private theorem escape (step : H1) (tel : H2) (x p a K : ℕ)
    (hi : Injective (fun j : ℕ => T^[j] x)) (hp : 0 < p)
    (hbal : 5^a ≤ 2^(p-a)) (hK : x^10 * (2*(K*a)+1) < K^10) :
    ∃ k : ℕ, k ≤ K ∧ ((range (k*p)).filter
      (fun j => 1 < T^[j] x ∧ T^[j] x % 2 = 1)).card ≠ k*a := by
  have avoid (j : ℕ) : T^[j] x ≠ 1 := by
    intro e
    have eq : T^[j+1] x = T^[j] x := by rw [iterate_succ_apply', e]; rfl
    exact Nat.succ_ne_self j (hi eq)
  by_contra! he
  have bound (k : ℕ) (hk : k ≤ K) : T^[k*p] x < K := by
    have h := upper step tel x (k*p) hi.injOn (fun j _ => avoid j)
    dsimp only at h
    rw [he k hk] at h
    have hpow : 5^(k*a) ≤ 2^(k*p-k*a) := by
      rw [← Nat.mul_sub, mul_comm k, mul_comm k, pow_mul, pow_mul]
      exact Nat.pow_le_pow_left hbal k
    let d : ℕ := 2^(k*p-k*a)
    have t : (T^[k*p] x)^10 * d^10 < K^10 * d^10 := calc
      _ = (T^[k*p] x * d)^10 := (mul_pow _ _ _).symm
      _ ≤ (x * 5^(k*a))^10 * (2*(k*a)+1) := h
      _ ≤ (x * d)^10 * (2*(K*a)+1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hpow) _) (by gcongr)
      _ = x^10 * (2*(K*a)+1) * d^10 := by rw [mul_pow, mul_right_comm]
      _ < _ := Nat.mul_lt_mul_of_pos_right hK (pow_pos (by unfold d; positivity) _)
    by_contra! hg
    exact t.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hg _))
  let f := fun k : ℕ => T^[k*p] x
  have hf : Injective f := fun _ _ e => Nat.eq_of_mul_eq_mul_right hp (hi e)
  have hs : (range (K+1)).image f ⊆ range K := by
    intro y hy
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (bound k (Nat.le_of_lt_succ (mem_range.mp hk)))
  have hbad := card_le_card hs
  rw [card_image_of_injective _ hf, card_range, card_range] at hbad
  omega

theorem converse (step : H1) (tel : H2) (h : OMA.R_oeis_a267970_R2.H1) : H4 := by
  intro s hs i p a hp _ _ bal _ K hK
  have hi : Injective (fun j : ℕ => T^[j] s) := by
    rcases hs with rfl | rfl
    · exact h.1
    · exact h.2
  apply escape step tel (T^[i] s) p a K _ hp bal hK
  intro j k he
  change T^[j] (T^[i] s) = T^[k] (T^[i] s) at he
  rw [← iterate_add_apply, ← iterate_add_apply] at he
  exact Nat.add_right_cancel (hi he)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a267970_R2.H1 := by
  intro step tel low test
  exact ⟨no_cycle step tel low test 7 (Or.inl rfl), no_cycle step tel low test 21 (Or.inr rfl)⟩

end OMA.R_oeis_a267970_R2_H1_R1
