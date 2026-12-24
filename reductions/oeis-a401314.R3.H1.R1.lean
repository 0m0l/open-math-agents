import OMAReductions.R_oeis_a401314_R3
import Mathlib

/-!
For an odd integer x, write y = (x+1)/2. In this coordinate the odd return map
has slopes 3/2, 3/4, and 1/4. Upper bounds on the square roots of these slopes
give integer weights whose k-step sum on all classes modulo 4^k is 31^k.
The height y-1 absorbs the additive terms once y is at least nine.

The resulting uniform stopping-time estimate applies separately in each of
the parent's even residue classes. It allows an exceptional set of classes.
The two remaining obligations concern cycles and the boundedness, on each
orbit, of points passing the weight test at every scale.
Source of the original map: OEIS A401314, Miquel Cerda.
-/

namespace OMA.R_oeis_a401314_R3_H1_R1
open Finset OMA.S_oeis_a401314

-- y > 0 represents the odd integer 2y-1.
private theorem cost_succ (k n : ℕ) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    let weight := fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)
    let cost := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => weight y * f (jump y))
    cost (k+1) n = weight n * cost k (jump n) := rfl
private theorem jump_def (y : ℕ) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    jump y = (if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) := rfl
private theorem weight_def (y : ℕ) :
    let weight := fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)
    weight y = (if y%2=0 then 10 else if y%4=1 then 7 else 4) := rfl

private theorem cost_period (k n t : ℕ) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    let weight := fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)
    let cost := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => weight y * f (jump y))
    cost k (n+4^k*t) = cost k n := by
  dsimp -beta -iota -proj only
  induction k generalizing n t with
  | zero => rfl
  | succ k ih =>
    let u := 4^k*t
    rw [show 4^(k+1)*t=4*u by dsimp [u];ring]
    simp only
    have h₂ : (n+4*u)%2=n%2 := by omega
    have h₄ : (n+4*u)%4=n%4 := by omega
    rw [h₂,h₄]
    split
    · rw [show 3*((n+4*u)/2)=3*(n/2)+4^k*(6*t) by
        rw [show (n+4*u)/2=n/2+2*u by omega];dsimp [u];ring,ih]
    · split
      · rw [show 3*((n+4*u)/4)+1=3*(n/4)+1+4^k*(3*t) by
          rw [show (n+4*u)/4=n/4+u by omega];dsimp [u];ring,ih]
      · rw [show (n+4*u)/4+1=n/4+1+4^k*t by change (n+4*u)/4+1=n/4+1+u;omega,ih]

private theorem cost_mod (k n : ℕ) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    let weight := fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)
    let cost := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => weight y * f (jump y))
    cost k (n%4^k) = cost k n := by
  intro jump weight cost
  have h := cost_period k (n%4^k) (n/4^k)
  rw [Nat.mod_add_div] at h
  exact h.symm

/-- An odd affine change permutes the input residues. -/
private theorem triple_sum (k a b : ℕ) (ha : (4^k).Coprime a) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    let weight := fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)
    let cost := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => weight y * f (jump y))
    (∑ j ∈ range (4^k), cost k (a*j+b)) = ∑ j ∈ range (4^k), cost k j := by
  intro jump weight cost
  let B := 4^k
  have hB : 0 < B := by dsimp [B]; positivity
  let f (j : Fin B) : Fin B := ⟨(a*j.val+b)%B,Nat.mod_lt _ hB⟩
  have inj : Function.Injective f := by
    intro i j eq
    have h : a*i.val+b ≡ a*j.val+b [MOD B] := congrArg Fin.val eq
    have hh := Nat.ModEq.cancel_left_of_coprime ha (h.add_right_cancel' b)
    exact Fin.ext (hh.eq_of_lt_of_lt i.isLt j.isLt)
  let e := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
  rw [←Fin.sum_univ_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ j : Fin B, cost k (e j).val := by
      apply sum_congr rfl
      intro j _
      exact (cost_mod k _).symm
    _ = _ := e.sum_comp (fun j : Fin B => cost k j.val)

private theorem pair_sum (n : ℕ) (f : ℕ → ℕ) : (∑ i ∈ range (2*n), f i) = (∑ i ∈ range n, f (2*i)) + ∑ i ∈ range n, f (2*i+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,sum_range_succ];ring

/-- The total weight on all classes modulo 4^k is exactly 31^k. -/
theorem cost_total (k : ℕ) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    let weight := fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)
    let cost := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => weight y * f (jump y))
    (∑ n ∈ range (4^k), cost k n) = 31^k := by
  dsimp -beta -iota -proj only
  induction k with
  | zero => decide
  | succ k ih =>
    let B := 4^k
    have c3 : (4^k).Coprime 3 := Nat.Coprime.pow_left _ (by decide : Nat.Coprime 4 3)
    have ev (j : ℕ) : (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => (fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) y * f ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) y))) (k+1) (2*j) = 10*(Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => (fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) y * f ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) y))) k (3*j) := by simp
    have oa (j : ℕ) : (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => (fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) y * f ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) y))) (k+1) (4*j+1) = 7*(Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => (fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) y * f ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) y))) k (3*j+1) := by
      simp [show (4*j+1)%2 ≠ 0 by omega,show (4*j+1)/4=j by omega]
    have ob (j : ℕ) : (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => (fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) y * f ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) y))) (k+1) (4*j+3) = 4*(Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => (fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) y * f ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) y))) k (j+1) := by
      simp [show (4*j+3)%2 ≠ 0 by omega,show (4*j+3)/4=j by omega]
    have evsum : (∑ j ∈ range (2*B), (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => (fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) y * f ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) y))) k (3*j)) = 2*31^k := by
      rw [two_mul,sum_range_add]
      have hh (j : ℕ) : 3*(B+j)=3*j+3*B := by ring
      simp_rw [hh]
      rw [triple_sum k 3 (3*B) c3]
      have h := triple_sum k 3 0 c3
      simp only [add_zero] at h
      rw [h,ih];omega
    rw [show 4^(k+1) = 2*(2*B) by dsimp [B];ring,pair_sum]
    simp_rw [ev]
    rw [←mul_sum,evsum,pair_sum B (fun j => (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => (fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) y * f ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) y))) (k+1) (2*j+1))]
    simp only [show ∀ j : ℕ, 2*(2*j)+1=4*j+1 by intro j;omega,
      show ∀ j : ℕ, 2*(2*j+1)+1=4*j+3 by intro j;omega,oa,ob,←mul_sum]
    have h := triple_sum k 1 1 (by simp)
    simp only [one_mul] at h
    rw [triple_sum k 3 1 c3,h,ih,pow_succ];ring

/-- A block contains at most 31^k/8^k classes with cost at least 8^k. -/
theorem heavy_count (k : ℕ) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    let weight := fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)
    let cost := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => weight y * f (jump y))
    ((range (4^k)).filter (fun n => 8^k ≤ cost k n)).card * 8^k ≤ 31^k := by
  intro jump weight cost
  let S := (range (4^k)).filter (fun n => 8^k ≤ cost k n)
  calc
    S.card * 8^k = ∑ _ ∈ S, 8^k := by simp
    _ ≤ ∑ n ∈ S, cost k n := sum_le_sum (fun n hn => (mem_filter.mp hn).2)
    _ ≤ ∑ n ∈ range (4^k), cost k n := sum_le_sum_of_subset (filter_subset ..)
    _ = _ := cost_total k

private theorem height_step {n : ℕ} (hn : 9 ≤ n) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    let weight := fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)
    64*(jump n-1) ≤ weight n ^ 2*(n-1) := by
  dsimp -beta -iota -proj only
  dsimp only [jump_def,weight_def]
  split
  · omega
  · split <;> omega

private theorem height_iter (n k : ℕ) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    let weight := fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)
    let cost := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => weight y * f (jump y))
    ∀ (high : ∀ i < k, 9 ≤ jump^[i] n), 64^k*(jump^[k] n-1) ≤ cost k n ^ 2*(n-1) := by
  dsimp -beta -iota -proj only
  intro high
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have hs := height_step (n := n) (high 0 (by omega))
    have h := ih ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) n) (fun i hi => by simpa [Function.iterate_succ_apply] using high (i+1) (by omega))
    rw [Function.iterate_succ_apply,cost_succ,pow_succ,mul_pow]
    calc
      _ = 64*(64^k*((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1)^[k] ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) n)-1)) := by ring
      _ ≤ 64*((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => (fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) y * f ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) y))) k ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) n)^2*((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) n-1)) := Nat.mul_le_mul_left _ h
      _ = (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => (fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) y * f ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) y))) k ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) n)^2*(64*((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) n-1)) := by ring
      _ ≤ (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => (fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) y * f ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) y))) k ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) n)^2*((fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) n^2*(n-1)) := Nat.mul_le_mul_left _ hs
      _ = _ := by ring

theorem heavy_of_no_drop (n k : ℕ) (hn : 9 ≤ n) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    let weight := fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)
    let cost := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => weight y * f (jump y))
    ∀ (h : ∀ i ≤ k, n ≤ jump^[i] n), 8^k ≤ cost k (n%4^k) := by
  dsimp -beta -iota -proj only
  intro h
  rw [cost_mod]
  have hh := height_iter n k (fun i hi => hn.trans (h i hi.le))
  have bound := (Nat.mul_le_mul_left (64^k) (Nat.sub_le_sub_right (h k le_rfl) 1)).trans hh
  have hpow := Nat.le_of_mul_le_mul_right bound (by omega : 0 < n-1)
  rw [show 64^k = (8^k)^2 by rw [←pow_mul, Nat.mul_comm, pow_mul]; rfl] at hpow
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hpow

private theorem jump_pos {n : ℕ} (hn : 0 < n) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    0 < jump n := by
  dsimp -beta -iota -proj only
  rw [jump_def];split_ifs <;> omega

private theorem physical {n : ℕ} (hn : 0 < n) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    ∃ t : ℕ, 0<t ∧ t≤2 ∧ step^[t] (4*n-2)=4*jump n-2 := by
  dsimp -beta -iota -proj only
  by_cases h : n%2=0
  · refine ⟨2,by decide,by decide,?_⟩
    change step (step (4*n-2)) = _
    have h₁ : step (4*n-2)=n-1 := by simp only [step]; split_ifs <;> omega
    rw [h₁,jump_def,if_pos h]
    simp only [step];split_ifs <;> omega
  · by_cases hh : n%4=1
    · refine ⟨2,by decide,by decide,?_⟩
      change step (step (4*n-2)) = _
      have h₁ : step (4*n-2)=n-1 := by simp only [step];split_ifs <;> omega
      rw [h₁,jump_def,if_neg h,if_pos hh]
      simp only [step];split_ifs <;> omega
    · refine ⟨1,by decide,by decide,?_⟩
      change step (4*n-2)=_
      rw [jump_def,if_neg h,if_neg hh]
      simp only [step];split_ifs <;> omega

private theorem simulate (k n : ℕ) (hn : 0<n) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    ∃ t : ℕ, t≤2*k ∧ step^[t] (4*n-2) = 4*jump^[k] n-2 := by
  intro jump
  induction k generalizing n with
  | zero => exact ⟨0,by omega,rfl⟩
  | succ k ih =>
    obtain ⟨s,_,hsize,hs⟩ := physical hn
    obtain ⟨t,hlim,ht⟩ := ih _ (jump_pos hn)
    exact ⟨t+s,by omega,by rw [Function.iterate_add_apply,hs,Function.iterate_succ_apply,ht]⟩

private theorem small (n : ℕ) (h₀ : 0<n) (h₁ : n < 9) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    ∃ k : ℕ, jump^[k] n=1 := by
  intro jump
  interval_cases n
  all_goals first | exact ⟨0,by decide⟩ | exact ⟨1,by decide⟩ | exact ⟨2,by decide⟩ |
    exact ⟨3,by decide⟩ | exact ⟨5,by decide⟩ | exact ⟨6,by decide⟩ | exact ⟨7,by decide⟩

/-- An explicit residue cover for all starts with no strict descent by time k. -/
theorem no_drop_cover (k : ℕ) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    ∃ E : Finset ℕ, E ⊆ range (4^k) ∧ E.card*8^k ≤ 31^k ∧
    ∀ n : ℕ, 9 ≤ n → (∀ i ≤ k, n ≤ jump^[i] n) → n%4^k ∈ E := by
  intro jump
  refine ⟨_,filter_subset ..,heavy_count k,?_⟩
  intro n hn h
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),heavy_of_no_drop _ _ hn h⟩

theorem cover_146 :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    ∃ E : Finset ℕ, E ⊆ range (4^146) ∧ 100*E.card < 4^146 ∧
    ∀ n : ℕ, 9 ≤ n → (∀ i ≤ 146, n ≤ jump^[i] n) → n%4^146 ∈ E := by
  intro jump
  obtain ⟨E,hE,hc,hn⟩ := no_drop_cover 146
  refine ⟨E,hE,?_,hn⟩
  have h := Nat.mul_le_mul_left 100 hc
  have g : 100*31^146 < 4^146*8^146 := by decide +kernel
  rw [←Nat.mul_assoc] at h
  exact Nat.lt_of_mul_lt_mul_right (h.trans_lt g)

/-- If the odd-return orbit of the first odd value of an even start 2m
stays above that even start, its weight is at least half the threshold. -/
private theorem cost_from_even {m k : ℕ} (hm : 8 ≤ m)
    (h : ∀ i ≤ k, m+1 ≤ (fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1)^[i] (3*m+1)) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    let weight := fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)
    let cost := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => weight y * f (jump y))
    8^k ≤ 2*cost k (3*m+1) := by
  dsimp -beta -iota -proj only
  have hh := height_iter (3*m+1) k (fun i hi => by have := h i hi.le;omega)
  have hend : m ≤ (fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1)^[k] (3*m+1)-1 := by have := h k le_rfl;omega
  have hmul := (Nat.mul_le_mul_left (64^k) hend).trans hh
  rw [show 3*m+1-1=3*m by omega,←Nat.mul_assoc] at hmul
  have hc := Nat.le_of_mul_le_mul_right hmul (show 0 < m by omega)
  rw [show 64^k = (8^k)^2 by rw [←pow_mul, Nat.mul_comm, pow_mul];rfl] at hc
  apply (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp
  nlinarith only [hc,Nat.zero_le ((Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => (fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) y * f ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) y))) k (3*m+1)^2)]

private theorem class_cover (d k M : ℕ) (mpos : 0 < M) (cp : M.Coprime 3) (eqB : 4^k=128*M) : ∃ S : Finset ℕ, S ⊆ range M ∧ S.card * 8^k ≤ 2*31^k ∧
    ∀ j : ℕ, 8 ≤ 128*j+d → j%M ∉ S →
      ∃ t ≤ 2*k+1, step^[t] (4*(128*j+d)) < 4*(128*j+d) := by
  let B := 4^k
  let f (j : ℕ) := (384*j+3*d+1)%B
  let E := (range B).filter (fun r => 8^k ≤ 2*(Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => (fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) y * f ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) y))) k r)
  let S := (range M).filter (fun j => f j ∈ E)
  have incl : S ⊆ range M := filter_subset ..
  have inject : Set.InjOn f (S : Set ℕ) := by
    intro i hi j hj he
    have h : 384*i+(3*d+1) ≡ 384*j+(3*d+1) [MOD B] := by simpa only [←Nat.add_assoc] using (show 384*i+3*d+1 ≡ 384*j+3*d+1 [MOD B] from he)
    have hh := h.add_right_cancel' (3*d+1)
    change 384*i ≡ 384*j [MOD 4^k] at hh
    rw [eqB,show 384=128*3 by decide,Nat.mul_assoc,Nat.mul_assoc] at hh
    have h₃ := Nat.ModEq.mul_left_cancel' (by decide : 128≠0) hh
    exact (h₃.cancel_left_of_coprime cp).eq_of_lt_of_lt (mem_range.mp (incl hi)) (mem_range.mp (incl hj))
  have cardle := card_le_card_of_injOn f (show Set.MapsTo f (S : Set ℕ) (E : Set ℕ) from fun j hj => (mem_filter.mp hj).2) inject
  have hmass : E.card*8^k ≤ 2*31^k := by
    calc E.card*8^k = ∑ _ ∈ E, 8^k := by simp
         _ ≤ ∑ n ∈ E, 2*(Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => (fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) y * f ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) y))) k n := sum_le_sum (fun n hn => (mem_filter.mp hn).2)
         _ ≤ ∑ n ∈ range B, 2*(Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => (fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) y * f ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) y))) k n := sum_le_sum_of_subset (filter_subset ..)
         _ = _ := by rw [←mul_sum,cost_total]
  have hlim := (Nat.mul_le_mul_right (8^k) cardle).trans hmass
  refine ⟨S,incl,hlim,?_⟩
  intro j hm hout
  let m := 128*j+d
  have ht : f (j%M)=f j := by
    have hj : j%M ≡ j [MOD M] := Nat.mod_modEq _ _
    have hh := (hj.mul_left 3).mul_left' 128
    rw [←Nat.mul_assoc,←Nat.mul_assoc,←eqB] at hh
    exact (hh.add_right (3*d)).add_right 1
  have low : ¬ 8^k ≤ 2*(Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => (fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) y * f ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) y))) k (3*m+1) := by
    intro high
    apply hout
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ mpos),?_⟩
    rw [ht]
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (Nat.mod_lt _ (by dsimp [B];positivity)),?_⟩
    change 8^k ≤ 2*(Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => (fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) y * f ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) y))) k ((384*j+3*d+1)%4^k)
    rw [cost_mod,show 384*j+3*d+1=3*m+1 by dsimp [m];ring]
    exact high
  have drop : ∃ i ≤ k, (fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1)^[i] (3*m+1) < m+1 := by
    by_contra! h
    exact low (cost_from_even hm h)
  obtain ⟨i,hi,hs⟩ := drop
  obtain ⟨t,htime,hraw⟩ := simulate i (3*m+1) (by omega)
  refine ⟨t+1,by omega,?_⟩
  change step^[t+1] (4*m) < 4*m
  have hfirst : step (4*m)=4*(3*m+1)-2 := by simp only [step];split_ifs <;> omega
  rw [Function.iterate_succ_apply,hfirst,hraw]
  omega


/-- Within each even class modulo 256, more than 99 percent of the classes
of j modulo 2^653 guarantee descent of 256j+2d within 661 original steps,
uniformly for starts at least 16. The formal state stores twice the value. -/
theorem even_class_descent (d : ℕ) : ∃ S : Finset ℕ, S ⊆ range (2^653) ∧ 100*S.card < 2^653 ∧
    ∀ j : ℕ, 8 ≤ 128*j+d → j%2^653 ∉ S →
      ∃ t ≤ 661, step^[t] (4*(128*j+d)) < 4*(128*j+d) := by
  have cp := Nat.Coprime.pow_left 653 (by decide : Nat.Coprime 2 3)
  obtain ⟨S,hS,hlim,h⟩ := class_cover d 330 (2^653) (by decide +kernel) cp (by decide +kernel)
  have hnum : 100*(2*31^330) < 2^653*8^330 := by decide +kernel
  have scaled := (Nat.mul_le_mul_left 100 hlim).trans_lt hnum
  rw [←Nat.mul_assoc] at scaled
  exact ⟨S,hS,Nat.lt_of_mul_lt_mul_right scaled,h⟩

private theorem branch_coeff (n : ℕ) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    ∃ a d b : ℕ, a ≤ 3 ∧ a%2=1 ∧ d ≤ 4 ∧ d%2=0 ∧
    0 < d ∧ b ≤ 1 ∧ d*jump n=a*n+b := by
  dsimp -beta -iota -proj only
  by_cases h : n%2=0
  · exact ⟨3,2,0,by rw [jump_def,if_pos h];omega⟩
  · by_cases hh : n%4=1
    · exact ⟨3,4,1,by rw [jump_def,if_neg h,if_pos hh];omega⟩
    · exact ⟨1,4,1,by rw [jump_def,if_neg h,if_neg hh];omega⟩

private theorem affine (n k : ℕ) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    ∃ A D C : ℕ, A%2=1 ∧ 0<D ∧ D≤4^k ∧
    (0<k → D%2=0) ∧ C+3^k ≤ 4^k ∧ D*jump^[k] n=A*n+C := by
  intro jump
  induction k with
  | zero => exact ⟨1,1,0,by simp⟩
  | succ k ih =>
    obtain ⟨A,D,C,hA,hD,dc,_,cc,eq⟩ := ih
    obtain ⟨a,d,b,ha,hao,hd,hde,dp,hb,js⟩ := branch_coeff (jump^[k] n)
    refine ⟨a*A,d*D,a*C+b*D,?_,Nat.mul_pos dp hD,?_,?_,?_,?_⟩
    · rw [Nat.mul_mod,hao,hA]
    · rw [pow_succ'];exact Nat.mul_le_mul hd dc
    · intro _;rw [Nat.mul_mod,hde];simp
    · have c := Nat.mul_le_mul_right C ha
      have z := Nat.mul_le_mul hb dc
      simp only [one_mul] at z
      rw [pow_succ,pow_succ];omega
    · rw [Function.iterate_succ_apply']
      calc (d*D)*jump (jump^[k] n) = D*(d*jump (jump^[k] n)) := by ring
           _ = a*(D*jump^[k] n)+b*D := by rw [js];ring
           _ = _ := by rw [eq];ring

theorem cycle_bound {n k : ℕ} (hn : 0<n) (hk : 0<k) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    ∀ (h : jump^[k] n=n), n+3^k ≤ 4^k := by
  intro jump h
  obtain ⟨A,D,C,hA,_,_,hD,hC,eq⟩ := affine n k
  rw [h] at eq
  have neq : D ≠ A := by have := hD hk;omega
  have hle : A ≤ D := Nat.le_of_mul_le_mul_right (show A*n ≤ D*n by omega) hn
  have := Nat.mul_le_mul_right n (show A+1 ≤ D by omega)
  rw [Nat.add_mul,one_mul] at this
  omega

private theorem short_cycle {n k : ℕ} (hn : 1<n) (hk : 0<k) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    ∀ (h : jump^[k] n=n), 5<k := by
  intro jump h
  by_contra! hshort
  have hb := cycle_bound (by omega) hk h
  have leq : 4^k ≤ 4^5 := Nat.pow_le_pow_right (by decide) hshort
  have check : ∀ x ∈ Icc 2 1024, ∀ j ∈ Icc 1 5, jump^[j] x ≠ x := by decide +kernel
  exact check n (mem_Icc.mpr ⟨by omega,(Nat.le_add_right n _).trans (hb.trans leq)⟩) k (mem_Icc.mpr ⟨hk,hshort⟩) h

/-- Exclude reachable cycles passing the period, height, and weight tests. -/
def H1 : Prop :=
  let J := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
  let w := fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)
  let W := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => w y * f (J y))
  ∀ n : ℕ, n%256 ∈ [2, 10, 18, 30, 34, 42, 58, 62, 74, 94, 98, 106, 122, 138, 154, 158, 162, 170, 186, 194, 198, 222, 226, 234, 250, 254] →
    ∀ t k : ℕ, let y := J^[t] (3*(n/2)+1)
               9 ≤ y → 5 < k → y+3^k ≤ 4^k → 8^k ≤ W k y → J^[k] y ≠ y

/-- On each relevant orbit the states passing every weight test are bounded. -/
def H2 : Prop :=
  let J := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
  let w := fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)
  let W := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => w y * f (J y))
  ∀ n : ℕ, n%256 ∈ [2, 10, 18, 30, 34, 42, 58, 62, 74, 94, 98, 106, 122, 138, 154, 158, 162, 170, 186, 194, 198, 222, 226, 234, 250, 254] →
    ∃ B : ℕ, ∀ t : ℕ,
      let y := J^[t] (3*(n/2)+1)
      (∀ k : ℕ, 8^k ≤ W k y) → y ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a401314_R3.H1 := by
  let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
  let weight := fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)
  let cost := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => weight y * f (jump y))
  classical
  intro hcyc hbound n hres
  change n%256 ∈ [2, 10, 18, 30, 34, 42, 58, 62, 74, 94, 98, 106, 122, 138, 154, 158, 162, 170, 186, 194, 198, 222, 226, 234, 250, 254] at hres
  have hEven : n%2=0 := by
    have table : ∀ j ∈ ([2, 10, 18, 30, 34, 42, 58, 62, 74, 94, 98, 106, 122, 138, 154, 158, 162, 170, 186, 194, 198, 222, 226, 234, 250, 254] : List ℕ), j%2=0 := by decide
    have hm := table _ hres
    omega
  let y := 3*(n/2)+1
  let o := fun t : ℕ => jump^[t] y
  have add (i j : ℕ) : jump^[i] (o j)=o (i+j) := (Function.iterate_add_apply ..).symm
  have reach : ∃ t : ℕ, o t=1 := by
    by_contra! bad
    have pos (t : ℕ) : 0 < o t := by
      induction t with
      | zero => dsimp [o,y];omega
      | succ t ih => simpa only [o,Function.iterate_succ_apply'] using jump_pos ih
    have large (t : ℕ) : 9 ≤ o t := by
      by_contra! hl
      obtain ⟨k,hk⟩ := small (o t) (pos _) hl
      rw [add] at hk
      exact bad _ hk
    have norep (i j : ℕ) (hij : i<j) (he : o i=o j) : False := by
      let k := j-i
      have hk : 0<k := by dsimp [k];omega
      have loop : jump^[k] (o i)=o i := by rw [add,show k+i=j by dsimp [k];omega,←he]
      have hh := height_iter (o i) k (fun a _ => by rw [add];exact large _)
      rw [loop] at hh
      have hpow := Nat.le_of_mul_le_mul_right hh (by have := large i;omega : 0<o i-1)
      rw [show 64^k=(8^k)^2 by rw [←pow_mul,Nat.mul_comm,pow_mul];rfl] at hpow
      exact hcyc n hres i k (large i) (short_cycle (by have := large i;omega) hk loop)
        (cycle_bound (pos _) hk loop) ((Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp hpow) loop
    have inject : Function.Injective o := by
      intro i j he
      rcases lt_trichotomy i j with h | h | h
      · exact (norep _ _ h he).elim
      · exact h
      · exact (norep _ _ h he.symm).elim
    obtain ⟨B,hB⟩ := hbound n hres
    have finite : (o ⁻¹' Set.Iic B).Finite := (Set.finite_Iic B).preimage inject.injOn
    obtain ⟨L,hL⟩ := finite.bddAbove
    let P (u : ℕ) := ∃ t : ℕ, L < t ∧ o t=u
    have ex : ∃ u, P u := ⟨o (L+1),L+1,by omega,rfl⟩
    obtain ⟨t,ht,he⟩ := Nat.find_spec ex
    have heavy (k : ℕ) : 8^k ≤ cost k (o t) := by
      change 8^k ≤ (Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1) (fun _ f y => (fun y : ℕ => if y%2=0 then 10 else if y%4=1 then 7 else (4:ℕ)) y * f ((fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1) y))) k (o t)
      rw [←cost_mod k (o t)]
      apply heavy_of_no_drop _ _ (large t)
      intro i _
      rw [add,he]
      exact Nat.find_min' ex (show P (o (i+t)) from ⟨i+t,by omega,rfl⟩)
    have smallAt : t ∈ o ⁻¹' Set.Iic B := hB t heavy
    exact (ht.not_ge (hL smallAt))
  obtain ⟨t,ht⟩ := reach
  obtain ⟨u,_,hu⟩ := simulate t y (by dsimp [y];omega)
  change step^[u] (4*y-2)=4*o t-2 at hu
  rw [ht] at hu
  have first : step (2*n)=4*y-2 := by
    dsimp [step,y]
    split_ifs <;> omega
  exact ⟨u+1,by rw [Function.iterate_succ_apply,first];exact hu⟩

private theorem extract_path (t n : ℕ) (hn : 0<n) (h : step^[t] (4*n-2)=2) :
    let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
    ∃ k : ℕ, jump^[k] n=1 := by
  intro jump
  induction t using Nat.strong_induction_on generalizing n with
  | h t ih =>
    by_cases ht : t=0
    · subst t
      change 4*n-2=2 at h
      exact ⟨0,by change n=1;omega⟩
    by_cases h₁ : t=1
    · subst t
      change step (4*n-2)=2 at h
      have e : step (4*n-2)=n-1 := by simp only [step];split_ifs <;> omega
      rw [e] at h
      exact small n hn (by omega)
    obtain ⟨s,hs,hs',hp⟩ := physical hn
    have eq : t-s+s=t := by omega
    have ht' : step^[t-s] (4*jump n-2)=2 := by
      rw [←hp,←Function.iterate_add_apply,eq,h]
    obtain ⟨k,hk⟩ := ih (t-s) (by omega) (jump n) (jump_pos hn) ht'
    exact ⟨k+1,by rwa [Function.iterate_succ_apply]⟩

/-- Both remaining obligations are necessary as well as sufficient. -/
theorem necessary (h : OMA.R_oeis_a401314_R3.H1) : H1 ∧ H2 := by
  let jump := fun y : ℕ => if y%2=0 then 3*(y/2) else if y%4=1 then 3*(y/4)+1 else y/4+1
  classical
  have normalized (n : ℕ) (hn : n%256 ∈ [2, 10, 18, 30, 34, 42, 58, 62, 74, 94, 98, 106, 122, 138, 154, 158, 162, 170, 186, 194, 198, 222, 226, 234, 250, 254]) :
      ∃ k : ℕ, jump^[k] (3*(n/2)+1)=1 := by
    have table : ∀ j ∈ ([2, 10, 18, 30, 34, 42, 58, 62, 74, 94, 98, 106, 122, 138, 154, 158, 162, 170, 186, 194, 198, 222, 226, 234, 250, 254] : List ℕ), j%2=0 := by decide
    have hEven := table _ hn
    obtain ⟨t,ht⟩ := h n hn
    cases t with
    | zero =>
      change 2*n=2 at ht
      omega
    | succ t =>
      rw [Function.iterate_succ_apply] at ht
      have e : step (2*n) = 4*(3*(n/2)+1)-2 := by simp only [step];split_ifs <;> omega
      rw [e] at ht
      exact extract_path t _ (by omega) ht
  have fixed : jump 1=1 := by decide
  have after {y K t : ℕ} (hit : jump^[K] y=1) (ht : K≤t) : jump^[t] y=1 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.add_comm,Function.iterate_add_apply,hit]
    exact Function.iterate_fixed (f := jump) fixed j
  constructor
  · intro n hn t k v hv hk _ _ loop
    obtain ⟨K,hit⟩ := normalized n hn
    have again (j : ℕ) : jump^[j*k] v=v := by
      induction j with
      | zero => simp
      | succ j ih => rw [Nat.succ_mul,Function.iterate_add_apply,loop,ih]
    have hbig : K ≤ K*k+t := by
      have := Nat.le_mul_of_pos_right K (show 0<k by omega)
      omega
    have eq := after hit hbig
    rw [Function.iterate_add_apply] at eq
    change jump^[K*k] v=1 at eq
    rw [again] at eq
    omega
  · intro n hn
    obtain ⟨K,hit⟩ := normalized n hn
    let o := fun t : ℕ => jump^[t] (3*(n/2)+1)
    refine ⟨1+∑ i ∈ range K, o i,?_⟩
    intro t v _
    change o t ≤ _
    by_cases ht : K ≤ t
    · have hv : o t=1 := after hit ht
      omega
    · have H := single_le_sum (f := o) (fun i _ => Nat.zero_le (o i)) (mem_range.mpr (by omega : t<K))
      omega

end OMA.R_oeis_a401314_R3_H1_R1
