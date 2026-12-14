import OMAReductions.R_oeis_a370394_R1_H2_R1_H2_R1

namespace TernarySlope
open Nat Finset OMA.S_oeis_a370394

private def c (n : ℕ) := if n%2=1 then 5 else 1
private def g (n : ℕ) := (c n*n+n%2)/3
private def weight : ℕ → ℕ → ℕ
  | 0,_ => 1
  | k+1,n => c n*weight k (g n)

private theorem realized (k n : ℕ) : ∃ j : ℕ, f^[j] n=g^[k] n := by
  have one (v : ℕ) : ∃ d : ℕ, f^[d] v=g v := by
    by_cases h : v%2=1
    · refine ⟨2,?_⟩
      have hu : (5*v+1)%2=0 := by omega
      simp [Function.iterate_succ_apply,f,g,c,h,hu]
    · refine ⟨1,?_⟩
      have he : v%2=0 := by omega
      simp [f,g,c,he]
  induction k generalizing n with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨j,hj⟩ := one n
    obtain ⟨s,hs⟩ := ih (g n)
    exact ⟨s+j,by rw [Function.iterate_add_apply,hj,hs,Function.iterate_succ_apply]⟩

end TernarySlope
namespace TernarySlope
open Nat OMA.S_oeis_a370394

private def odds : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,n => n%2+odds k (g n)

private theorem odds_sum (k n : ℕ) : odds k n = ∑ i ∈ Finset.range k, (g^[i] n)%2 := by
  induction k generalizing n with
  | zero => simp [odds]
  | succ k ih =>
    rw [odds,Finset.sum_range_succ',ih]
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
    omega

private theorem weight_odds (k n : ℕ) : weight k n=5^(odds k n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [weight,odds,pow_add,ih]
    suffices c n=5^(n%2) by rw [this]
    by_cases h : n%2=1
    · simp [c,h]
    · have he : n%2=0 := by omega
      simp [c,he]

private theorem scaled_step (M n : ℕ) (hM : 2≤M) (hn : M≤n) :
    c n*(M-2)*n ≤ (3*M)*g n ∧ (3*M)*g n ≤ c n*(M+1)*n := by
  have hfloor := Nat.div_add_mod (c n*n+n%2) 3
  change 3*g n+(c n*n+n%2)%3=c n*n+n%2 at hfloor
  have hr := Nat.mod_lt (c n*n+n%2) (by decide : 0<3)
  have low : c n*n≤3*g n+2 := by omega
  have high : 3*g n≤c n*n+1 := by omega
  have h0 : M-2+2=M := by omega
  have hc : 1≤c n := by unfold c;split <;> decide
  have hnc : M≤c n*n := hn.trans (Nat.le_mul_of_pos_left n hc)
  have h1 := Nat.mul_le_mul_left M low
  have h2 := Nat.mul_le_mul_left M high
  constructor
  · nlinarith only [h1,hnc,congrArg (fun z => z*(c n*n)) h0]
  · nlinarith only [h2,hnc]

/-- The product squeeze follows the actual odd count and only needs the
lower bound on the visited points before the final point. -/
theorem orbit_squeeze (M k n : ℕ) (hM : 2≤M) (hn : ∀ i<k, M≤g^[i] n) :
    weight k n*(M-2)^k*n ≤ (3*M)^k*g^[k] n ∧
    (3*M)^k*g^[k] n ≤ weight k n*(M+1)^k*n := by
  induction k generalizing n with
  | zero => simp [weight]
  | succ k ih =>
    have step := scaled_step M n hM (hn 0 (Nat.zero_lt_succ k))
    have hind :=  ih (g n) (fun i hi => by simpa only [Function.iterate_succ_apply] using hn (i+1) (by omega))
    have L := Nat.mul_le_mul_left (3*M) hind.1
    have U := Nat.mul_le_mul_left (3*M) hind.2
    have lower := Nat.mul_le_mul_left (weight k (g n)*(M-2)^k) step.1
    have upper := Nat.mul_le_mul_left (weight k (g n)*(M+1)^k) step.2
    simp only [weight,pow_succ,Function.iterate_succ_apply]
    constructor
    · nlinarith only [L,lower]
    · nlinarith only [U,upper]

/-- Every cycle entirely above one million satisfies two adjacent Farey
bounds on its odd-step count and has length at least 1213. -/
theorem cycle_restriction (k z : ℕ) (hk : 0<k) (hz : ∀ i<k, 1000000≤g^[i] z)
    (hcycle : g^[k] z=z) :
    671*k<983*odds k z ∧ 230*odds k z<157*k ∧ 1213≤k := by
  let s := odds k z
  have zp : 0<z := by have := hz 0 hk; simp only [Function.iterate_zero_apply] at this;omega
  obtain ⟨hl,hu⟩ := orbit_squeeze 1000000 k z (by decide) hz
  rw [hcycle,weight_odds] at hl hu
  have l : 5^s*999998^k≤3000000^k := Nat.le_of_mul_le_mul_right hl zp
  have u : 3000000^k≤5^s*1000001^k := Nat.le_of_mul_le_mul_right hu zp
  have hLo : (5:ℕ)^671*1000001^983 < 3000000^983 := by decide +kernel
  have hHi : (3000000:ℕ)^230 < 5^157*999998^230 := by decide +kernel
  have A : 671*k<983*s := by
    by_contra! h
    have h1 := Nat.pow_lt_pow_left hLo hk.ne'
    have h2 := pow_le_pow_left' u 983
    simp only [mul_pow,←pow_mul] at h1 h2
    have hh : s*983≤671*k := by omega
    have h3 := Nat.mul_le_mul_right (1000001^(983*k)) (pow_le_pow_right' (by decide : 1≤(5:ℕ)) hh)
    rw [Nat.mul_comm k 983] at h2
    omega
  have B : 230*s<157*k := by
    by_contra! h
    have h1 := Nat.pow_lt_pow_left hHi hk.ne'
    have h2 := pow_le_pow_left' l 230
    simp only [mul_pow,←pow_mul] at h1 h2
    have hh : 157*k ≤ s*230 := by omega
    have h3 := Nat.mul_le_mul_right (999998^(230*k)) (pow_le_pow_right' (by decide : 1≤(5:ℕ)) hh)
    rw [Nat.mul_comm k 230] at h2
    omega
  exact ⟨A,B,by omega⟩

end TernarySlope
namespace TernarySlope
open OMA.S_oeis_a370394

private def residual (q : ℕ) : Prop := q%27 ∈ ([5,6,10,14,17,20,23] : List ℕ)
private instance (q : ℕ) : Decidable (residual q) :=
  inferInstanceAs (Decidable (q%27 ∈ ([5,6,10,14,17,20,23] : List ℕ)))

private def dropsWithin (n : ℕ) : ℕ → ℕ → Bool
  | 0,z => decide (z<n)
  | fuel+1,z => if z<n then true else dropsWithin n fuel (g z)

private theorem drops_sound {n z t : ℕ} (h : dropsWithin n t z = true) :
    ∃ k : ℕ, g^[k] z<n := by
  induction t generalizing z with
  | zero => exact ⟨0,of_decide_eq_true h⟩
  | succ t ih =>
    simp only [dropsWithin] at h
    split at h
    · rename_i hz; exact ⟨0,hz⟩
    · obtain ⟨k,hk⟩ := ih h
      exact ⟨k+1,by simpa only [Function.iterate_succ_apply] using hk⟩

private theorem low_table : ∀ q : Fin 2058, residual q.val →
    dropsWithin (486*q.val+135) 28 (486*q.val+135) = true := by decide +kernel

private theorem low_drop {q : ℕ} (hq : residual q) (hl : 486*q+135<1000000) :
    ∃ k : ℕ, g^[k] (486*q+135)<486*q+135 :=
  drops_sound (low_table ⟨q,by omega⟩ hq)

end TernarySlope

namespace OMA.R_oeis_a370394_R1_H2_R1_H2_R1_H1_R1
open OMA.S_oeis_a370394 TernarySlope Filter

/-- A high periodic orbit with period and odd count in the residual Farey
interval must visit a point below one million in at most one circuit. -/
def H1 : Prop :=
  let G : ℕ → ℕ := fun x => ((if x%2=1 then 5 else 1)*x+x%2)/3
  ∀ z k : ℕ, 1000000≤z → 1213≤k →
  let s := ∑ i ∈ Finset.range k, (G^[i] z)%2
  671*k<983*s → 230*s<157*k → G^[k] z=z → ∃ i<k, G^[i] z<1000000

/-- In a divergent accelerated orbit starting in one of the seven classes,
find a prefix whose odd count falls below the explicit product bound. -/
def H2 : Prop :=
  let G : ℕ → ℕ := fun x => ((if x%2=1 then 5 else 1)*x+x%2)/3
  ∀ q : ℕ, q%27 ∈ ([5,6,10,14,17,20,23] : List ℕ) →
  let n := 486*q+135
  1000000≤n → Tendsto (fun i : ℕ => G^[i] n) atTop atTop →
  ∃ k : ℕ, 5^(∑ i ∈ Finset.range k, (G^[i] n)%2)*(n+1)^k < (3*n)^k

theorem main : H1 → H2 → OMA.R_oeis_a370394_R1_H2_R1_H2_R1.H1 := by
  intro hcycle hdiv q hq
  let n := 486*q+135
  change ∃ j : ℕ, f^[j] n<n
  by_contra! hbad
  have never (i : ℕ) : n≤g^[i] n := by
    obtain ⟨j,hj⟩ := realized i n
    simpa only [hj] using hbad j
  have hn : 1000000≤n := by
    by_contra! h
    obtain ⟨k,hk⟩ := low_drop hq h
    exact hk.not_ge (never k)
  let v : ℕ → ℕ := fun i => g^[i] n
  by_cases hinj : Function.Injective v
  · obtain ⟨k,hk⟩ := hdiv q hq hn hinj.nat_tendsto_atTop
    have H := (orbit_squeeze n k n (by omega) (fun i _ => never i)).2
    rw [weight_odds,odds_sum] at H
    have hmult := Nat.mul_le_mul_left ((3*n)^k) (never k)
    exact hk.not_ge (Nat.le_of_mul_le_mul_right (hmult.trans H) (by omega))
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨i,j,hs,hne⟩ := hinj
    have pair : ∃ i d : ℕ, 0<d ∧ v (d+i)=v i := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact ⟨i,j-i,by omega,by simpa only [Nat.sub_add_cancel h.le] using hs.symm⟩
      · exact ⟨j,i-j,by omega,by simpa only [Nat.sub_add_cancel h.le] using hs⟩
    obtain ⟨b,d,hd,heq⟩ := pair
    have he : g^[d] (v b)=v b := by simpa only [v,Function.iterate_add_apply] using heq
    have floorAt (i : ℕ) : 1000000≤g^[i] (v b) :=
      hn.trans (by simpa only [v,Function.iterate_add_apply] using never (i+b))
    obtain ⟨hl,hu,hlen⟩ := cycle_restriction d (v b) hd (fun i _ => floorAt i) he
    obtain ⟨i,_,hi⟩ := hcycle (v b) d (hn.trans (never b)) hlen (by simpa only [odds_sum,show g = (fun x : ℕ => ((if x%2=1 then 5 else 1)*x+x%2)/3) from rfl] using hl) (by simpa only [odds_sum,show g = (fun x : ℕ => ((if x%2=1 then 5 else 1)*x+x%2)/3) from rfl] using hu) he
    exact hi.not_ge (floorAt i)

end OMA.R_oeis_a370394_R1_H2_R1_H2_R1_H1_R1
