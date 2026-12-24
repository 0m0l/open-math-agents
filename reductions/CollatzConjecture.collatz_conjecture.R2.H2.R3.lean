import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2

/-!
For positive multiplicative step weights, an eventual period with gain
at most one cannot create a new crossing beyond the first period. A
positive-gain period eventually creates a crossing. For Collatz, a visit
below 1000 enters the positive-gain 1-4-2 cycle. A high cycle has
3^o < 2^e <= (3001/1000)^o. The adjacent fractions 19/12 and 46/29
force at least 41 odd steps and 65 even steps. The residual asks for a
finite-window crossing on high periodic trajectories and an unrestricted
crossing on high escaping trajectories. Credit to @Twalways for R2.
-/

namespace CollatzRatioWindow

open Finset

theorem product_iterate_add {f : ℕ → ℕ} (w : ℕ → ℚ) (x a b : ℕ) :
    (∏ i ∈ range (a+b), w (f^[i] x)) =
      (∏ i ∈ range a, w (f^[i] x)) * ∏ i ∈ range b, w (f^[i] (f^[a] x)) := by
  rw [prod_range_add]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [Nat.add_comm a i,Function.iterate_add_apply]

theorem period_product_horizon {f : ℕ → ℕ} (w : ℕ → ℚ) (hw : ∀ a, 0 < w a)
    {n t p : ℕ} (hp : 0 < p) (hperiod : f^[t+p] n = f^[t] n) :
    let G (x m : ℕ) := ∏ i ∈ range m, w (f^[i] x)
    (∃ m, 1 < G n m) ↔ (∃ m < t+p, 1 < G n m) ∨ 1 < G (f^[t] n) p := by
  dsimp only
  let G (x m : ℕ) := ∏ i ∈ range m, w (f^[i] x)
  let x := f^[t] n
  let g := G x p
  change (∃ m, 1 < G n m) ↔ (∃ m < t+p, 1 < G n m) ∨ 1 < g
  have addGain (y a b : ℕ) : G y (a+b) = G y a*G (f^[a] y) b :=
    product_iterate_add w y a b
  have pos (x m : ℕ) : 0 < G x m := prod_pos (fun _ _ => hw _)
  have reset : f^[p] x = x := by rw [← Function.iterate_add_apply,Nat.add_comm]; exact hperiod
  have returns (k : ℕ) : f^[k*p] x = x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,Function.iterate_add_apply,reset,ih]
  have gpow (k : ℕ) : G x (k*p) = g^k := by
    induction k with
    | zero => simp [G]
    | succ k ih =>
      rw [Nat.succ_mul,addGain,returns,ih,pow_succ]
  have formula (k r : ℕ) : G n (t+(k*p+r)) = G n t*g^k*G x r := by
    rw [addGain,addGain,returns,gpow,mul_assoc]
  constructor
  · rintro ⟨m,hm⟩
    by_cases hfast : m < t+p
    · exact Or.inl ⟨m,hfast,hm⟩
    by_cases hg : 1 < g
    · exact Or.inr hg
    · let k := (m-t)/p
      let r := (m-t)%p
      have hr : r < p := Nat.mod_lt _ hp
      have hdecomp : k*p+r = m-t := by
        dsimp [k,r]
        rw [Nat.mul_comm,Nat.div_add_mod]
      have he : m = t+(k*p+r) := by omega
      have hpow : g^k ≤ 1 := pow_le_one₀ (pos x p).le (le_of_not_gt hg)
      refine Or.inl ⟨t+r,by omega,?_⟩
      rw [he,formula] at hm
      rw [addGain]
      have h := mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (pos n t).le hpow) (pos x r).le
      exact hm.trans_le h
  · rintro (⟨m,_,hm⟩ | hg)
    · exact ⟨m,hm⟩
    · obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/G n t) hg
      refine ⟨t+(k*p+0),?_⟩
      rw [formula]
      have hG0 : G x 0 = 1 := by simp [G]
      rw [hG0,mul_one,mul_comm]
      exact (div_lt_iff₀ (pos n t)).mp hk


end CollatzRatioWindow

namespace CollatzRatioWindow

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R2
open Finset

theorem collatz_product_counts (a b : ℚ) (n m : ℕ) :
    (∏ i ∈ range m, if collatzStep^[i] n%2=0 then a else b) =
      a^((range m).filter (fun i => collatzStep^[i] n%2=0)).card *
        b^((range m).filter (fun i => collatzStep^[i] n%2=1)).card := by
  calc
    _ = ∏ i ∈ range m, ((if collatzStep^[i] n%2=0 then a else 1) *
        (if collatzStep^[i] n%2=1 then b else 1)) := by
      apply prod_congr rfl
      intro i _
      by_cases h : collatzStep^[i] n%2=0
      · simp [h]
      · have hb : collatzStep^[i] n%2=1 := by omega
        simp [hb]
    _ = _ := by
      rw [prod_mul_distrib,← prod_filter,← prod_filter,prod_const,prod_const]

theorem even_add_odd (n m : ℕ) :
    ((range m).filter (fun i => collatzStep^[i] n%2=0)).card +
      ((range m).filter (fun i => collatzStep^[i] n%2=1)).card = m := by
  have h := Finset.card_filter_add_card_filter_not (s := range m)
    (fun i => collatzStep^[i] n%2=0)
  rw [card_range] at h
  have he : (range m).filter (fun i => ¬ collatzStep^[i] n%2=0) =
      (range m).filter (fun i => collatzStep^[i] n%2=1) := by
    ext i
    simp only [mem_filter]
    have hmod := Nat.mod_lt (collatzStep^[i] n) (by decide : 0 < 2)
    aesop
  rwa [he] at h

theorem ratio_iff_product (n m : ℕ) :
    let e := ((range m).filter (fun i => collatzStep^[i] n%2=0)).card
    let o := ((range m).filter (fun i => collatzStep^[i] n%2=1)).card
    (3001^o < 2^e*1000^o) ↔
      (1 : ℚ) < ∏ i ∈ range m, if collatzStep^[i] n%2=0 then 2 else 1000/3001 := by
  dsimp only
  rw [collatz_product_counts,div_pow,← mul_div_assoc,lt_div_iff₀ (by positivity),one_mul]
  exact_mod_cast Iff.rfl

theorem high_prefix_upper (x m : ℕ) (hhigh : ∀ i < m, 1000 ≤ collatzStep^[i] x) :
    (∏ i ∈ range m, if collatzStep^[i] x%2=0 then (2 : ℚ) else 1000/3001) *
      (collatzStep^[m] x : ℚ) ≤ x := by
  induction m with
  | zero => simp
  | succ m ih =>
    specialize ih (fun i hi => hhigh i (by omega))
    let y := collatzStep^[m] x
    have step : (if y%2=0 then (2 : ℚ) else 1000/3001)*(collatzStep y : ℚ) ≤ y := by
      by_cases h : y%2=0
      · rw [if_pos h,collatzStep_even h]
        have he : 2*(y/2)=y := by omega
        exact_mod_cast he.le
      · rw [if_neg h,collatzStep_odd (by omega)]
        have hy : (1000 : ℚ) ≤ y := by exact_mod_cast hhigh m (by omega)
        push_cast
        linarith
    have hpos : 0 ≤ ∏ i ∈ range m, if collatzStep^[i] x%2=0 then (2 : ℚ) else 1000/3001 :=
      prod_nonneg (fun i _ => by split <;> norm_num)
    rw [prod_range_succ,Function.iterate_succ_apply',mul_assoc]
    exact (mul_le_mul_of_nonneg_left step hpos).trans ih

theorem lower_gain_of_odd (x m : ℕ) :
    (x : ℚ) ≤ (∏ i ∈ range m, if collatzStep^[i] x%2=0 then (2 : ℚ) else 1/3) *
      (collatzStep^[m] x : ℚ) ∧
    ((∃ i < m, collatzStep^[i] x%2=1) →
      (x : ℚ) < (∏ i ∈ range m, if collatzStep^[i] x%2=0 then (2 : ℚ) else 1/3) *
        (collatzStep^[m] x : ℚ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let y := collatzStep^[m] x
    let gain := ∏ i ∈ range m, if collatzStep^[i] x%2=0 then (2 : ℚ) else 1/3
    have hpos : 0 < gain := prod_pos (fun i _ => by split <;> norm_num)
    have step : (y : ℚ) ≤ (if y%2=0 then (2 : ℚ) else 1/3)*(collatzStep y : ℚ) := by
      by_cases h : y%2=0
      · rw [if_pos h,collatzStep_even h]
        have he : 2*(y/2)=y := by omega
        exact_mod_cast he.ge
      · rw [if_neg h,collatzStep_odd (by omega)]
        push_cast
        linarith
    have hle := mul_le_mul_of_nonneg_left step hpos.le
    rw [prod_range_succ,Function.iterate_succ_apply',mul_assoc]
    refine ⟨ih.1.trans hle,?_⟩
    rintro ⟨i,hi,ho⟩
    by_cases hlt : i < m
    · exact (ih.2 ⟨i,hlt,ho⟩).trans_le hle
    · have hodd : y%2=1 := by rwa [show i=m by omega] at ho
      have hh : (y : ℚ) < (if y%2=0 then (2 : ℚ) else 1/3)*(collatzStep y : ℚ) := by
        rw [if_neg (by omega),collatzStep_odd hodd]
        push_cast
        linarith
      exact ih.1.trans_lt (mul_lt_mul_of_pos_left hh hpos)


end CollatzRatioWindow

namespace CollatzRatioWindow

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R2
open Finset

theorem high_cycle_no_gain {x p : ℕ} (hhigh : ∀ i < p, 1000 ≤ collatzStep^[i] x)
    (hp : 0 < p) (hperiod : collatzStep^[p] x=x) :
    (∏ i ∈ range p, if collatzStep^[i] x%2=0 then (2:ℚ) else 1000/3001) ≤ 1 := by
  have hx : 1000 ≤ x := by simpa using hhigh 0 hp
  have hpos : (0 : ℚ) < x := by exact_mod_cast (show 0<x by omega)
  have h := high_prefix_upper x p hhigh
  rw [hperiod] at h
  exact (mul_le_mul_iff_right₀ hpos).mp (by simpa [mul_comm] using h)

private theorem lower_separator {e o : ℕ} (ho : 0 < o) (h : 3^o < 2^e) : 19*o < 12*e := by
  by_contra! hle
  have hh : (2^e : ℕ)^12 < (3^o : ℕ)^12 := by
    calc
      _ = 2^(12*e) := by rw [← pow_mul,Nat.mul_comm e]
      _ ≤ 2^(19*o) := Nat.pow_le_pow_right (by decide) hle
      _ = (2^19)^o := by rw [pow_mul]
      _ < (3^12)^o := Nat.pow_lt_pow_left (by decide) ho.ne'
      _ = _ := by rw [← pow_mul,← pow_mul,Nat.mul_comm 12]
  exact (not_lt_of_ge (Nat.pow_le_pow_left h.le 12)) hh

private theorem upper_separator {e o : ℕ} (ho : 0 < o)
    (h : 2^e*1000^o ≤ 3001^o) : 29*e < 46*o := by
  by_contra! hle
  have hh : (3001^o : ℕ)^29 < (2^e*1000^o : ℕ)^29 := by
    calc
      _ = (3001^29)^o := by rw [← pow_mul,← pow_mul,Nat.mul_comm o]
      _ < (2^46*1000^29)^o := Nat.pow_lt_pow_left (by decide) ho.ne'
      _ = 2^(46*o)*1000^(29*o) := by rw [mul_pow,pow_mul,pow_mul]
      _ ≤ 2^(29*e)*1000^(29*o) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hle)
      _ = _ := by rw [Nat.mul_comm 29 e,Nat.mul_comm 29 o,pow_mul,pow_mul,mul_pow]
  exact (not_lt_of_ge (Nat.pow_le_pow_left h 29)) hh

theorem high_cycle_counts {x p : ℕ} (hp : 0 < p) (hcp : collatzStep^[p] x=x)
    (hhigh : ∀ i < p, 1000 ≤ collatzStep^[i] x) :
    let e := ((range p).filter (fun i => collatzStep^[i] x%2=0)).card
    let o := ((range p).filter (fun i => collatzStep^[i] x%2=1)).card
    41 ≤ o ∧ 65 ≤ e ∧ 106 ≤ p := by
  let e := ((range p).filter (fun i => collatzStep^[i] x%2=0)).card
  let o := ((range p).filter (fun i => collatzStep^[i] x%2=1)).card
  have hcount : e+o=p := even_add_odd x p
  have hupper : 2^e*1000^o ≤ 3001^o := by
    by_contra! h
    exact (high_cycle_no_gain hhigh hp hcp).not_gt ((ratio_iff_product x p).mp h)
  have ho : 0 < o := by
    by_contra! h
    have hz : o=0 := by omega
    rw [hz,pow_zero,pow_zero,mul_one] at hupper
    exact (not_lt_of_ge hupper) (Nat.one_lt_pow (by omega) (by decide))
  have oddExists : ∃ i < p, collatzStep^[i] x%2=1 := by
    obtain ⟨i,hi⟩ := card_pos.mp ho
    exact ⟨i,mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
  have hx : 1000 ≤ x := by simpa using hhigh 0 hp
  have hxpos : (0 : ℚ) < x := by exact_mod_cast (show 0<x by omega)
  have lower := (lower_gain_of_odd x p).2 oddExists
  rw [hcp] at lower
  have hgt : (1:ℚ) < ∏ i ∈ range p, if collatzStep^[i] x%2=0 then (2:ℚ) else 1/3 := by
    apply (mul_lt_mul_iff_right₀ hxpos).mp
    simpa [mul_comm] using lower
  rw [collatz_product_counts,div_pow,one_pow,← mul_div_assoc, mul_one,
    lt_div_iff₀ (by positivity),one_mul] at hgt
  have low : 3^o < 2^e := by exact_mod_cast hgt
  have hs₁ := lower_separator ho low
  have hs₂ := upper_separator ho hupper
  change 41 ≤ o ∧ 65 ≤ e ∧ 106 ≤ p
  omega

theorem high_tail_ratio_window {n t p : ℕ} (hp : 0 < p)
    (hperiod : collatzStep^[t+p] n = collatzStep^[t] n)
    (hhigh : ∀ i < p, 1000 ≤ collatzStep^[t+i] n) :
    (∃ m : ℕ,
      3001^((range m).filter (fun i => collatzStep^[i] n%2=1)).card <
        2^((range m).filter (fun i => collatzStep^[i] n%2=0)).card *
          1000^((range m).filter (fun i => collatzStep^[i] n%2=1)).card) ↔
    (∃ m < t+p,
      3001^((range m).filter (fun i => collatzStep^[i] n%2=1)).card <
        2^((range m).filter (fun i => collatzStep^[i] n%2=0)).card *
          1000^((range m).filter (fun i => collatzStep^[i] n%2=1)).card) := by
  simp_rw [ratio_iff_product]
  let w (a : ℕ) : ℚ := if a%2=0 then 2 else 1000/3001
  have hw (a : ℕ) : 0 < w a := by dsimp [w]; split <;> norm_num
  have h := period_product_horizon (f := collatzStep) w hw hp hperiod
  have hperiod' : collatzStep^[p] (collatzStep^[t] n) = collatzStep^[t] n := by
    rw [← Function.iterate_add_apply,Nat.add_comm p]
    exact hperiod
  have hhigh' (i : ℕ) (hi : i < p) : 1000 ≤ collatzStep^[i] (collatzStep^[t] n) := by
    rw [← Function.iterate_add_apply,Nat.add_comm i]
    exact hhigh i hi
  have hno := (high_cycle_no_gain hhigh' hp hperiod').not_gt
  exact h.trans ⟨fun h => h.resolve_right hno,Or.inl⟩


end CollatzRatioWindow

namespace CollatzRatioWindow

open CollatzConjecture
open OMA.R_CollatzConjecture_collatz_conjecture_R2
open Finset

private theorem finite_checkpoint :
    ∀ x : Fin 1000, 0 < x.val →
      collatzStep^[180] x.val = 1 ∨ collatzStep^[180] x.val = 2 ∨ collatzStep^[180] x.val = 4 := by
  decide +kernel

theorem small_reaches_one {x : ℕ} (hpos : 0 < x) (hsmall : x < 1000) :
    ∃ t : ℕ, collatzStep^[t] x = 1 := by
  rcases finite_checkpoint ⟨x,hsmall⟩ hpos with h | h | h
  · exact ⟨180,h⟩
  · exact ⟨181,by
      change collatzStep^[180+1] x=1
      rw [Nat.add_comm 180,Function.iterate_add_apply,h]
      decide⟩
  · exact ⟨182,by
      change collatzStep^[180+2] x=1
      rw [Nat.add_comm 180,Function.iterate_add_apply,h]
      decide⟩

theorem ratio_from_small_visit {n s : ℕ} (hn : 0 < n) (h : collatzStep^[s] n < 1000) :
    ∃ m : ℕ,
      3001^((range m).filter (fun i => collatzStep^[i] n%2=1)).card <
        2^((range m).filter (fun i => collatzStep^[i] n%2=0)).card *
          1000^((range m).filter (fun i => collatzStep^[i] n%2=1)).card := by
  obtain ⟨t,ht⟩ := small_reaches_one (iterate_pos hn s) h
  have he : collatzStep^[t+s] n = 1 := by rw [Function.iterate_add_apply,ht]
  have hcycle : collatzStep^[t+s+3] n = collatzStep^[t+s] n := by
    rw [Nat.add_comm (t+s),Function.iterate_add_apply,he]
    decide
  let w (a : ℕ) : ℚ := if a%2=0 then 2 else 1000/3001
  have hw (a : ℕ) : 0 < w a := by dsimp [w]; split <;> norm_num
  have hG : (1 : ℚ) < ∏ i ∈ range 3, w (collatzStep^[i] (collatzStep^[t+s] n)) := by
    rw [he]
    exact (ratio_iff_product 1 3).mp (by decide)
  obtain ⟨m,hm⟩ := (period_product_horizon w hw (by decide) hcycle).mpr (Or.inr hG)
  exact ⟨m,(ratio_iff_product n m).mpr hm⟩

theorem injective_orbit_escapes {f : ℕ → ℕ} (h : Function.Injective f) :
    ∀ a : ℕ, ∃ t : ℕ, ∀ k ≥ t, a ≤ f k := by
  intro a
  have hs : {i : ℕ | f i < a}.Finite :=
    (Set.finite_lt_nat a).preimage h.injOn
  obtain ⟨b,hb⟩ := hs.bddAbove
  refine ⟨b+1,fun k hk => ?_⟩
  by_contra! hsmall
  have := hb hsmall
  omega


end CollatzRatioWindow

namespace OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3

open CollatzConjecture
open CollatzRatioWindow

/-- A high eventually periodic trajectory has a ratio witness before the end
of its first complete circuit. A positive return period has at least 106 steps. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n →
    (n%32=7 ∨ n%32=15 ∨ n%32=27 ∨ n%32=31) → n%3≠2 →
    (∀ i : ℕ, 1000 ≤ collatzStep^[i] n) →
    ∀ t p : ℕ, 106 ≤ p → collatzStep^[t+p] n = collatzStep^[t] n →
    ∃ m < t+p,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=1)).card
      3001^o < 2^e*1000^o

/-- An injective high orbit tends to infinity and must acquire a ratio witness. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n →
    (n%32=7 ∨ n%32=15 ∨ n%32=27 ∨ n%32=31) → n%3≠2 →
    (∀ i : ℕ, 1000 ≤ collatzStep^[i] n) →
    Function.Injective (fun i : ℕ => collatzStep^[i] n) →
    (∀ a : ℕ, ∃ t : ℕ, ∀ k ≥ t, a ≤ collatzStep^[k] n) →
    ∃ m : ℕ,
      let e := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=0)).card
      let o := ((Finset.range m).filter (fun i => collatzStep^[i] n%2=1)).card
      3001^o < 2^e*1000^o

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R2.H2 := by
  intro h1 h2 n hn h32 h3
  by_cases hsmall : ∃ t : ℕ, collatzStep^[t] n < 1000
  · obtain ⟨t,ht⟩ := hsmall
    exact ratio_from_small_visit (by omega) ht
  have high (i : ℕ) : 1000 ≤ collatzStep^[i] n := le_of_not_gt (fun h => hsmall ⟨i,h⟩)
  by_cases hrepeat : ∃ t p : ℕ, 0 < p ∧ collatzStep^[t+p] n = collatzStep^[t] n
  · obtain ⟨t,p,hp,hret⟩ := hrepeat
    have hc : collatzStep^[p] (collatzStep^[t] n) = collatzStep^[t] n := by
      rwa [← Function.iterate_add_apply,Nat.add_comm p]
    have hhigh (i : ℕ) (_ : i < p) : 1000 ≤ collatzStep^[i] (collatzStep^[t] n) := by
      rw [← Function.iterate_add_apply]
      exact high _
    have hplen := (high_cycle_counts hp hc hhigh).2.2
    obtain ⟨m,_,hm⟩ := h1 n hn h32 h3 high t p hplen hret
    exact ⟨m,hm⟩
  · have hinj : Function.Injective (fun i : ℕ => collatzStep^[i] n) := by
      intro i j he
      by_contra hnij
      change collatzStep^[i] n = collatzStep^[j] n at he
      rcases lt_or_gt_of_ne hnij with hlt | hgt
      · apply hrepeat
        exact ⟨i,j-i,by omega,by simpa only [Nat.add_sub_of_le hlt.le] using he.symm⟩
      · apply hrepeat
        exact ⟨j,i-j,by omega,by simpa only [Nat.add_sub_of_le hgt.le] using he⟩
    exact h2 n hn h32 h3 high hinj (injective_orbit_escapes hinj)


end OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R3
