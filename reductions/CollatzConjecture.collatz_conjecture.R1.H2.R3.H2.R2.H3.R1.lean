import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2

-- Credit: @HrBDev
-- Rotate a cycle at its least visit to 11 mod 24, or compress its initial five-step blocks.
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2_H3_R1
open CollatzConjecture

private lemma pair (x : ℕ) (hx : x%2 = 1) :
    collatzStep^[2] x = (3*x+1)/2 := by
  have e : collatzStep x = 3*x+1 := if_neg (by rw [Nat.even_iff]; omega)
  change collatzStep (collatzStep x) = _
  rw [e,collatzStep,if_pos (Nat.even_iff.mpr (by omega))]

private lemma five (x : ℕ) (hx : x%8 = 3) :
    collatzStep^[5] x = (9*x+5)/8 := by
  rw [show 5 = 1+(2+2) by decide, Function.iterate_add_apply, Function.iterate_add_apply,
    pair x (by omega),pair _ (by omega),Function.iterate_one,collatzStep,
    if_pos (Nat.even_iff.mpr (by omega))]
  omega

private lemma blocks (r x u : ℕ) (h : x+5 = 8^r*u) :
    collatzStep^[5*r] x + 5 = 9^r*u := by
  induction r generalizing x u with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ',mul_assoc] at h
    have eq : collatzStep^[5] x + 5 = 8^r*(9*u) := by
      rw [five x (by omega),mul_left_comm]; omega
    rw [Nat.mul_succ,Function.iterate_add_apply,ih _ _ eq,pow_succ,mul_assoc]

private lemma avoidSeven (x : ℕ) (ha : ∀ t, collatzStep^[t] x % 24 ≠ 11) :
    x%8 ≠ 7 := by
  intro hx
  have div (k y : ℕ) (hy : y%8 = 7) (h : ∀ t, collatzStep^[t] y % 24 ≠ 11) :
      2^k ∣ y+1 := by
    induction k generalizing y with
    | zero => simp
    | succ k ih =>
      have e := h 2
      rw [pair _ (by omega)] at e
      have d := ih ((3*y+1)/2) (by omega) (fun t => by
        rw [← pair y (by omega),← Function.iterate_add_apply]; exact h _)
      have cop : Nat.Coprime (2^k) 3 := (show Nat.Coprime 2 3 by decide).pow_left k
      have dd : 2^k ∣ (y+1)/2 := cop.dvd_of_dvd_mul_left (by
        rw [show 3*((y+1)/2) = (3*y+1)/2+1 by omega]; exact d)
      rw [pow_succ',show y+1 = 2*((y+1)/2) by omega]
      exact Nat.mul_dvd_mul_left _ dd
  exact (Nat.not_le.mpr (Nat.lt_two_pow_self (n := x+1)))
    (Nat.le_of_dvd (by omega) (div (x+1) x hx ha))

private lemma forbidden (x : ℕ) (ha : ∀ t, collatzStep^[t] x % 24 ≠ 11)
    (r u : ℕ) : x+5 ≠ 8^r*(8*u+4) := by
  intro h
  have mod9 (j : ℕ) : 9^j % 8 = 1 := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ,Nat.mul_mod,ih]
  have b : (collatzStep^[5*r] x + 5) % 8 = 4 := by
    rw [blocks r x _ h,Nat.mul_mod,mod9 r,show (8*u+4)%8 = 4 by omega]
  exact avoidSeven (collatzStep^[5*r] x) (fun t => by
    rw [← Function.iterate_add_apply]; exact ha _) (by omega)

private lemma narrow (n k : ℕ) (hn : 1 < n) (hk : 0 < k) (ret : collatzStep^[k] n = n)
    (mn : ∀ i, n ≤ collatzStep^[i] n) (ha : ∀ t, collatzStep^[t] n % 24 ≠ 11) :
    n % 1536 = 1531 := by
  have no (i : ℕ) : collatzStep^[i] n % 8 ≠ 7 :=
    avoidSeven _ (fun t => by rw [← Function.iterate_add_apply]; exact ha _)
  have force (i : ℕ) (b : 3*collatzStep^[i] n+1 < 4*n) :
      collatzStep^[i] n % 8 = 3 := by
    have a := mn (1+i)
    rw [Function.iterate_add_apply,Function.iterate_one,collatzStep] at a
    have odd : collatzStep^[i] n % 2 = 1 := by
      split at a <;> simp only [Nat.even_iff] at * <;> omega
    have c := mn (3+i)
    rw [Function.iterate_add_apply,show 3 = 1+2 by decide,Function.iterate_add_apply,
      pair _ odd,Function.iterate_one,collatzStep] at c
    have := no i
    split at c <;> simp only [Nat.even_iff] at * <;> omega
  have r : n%8 = 3 := force 0 (by simp; omega)
  have cop (i : ℕ) : collatzStep^[i+1] n % 3 ≠ 0 := by
    induction i with
    | zero =>
      rw [Function.iterate_one,collatzStep,if_neg (by rw [Nat.even_iff]; omega)]
      omega
    | succ i ih =>
      rw [Function.iterate_succ_apply',collatzStep]
      split <;> simp only [Nat.even_iff] at * <;> omega
  have h := cop (k-1)
  rw [Nat.sub_add_cancel hk,ret] at h
  have a := ha 0
  rw [Function.iterate_zero_apply] at a
  have s := force 5 (by rw [five n r]; omega)
  have e := five n r
  have f := five _ s
  have t := force (5+5) (by rw [Function.iterate_add_apply,f]; omega)
  rw [Function.iterate_add_apply,f] at t
  omega

private lemma back (n k : ℕ) (hk : 0 < k) (ret : collatzStep^[k] n = n) (m : ℕ) :
    ∃ t, collatzStep^[t] (collatzStep^[m] n) = n := by
  have e (j : ℕ) : collatzStep^[j*k] n = n := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul,Function.iterate_add_apply,ret,ih]
  refine ⟨m*k-m,?_⟩
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hk),e]

private lemma strip (m : ℕ) (hm : 0 < m) : ∃ r u : ℕ, m = 8^r*u ∧ u%8 ≠ 0 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases d : m%8 = 0
    · obtain ⟨r,u,e,h⟩ := ih (m/8) (by omega) (by omega)
      exact ⟨r+1,u,by rw [pow_succ',mul_assoc,← e]; omega,h⟩
    · exact ⟨0,m,by simp,d⟩

private lemma mult (x t : ℕ) :
    let e := ((Finset.range t).filter (fun i => collatzStep^[i] x % 2 = 0)).card
    3^(t-e)*x ≤ 2^e * collatzStep^[t] x := by
  induction t with
  | zero => simp
  | succ t ih =>
    let e := ((Finset.range t).filter (fun i => collatzStep^[i] x % 2 = 0)).card
    have et : e ≤ t := (Finset.card_filter_le _ _).trans (Finset.card_range _).le
    change 3^(t-e)*x ≤ 2^e * collatzStep^[t] x at ih
    dsimp only
    rw [Finset.range_add_one,Finset.filter_insert,Function.iterate_succ_apply']
    by_cases he : collatzStep^[t] x % 2 = 0
    · rw [if_pos he,Finset.card_insert_of_notMem (by simp),collatzStep,
          if_pos (Nat.even_iff.mpr he)]
      change 3^(t+1-(e+1))*x ≤ 2^(e+1)*(collatzStep^[t] x / 2)
      rw [Nat.add_sub_add_right,pow_succ,mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero he)]
      exact ih
    · rw [if_neg he,collatzStep,if_neg (by rw [Nat.even_iff]; exact he)]
      change 3^(t+1-e)*x ≤ 2^e*(3*collatzStep^[t] x+1)
      rw [show t+1-e = (t-e)+1 by omega,pow_succ',mul_assoc,mul_add,
        mul_left_comm (2^e) 3]
      exact le_trans (Nat.mul_le_mul_left _ ih) (Nat.le_add_right _ _)

private lemma compress (n k r u : ℕ) (hk : 0 < k) (ret : collatzStep^[k] n = n)
    (hr : 0 < r) (b : n+5 = 8^r*u) :
    ∃ t : ℕ, collatzStep^[t] (9^r*u-5) = n ∧
      let e := ((Finset.range t).filter (fun i => collatzStep^[i] (9^r*u-5) % 2 = 0)).card
      3^(t-e)*9^r < 2^e*8^r := by
  obtain ⟨t,ht⟩ := back n k hk ret (5*r)
  have eq := blocks r n u b
  rw [show collatzStep^[5*r] n = 9^r*u-5 by omega] at ht
  refine ⟨t,ht,?_⟩
  let y := 9^r*u-5
  let e := ((Finset.range t).filter (fun i => collatzStep^[i] y % 2 = 0)).card
  have step : 3^(t-e)*y ≤ 2^e*n := by
    have h := mult y t
    dsimp only at h
    rw [show collatzStep^[t] y = n from ht] at h
    exact h
  have grow : 9^r*n < 8^r*y := by
    have h : 8^r < (9:ℕ)^r := Nat.pow_lt_pow_left (by decide) hr.ne'
    have hy : y+5 = 9^r*u := by unfold y; omega
    have cross : 9^r*(n+5) = 8^r*(y+5) := by rw [b,hy,mul_left_comm]
    nlinarith
  have pos : 0 < n := by
    by_contra! h
    have hy : 0 < y := Nat.pos_of_ne_zero (by intro hz; rw [hz] at grow; omega)
    have bad := Nat.mul_pos (show 0 < (3:ℕ)^(t-e) by positivity) hy
    rw [show n = 0 by omega,mul_zero] at step
    omega
  apply (mul_lt_mul_iff_left₀ pos).mp
  calc
    _ = 3^(t-e)*(9^r*n) := by rw [mul_assoc]
    _ < 3^(t-e)*(8^r*y) := Nat.mul_lt_mul_of_pos_left grow (by positivity)
    _ = 8^r*(3^(t-e)*y) := mul_left_comm _ _ _
    _ ≤ 8^r*(2^e*n) := Nat.mul_le_mul_left _ step
    _ = _ := by rw [mul_left_comm,← mul_assoc]

/-- A return from a maximal block at a marked value forces a smaller marked visit. -/
def H1 : Prop :=
  ∀ n r u t : ℕ, n%24 = 11 → 1 ≤ r → n+5 = 8^r*u → u%8 ≠ 0 →
    collatzStep^[t] (9^r*u-5) = n →
    let e := ((Finset.range t).filter (fun i => collatzStep^[i] (9^r*u-5) % 2 = 0)).card
    3^(t-e)*9^r < 2^e*8^r →
    ∃ i : ℕ, collatzStep^[i] n % 24 = 11 ∧ collatzStep^[i] n < n

/-- The remaining cycles must descend from the compressed candidate minimum. -/
def H2 : Prop :=
  ∀ n r u t : ℕ, n%1536 = 1531 → 3 ≤ r → n+5 = 8^r*u → u%8 ≠ 0 →
    (∀ i, collatzStep^[i] n % 24 ≠ 11) →
    (∀ i j v : ℕ, collatzStep^[i] n + 5 ≠ 8^j*(8*v+4)) →
    collatzStep^[t] (9^r*u-5) = n →
    let e := ((Finset.range t).filter (fun i => collatzStep^[i] (9^r*u-5) % 2 = 0)).card
    3^(t-e)*9^r < 2^e*8^r → ∃ i, collatzStep^[i] n < n

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2.H3 := by
  intro marked unmarked n k hn hk ret mn
  suffices False from this.elim
  by_cases hit : ∃ i, collatzStep^[i] n % 24 = 11
  · classical
    let P (v : ℕ) := v%24 = 11 ∧ ∃ i, collatzStep^[i] n = v
    have ex : ∃ v, P v := by
      obtain ⟨i,e⟩ := hit
      exact ⟨_,e,i,rfl⟩
    obtain ⟨res,i,eq⟩ := Nat.find_spec ex
    let z := Nat.find ex
    have rt : collatzStep^[k] z = z := by
      unfold z
      rw [← eq,← Function.iterate_add_apply,Nat.add_comm,Function.iterate_add_apply,ret]
    obtain ⟨s,u,e,hu⟩ := strip ((z+5)/8) (by unfold z; omega)
    have b : z+5 = 8^(s+1)*u := by rw [pow_succ',mul_assoc,← e]; unfold z; omega
    obtain ⟨t,ht,hg⟩ := compress _ _ _ _ hk rt (by omega : 0 < s+1) b
    obtain ⟨j,hj,lt⟩ := marked z (s+1) u t res (by omega) b hu ht hg
    exact lt.not_ge (Nat.find_min' ex (m := collatzStep^[j] z)
      ⟨hj,j+i,by rw [Function.iterate_add_apply,eq]⟩)
  · push Not at hit
    have res := narrow n k hn hk ret mn hit
    obtain ⟨s,u,e,hu⟩ := strip ((n+5)/512) (by omega)
    have b : n+5 = 8^(s+3)*u := by rw [pow_add,mul_right_comm,← e]; omega
    obtain ⟨t,ht,hg⟩ := compress _ _ _ _ hk ret (by omega : 0 < s+3) b
    obtain ⟨i,hi⟩ := unmarked n (s+3) u t res (by omega) b hu hit
      (fun i => forbidden _ (fun j => by rw [← Function.iterate_add_apply]; exact hit _)) ht hg
    exact (mn i).not_gt hi

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R3_H2_R2_H3_R1
