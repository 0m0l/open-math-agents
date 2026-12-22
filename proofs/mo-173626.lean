import OMAStatements.S_mo_173626
import Mathlib

-- Problem: mo-173626
-- Upstream: https://mathoverflow.net/questions/173626
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_173626
open OMA.S_mo_173626

lemma scale (A B u : ℤ) :
    weierstrassDisc (u ^ 4 * A) (u ^ 6 * B) = u ^ 12 * weierstrassDisc A B ∧
    naiveHeight (u ^ 4 * A) (u ^ 6 * B) = u.natAbs ^ 12 * naiveHeight A B := by
  constructor
  · unfold weierstrassDisc
    ring
  · unfold naiveHeight
    rw [mul_max_of_nonneg _ _ (Nat.zero_le _)]
    simp only [Int.natAbs_mul, Int.natAbs_pow]
    congr 1 <;> ring

lemma reduceModel (A B : ℤ) (h : weierstrassDisc A B ≠ 0) :
    ∃ u : ℕ, ∃ a b : ℤ, 1 ≤ u ∧ A = (u : ℤ)^4*a ∧ B = (u : ℤ)^6*b ∧
      weierstrassDisc a b ≠ 0 ∧ IsMinimalShort a b ∧ naiveHeight a b ≤ naiveHeight A B := by
  by_cases hm : IsMinimalShort A B
  · exact ⟨1,A,B,by simp [h,hm]⟩
  unfold IsMinimalShort at hm
  push Not at hm
  obtain ⟨v,hv,⟨a,ha⟩,⟨b,hb⟩⟩ := hm
  have hd := (scale a b v).1
  rw [← ha, ← hb] at hd
  have hn : weierstrassDisc a b ≠ 0 := by
    intro hz
    simp [hd,hz] at h
  have lt : (weierstrassDisc a b).natAbs < (weierstrassDisc A B).natAbs := by
    rw [hd, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hn)
      (one_lt_pow₀ (by omega) (by decide))
  obtain ⟨u,x,y,hu,hx,hy,hxy,m,l⟩ := reduceModel a b hn
  refine ⟨v*u,x,y,by exact Nat.mul_pos (by omega) hu,?_,?_,hxy,m,l.trans ?_⟩
  · rw [ha,hx,Nat.cast_mul,mul_pow,mul_assoc]
  · rw [hb,hy,Nat.cast_mul,mul_pow,mul_assoc]
  · rw [ha,hb,(scale a b v).2,Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
termination_by (weierstrassDisc A B).natAbs

lemma bounds (p r : ℕ) (hp : 2 ≤ p) (S : List (ℕ × ℕ)) :
    (∀ k, p^k * countGe k S ≤ selmerMoment p S) ∧
    (p^2-1)*countGe 2 S + S.length ≤ selmerMoment p S ∧
    (p^r-p^(r%2))*countEq r S + (countParity 0 S + p*countParity 1 S) ≤ selmerMoment p S ∧
    (p^2-1)*countGe 2 S + (countParity 0 S + p*countParity 1 S) ≤ selmerMoment p S := by
  induction S with
  | nil => simp [countGe,countParity,countEq,selmerMoment]
  | cons z S ih =>
    obtain ⟨a,b⟩ := z
    obtain ⟨i,j,k,l⟩ := ih
    have pow := fun {n : ℕ} (hn : n ≤ a) => Nat.pow_le_pow_right (n := p) (by omega) hn
    have base := pow (Nat.zero_le a)
    simp only [pow_zero] at base
    simp only [countGe,countParity,countEq,selmerMoment,List.length_cons,mul_add]
    refine ⟨?_,?_,?_,?_⟩
    · intro t
      apply Nat.add_le_add _ (i t)
      split
      · simpa using pow ‹t ≤ a›
      · simp
    · split
      · have := pow ‹2 ≤ a›
        rw [mul_one]
        omega
      · rw [mul_zero]
        omega
    · have h1 : 1 ≤ a → p ≤ p^a := fun h => by simpa using pow h
      split
      · rename_i h
        obtain ⟨rfl,_⟩ := h
        by_cases e : a%2 = 0
        · simp [e] at k ⊢
          omega
        · have e' : a%2 = 1 := by omega
          have := h1 (by omega)
          simp [e'] at k ⊢
          omega
      · rw [mul_zero]
        by_cases e : a%2 = 0
        · simp [e]
          omega
        · have e' : a%2 = 1 := by omega
          have := h1 (by omega)
          simp [e']
          omega
    · have h1 : 1 ≤ a → p ≤ p^a := fun h => by simpa using pow h
      by_cases e : a%2 = 0
      · simp [e]
        split
        · have := pow ‹2 ≤ a›
          omega
        · omega
      · have e' : a%2 = 1 := by omega
        have := h1 (by omega)
        simp [e']
        split
        · have h3 := pow (show 3 ≤ a by omega)
          have h2 := Nat.mul_le_mul_left (p^2) hp
          have h4 : p ≤ p^2 := by simpa using Nat.pow_le_pow_right (n := p) (by omega) (show 1 ≤ 2 by decide)
          rw [← pow_succ, show 2+1 = (3 : ℕ) by decide] at h2
          omega
        · omega

lemma sample (r : ℕ) (hr : 2 ≤ r) (m n : ℕ) (hm : m ≤ n) :
    ∃ S : List (ℕ × ℕ), S.length = 2*n ∧ countParity 0 S = n ∧ countParity 1 S = n ∧
      countEq r S = m ∧ ∀ p : ℕ, 2 ≤ p →
      selmerMoment p S = (p+1)*n + (p^r-p^(r%2))*m := by
  induction m generalizing n with
  | zero =>
    induction n with
    | zero => exact ⟨[], by simp [countParity,countEq,selmerMoment]⟩
    | succ n ih =>
      obtain ⟨S,h,a,b,c,d⟩ := ih (Nat.zero_le _)
      refine ⟨(0,0)::(1,1)::S,?_,?_,?_,?_,?_⟩
      · simp [h]; omega
      · simp [countParity,a, Nat.add_comm]
      · simp [countParity,b, Nat.add_comm]
      · simp [countEq,c,show 0 ≠ r by omega,show 1 ≠ r by omega]
      · intro p hp
        simp [selmerMoment,d p hp,mul_add]
        omega
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨S,h,a,b,c,d⟩ := ih n (by omega)
      refine ⟨(r,r)::(1-r%2,1-r%2)::S,?_,?_,?_,?_,?_⟩
      · simp [h]; omega
      · rcases (show r%2 = 0 ∨ r%2 = 1 by omega) with e|e <;>
          simp [countParity,a,e,Nat.add_comm]
      · rcases (show r%2 = 0 ∨ r%2 = 1 by omega) with e|e <;>
          simp [countParity,b,e,Nat.add_comm]
      · simp [countEq,c,show 1-r%2 ≠ r by omega,Nat.add_comm]
      · intro p hp
        have le := Nat.pow_le_pow_right (n := p) (by omega) (show r%2 ≤ r by omega)
        rw [selmerMoment,selmerMoment,d p hp,Nat.mul_succ,Nat.mul_succ]
        rcases (show r%2 = 0 ∨ r%2 = 1 by omega) with e|e <;>
          simp [e] at le ⊢ <;> omega

end OMA.Aux_mo_173626

open OMA.S_mo_173626 OMA.Aux_mo_173626

theorem OMA.solution : type_of% @OMA.S_mo_173626.main := by
  refine ⟨scale,reduceModel,?_,?_,?_,?_,?_,?_⟩
  · intro t
    constructor
    · unfold weierstrassDisc
      ring
    · unfold naiveHeight
      simp only [Int.natAbs_mul,Int.natAbs_pow]
      norm_num
      ring_nf
      simp
  · intro p hp S
    have h := bounds p 2 hp S
    exact ⟨h.1,h.2.1⟩
  · intro p r hp _ S h0 h1 hs
    have h := (bounds p r hp S).2.2
    have e : 2*(countParity 0 S + p*countParity 1 S) = (p+1)*S.length := by
      rw [mul_add,h0,mul_left_comm 2 p,h1,add_mul,one_mul,add_comm]
    rw [mul_assoc,mul_assoc 2 (p^2-1)]
    omega
  · intro p r hp hr
    have h : p+1 ≤ p^r-p^(r%2) := by
      have l := Nat.pow_le_pow_right (n := p) (by omega) hr
      have k : 2*p ≤ p^2 := by rw [sq]; exact Nat.mul_le_mul_right p hp
      rcases (show r%2 = 0 ∨ r%2 = 1 by omega) with e|e
      · rw [e,pow_zero]; omega
      · have j := Nat.pow_le_pow_right (n := p) (by omega) (show 3 ≤ r by omega)
        have u := Nat.mul_le_mul_left (p^2) hp
        rw [← pow_succ,show 2+1 = (3 : ℕ) by decide] at u
        rw [e,pow_one]; omega
    obtain ⟨S,s,a,b,c,d⟩ := sample r hr _ _ h
    refine ⟨S,by omega,by omega,by omega,?_,by omega,?_⟩
    · rw [d p hp,s]
      exact le_of_eq (by ring)
    · rw [c,s]; ring
  · intro r hr P hP
    let n := 1 + (P.map (fun p => p^r)).sum
    obtain ⟨S,s,a,b,c,d⟩ := sample r hr 1 n (by unfold n; omega)
    refine ⟨S,by omega,by omega,by omega,by omega,?_⟩
    intro p hp
    have le : p^r ≤ (P.map (fun q => q^r)).sum :=
      List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.mem_map_of_mem hp)
    have l : n ≤ (p+1)*n := Nat.le_mul_of_pos_left _ (by omega)
    rw [d p (hP p hp),s,mul_one,mul_left_comm (p+1) 2]
    unfold n at *
    omega
  · intro p D hp _
    let R := D*(p+1)
    refine ⟨R,?_⟩
    intro S hS hs
    have le := (bounds p 2 hp S).1 R
    have lt : D*(p+1) < p^R := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp R)
    by_contra! h
    have u := Nat.mul_lt_mul_of_pos_right lt hS
    have v := Nat.mul_le_mul_left (p^R) h
    have w := Nat.mul_le_mul_left D (le.trans hs)
    rw [mul_left_comm (p^R) D] at v
    rw [mul_assoc] at u
    omega
