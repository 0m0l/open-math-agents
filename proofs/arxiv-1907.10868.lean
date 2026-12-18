import OMAStatements.S_arxiv_1907_10868
import Mathlib

open OMA.S_arxiv_1907_10868

private lemma clearDen (a b : ℕ) (hb : b ≠ 0) (x y : ℚ)
    (h : x^2 + y^2 = (a:ℚ) / b) :
    ∃ d : ℕ, d ≠ 0 ∧ ∃ u v : ℕ, a*b*d^2 = u^2+v^2 := by
  let d := x.den*y.den
  let u : ℤ := x.num*y.den*b
  let v : ℤ := y.num*x.den*b
  have hx := Rat.num_div_den x
  have hy := Rat.num_div_den y
  rw [← hx, ← hy] at h
  have hx0 := x.den_nz
  have hy0 := y.den_nz
  field_simp at h
  have hh : (a:ℚ)*b*(d:ℚ)^2 = (u:ℚ)^2+(v:ℚ)^2 := by
    dsimp [d,u,v]
    push_cast
    linear_combination -(b:ℚ)*h
  have hh' : (a:ℤ)*b*(d:ℤ)^2 = u^2+v^2 := by exact_mod_cast hh
  refine ⟨d, Nat.mul_ne_zero hx0 hy0, u.natAbs, v.natAbs, ?_⟩
  zify
  simpa [sq_abs] using hh'

private lemma normObstruction (a b : ℕ) (ha : a % 4 = 3) (hb : b ≠ 0) (hc : a.Coprime b)
    (x y : ℚ) (h : x^2+y^2 = (a:ℚ)/b) : False := by
  obtain ⟨d,hd,u,v,he⟩ := clearDen a b hb x y h
  have ha0 : a ≠ 0 := by omega
  have hh := Nat.eq_sq_add_sq_iff.mp (show ∃ i j, a*b*d^2 = i^2+j^2 from ⟨u,v,he⟩)
  have hs : ∃ i j, a = i^2+j^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq hmod
    have hmem := Nat.mem_primeFactors.mp hq
    have : Fact q.Prime := ⟨hmem.1⟩
    have hq' : q ∈ (a*b*d^2).primeFactors := Nat.mem_primeFactors.mpr ⟨hmem.1, dvd_trans hmem.2.1 (by use b*d^2; ring), by positivity⟩
    have hEven := hh q hq' hmod
    have hn : ¬ q ∣ b := by
      intro hqb
      have hh1 := Nat.dvd_gcd hmem.2.1 hqb
      rw [hc.gcd_eq_one] at hh1
      exact hmem.1.not_dvd_one hh1
    rw [padicValNat.mul (by positivity) (by positivity), padicValNat.mul ha0 hb, padicValNat.eq_zero_of_not_dvd hn, padicValNat.pow] at hEven
    simp_all [even_iff_two_dvd]
    omega
  obtain ⟨i,j,rfl⟩ := hs
  have modsq (i : ℕ) : i^2 % 4 = 0 ∨ i^2 % 4 = 1 := by
    rw [pow_two, Nat.mul_mod]
    have hlt := Nat.mod_lt i (by decide : 0 < 4)
    interval_cases i % 4 <;> decide
  have := modsq i
  have := modsq j
  omega

private def valueAt (j : ℕ) := 2*m j^4+1

private lemma seqOdd (j : ℕ) : Odd (m j) := by
  cases j with
  | zero => simp [m]
  | succ j =>
    rw [m]
    generalize (Finset.univ : Finset (Fin (j+1))) = s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact (show Odd (2 * m i ^ 4 + 1) from ⟨_, rfl⟩).mul ih

private lemma valueMod (j : ℕ) : valueAt j % 4 = 3 := by
  obtain ⟨t,ht⟩ := seqOdd j
  unfold valueAt
  rw [ht]
  ring_nf
  omega

private lemma valueCop {j k : ℕ} (h : j < k) : (valueAt j).Coprime (valueAt k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hd : valueAt j ∣ m (k+1) := by
    rw [m]
    exact Finset.dvd_prod_of_mem (fun i : Fin (k+1) => valueAt i) (Finset.mem_univ ⟨j,h⟩)
  apply Nat.Coprime.of_dvd_left hd
  rw [show valueAt (k+1) = 1 + (2*m (k+1)^3)*m (k+1) by unfold valueAt; ring]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_10868.main := by
  constructor
  · rintro j ⟨x,y,_,h⟩
    exact normObstruction (valueAt j) 1 (valueMod j) one_ne_zero (by simp) x y (by simpa [valueAt] using h)
  · rintro j k hjk ⟨x,y,_,h⟩
    exact normObstruction (valueAt j) (valueAt k) (valueMod j) (by simp [valueAt]) (by
      rcases lt_or_gt_of_ne hjk with hh|hh
      · exact valueCop hh
      · exact (valueCop hh).symm) x y h
