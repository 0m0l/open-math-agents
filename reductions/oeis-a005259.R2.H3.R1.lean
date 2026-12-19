import OMAReductions.R_oeis_a005259_R2
import Mathlib

open Polynomial
open scoped BigOperators

namespace OMA.R_oeis_a005259_R2_H3_R1

/-- For the remaining mixed indices, the only possible rational roots have a positive
even denominator dividing the square of the central binomial coefficient. -/
def H1 : Prop := ∀ n : ℕ, 1<n → (∀ p r : ℕ, p.Prime → n ≠ p^(r+1)) →
  (∀ r : ℕ, n ≠ 3*11^r) →
  ∀ b : ℤ, 0<b → 2∣b → b∣((2*n).choose n : ℤ)^2 →
    (OMA.S_oeis_a005259.aperyPoly n).eval (-1/(b:ℚ)) ≠ 0

/-- A bounded forward-difference test on signed divisor pairs at the n+1 sample points.
The displayed bounds keep every difference within the sampled values. -/
def H2 : Prop := ∀ n : ℕ, 1<n → (∀ p r : ℕ, p.Prime → n ≠ p^(r+1)) →
  (∀ r : ℕ, n ≠ 3*11^r) →
  let Δ := fun (a : Fin (n+1) → ℤ) (t m : ℕ) => (∑ j ∈ Finset.range (m+1), ((-1 : ℤ)^(m-j) * (m.choose j : ℤ)) * a ⟨(t+j)%(n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩); ∀ d : ℕ, 2≤d → 2*d≤n → ∀ u v : Fin (n+1) → ℤ,
    (∀ i : Fin (n+1), u i * v i = ∑ k ∈ Finset.range (n+1),
        (((n.choose k : ℤ)*((n+k).choose k : ℤ))^2) * (i.val : ℤ)^k) →
    (∃ t : ℕ, t+(d+1)≤n ∧ Δ u t (d+1) ≠ 0) ∨
    (∃ t : ℕ, t+(n-d+1)≤n ∧ Δ v t (n-d+1) ≠ 0)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
theorem mixed_cubic (s : ℕ) :
    Irreducible (∑ k ∈ Finset.range (3*11^s+1),
      C (((3*11^s).choose k : ℚ)^2 * ((3*11^s+k).choose k : ℚ)^2) * X^k) := by
  have outside_choose (a j : ℕ) (h : ¬11∣j) : 11∣(11*a).choose j := by
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    have nz : j%11 ≠ 0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
    have h' := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n:=11*a) (k:=j) (p:=11)
    have zero : (0:ℕ).choose (j%11)=0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero nz)
    rw [Nat.mul_mod_right,zero,zero_mul] at h'
    exact Nat.dvd_of_mod_eq_zero h'
  have choose_scale (a b : ℕ) : (((11*a).choose (11*b) : ℕ) : ZMod 121) = (a.choose b : ℕ) := by
    induction a generalizing b with
    | zero =>
      cases b with
      | zero => simp
      | succ b => rw [mul_zero,Nat.choose_eq_zero_of_lt (by omega),Nat.choose_eq_zero_of_lt (by omega)]
    | succ a ih =>
      cases b with
      | zero => simp
      | succ b =>
        let t := 11*(b+1)
        have e : 11*(a+1)=11+11*a := by ring
        have accum : (((11+11*a).choose t : ℕ) : ZMod 121) =
            ((11*a).choose t : ℕ) + ((11*a).choose (t-11) : ℕ) := by
          rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Nat.cast_sum]
          change (∑ j ∈ Finset.range (t+1), (((11:ℕ).choose j * (11*a).choose (t-j) : ℕ) : ZMod 121)) = _
          have sub : ({0,11} : Finset ℕ) ⊆ Finset.range (t+1) := by
            intro j hj
            simp only [Finset.mem_insert,Finset.mem_singleton] at hj
            rcases hj with rfl | rfl <;> apply Finset.mem_range.mpr <;> dsimp [t] <;> omega
          rw [← Finset.sum_subset sub]
          · simp
          · intro j hj hj'
            by_cases big : 11<j
            · rw [Nat.choose_eq_zero_of_lt big,zero_mul,Nat.cast_zero]
            have z : j ≠ 0 ∧ j ≠ 11 := by simpa using hj'
            have h₁ : 11∣((11:ℕ).choose j) := (by decide : Nat.Prime 11).dvd_choose_self z.1 (by omega)
            have h₂ : 11∣(11*a).choose (t-j) := outside_choose _ _ (by dsimp [t]; omega)
            apply (ZMod.natCast_eq_zero_iff _ 121).mpr
            exact Nat.mul_dvd_mul h₁ h₂
        rw [e,accum,Nat.choose_succ_succ,Nat.cast_add]
        dsimp [t]
        rw [show 11*(b+1)-11=11*b by omega,ih,ih,add_comm]
  let ap (R : Type) [CommSemiring R] (n : ℕ) : R[X] :=
    ∑ k ∈ Finset.range (n+1), monomial k (((n.choose k : R)*((n+k).choose k : R))^2)
  have ap_coeff {R : Type} [CommSemiring R] (n k : ℕ) :
      (ap R n).coeff k = (((n.choose k : R)*((n+k).choose k : R))^2) := by
    classical
    dsimp only [ap]
    rw [finsetSum_coeff]
    simp_rw [coeff_monomial]
    by_cases h : k ≤ n
    · simp [h,Finset.mem_range]
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h),Finset.mem_range,show ¬k<n+1 by omega]
  have ap_map {R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) (n : ℕ) :
      (ap R n).map f = ap S n := by
    ext k
    simp [coeff_map,ap_coeff]
  have ap_scale (a : ℕ) : ap (ZMod 121) (11*a) = expand (ZMod 121) 11 (ap (ZMod 121) a) := by
    ext j
    rw [ap_coeff,coeff_expand (by decide : 0 < 11)]
    split_ifs with h
    · obtain ⟨k,rfl⟩ := h
      rw [show 11*a+11*k=11*(a+k) by ring,choose_scale,choose_scale,ap_coeff,Nat.mul_div_cancel_left _ (by decide : 0<11)]
    · obtain ⟨b,eq⟩ := outside_choose a j h
      rw [eq,Nat.cast_mul,mul_pow,mul_pow]
      norm_num
      rw [show (121 : ZMod 121)=0 by decide,zero_mul,zero_mul]
  have ap_scaled (a r : ℕ) : ap (ZMod 121) (a*11^r) = expand (ZMod 121) (11^r) (ap (ZMod 121) a) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ,show a*(11^r*11)=11*(a*11^r) by ring,ap_scale,ih,expand_expand]
      rw [mul_comm 11]
  let q (R : Type) [CommRing R] : R[X] := X^3 + (93*X^2 + 102*X + 47)
  have q_monic {R : Type} [CommRing R] [Nontrivial R] : (q R).Monic := by
    apply monic_X_pow_add
    compute_degree
    norm_num
  have q_degree {R : Type} [CommRing R] [Nontrivial R] : (q R).natDegree = 3 := by
    unfold q
    compute_degree <;> norm_num
  have q_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
      (q R).map f = q S := by
    simp [q]
  have ap_three {R : Type} [CommRing R] :
      ap R 3 = 1+144*X+900*X^2+400*X^3 := by
    norm_num [ap,Finset.sum_range_succ,← C_mul_X_pow_eq_monomial,Nat.choose]
  have q_irred : Irreducible (q (ZMod 11)) := by
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    apply (q_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [q_degree]; decide) (by rw [q_degree])).2
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro t ht
    have root := (mem_roots (q_monic.ne_zero)).mp ht
    have test : ∀ z : ZMod 11, z^3 + (93*z^2 + 102*z + 47) ≠ 0 := by decide
    exact test t (by simpa [Polynomial.IsRoot,q] using root)
  have ap_primitive (n : ℕ) : (ap ℤ n).IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro c h
    apply isUnit_iff_dvd_one.mpr
    simpa [ap_coeff] using (C_dvd_iff_dvd_coeff c _).mp h 0
  have ap_deg (n : ℕ) : (ap ℤ n).natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => by simp [ap_coeff,Nat.choose_eq_zero_of_lt hk])
    · rw [ap_coeff]
      have h := Nat.choose_pos (show n≤n+n by omega)
      rw [Nat.choose_self,Nat.cast_one,one_mul]
      exact pow_ne_zero _ (by exact_mod_cast h.ne')
  have scaled_mod (r : ℕ) : ap (ZMod 11) (3*11^r) = ap (ZMod 11) 3 ^ (11^r) := by
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let red := ZMod.castHom (by decide : 11∣121) (ZMod 11)
    have h := congrArg (Polynomial.map red) (ap_scaled 3 r)
    rw [ap_map,map_expand,ap_map] at h
    rw [h]
    clear h
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ,← expand_expand,ZMod.expand_card,map_pow,ih,pow_mul]
  have seed_identity : ap (ZMod 11) 3 = C 4 * q (ZMod 11) := by
    rw [ap_three]
    dsimp only [q]
    rw [C_ofNat]
    ring_nf
    reduce_mod_char
  have seed_lc (r : ℕ) :
      algebraMap ℤ (ZMod 11) (ap ℤ (3*11^r)).leadingCoeff = (4 : ZMod 11)^(11^r) := by
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let n := 3*11^r
    have h : ap (ZMod 11) n = C (4^(11^r)) * q (ZMod 11)^(11^r) := by
      rw [scaled_mod,seed_identity,mul_pow,map_pow]
    have zero4 : (4 : ZMod 11)^(11^r) ≠ 0 := by
      exact pow_ne_zero _ (by decide)
    have deg : (ap (ZMod 11) n).natDegree = n := by
      rw [h,natDegree_C_mul zero4,natDegree_pow,q_degree]
      dsimp [n]
      omega
    change algebraMap ℤ (ZMod 11) (ap ℤ n).leadingCoeff = _
    rw [← coeff_natDegree,ap_deg,← coeff_map,ap_map]
    calc
      _ = (ap (ZMod 11) n).leadingCoeff := (congrArg (ap (ZMod 11) n).coeff deg.symm).trans coeff_natDegree
      _ = _ := by rw [h,leadingCoeff_mul,leadingCoeff_C,(q_monic.pow _).leadingCoeff,mul_one]
  let M := Matrix (Fin 3) (Fin 3) (ZMod 121)
  let m0 : M := !![0, 0, 74; 1, 0, 19; 0, 1, 28]
  let m1 : M := !![72, 39, 12; 41, 100, 29; 97, 95, 98]
  let m2 : M := !![44, 93, 57; 13, 27, 106; 101, 58, 78]
  let m3 : M := !![33, 110, 52; 67, 22, 107; 44, 89, 94]
  have q_zero : m0^3 + 93*m0^2 + 102*m0 + 47 = 0 := by
    decide
  have cycle0 : m0 ^ 11 = m1 := by
    decide
  have cycle1 : m1 ^ 11 = m2 := by
    decide
  have cycle2 : m2 ^ 11 = m3 := by
    decide
  have cycle3 : m3 ^ 11 = m1 := by
    decide
  have cycle_pos (r : ℕ) : m0^(11^(r+1))=m1 ∨ m0^(11^(r+1))=m2 ∨ m0^(11^(r+1))=m3 := by
    induction r with
    | zero => exact Or.inl (by simpa using cycle0)
    | succ r ih =>
      rw [pow_succ (11:ℕ) (r+1),pow_mul]
      rcases ih with h | h | h
      · exact Or.inr (Or.inl (h ▸ cycle1))
      · exact Or.inr (Or.inr (h ▸ cycle2))
      · exact Or.inl (h ▸ cycle3)
  have residual1 : 1+144*m1+900*m1^2+400*m1^3 ≠ 0 := by
    decide
  have residual2 : 1+144*m2+900*m2^2+400*m2^3 ≠ 0 := by
    decide
  have residual3 : 1+144*m3+900*m3^2+400*m3^3 ≠ 0 := by
    decide
  have residual0 : 1+144*m0+900*m0^2+400*m0^3 ≠ 0 := by
    decide
  have kernel_square :
      (RingHom.ker (algebraMap ℤ (ZMod 11)))^2 = RingHom.ker (Int.castRingHom (ZMod 121)) := by
    change (RingHom.ker (Int.castRingHom (ZMod 11)))^2 = _
    rw [ZMod.ker_intCastRingHom,ZMod.ker_intCastRingHom,Ideal.span_singleton_pow]
    norm_num
  have to_mod_sq {g : ℤ[X]}
      (hg : g.map (Ideal.Quotient.mk ((RingHom.ker (algebraMap ℤ (ZMod 11)))^2)) = 0) :
      g.map (Int.castRingHom (ZMod 121)) = 0 := by
    ext k
    rw [coeff_map,coeff_zero]
    apply RingHom.mem_ker.mp
    rw [← kernel_square]
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← coeff_map,hg,coeff_zero]
  have no_division (r : ℕ) : ¬ q (ZMod 121) ∣ ap (ZMod 121) (3*11^r) := by
    intro ⟨w,hw⟩
    have rz : (aeval m0) (q (ZMod 121)) = 0 := by simpa [q,add_assoc,map_ofNat] using q_zero
    have ev : (aeval m0) (ap (ZMod 121) (3*11^r)) = 0 := by rw [hw,map_mul,rz,zero_mul]
    rw [ap_scaled,expand_aeval,ap_three] at ev
    simp only [map_add,map_mul,map_pow,map_one,map_ofNat,aeval_X] at ev
    cases r with
    | zero => exact residual0 (by simpa using ev)
    | succ r =>
      rcases cycle_pos r with h | h | h
      · exact residual1 (h ▸ ev)
      · exact residual2 (h ▸ ev)
      · exact residual3 (h ▸ ev)
  have family_int (r : ℕ) : Irreducible (ap ℤ (3*11^r)) := by
    let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
    let _ : Nontrivial (ZMod 121) := ⟨0,1,by decide⟩
    apply generalizedEisenstein (K := ZMod 11) (q := q ℤ) (p := 11^r)
    · simpa only [q_map] using q_irred
    · exact q_monic
    · exact ap_primitive _
    · rw [ap_deg]
      positivity
    · rw [seed_lc]
      exact pow_ne_zero _ (by decide)
    · rw [ap_map,q_map,scaled_mod,seed_identity,mul_pow,seed_lc,map_pow]
    · intro h
      have z := to_mod_sq h
      rw [map_modByMonic _ q_monic,q_map,ap_map] at z
      exact no_division r ((modByMonic_eq_zero_iff_dvd q_monic).mp z)
  have family (r : ℕ) : Irreducible (ap ℚ (3*11^r)) := by
    have h := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (ap_primitive _)).mp (family_int r)
    rwa [ap_map] at h
  simpa only [ap,C_mul_X_pow_eq_monomial,mul_pow] using family s

theorem normalized_linear {P g : ℤ[X]} (P0 : P.coeff 0 = 1)
    (hg : g ∣ P) (hd : g.natDegree = 1) :
    ∃ b : ℤ, b ≠ 0 ∧ C b*X + 1 ∣ P := by
  obtain ⟨a,ha,c,hg1⟩ := natDegree_eq_one.mp hd
  obtain ⟨V,hP⟩ := hg
  have u : c * V.coeff 0 = 1 := by simpa [hP,← hg1,mul_coeff_zero] using P0
  rcases Int.eq_one_or_neg_one_of_mul_eq_one u with hc | hc
  · exact ⟨a,ha,V,by simpa [← hg1,hc] using hP⟩
  · refine ⟨-a,neg_ne_zero.mpr ha,-V,?_⟩
    rw [hP,← hg1,hc]
    simp only [map_neg,C_1]
    ring

theorem linear_sample {P g : ℤ[X]} (P0 : P.coeff 0 = 1)
    (odd : ¬ (2:ℤ)∣P.eval 1)
    (pos : ∀ t : ℚ, 0<t → 0<(P.map (Int.castRingHom ℚ)).eval t)
    (hg : g ∣ P) (hd : g.natDegree = 1) :
    ∃ b : ℤ, 0<b ∧ 2∣b ∧ b∣P.leadingCoeff ∧ (P.map (Int.castRingHom ℚ)).eval (-1/(b:ℚ))=0 := by
  obtain ⟨b,hb,V,hP⟩ := normalized_linear P0 hg hd
  have root : (P.map (Int.castRingHom ℚ)).eval (-1/(b:ℚ)) = 0 := by
    rw [hP,Polynomial.map_mul,eval_mul]
    apply mul_eq_zero_of_left
    simp only [Polynomial.map_add,Polynomial.map_mul,map_C,map_X,Polynomial.map_one,
      eval_add,eval_mul,eval_C,eval_X,eval_one,Int.coe_castRingHom]
    field_simp
    ring
  have bp : 0 < b := by
    by_contra h
    have hn : (b:ℚ)<0 := by exact_mod_cast (show b<0 by omega)
    exact (pos _ (div_pos_of_neg_of_neg (by norm_num) hn)).ne' root
  have be : (2:ℤ)∣b := by
    by_contra h
    have h' : (2:ℤ)∣b+1 := by omega
    apply odd
    rw [hP,eval_mul]
    simpa using (dvd_mul_of_dvd_left h' (V.eval 1))
  have lc : (C b*X + 1 : ℤ[X]).leadingCoeff = b := by
    rw [← coeff_natDegree, show (C b*X + 1 : ℤ[X]).natDegree = 1 from
      natDegree_eq_one.mpr ⟨b,hb,1,by simp⟩]
    simp [coeff_one]
  exact ⟨b,bp,be,⟨V.leadingCoeff,by rw [hP,leadingCoeff_mul,lc]⟩,root⟩

theorem apery_binomial_even {k : ℕ} (h : 0 < k) (n : ℕ) :
    2∣n.choose k * (n+k).choose k := by
  have t := Nat.choose_mul (n:=n+k) (k:=2*k) (s:=k) (by omega)
  rw [show n+k-k=n by omega,show 2*k-k=k by omega] at t
  rw [mul_comm,← t]
  apply dvd_mul_of_dvd_right
  rw [← Nat.centralBinom_eq_two_mul_choose]
  exact Nat.two_dvd_centralBinom_of_one_le h

theorem ap_eval_odd {P : ℤ[X]} {n : ℕ}
    (hc : ∀ k, P.coeff k = ((n.choose k : ℤ) * ((n+k).choose k : ℤ))^2) :
    ¬ (2:ℤ) ∣ P.eval 1 := by
  let red := Int.castRingHom (ZMod 2)
  have hp : P.map red = 1 := by
    ext k
    rw [coeff_map,hc]
    cases k with
    | zero => simp
    | succ k =>
      obtain ⟨a,ha⟩ := apery_binomial_even (Nat.succ_pos k) n
      rw [← Nat.cast_mul,ha]
      simp [red,coeff_one,show (2:ZMod 2)=0 by decide]
  have hv := congrArg (Polynomial.eval (1:ZMod 2)) hp
  have hv' : red (P.eval 1)=1 := by simpa [eval_map,← eval₂_at_apply] using hv
  intro h
  obtain ⟨v,hv⟩ := h
  rw [hv,map_mul] at hv'
  change (2:ZMod 2)*red v=1 at hv'
  rw [show (2:ZMod 2)=0 by decide,zero_mul] at hv'
  exact zero_ne_one hv'

theorem ap_eval_pos {P : ℤ[X]} {n : ℕ}
    (hc : ∀ k, P.coeff k = ((n.choose k : ℤ) * ((n+k).choose k : ℤ))^2)
    (t : ℚ) (ht : 0<t) : 0<(P.map (Int.castRingHom ℚ)).eval t := by
  rw [eval_eq_sum_range]
  apply Finset.sum_pos'
  · intro k hk
    rw [coeff_map,hc]
    simp only [map_pow]
    positivity
  · refine ⟨0,Finset.mem_range.mpr (Nat.succ_pos _),?_⟩
    simp [coeff_map,hc]

theorem sampled_difference (P : ℤ[X]) (n m t : ℕ) (hdeg : P.natDegree < m)
    (hbound : t+m≤n) :
    ∑ i ∈ Finset.range (m+1), ((-1:ℤ)^(m-i) * (m.choose i : ℤ)) *
      P.eval (((t+i)%(n+1) : ℕ) : ℤ) = 0 := by
  have hz := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) (t:ℤ)
  rw [fwdDiff_iter_eq_sum_shift] at hz
  calc
    _ = ∑ i ∈ Finset.range (m+1), ((-1:ℤ)^(m-i) * (m.choose i : ℤ)) *
          P.eval ((t:ℤ)+(i:ℤ)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [Nat.mod_eq_of_lt (by omega : t+i<n+1),Nat.cast_add]
    _ = 0 := by simpa only [nsmul_eq_mul,mul_one,zsmul_eq_mul,Int.cast_id,Pi.zero_apply] using hz

theorem integer_sample_criterion (n : ℕ) (hn : 1<n) (P : ℤ[X])
    (hp0 : P.coeff 0 = 1) (hd : P.natDegree = n)
    (odd : ¬ (2:ℤ) ∣ P.eval 1)
    (pos : ∀ t : ℚ, 0<t → 0<(P.map (Int.castRingHom ℚ)).eval t)
    (lin : ∀ b : ℤ, 0<b → 2∣b → b∣P.leadingCoeff →
        (P.map (Int.castRingHom ℚ)).eval (-1/(b:ℚ)) ≠ 0)
    (samp : let Δ := fun (a : Fin (n+1) → ℤ) (t m : ℕ) => (∑ j ∈ Finset.range (m+1), ((-1 : ℤ)^(m-j) * (m.choose j : ℤ)) * a ⟨(t+j)%(n+1), Nat.mod_lt _ (Nat.succ_pos n)⟩); ∀ d : ℕ, 2≤d → 2*d≤n → ∀ u v : Fin (n+1) → ℤ,
    (∀ i : Fin (n+1), u i * v i = P.eval (i.val:ℤ)) →
    (∃ t : ℕ, t+(d+1)≤n ∧ Δ u t (d+1) ≠ 0) ∨
    (∃ t : ℕ, t+(n-d+1)≤n ∧ Δ v t (n-d+1) ≠ 0)) :
    Irreducible (P.map (Int.castRingHom ℚ)) := by
  have prim : P.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro c hc
    exact isUnit_iff_dvd_one.mpr (hp0 ▸ (C_dvd_iff_dvd_coeff c P).mp hc 0)
  apply (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast prim).mp
  have Pnz : P≠0 := fun h => by simp [h] at hp0
  constructor
  · intro hu
    have hh := natDegree_eq_zero_of_isUnit hu
    omega
  · intro g h hP
    have bad (u v : ℤ[X]) (prod : P=u*v) (nu : ¬IsUnit u) (duv : u.natDegree≤v.natDegree) : False := by
      have uz : u≠0 := fun he => Pnz (by simp [prod,he])
      have vz : v≠0 := fun he => Pnz (by simp [prod,he])
      have degs : u.natDegree + v.natDegree = n := by simpa [prod,natDegree_mul uz vz] using hd
      have du : 0<u.natDegree := by
        by_contra! z
        obtain ⟨c,rfl⟩ := natDegree_eq_zero.mp (by omega : u.natDegree=0)
        exact nu ((isPrimitive_iff_isUnit_of_C_dvd.mp prim c ⟨v,prod⟩).map C)
      by_cases one : u.natDegree=1
      · obtain ⟨b,bp,be,bl,br⟩ := linear_sample hp0 odd pos ⟨v,prod⟩ one
        exact lin b bp be bl br
      let uval : Fin (n+1) → ℤ := fun i => u.eval (i.val:ℤ)
      let vval : Fin (n+1) → ℤ := fun i => v.eval (i.val:ℤ)
      have hsam := samp u.natDegree (by omega) (by omega) uval vval
        (fun i => by simp [prod,uval,vval])
      rcases hsam with ⟨t,ht,hnz⟩ | ⟨t,ht,hnz⟩
      · exact hnz (sampled_difference u n _ t (by omega) ht)
      · exact hnz (sampled_difference v n _ t (by omega) ht)
    by_contra! hnunit
    rcases le_total g.natDegree h.natDegree with small | small
    · exact bad g h hP hnunit.1 small
    · exact bad h g (hP.trans (mul_comm g h)) hnunit.2 small

theorem main : H1 → H2 → OMA.R_oeis_a005259_R2.H3 := by
  intro linear nonlinear n hn mixed
  by_cases hf : ∃ r : ℕ, n = 3*11^r
  · obtain ⟨r,rfl⟩ := hf
    exact mixed_cubic r
  push_neg at hf
  let P : ℤ[X] := ∑ k ∈ Finset.range (n+1),
    monomial k (((n.choose k : ℤ) * ((n+k).choose k : ℤ))^2)
  have hc (k : ℕ) : P.coeff k = ((n.choose k : ℤ) * ((n+k).choose k : ℤ))^2 := by
    dsimp only [P]
    rw [finsetSum_coeff]
    simp_rw [coeff_monomial]
    by_cases h : k≤n
    · simp [h,Finset.mem_range]
    · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h),Finset.mem_range,show ¬k<n+1 by omega]
  have hp0 : P.coeff 0=1 := by simp [hc]
  have deg : P.natDegree=n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · exact natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => by simp [hc,Nat.choose_eq_zero_of_lt hk])
    · rw [hc,Nat.choose_self,Nat.cast_one,one_mul]
      have positive := Nat.choose_pos (show n≤n+n by omega)
      exact pow_ne_zero _ (by exact_mod_cast positive.ne')
  have lc : P.leadingCoeff = ((2*n).choose n : ℤ)^2 := by
    rw [← coeff_natDegree,deg,hc,Nat.choose_self,Nat.cast_one,one_mul,show n+n=2*n by omega]
  have hQ : P.map (Int.castRingHom ℚ) = OMA.S_oeis_a005259.aperyPoly n := by
    unfold OMA.S_oeis_a005259.aperyPoly
    simp only [C_mul_X_pow_eq_monomial]
    simp only [P,Polynomial.map_sum,Polynomial.map_monomial,map_pow,map_mul,map_natCast,mul_pow]
  rw [← hQ]
  apply integer_sample_criterion n hn P hp0 deg (ap_eval_odd hc) (ap_eval_pos hc)
  · intro b hb be bl
    rw [hQ]
    exact linear n hn mixed hf b hb be (lc ▸ bl)
  · intro Δ d hd hsmall u v prod
    apply nonlinear n hn mixed hf d hd hsmall u v
    intro i
    rw [prod]
    simp [P,eval_finsetSum,eval_monomial]

end OMA.R_oeis_a005259_R2_H3_R1

