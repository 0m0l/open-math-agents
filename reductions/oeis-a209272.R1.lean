import OMAStatements.S_oeis_a209272

/-!
# Cloitre's greedy squarefree continued fraction

Source https://oeis.org/A209272 (Benoit Cloitre, January 2013).
Lean statement registered by Sudharsan Rajendiran. Mirsky's classical work
on squarefree patterns provides background (doi:10.1112/plms/s2-50.7.497).

For two primitive increasing linear forms Ak+B and Ck+D, at least
N/36-2T of the coefficients 1<=k<=N give simultaneous squarefree values
whenever both terminal values are below T^2. A prime square rules out
at most one residue per form, and the elementary bound on the sum of
the reciprocal prime squares is 35/72. Thus every greedy coefficient
in the registered recurrence exists, is positive, and is at most
10000*(1+A+B+C+D) in its current state.

From every state in the actual orbit and for any K, a single admissible
choice of the next digit can force the following greedy digit to exceed K.
A Chinese-remainder construction forces every one of its first K trial
digits to introduce a prime-square factor. The same sieve keeps the one
freely chosen intermediate digit admissible. This leaves open whether
the greedy choice itself visits such states for every K. The second
residual criterion concerns the ordinary averages of logarithmic digits.
-/

namespace OMA.SquarefreeConvergents

theorem weight_nonneg (p : ℕ) : 0 ≤ (fun (p : ℕ) => if p.Prime then 1/(p:ℝ)^2 else 0) p := by
  let primeWeight : ℕ → ℝ := fun (p : ℕ) => if p.Prime then 1/(p:ℝ)^2 else 0
  change 0 ≤ primeWeight p
  dsimp only [primeWeight]
  split <;> positivity

theorem odd_end_bound (J : ℕ) :
    (∑ p ∈ Finset.range (2*J+5), (fun (p : ℕ) => if p.Prime then 1/(p:ℝ)^2 else 0) p) ≤
      35/72 - 1/(4*((J:ℝ)+2)) := by
  let primeWeight : ℕ → ℝ := fun (p : ℕ) => if p.Prime then 1/(p:ℝ)^2 else 0
  change (∑ p ∈ Finset.range (2*J+5), primeWeight p) ≤
          35/72 - 1/(4*((J:ℝ)+2))
  induction J with
  | zero => norm_num [Finset.sum_range_succ,primeWeight]
  | succ J ih =>
    let x : ℝ := J
    have h0 : 0 ≤ x := by positivity
    have oddBound : primeWeight (2*J+5) ≤ 1/(2*x+5)^2 := by
      dsimp only [primeWeight]
      split
      · norm_num [x]
      · positivity
    have evenWeight : primeWeight (2*J+6) = 0 := by
      have H : ¬ Nat.Prime (2*J+6) := by
        intro prime
        have d : 2 ∣ 2*J+6 := ⟨J+3,by ring⟩
        rcases (Nat.dvd_prime prime).mp d with h | h <;> omega
      simp [primeWeight,H]
    have small : 1/(2*x+5)^2 ≤ 1/(4*(x+2))-1/(4*(x+3)) := by
      field_simp
      nlinarith [sq_nonneg x]
    show (∑ p ∈ Finset.range ((2*J+5)+1+1), primeWeight p) ≤ _
    rw [Finset.sum_range_succ,Finset.sum_range_succ,show 2*J+5+1=2*J+6 by omega,evenWeight,add_zero]
    simp only [Nat.cast_succ]
    rw [show (J:ℝ)+1+2=(J:ℝ)+3 by ring]
    dsimp [x] at oddBound small
    linarith

theorem prime_weight_sum (T : ℕ) : (∑ p ∈ Finset.range T, (fun (p : ℕ) => if p.Prime then 1/(p:ℝ)^2 else 0) p) ≤ 35/72 := by
  let primeWeight : ℕ → ℝ := fun (p : ℕ) => if p.Prime then 1/(p:ℝ)^2 else 0
  change (∑ p ∈ Finset.range T, primeWeight p) ≤ 35/72
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=primeWeight)
    (Finset.range_mono (show T ≤ 2*T+5 by omega)) (fun p _ _ => weight_nonneg p)
  have tail : 0 ≤ 1/(4*((T:ℝ)+2)) := by positivity
  linarith [odd_end_bound T]

end OMA.SquarefreeConvergents

namespace OMA.SquarefreeConvergents
open Finset

theorem one_prime_bound {A B N p : ℕ} (ab : A.Coprime B) :
    (((fun (A B N p : ℕ) => (Icc 1 N).filter (fun k => p.Prime ∧ p*p ∣ A*k+B)) A B N p).card : ℝ) ≤ (N:ℝ)*(fun (p : ℕ) => if p.Prime then 1/(p:ℝ)^2 else 0) p + 1 := by
  let primeWeight : ℕ → ℝ := fun (p : ℕ) => if p.Prime then 1/(p:ℝ)^2 else 0
  let hits : ℕ → ℕ → ℕ → ℕ → Finset ℕ := fun (A B N p : ℕ) => (Icc 1 N).filter (fun k => p.Prime ∧ p*p ∣ A*k+B)
  change ((hits A B N p).card : ℝ) ≤ (N:ℝ)*primeWeight p + 1
  classical
  by_cases hp : p.Prime
  · have hc : (hits A B N p).card ≤ N/(p*p)+1 := by
      rw [← Finset.card_range (N/(p*p)+1)]
      apply Finset.card_le_card_of_injOn (fun k => k/(p*p))
      · intro k hk
        obtain ⟨hk,_⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp hk).2))
      · intro x hx y hy eq
        obtain ⟨_,_,dx⟩ := Finset.mem_filter.mp hx
        obtain ⟨_,_,dy⟩ := Finset.mem_filter.mp hy
        have cp : p.Coprime A := hp.coprime_iff_not_dvd.mpr (by
          intro pa
          have pv := (dvd_mul_right p p).trans dx
          have pb : p ∣ B := (Nat.dvd_add_right (pa.trans (dvd_mul_right A x))).mp pv
          exact hp.ne_one (Nat.eq_one_of_dvd_coprimes ab pa pb))
        have hc : A*x+B ≡ A*y+B [MOD p*p] := dx.modEq_zero_nat.trans dy.zero_modEq_nat
        have rem := Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_mul_iff_left.mpr ⟨cp,cp⟩).gcd_eq_one)
          (hc.add_right_cancel' B)
        change x%(p*p)=y%(p*p) at rem
        change x/(p*p)=y/(p*p) at eq
        have e := Nat.mod_add_div x (p*p)
        rw [rem,eq,Nat.mod_add_div] at e
        exact e.symm
    have frac : ((N/(p*p):ℕ):ℝ) ≤ (N:ℝ)/(p*p:ℕ) := Nat.cast_div_le
    dsimp only [primeWeight]
    rw [if_pos hp]
    push_cast at frac
    have hcast : ((hits A B N p).card : ℝ) ≤ (N/(p*p):ℕ)+1 := by exact_mod_cast hc
    calc
      _ ≤ ((N/(p*p):ℕ):ℝ)+1 := hcast
      _ ≤ (N:ℝ)/((p:ℝ)*p)+1 := by linarith
      _ = _ := by simp [pow_two,div_eq_mul_inv]
  · have emp : hits A B N p = ∅ := by simp [hits,hp]
    simp [emp,primeWeight,hp]

theorem bad_count {A B N T : ℕ} (Apos : 0<A) (ab : A.Coprime B)
    (limit : A*N+B < T*T) :
    (((fun (A B N : ℕ) => (Icc 1 N).filter (fun k => ¬Squarefree (A*k+B))) A B N).card : ℝ) ≤ (N:ℝ)*(35/72) + T := by
  let primeWeight : ℕ → ℝ := fun (p : ℕ) => if p.Prime then 1/(p:ℝ)^2 else 0
  let hits : ℕ → ℕ → ℕ → ℕ → Finset ℕ := fun (A B N p : ℕ) => (Icc 1 N).filter (fun k => p.Prime ∧ p*p ∣ A*k+B)
  let bad : ℕ → ℕ → ℕ → Finset ℕ := fun (A B N : ℕ) => (Icc 1 N).filter (fun k => ¬Squarefree (A*k+B))
  change ((bad A B N).card : ℝ) ≤ (N:ℝ)*(35/72) + T
  classical
  have cover : bad A B N ⊆ (range T).biUnion (hits A B N) := by
    intro k hk
    obtain ⟨hI,notFree⟩ := Finset.mem_filter.mp hk
    obtain ⟨kpos,kle⟩ := Finset.mem_Icc.mp hI
    rw [Nat.squarefree_iff_prime_squarefree] at notFree
    push Not at notFree
    obtain ⟨p,prime,dvd⟩ := notFree
    have psmall := Nat.le_of_dvd (show 0<A*k+B by positivity) dvd
    have bound := Nat.mul_le_mul_left A kle
    have pt : p<T := by by_contra! ge; nlinarith [Nat.mul_self_le_mul_self ge]
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_range.mpr pt,
      Finset.mem_filter.mpr ⟨hI,prime,dvd⟩⟩
  have count := (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have c : ((bad A B N).card : ℝ) ≤ ∑ p ∈ range T, ((hits A B N p).card : ℝ) := by exact_mod_cast count
  calc
    _ ≤ _ := c
    _ ≤ ∑ p ∈ range T, ((N:ℝ)*primeWeight p + 1) :=
      Finset.sum_le_sum (fun p _ => one_prime_bound ab)
    _ = (N:ℝ)*(∑ p ∈ range T, primeWeight p) + T := by simp [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := by gcongr; exact prime_weight_sum T

end OMA.SquarefreeConvergents

namespace OMA.SquarefreeConvergents
open Finset OMA.S_oeis_a209272

theorem mem_candidates {A B C D N k : ℕ} : k ∈ (fun (A B C D N : ℕ) => (Icc 1 N) \ ((fun (A B N : ℕ) => (Icc 1 N).filter (fun k => ¬Squarefree (A*k+B))) A B N ∪ (fun (A B N : ℕ) => (Icc 1 N).filter (fun k => ¬Squarefree (A*k+B))) C D N)) A B C D N ↔
    1 ≤ k ∧ k ≤ N ∧ Squarefree (A*k+B) ∧ Squarefree (C*k+D) := by
  let bad : ℕ → ℕ → ℕ → Finset ℕ := fun (A B N : ℕ) => (Icc 1 N).filter (fun k => ¬Squarefree (A*k+B))
  let candidates : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ := fun (A B C D N : ℕ) => (Icc 1 N) \ (bad A B N ∪ bad C D N)
  change k ∈ candidates A B C D N ↔
        1 ≤ k ∧ k ≤ N ∧ Squarefree (A*k+B) ∧ Squarefree (C*k+D)
  simp only [candidates,Finset.mem_sdiff,Finset.mem_union,bad,Finset.mem_filter,Finset.mem_Icc]
  tauto

/-- At least N/36−2T candidate coefficients work when both forms stay below T².
The estimate is uniform in the two primitive forms. -/
theorem count_candidates {A B C D N T : ℕ} (ha : 0<A) (hc : 0<C)
    (hab : A.Coprime B) (hcd : C.Coprime D) (la : A*N+B<T*T) (lc : C*N+D<T*T) :
    (N:ℝ)/36 - 2*T ≤ (((fun (A B C D N : ℕ) => (Icc 1 N) \ ((fun (A B N : ℕ) => (Icc 1 N).filter (fun k => ¬Squarefree (A*k+B))) A B N ∪ (fun (A B N : ℕ) => (Icc 1 N).filter (fun k => ¬Squarefree (A*k+B))) C D N)) A B C D N).card : ℝ) := by
  let bad : ℕ → ℕ → ℕ → Finset ℕ := fun (A B N : ℕ) => (Icc 1 N).filter (fun k => ¬Squarefree (A*k+B))
  let candidates : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ := fun (A B C D N : ℕ) => (Icc 1 N) \ (bad A B N ∪ bad C D N)
  change (N:ℝ)/36 - 2*T ≤ ((candidates A B C D N).card : ℝ)
  have hU : bad A B N ∪ bad C D N ⊆ Icc 1 N :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have full := Finset.card_sdiff_add_card_eq_card hU
  change (candidates A B C D N).card + (bad A B N ∪ bad C D N).card = _ at full
  rw [Nat.card_Icc] at full
  have full' : (N:ℝ) ≤ (candidates A B C D N).card + (bad A B N).card + (bad C D N).card := by
    exact_mod_cast (show N ≤ (candidates A B C D N).card + (bad A B N).card + (bad C D N).card by
      have := Finset.card_union_le (bad A B N) (bad C D N)
      omega)
  linarith [bad_count ha hab la,bad_count hc hcd lc]

theorem bounded_candidate {A B C D : ℕ} (ha : 0<A) (hc : 0<C)
    (hab : A.Coprime B) (hcd : C.Coprime D) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 10000*(1+A+B+C+D) ∧
      Squarefree (A*k+B) ∧ Squarefree (C*k+D) := by
  let bad : ℕ → ℕ → ℕ → Finset ℕ := fun (A B N : ℕ) => (Icc 1 N).filter (fun k => ¬Squarefree (A*k+B))
  let candidates : ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ := fun (A B C D N : ℕ) => (Icc 1 N) \ (bad A B N ∪ bad C D N)
  let S := 1+A+B+C+D
  have s0 : 0 < S := by dsimp [S]; omega
  have ba : A*(10000*S)+B < (101*S)*(101*S) := by
    have hA : A ≤ S := by dsimp [S]; omega
    have hB : B ≤ S := by dsimp [S]; omega
    nlinarith [Nat.mul_le_mul_right S hA,Nat.mul_le_mul_left S s0]
  have bc : C*(10000*S)+D < (101*S)*(101*S) := by
    have hC : C ≤ S := by dsimp [S]; omega
    have hD : D ≤ S := by dsimp [S]; omega
    nlinarith [Nat.mul_le_mul_right S hC,Nat.mul_le_mul_left S s0]
  have count := count_candidates ha hc hab hcd ba bc
  push_cast at count
  have sf : 0 < (S:ℝ) := by exact_mod_cast s0
  have hcard : 0 < (candidates A B C D (10000*S)).card := by
    by_contra! hn
    have eq : (candidates A B C D (10000*S)).card = 0 := by omega
    rw [eq] at count
    norm_num at count
    linarith
  obtain ⟨k,hk⟩ := Finset.card_pos.mp hcard
  exact ⟨k,mem_candidates.mp hk⟩

theorem choice_spec {A B C D : ℕ} (ha : 0<A) (hc : 0<C) (hab : A.Coprime B) (hcd : C.Coprime D) :
    let k := choice (A,B,C,D)
    1 ≤ k ∧ k ≤ 10000*(1+A+B+C+D) ∧ Squarefree (k*A+B) ∧ Squarefree (k*C+D) := by
  dsimp only
  obtain ⟨u,up,ub,U,V⟩ := bounded_candidate ha hc hab hcd
  let S := {k : ℕ | 1 ≤ k ∧ Squarefree (k*A+B) ∧ Squarefree (k*C+D)}
  have us : u ∈ S := ⟨up,by simpa [mul_comm] using U,by simpa [mul_comm] using V⟩
  have ks := Nat.sInf_mem (show S.Nonempty from ⟨u,us⟩)
  exact ⟨ks.1,(Nat.sInf_le us).trans ub,ks.2⟩

theorem registered_states (m : ℕ) :
    let s := st m
    0 < s.1 ∧ 0 < s.2.2.1 ∧ s.1.Coprime s.2.1 ∧ s.2.2.1.Coprime s.2.2.2 ∧
      Squarefree s.1 ∧ Squarefree s.2.2.1 := by
  induction m with
  | zero => simp [st]
  | succ m ih =>
    generalize he : st m = s at ih ⊢
    rcases s with ⟨A,B,C,D⟩
    obtain ⟨ha,hc,ab,cd,_,_⟩ := ih
    obtain ⟨kp,_,hP,hQ⟩ := choice_spec ha hc ab cd
    simp only [st,he]
    exact ⟨by positivity,by positivity,
      (Nat.coprime_mul_right_add_left B A _).2 ab.symm,
      (Nat.coprime_mul_right_add_left D C _).2 cd.symm,hP,hQ⟩

theorem registered_positive {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  match n with
  | 0 => omega
  | 1 => decide
  | m+2 =>
    obtain ⟨a,c,ab,cd,_,_⟩ := registered_states m
    exact (choice_spec a c ab cd).1

end OMA.SquarefreeConvergents

namespace OMA.SquarefreeConvergents

theorem solve_linear_zero {a b m : ℕ} [NeZero m] (cop : a.Coprime m) :
    ∃ r : ℕ, m ∣ a*r+b := by
  let z : ZMod m := -(b:ZMod m)*(a:ZMod m)⁻¹
  refine ⟨z.val,(ZMod.natCast_eq_zero_iff ..).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  have u : (a:ZMod m)*(a:ZMod m)⁻¹ = 1 :=
    ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime a m).mpr cop)
  calc
    _ = -(b:ZMod m)*((a:ZMod m)*(a:ZMod m)⁻¹)+(b:ZMod m) := by dsimp [z]; ring
    _ = _ := by rw [u]; ring

theorem one_blocker {A B C D k : ℕ} (ha : 0<A) (hc : 0<C) (hk : 0<k)
    (order : A*D ≤ B*C) (M : ℕ) :
    ∃ p r : ℕ, p.Prime ∧ M < p ∧ ¬ p ∣ A*r+B ∧ ¬ p ∣ C*r+D ∧ p*p ∣ k*(A*r+B)+A := by
  let E := k*(B*C-A*D)+A*C
  obtain ⟨p,big,hp⟩ := Nat.exists_infinite_primes (1+M+k*A+A+E)
  have co : p.Coprime (k*A) := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hk ha) (by omega))
  let _ : NeZero (p*p) := ⟨Nat.mul_ne_zero hp.ne_zero hp.ne_zero⟩
  obtain ⟨r,h⟩ := solve_linear_zero (a:=k*A) (b:=k*B+A) (m:=p*p)
    (Nat.coprime_mul_iff_right.mpr ⟨co.symm,co.symm⟩)
  have target : p*p ∣ k*(A*r+B)+A := by convert h using 1; ring
  have div := (dvd_mul_right p p).trans target
  have pA : ¬p ∣ A := Nat.not_dvd_of_pos_of_lt ha (by omega)
  have pE : ¬p ∣ E := Nat.not_dvd_of_pos_of_lt (by dsimp [E]; positivity) (by omega)
  refine ⟨p,r,hp,by omega,?_,?_,target⟩
  · intro t
    exact pA ((Nat.dvd_add_right (dvd_mul_of_dvd_right t k)).mp div)
  · intro t
    have iden : C*(k*(A*r+B)+A) = k*A*(C*r+D)+E := by
      dsimp [E]
      nlinarith [congrArg (fun y : ℕ => k*y) (Nat.sub_add_cancel order)]
    have pe : p ∣ k*A*(C*r+D)+E := iden ▸ dvd_mul_of_dvd_right div C
    exact pE ((Nat.dvd_add_right (dvd_mul_of_dvd_right t (k*A))).mp pe)

theorem blocking_progression {A B C D : ℕ} (ha : 0<A) (hc : 0<C) (order : A*D ≤ B*C) (K : ℕ) :
    ∃ M u : ℕ, 0 < M ∧ (A*u+B).Coprime M ∧ (C*u+D).Coprime M ∧
      ∀ t : ℕ, t ≡ u [MOD M] → ∀ k : ℕ, 1 ≤ k → k ≤ K → ¬ Squarefree (k*(A*t+B)+A) := by
  induction K with
  | zero => exact ⟨1,0,by decide,by simp,by simp,fun _ _ k hk h => by omega⟩
  | succ K ih =>
    obtain ⟨M,u,hM,hA,hC,old⟩ := ih
    obtain ⟨p,r,hp,large,pa,pc,div⟩ := one_blocker (k:=K+1) ha hc (by omega) order M
    have cp : p.Coprime M := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hM large)
    have co := Nat.coprime_mul_iff_right.mpr ⟨cp.symm,cp.symm⟩
    let w := Nat.chineseRemainder co u r
    have affine {U V x y m : ℕ} (h : x ≡ y [MOD m]) : U*x+V ≡ U*y+V [MOD m] :=
      (h.mul_left U).add_right V
    have lift {U V : ℕ} (mold : (U*u+V).Coprime M) (new : ¬p ∣ U*r+V) :
        (U*w.val+V).Coprime (M*(p*p)) := by
      apply Nat.coprime_mul_iff_right.mpr
      have O := affine (U:=U) (V:=V) w.property.1
      have P := (affine (U:=U) (V:=V) w.property.2).of_dvd (dvd_mul_right p p)
      have W : ¬p ∣ U*w.val+V := fun d => new ((P.dvd_iff (dvd_refl p)).mp d)
      have prime := (hp.coprime_iff_not_dvd.mpr W).symm
      exact ⟨O.gcd_eq.trans mold.gcd_eq_one,Nat.coprime_mul_iff_right.mpr ⟨prime,prime⟩⟩
    refine ⟨M*(p*p),w.val,Nat.mul_pos hM (Nat.mul_pos hp.pos hp.pos),lift hA pa,lift hC pc,?_⟩
    intro t ht k hk bound
    rcases Nat.lt_or_eq_of_le bound with smaller | rfl
    · exact old t ((ht.of_dvd (dvd_mul_right M (p*p))).trans w.property.1) k hk (by omega)
    · have classR := (ht.of_dvd (dvd_mul_left (p*p) M)).trans w.property.2
      have res := ((affine (U:=A) (V:=B) classR).mul_left (K+1)).add_right A
      exact fun h => Nat.squarefree_iff_prime_squarefree.mp h p hp ((res.dvd_iff (dvd_refl _)).mpr div)

end OMA.SquarefreeConvergents

namespace OMA.SquarefreeConvergents
open OMA.S_oeis_a209272

theorem one_sided_extension {A B C D : ℕ} (ha : 0<A) (hc : 0<C)
    (ab : A.Coprime B) (cd : C.Coprime D) (order : A*D ≤ B*C) (K : ℕ) :
    ∃ t : ℕ, 1 ≤ t ∧ Squarefree (t*A+B) ∧ Squarefree (t*C+D) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ K → ¬ Squarefree (k*(t*A+B)+A) := by
  obtain ⟨M,u,hM,hA,hC,block⟩ := blocking_progression ha hc order K
  have cA : (A*M).Coprime (A*u+B) :=
    Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_left_add_right A B u).mpr ab,hA.symm⟩
  have cC : (C*M).Coprime (C*u+D) :=
    Nat.coprime_mul_iff_left.mpr ⟨(Nat.coprime_mul_left_add_right C D u).mpr cd,hC.symm⟩
  obtain ⟨z,zp,_,az,cz⟩ := bounded_candidate (Nat.mul_pos ha hM) (Nat.mul_pos hc hM) cA cC
  let t := M*z+u
  have form (x y : ℕ) : t*x+y = (x*M)*z+(x*u+y) := by dsimp [t]; ring
  have tpos : 0<t := by dsimp [t]; positivity
  refine ⟨t,tpos,by rwa [form],by rwa [form],?_⟩
  intro k kp small
  simpa only [mul_comm A t] using block t Nat.ModEq.modulus_mul_add k kp small

/-- From any primitive state, an admissible alternative digit can force the *next*
greedy digit beyond any preset bound. Only that one intervening digit is freely chosen. -/
theorem force_next_digit {A B C D : ℕ} (ha : 0<A) (hc : 0<C)
    (ab : A.Coprime B) (cd : C.Coprime D) (K : ℕ) :
    ∃ t : ℕ, 1 ≤ t ∧ Squarefree (t*A+B) ∧ Squarefree (t*C+D) ∧
      K < choice (t*A+B,A,t*C+D,C) := by
  have extn : ∃ t : ℕ, 1 ≤ t ∧ Squarefree (t*A+B) ∧ Squarefree (t*C+D) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ K →
        ¬(Squarefree (k*(t*A+B)+A) ∧ Squarefree (k*(t*C+D)+C)) := by
    rcases le_total (A*D) (B*C) with h | h
    · obtain ⟨t,ht,U,V,block⟩ := one_sided_extension ha hc ab cd h K
      exact ⟨t,ht,U,V,fun k kp b h => block k kp b h.1⟩
    · obtain ⟨t,ht,V,U,block⟩ := one_sided_extension hc ha cd ab (by simpa [mul_comm] using h) K
      exact ⟨t,ht,U,V,fun k kp b h => block k kp b h.2⟩
  obtain ⟨t,tp,U,V,block⟩ := extn
  let s := (t*A+B,A,t*C+D,C)
  have hA : (t*A+B).Coprime A := (Nat.coprime_mul_right_add_left B A t).mpr ab.symm
  have hC : (t*C+D).Coprime C := (Nat.coprime_mul_right_add_left D C t).mpr cd.symm
  obtain ⟨kp,_,u,v⟩ := choice_spec (by positivity) (by positivity) hA hC
  refine ⟨t,tp,U,V,?_⟩
  by_contra! small
  exact block _ kp small ⟨u,v⟩

theorem registered_alternative (m K : ℕ) :
    let s := st m
    ∃ t : ℕ, 1 ≤ t ∧ Squarefree (t*s.1+s.2.1) ∧ Squarefree (t*s.2.2.1+s.2.2.2) ∧
      K < choice (t*s.1+s.2.1,s.1,t*s.2.2.1+s.2.2.2,s.2.2.1) := by
  obtain ⟨a,c,ab,cd,_,_⟩ := registered_states m
  exact force_next_digit a c ab cd K

end OMA.SquarefreeConvergents

namespace OMA.R_oeis_a209272_R1
open OMA.S_oeis_a209272 OMA.SquarefreeConvergents Filter

/-- Along the fixed greedy orbit there is a state blocking every initial run of B trial digits. -/
def H1 : Prop := ∀ B : ℕ, ∃ m : ℕ, ∀ k : ℕ, 1 ≤ k → k ≤ B →
  ¬(Squarefree (k*(st m).1+(st m).2.1) ∧ Squarefree (k*(st m).2.2.1+(st m).2.2.2))

/-- The logarithmic digit averages have a finite limit whose exponential differs from Khinchin's constant. -/
def H2 : Prop := ∃ u : ℝ, Real.exp u ≠ khinchin ∧ Tendsto
  (fun n : ℕ => (∑ i ∈ Finset.Icc 1 n, Real.log (a i : ℝ)) / (n:ℝ)) atTop (nhds u)

theorem geometric_log_formula (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 n, (a i : ℝ)) ^ (1/(n:ℝ)) =
      Real.exp ((∑ i ∈ Finset.Icc 1 n, Real.log (a i : ℝ))/(n:ℝ)) := by
  have pos (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : (0:ℝ)<a i := by
    exact_mod_cast (registered_positive (Finset.mem_Icc.mp hi).1)
  rw [Real.rpow_def_of_pos (Finset.prod_pos pos),Real.log_prod (fun i h => (pos i h).ne')]
  congr 1
  ring

theorem necessary (given : type_of% @OMA.S_oeis_a209272.main) : H1 ∧ H2 := by
  constructor
  · intro B
    obtain ⟨n,hn,big⟩ := given.1 (B+1)
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => simp [a] at big
      | succ m =>
        refine ⟨m,?_⟩
        intro k kp kb good
        have bound : choice (st m) ≤ k := Nat.sInf_le
          (show k ∈ {k : ℕ | 1 ≤ k ∧ Squarefree (k*(st m).1+(st m).2.1) ∧
            Squarefree (k*(st m).2.2.1+(st m).2.2.2)} from ⟨kp,good⟩)
        change B+1 < choice (st m) at big
        omega
  · obtain ⟨L,diff,lim⟩ := given.2
    simp_rw [geometric_log_formula] at lim
    have left (n : ℕ) : 0 ≤ (∑ i ∈ Finset.Icc 1 n, Real.log (a i : ℝ))/(n:ℝ) := by
      apply div_nonneg _ (Nat.cast_nonneg _)
      apply Finset.sum_nonneg
      intro i hi
      apply Real.log_nonneg
      exact_mod_cast registered_positive (Finset.mem_Icc.mp hi).1
    have pos : 0 < L := lt_of_lt_of_le zero_lt_one
      (ge_of_tendsto lim (Eventually.of_forall (fun n => Real.one_le_exp (left n))))
    refine ⟨Real.log L,by rwa [Real.exp_log pos],?_⟩
    simpa only [Function.comp_def,Real.log_exp] using (Real.continuousAt_log pos.ne').tendsto.comp lim

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a209272.main := by
  intro cover logLimit
  constructor
  · intro B
    obtain ⟨m,block⟩ := cover B
    obtain ⟨pa,qc,pairA,pairC,_,_⟩ := registered_states m
    obtain ⟨at_least,_,num,den⟩ := choice_spec pa qc pairA pairC
    refine ⟨m+2,by omega,?_⟩
    change B < choice (st m)
    by_contra! bound
    exact block _ at_least bound ⟨num,den⟩
  · obtain ⟨u,diff,H⟩ := logLimit
    refine ⟨Real.exp u,diff,?_⟩
    simp_rw [geometric_log_formula]
    exact Real.continuous_exp.continuousAt.tendsto.comp H

end OMA.R_oeis_a209272_R1
