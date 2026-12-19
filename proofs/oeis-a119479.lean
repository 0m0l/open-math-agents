/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @SudharsanAnimations (upstream commit a97846ba8082c393b02c6feb073aa821bbf7a9b4).
Proof from @asieke (PR #127363, commit 2943a9afa78d84e4f90a290520e6d682dce0b75f).
Source: https://github.com/asieke/open-math-agents/blob/2943a9afa78d84e4f90a290520e6d682dce0b75f/proofs/oeis-a119479.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a119479

open OMA.S_oeis_a119479 Polynomial ArithmeticFunction

namespace OMA.A119479Proof

lemma linearSubst {A B d : ℤ} (g : ℤ[X]) (hA : d ∣ A) (hB : d ∣ g.eval B) :
    C d ∣ g.comp (C A * X + C B) := by
  let l : ℤ[X] := C A * X + C B
  have h := sub_dvd_eval_sub l (C B) (g.map C)
  rw [eval_map_apply, eval_map] at h
  change l-C B ∣ g.comp l - C (g.eval B) at h
  have hl : C d ∣ l-C B := by simpa [l] using dvd_mul_of_dvd_left (map_dvd C hA) X
  exact (dvd_sub_left (map_dvd C hB)).mp (hl.trans h)

lemma primitiveFromLocal {f : ℤ[X]} (hf : ∀ p : ℕ, p.Prime → ∃ x : ℤ, ¬(p:ℤ) ∣ f.eval x) :
    f.IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro r hr
  by_contra! h
  have hr1 : r.natAbs ≠ 1 := by simpa [Int.isUnit_iff_natAbs_eq] using h
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hr1
  obtain ⟨x,hx⟩ := hf p hp
  apply hx
  have h' := map_dvd (evalRingHom x) hr
  simp at h'
  exact (Int.natCast_dvd.mpr hd).trans h'

lemma substIrred {g f : ℤ[X]} {A B d : ℤ} (hA : 0<A) (hd : 0<d)
    (he : g.comp (C A*X+C B)=C d*f)
    (hprim : f.IsPrimitive) (hdeg : g.natDegree=1 ∨ g.natDegree=2)
    (hnr : g.natDegree=2 → ∀ x : ℚ, ¬ (g.map (Int.castRingHom ℚ)).IsRoot x)
    (hl : 0 < g.leadingCoeff) : Irreducible f ∧ 0 < f.leadingCoeff := by
  let l : ℤ[X] := C A*X+C B
  have hld : l.natDegree=1 := natDegree_linear hA.ne'
  have hll : l.leadingCoeff=A := leadingCoeff_linear hA.ne'
  change g.comp l = C d*f at he
  have hfd := congrArg natDegree he
  rw [natDegree_comp,hld,mul_one,natDegree_C_mul hd.ne'] at hfd
  have hfl := congrArg leadingCoeff he
  rw [leadingCoeff_comp (by omega),hll,leadingCoeff_mul,leadingCoeff_C] at hfl
  have hpos : 0 < g.leadingCoeff*A^g.natDegree := by positivity
  refine ⟨IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim |>.mpr ?_, by nlinarith⟩
  have hmap : (f.map (Int.castRingHom ℚ)).natDegree=f.natDegree :=
    natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective f
  rcases hdeg with hg|hg
  · apply irreducible_of_degree_eq_one
    exact degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 1) |>.mpr (by omega)
  · apply irreducible_of_degree_le_three_of_not_isRoot (by rw [Finset.mem_Icc]; omega)
    intro x hx
    have hh := congrArg (fun v : ℤ[X] => (v.map (Int.castRingHom ℚ)).eval x) he
    simp only [map_comp,eval_comp,Polynomial.map_mul,map_C,eval_mul,eval_C,hx.eq_zero,mul_zero] at hh
    exact hnr hg _ hh

-- Combine local values having the required prime exponents by the Chinese
-- remainder theorem. Substitution along the resulting progression and division
-- by the fixed factors yield primitive linear or quadratic polynomials.
lemma polynomialFamily (H : HypothesisH) {k r : ℕ} (P u : Fin r → ℕ)
    (v : Fin r → Fin k → ℕ) (g : Fin k → ℤ[X])
    (hp : ∀ j, (P j).Prime) (hinj : Function.Injective P)
    (hb : ∀ j i, v j i ≤ u j)
    (hloc : ∀ j, ∃ c : ℤ, ∀ i, (P j : ℤ)^v j i ∣ (g i).eval c ∧
      ¬(P j : ℤ)^(v j i+1) ∣ (g i).eval c)
    (hother : ∀ q : ℕ, q.Prime → (∀ j, q ≠ P j) → ∀ i, ¬(q : ℤ) ∣ (g i).eval 1)
    (hdeg : ∀ i, (g i).natDegree=1 ∨ (g i).natDegree=2)
    (hnr : ∀ i, (g i).natDegree=2 → ∀ x : ℚ, ¬ ((g i).map (Int.castRingHom ℚ)).IsRoot x)
    (hlead : ∀ i, 0 < (g i).leadingCoeff) (T : ℕ) :
    ∃ s : ℕ, T < s ∧ ∀ i, ∃ y : ℕ, y.Prime ∧
      (g i).eval (s:ℤ) = (∏ j, (P j : ℤ)^v j i) * y := by
  classical
  choose c hc using hloc
  let M (j) := P j ^ (u j+1)
  let d (i) := ∏ j, P j ^ v j i
  let A := ∏ j, M j
  have hM j : 0 < M j := pow_pos (hp j).pos _
  have hA : 0 < A := Finset.prod_pos fun j _ => hM j
  have hd i : 0 < d i := Finset.prod_pos fun j _ => pow_pos (hp j).pos _
  have hdA i : d i ∣ A := Finset.prod_dvd_prod_of_dvd _ _ fun j _ =>
    pow_dvd_pow _ (Nat.le_succ_of_le (hb j i))
  let res (j) := ((c j) % (M j : ℤ)).toNat
  let B := Nat.chineseRemainderOfFinset res M Finset.univ (fun j _ => (hM j).ne')
    (fun j _ l _ h => (((Nat.coprime_primes (hp j) (hp l)).mpr (hinj.ne h)).pow_left _).pow_right _)
  have hBC (j) : (M j : ℤ) ∣ (B.val:ℤ) - c j := by
    apply Int.modEq_iff_dvd.mp
    apply Int.ModEq.trans (b := (res j : ℤ)) _ (Int.natCast_modEq_iff.mpr (B.prop j (Finset.mem_univ _)).symm)
    dsimp [res]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (hM j).ne'))]
    simp [Int.ModEq]
  have htransfer (j i) (w : ℕ) (hw : w ≤ u j+1) :
      (P j : ℤ)^w ∣ (g i).eval B.val ↔ (P j : ℤ)^w ∣ (g i).eval (c j) := by
    apply dvd_iff_dvd_of_dvd_sub
    exact ((by exact_mod_cast pow_dvd_pow (P j) hw : (P j : ℤ)^w ∣ (M j : ℤ)).trans (hBC j)).trans
      (sub_dvd_eval_sub _ _ _)
  have hdB (i) : (d i : ℤ) ∣ (g i).eval B.val := by
    dsimp [d]; push_cast
    apply Fintype.prod_dvd_of_coprime
    · intro a b hab
      change IsCoprime ((P a : ℤ)^v a i) ((P b : ℤ)^v b i)
      norm_cast
      exact (((Nat.coprime_primes (hp a) (hp b)).mpr (hinj.ne hab)).pow_left (v a i) |>.pow_right (v b i))
    · intro j
      exact (htransfer j i _ (Nat.le_succ_of_le (hb j i))).mpr (hc j i).1
  choose f he using fun i => linearSubst (B := (B.val:ℤ)) (g i) (by exact_mod_cast hdA i : (d i:ℤ) ∣ (A:ℤ)) (hdB i)
  have hev i (t : ℤ) : (g i).eval (A*t+B.val) = (d i : ℤ)*(f i).eval t := by
    simpa using congrArg (eval t) (he i)
  have loc (q : ℕ) (hq : q.Prime) : ∃ t : ℤ, ∀ i, ¬(q : ℤ) ∣ (f i).eval t := by
    by_cases h : ∃ j, q=P j
    · obtain ⟨j,rfl⟩ := h
      use 0
      intro i hi
      apply (hc j i).2
      apply (htransfer j i _ (Nat.succ_le_succ (hb j i))).mp
      have he0 := hev i 0
      simp only [mul_zero,zero_add] at he0
      rw [he0,pow_succ]
      apply mul_dvd_mul _ hi
      exact_mod_cast Finset.dvd_prod_of_mem (fun j => P j ^ v j i) (Finset.mem_univ j)
    · push Not at h
      have hqA : ¬ q ∣ A := by
        intro hh
        obtain ⟨j,_,hj⟩ := (hq.prime.dvd_finsetProd_iff M).mp hh
        exact h j ((Nat.prime_dvd_prime_iff_eq hq (hp j)).mp (hq.dvd_of_dvd_pow hj))
      obtain ⟨a,b,hab⟩ := (hq.coprime_iff_not_dvd.mpr hqA).symm.isCoprime
      let t := a*(1-(B.val:ℤ))
      use t
      intro i hh
      apply hother q hq h i
      have hdv : (q : ℤ) ∣ (g i).eval (A*t+B.val) := hev i t ▸ dvd_mul_of_dvd_right hh _
      apply (dvd_iff_dvd_of_dvd_sub _).mp hdv
      apply Dvd.dvd.trans _ (sub_dvd_eval_sub _ _ _)
      use b*((B.val:ℤ)-1)
      dsimp [t]
      linear_combination (1-(B.val:ℤ))*hab
  have hff (i) := substIrred (by exact_mod_cast hA : 0 < (A:ℤ))
    (by exact_mod_cast hd i : 0 < (d i:ℤ)) (he i)
    (primitiveFromLocal (fun q hq => (loc q hq).imp (fun t ht => ht i))) (hdeg i) (hnr i) (hlead i)
  have hprod q (hq : Nat.Prime q) : ∃ t : ℤ, ¬(q:ℤ) ∣ ∏ i, (f i).eval t := by
    obtain ⟨t,ht⟩ := loc q hq
    exact ⟨t,fun hh => by obtain ⟨i,_,hi⟩ := ((Nat.prime_iff_prime_int.mp hq).dvd_finsetProd_iff _).mp hh; exact ht i hi⟩
  obtain ⟨t,ht,hgt⟩ := (H k f hff hprod).exists_gt T
  refine ⟨A*t+B.val,by nlinarith,?_⟩
  intro i
  refine ⟨((f i).eval (t:ℤ)).natAbs,(ht i).2,?_⟩
  rw [Int.natCast_natAbs,abs_of_pos (ht i).1]
  simpa [d] using hev i t

-- Once the prescribed prime powers have been removed from each shift,
-- Schinzel's hypothesis supplies one further prime factor per shift.
lemma fromLocal (H : HypothesisH) {k n r : ℕ} (P u : Fin r → ℕ) (v : Fin r → Fin k → ℕ)
    (hp : ∀ j, (P j).Prime) (hinj : Function.Injective P)
    (hsmall : ∀ q, Nat.Prime q → q ≤ k → ∃ j, P j = q)
    (hbound : ∀ j i, v j i ≤ u j)
    (hloc : ∀ j, ∃ c : ℕ, ∀ i : Fin k,
      P j ^ v j i ∣ c + i.val ∧ ¬ P j ^ (v j i + 1) ∣ c + i.val)
    (hcount : ∀ i, (∏ j, (v j i + 1)) * 2 = n) : k ∈ runs n := by
  let g (i : Fin k) : ℤ[X] := X + C (i.val : ℤ)
  let d (i : Fin k) := ∏ j, P j ^ v j i
  have localFactors j : ∃ c : ℤ, ∀ i, (P j : ℤ) ^ v j i ∣ (g i).eval c ∧
      ¬ (P j : ℤ) ^ (v j i + 1) ∣ (g i).eval c := by
    obtain ⟨c,hc⟩ := hloc j
    refine ⟨c, fun i => ?_⟩
    simp only [g, eval_add, eval_X, eval_C]
    exact_mod_cast hc i
  have other (q : ℕ) (hq : q.Prime) (hn : ∀ j, q ≠ P j) (i : Fin k) :
      ¬ (q : ℤ) ∣ (g i).eval 1 := by
    have hkq : k < q := by
      by_contra! h
      obtain ⟨j,hj⟩ := hsmall q hq h
      exact hn j hj.symm
    simp only [g, eval_add, eval_X, eval_C]
    intro hd
    have h : q ∣ 1 + i.val := by exact_mod_cast hd
    have := Nat.le_of_dvd (by omega : 0 < 1 + i.val) h
    omega
  let bound := ∑ i, d i
  obtain ⟨s,hs,hfirst⟩ := polynomialFamily H P u v g hp hinj hbound localFactors other
    (fun i => Or.inl (natDegree_X_add_C _))
    (fun i h => by rw [show (g i).natDegree = 1 from natDegree_X_add_C _] at h; contradiction)
    (fun i => by rw [show (g i).leadingCoeff = 1 from leadingCoeff_X_add_C _]; decide) (bound^2)
  refine ⟨s,by omega,?_⟩
  intro t ht
  let i : Fin k := ⟨t,ht⟩
  obtain ⟨y,hy,heq⟩ := hfirst i
  have he : s+t = d i * y := by
    simp only [g,eval_add,eval_X,eval_C] at heq
    exact_mod_cast (by simpa [d,i] using heq :
      (s:ℤ) + t = (d i : ℤ) * y)
  have hd : d i ≤ bound := Finset.single_le_sum (f := d) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hlt : d i < y := by
    by_contra! h
    have := Nat.mul_le_mul hd (h.trans hd)
    nlinarith
  have hdpos : 0 < d i := Finset.prod_pos fun j _ => pow_pos (hp j).pos _
  have hc := (hy.coprime_iff_not_dvd.mpr (fun h => (not_le.mpr hlt) (Nat.le_of_dvd hdpos h))).symm
  rw [he,hc.card_divisors_mul,hy.divisors]
  have hprod (S : Finset (Fin r)) :
      (∏ j ∈ S, P j ^ v j i).divisors.card = ∏ j ∈ S, (v j i + 1) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have cop : (P a ^ v a i).Coprime (∏ j ∈ S, P j ^ v j i) := by
        apply Nat.Coprime.prod_right
        intro j hj
        have haj : a ≠ j := fun h => ha (h.symm ▸ hj)
        exact (((Nat.coprime_primes (hp a) (hp j)).mpr (hinj.ne haj)).pow_left _).pow_right _
      simp [Finset.prod_insert ha,cop.card_divisors_mul,ih,Nat.divisors_prime_pow (hp a)]
  simpa [d,hprod,hy.ne_one.symm] using hcount i

-- A term congruent to four modulo eight contributes a factor of three
-- to the divisor count.
lemma upperSeven {n : ℕ} (hn : ¬3 ∣ n) : ∀ L ∈ runs n, L ≤ 7 := by
  rintro L ⟨m, hm, h⟩
  by_contra! hL
  let i := (12 - m % 8) % 8
  have hi : i < 8 := Nat.mod_lt _ (by decide)
  have h4 : m + i = 4 * (2 * ((m + i) / 8) + 1) := by dsimp [i]; omega
  have hc : Nat.Coprime 4 (2 * ((m + i) / 8) + 1) := by
    have ht : Nat.Coprime 2 (2 * ((m + i) / 8) + 1) :=
      Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    exact ht.pow_left 2
  apply hn
  rw [← h i (by omega), h4, hc.card_divisors_mul]
  have hd : (4 : ℕ).divisors.card = 3 := by decide
  rw [hd]
  exact dvd_mul_right _ _

lemma exactPower {p : ℕ} (hp : 1 < p) (e : ℕ) : p^e ∣ p^e ∧ ¬ p^(e+1) ∣ p^e :=
  ⟨dvd_refl _, fun h => by have := (Nat.pow_dvd_pow_iff_le_right hp).mp h; omega⟩

lemma triple (H : HypothesisH) (m : ℕ) : 3 ∈ runs (2 * (m+2)) := by
  let P : Fin 3 → ℕ := ![3, 2, 5]
  let v (j i : Fin 3) := if j = i then m+1 else 0
  refine fromLocal H P (fun _ => m+1) v (by decide) (by decide) ?_ ?_ ?_ ?_
  · intro q hq h
    interval_cases q <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | norm_num at hq
  · intro j i
    simp [v]; split <;> omega
  · intro j
    use P j ^ (m+1) - j.val
    intro i
    by_cases hij : j = i
    · subst i
      have hle : j.val ≤ P j ^ (m+1) := by
        have hx : 2 ≤ P j := by fin_cases j <;> decide
        have hy : P j ≤ P j ^ (m+1) := le_self_pow₀ (by omega) (by omega)
        omega
      simpa [v, Nat.sub_add_cancel hle] using exactPower (by fin_cases j <;> decide : 1 < P j) (m+1)
    · fin_cases j <;> fin_cases i <;> simp_all [v, P, pow_succ, Matrix.cons_val, Fin.isValue] <;>
        first | omega | (have := Nat.one_le_pow m _ (by decide : 0 < 2); omega) |
          (have := Nat.one_le_pow m _ (by decide : 0 < 5); omega)
  · intro i
    fin_cases i <;> simp [Fin.prod_univ_succ, v] <;> omega

-- Each row prescribes the exponent of one prime at all seven positions.
-- The extra entries record the other multiples of two and three in the run.
set_option maxHeartbeats 1200000 in
lemma seven (H : HypothesisH) (m : ℕ) : 7 ∈ runs (4*(m+2)) := by
  let P : Fin 7 → ℕ := ![7,3,5,2,11,13,17]
  let u : Fin 7 → ℕ := ![2*m+3,m+1,2*m+3,2*m+3,m+1,m+1,2*m+3]
  let v (j i : Fin 7) := if j = i then u j else
    if (j = 3 ∧ (i = 1 ∨ i = 5)) ∨ (j = 1 ∧ i = 4) then 1 else 0
  refine fromLocal H P u v (by decide) (by decide) ?_ ?_ ?_ ?_
  · intro q hq h
    interval_cases q <;> first | exact ⟨0,rfl⟩ | exact ⟨1,rfl⟩ | exact ⟨2,rfl⟩ | exact ⟨3,rfl⟩ | norm_num at hq
  · intro j i
    dsimp [v]
    split
    · rfl
    · split
      · fin_cases j <;> simp [u, Matrix.cons_val]
      · omega
  · intro j
    use P j ^ u j - j.val
    have hlow : j.val ≤ P j ^ u j := by
      have helper (p e i : ℕ) (hp : 1 ≤ p) (he : 0 < e) (hi : i ≤ p) : i ≤ p^e :=
        hi.trans (le_self_pow₀ hp he.ne')
      fin_cases j <;> simp [P,u,Matrix.cons_val] <;> first | apply helper <;> omega | (simp [pow_succ]; have := Nat.one_le_pow (2*m) 2 two_pos; omega)
    intro i
    by_cases he : j = i
    · subst i
      simpa [v, Nat.sub_add_cancel hlow] using exactPower (by fin_cases j <;> decide : 1 < P j) (u j)
    · fin_cases j <;> fin_cases i <;> simp_all [v,P,u,Matrix.cons_val,Fin.isValue] <;>
        (cases m <;> simp [pow_succ] at *; omega)
  · intro i
    fin_cases i <;> simp [Fin.prod_univ_succ, v, u] <;> omega

lemma fourth (H : HypothesisH) {n : ℕ} (hn : 4 < n) (h4 : 4 ∣ n) (h3 : ¬3 ∣ n) :
    IsGreatest (runs n) 7 := by
  obtain ⟨k, rfl⟩ := h4
  exact ⟨by convert seven H (k-2) using 2; omega, upperSeven h3⟩

lemma primeCountBound {N : ℕ} (hN : N ≠ 0) :
    N.primeFactors.card ≤ cardFactors N.divisors.card := by
  rw [Nat.card_divisors hN]
  let f := fun p => N.factorization p + 1
  change _ ≤ cardFactors (∏ p ∈ N.primeFactors, f p)
  have aux (S : Finset ℕ) (hs : S ⊆ N.primeFactors) :
      S.card ≤ cardFactors (∏ p ∈ S, f p) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have ham := hs (Finset.mem_insert_self a S)
      have hp := (Nat.prime_of_mem_primeFactors ham).factorization_pos_of_dvd hN (Nat.dvd_of_mem_primeFactors ham)
      have hf : 0 < cardFactors (f a) := cardFactors_pos_iff_one_lt.mpr (by dsimp [f]; omega)
      rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, cardFactors_mul (by simp [f])
        (Finset.prod_ne_zero_iff.mpr (by simp [f]))]
      have := ih (Finset.Subset.trans (Finset.subset_insert _ _) hs)
      omega
  exact aux _ (by rfl)

lemma powerOfCount {N d : ℕ} (hN : 0 < N)
    (hd : ∀ a, a ∣ N.divisors.card → d ∣ a-1) : ∃ x : ℕ, N = x^d := by
  use ∏ q ∈ N.primeFactors, q^(N.factorization q / d)
  rw [← Finset.prod_pow]
  refine (Nat.prod_primeFactors_pow_factorization hN.ne').trans (Finset.prod_congr rfl ?_)
  intro q hq
  rw [← pow_mul, Nat.div_mul_cancel]
  simpa using hd (N.factorization q+1) (by
    rw [Nat.card_divisors hN.ne']
    exact Finset.dvd_prod_of_mem _ hq)

lemma existsPrimeInt {z : ℤ} (hz : 1 < z.natAbs) :
    ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ z := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (by omega : z.natAbs ≠ 1)
  exact ⟨q,hq, Int.natCast_dvd.mpr hd⟩

-- For an odd prime l, the geometric sum can share only l with z - 1,
-- and that shared prime has exponent one. A larger sum has a new prime.
lemma geomNewPrime {z : ℤ} {l : ℕ} (hl : l.Prime) (ho : Odd l)
    (hb : (l : ℤ) < |∑ i ∈ Finset.range l, z^i|) :
    ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ z^l-1 ∧ ¬ (q : ℤ) ∣ z-1 := by
  let s := ∑ i ∈ Finset.range l, z^i
  have hs : l < s.natAbs := by exact_mod_cast (Int.natCast_natAbs s ▸ hb : (l : ℤ) < (s.natAbs : ℤ))
  have hgood {q : ℕ} (hq : q.Prime) (hd : (q : ℤ) ∣ s) (hbad : (q : ℤ) ∣ z-1) :
      q = l := by
    have h := (dvd_geom_sum₂_iff_of_dvd_sub (n := l) hbad).mp (by simpa [s] using hd)
    have h' : q ∣ l := by exact_mod_cast (by simpa using h : (q : ℤ) ∣ l)
    exact (Nat.prime_dvd_prime_iff_eq hq hl).mp h'
  suffices hw : ∃ q : ℕ, q.Prime ∧ (q : ℤ) ∣ s ∧ ¬ (q : ℤ) ∣ z-1 by
    obtain ⟨q,hq,hqs,hqz⟩ := hw
    exact ⟨q,hq, (geom_sum_mul z l ▸ dvd_mul_of_dvd_left hqs (z-1)), hqz⟩
  by_contra! hh
  obtain ⟨q,hq,hqs⟩ := existsPrimeInt (lt_trans hl.one_lt hs)
  have hqz := hh q hq hqs
  have hEq := hgood hq hqs hqz
  subst l
  obtain ⟨b,hb'⟩ := hqs
  have hbig : 1 < b.natAbs := by
    rw [hb', Int.natAbs_mul, Int.natAbs_natCast] at hs
    nlinarith
  obtain ⟨a,ha,had⟩ := existsPrimeInt hbig
  have has : (a : ℤ) ∣ s := hb' ▸ dvd_mul_of_dvd_right had _
  have hEq := hgood ha has (hh a ha has)
  subst a
  have hno : ¬ (q : ℤ) ∣ z := by
    intro h
    have hh' := Int.dvd_sub h hqz
    simp only [sub_sub_cancel] at hh'
    exact hq.not_dvd_one (by exact_mod_cast hh')
  have he := emultiplicity_geom_sum₂_eq_one (Nat.prime_iff_prime_int.mp hq) ho hqz hno
  have hsq : (q : ℤ)^2 ∣ s := by rw [hb',sq]; exact mul_dvd_mul_left _ had
  have h2 := (emultiplicity_eq_coe.mp (show emultiplicity (q : ℤ)
    (∑ i ∈ Finset.range q, z^i * (1:ℤ)^(q-1-i)) = (1:ℕ) from he)).2
  exact h2 (by simpa [s] using hsq)

lemma bigGeom {z : ℤ} {l : ℕ} (hz : 3 ≤ |z|) (hl : 3 ≤ l) :
    (l : ℤ) < |∑ i ∈ Finset.range l, z^i| := by
  have aux (n : ℕ) (hn : 3 ≤ n) : (n : ℤ) * (|z|+1)+1 < |z|^n := by
    induction n, hn using Nat.le_induction with
    | base => norm_num; nlinarith [sq_nonneg (|z|-3), mul_nonneg (sq_nonneg |z|) (by linarith : 0 ≤ |z|-3)]
    | succ k hk ih =>
      rw [pow_succ, Nat.cast_succ]
      have hk' : (3 : ℤ) ≤ k := by exact_mod_cast hk
      nlinarith [mul_le_mul_of_nonneg_right ih.le (by positivity : 0 ≤ |z|),
        mul_nonneg (show 0 ≤ (k:ℤ)-3 by linarith) (show 0 ≤ |z|^2 - 1 by nlinarith)]
  by_contra! h
  have h1 := mul_le_mul h (abs_sub z 1) (abs_nonneg _) (show (0:ℤ) ≤ l by positivity)
  rw [← abs_mul, geom_sum_mul, abs_one] at h1
  have ht := abs_sub_abs_le_abs_sub (z^l) 1
  rw [abs_pow, abs_one] at ht
  linarith [aux l hl]


def oddPrimeAt (q : ℕ) (z : ℤ) := q.Prime ∧ q ≠ 2 ∧ (q : ℤ) ∣ z

lemma apartTwo {q : ℕ} (hq : q.Prime) (hne : q ≠ 2) {x : ℤ} (hl : (q : ℤ) ∣ x-1)
    (hr : (q : ℤ) ∣ x+1) : False := by
  have ht := dvd_sub hr hl
  ring_nf at ht
  exact hne ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (by exact_mod_cast ht))

lemma primeAtOddHalf {b : ℤ} (hb : 2 < |b|) (hodd : b % 4 = 2) :
    ∃ q, oddPrimeAt q b := by
  have hhalf : 2*(b/2) = b := by omega
  have hbig : 1 < (b/2).natAbs := by
    rw [← Nat.cast_lt (α := ℤ), Int.natCast_natAbs]; norm_num; rw [lt_abs] at hb ⊢; omega
  obtain ⟨q,hq,hd⟩ := existsPrimeInt hbig
  refine ⟨q,hq,?_, hhalf ▸ dvd_mul_of_dvd_right hd 2⟩
  rintro rfl
  omega

lemma atBase {x : ℕ} (hx : 3 < x) (ho : x % 2 = 1) :
    ∃ q, oddPrimeAt q ((x : ℤ)^2-1) := by
  let z := (x : ℤ)
  have hz : 3 < z := by dsimp [z]; exact_mod_cast hx
  have hodd : z % 2 = 1 := by dsimp [z]; exact_mod_cast ho
  rw [show z^2-1 = (z-1)*(z+1) by ring]
  by_cases h : z % 4 = 1
  · obtain ⟨q,hq,hn,hd⟩ := primeAtOddHalf (b := z+1) (by rw [abs_of_pos (by omega)]; omega) (by omega)
    exact ⟨q,hq,hn,dvd_mul_of_dvd_right hd _⟩
  · obtain ⟨q,hq,hn,hd⟩ := primeAtOddHalf (b := z-1) (by rw [abs_of_pos (by omega)]; omega) (by omega)
    exact ⟨q,hq,hn,dvd_mul_of_dvd_left hd _⟩

lemma sqPlusPrime {z : ℤ} (hz : 1 < z) (ho : z % 2 = 1) :
    ∃ q, oddPrimeAt q (z^2+1) := by
  apply primeAtOddHalf
  · rw [abs_of_pos (by positivity)]; nlinarith
  · obtain ⟨t,ht⟩ : 2 ∣ z-1 := by omega
    rw [show z=2*t+1 by omega]; ring_nf; omega

lemma doubleExponent {x l d : ℕ} (hx : 3 ≤ x) (ho : x % 2 = 1)
    (hl : l.Prime) (hl' : Odd l) (hd : 2*l ∣ d) :
    ∃ a b, a ≠ b ∧ oddPrimeAt a ((x : ℤ)^d-1) ∧ oddPrimeAt b ((x : ℤ)^d-1) ∧
      ¬ (a : ℤ) ∣ (x : ℤ)^2-1 ∧ ¬ (b : ℤ) ∣ (x : ℤ)^2-1 := by
  let z := (x : ℤ)
  have hz : 3 ≤ z := by dsimp [z]; exact_mod_cast hx
  have hodd : z%2 = 1 := by dsimp [z]; exact_mod_cast ho
  have hl3 : 3 ≤ l := by have := hl.two_le; obtain ⟨j,hj⟩ := hl'; omega
  have help (t : ℤ) (ht : 3 ≤ |t|) (ht' : t%2=1) :
      ∃ q, oddPrimeAt q (t^l-1) ∧ ¬ (q:ℤ) ∣ t^2-1 := by
    obtain ⟨q,hq,hdv,hn⟩ := geomNewPrime hl hl' (bigGeom ht hl3)
    have hne : q ≠ 2 := by rintro rfl; apply hn; omega
    refine ⟨q,⟨hq,hne,hdv⟩,?_⟩
    rw [show t^2-1=(t-1)*(t+1) by ring]
    intro hd'
    have hdiv := ((Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hd').resolve_left hn
    apply apartTwo hq hne hdv
    exact hdiv.trans (by simpa using hl'.add_dvd_pow_add_pow t (1:ℤ))
  obtain ⟨a,⟨ha,hna,hda⟩,hxa⟩ := help z (by simpa [abs_of_pos (by omega : 0 < z)]) hodd
  obtain ⟨b,⟨hb,hnb,hdb⟩,hxb⟩ := help (-z) (by simpa [abs_of_pos (by omega : 0 < z)]) (by omega)
  rw [hl'.neg_pow, show -(z^l)-1 = -(z^l+1) by ring, dvd_neg] at hdb
  rw [neg_sq] at hxb
  have hsum : (z^l-1)*(z^l+1) = z^(2*l)-1 := by rw [mul_comm 2, pow_mul]; ring
  have hw := dvd_pow_sub_one_of_dvd (r := z) hd
  rw [← hsum] at hw
  exact ⟨a,b,fun he => apartTwo ha hna hda (he ▸ hdb),
    ⟨ha,hna,(dvd_mul_of_dvd_left hda _).trans hw⟩,
    ⟨hb,hnb,(dvd_mul_of_dvd_right hdb _).trans hw⟩,hxa,hxb⟩

-- For an odd prime dividing d / 2, use the geometric sums at x and -x.
-- When eight divides d, use odd prime divisors of x² + 1 and x⁴ + 1.
lemma manyPrimes {x d : ℕ} (hx : 3 ≤ x) (ho : x % 2 = 1) (he : 2 ∣ d) (hd : 4 < d) :
    ∃ a b, a ≠ b ∧ oddPrimeAt a ((x : ℤ)^d-1) ∧ oddPrimeAt b ((x : ℤ)^d-1) ∧
      ¬ (a : ℤ) ∣ (x : ℤ)^2-1 ∧ ¬ (b : ℤ) ∣ (x : ℤ)^2-1 := by
  by_cases h8 : 8 ∣ d
  · let z := (x : ℤ)
    have hz : 3 ≤ z := by dsimp [z]; exact_mod_cast hx
    have hodd : z%2=1 := by dsimp [z]; exact_mod_cast ho
    obtain ⟨a,ha,hna,hda⟩ := sqPlusPrime (z := z) (by omega) hodd
    obtain ⟨b,hb,hnb,hdb⟩ := sqPlusPrime (z := z^2) (by nlinarith) (by rw [sq,Int.mul_emod,hodd]; decide)
    have hab : ∀ q : ℕ, (q : ℤ) ∣ z^2-1 ∨ (q : ℤ) ∣ z^2+1 → (q : ℤ) ∣ (z^2)^2-1 := by
      intro q h
      rw [show (z^2)^2-1=(z^2-1)*(z^2+1) by ring]
      exact h.elim (fun t => dvd_mul_of_dvd_left t _) (fun t => dvd_mul_of_dvd_right t _)
    have hw := dvd_pow_sub_one_of_dvd (r := z) h8
    rw [show z^8-1=((z^2)^2-1)*((z^2)^2+1) by ring] at hw
    exact ⟨a,b,fun h => apartTwo hb hnb (h ▸ hab a (.inr hda)) hdb,
      ⟨ha,hna,(dvd_mul_of_dvd_left (hab a (.inr hda)) _).trans hw⟩,
      ⟨hb,hnb,(dvd_mul_of_dvd_right hdb _).trans hw⟩,
      fun h => apartTwo ha hna h hda, fun h => apartTwo hb hnb (hab b (.inl h)) hdb⟩
  · have help (v : ℕ) (hv : 1 < v) (hodd : v%2=1) (hdiv : 2*v ∣ d) :
        ∃ a b, a ≠ b ∧ oddPrimeAt a ((x : ℤ)^d-1) ∧ oddPrimeAt b ((x : ℤ)^d-1) ∧
      ¬ (a : ℤ) ∣ (x : ℤ)^2-1 ∧ ¬ (b : ℤ) ∣ (x : ℤ)^2-1 := by
      obtain ⟨l,hl,hvl⟩ := Nat.exists_prime_and_dvd hv.ne'
      have hlo : Odd l := hl.odd_of_ne_two (by rintro rfl; omega)
      exact doubleExponent hx ho hl hlo ((Nat.mul_dvd_mul_left 2 hvl).trans hdiv)
    by_cases h4 : 4 ∣ d
    · apply help (d/4) (by omega) (by omega)
      use 2; omega
    · apply help (d/2) (by omega) (by omega)
      exact (show 2*(d/2)=d by omega).dvd


lemma bigLeft {x d N : ℕ} (hx : 3 ≤ x) (ho : x%2=1) (he : 2 ∣ d)
    (hd : 4 < d) (hN : (N : ℤ) = 2*((x:ℤ)^d-1)) (hn : 0 < N) :
    3 ≤ N.primeFactors.card ∧ (3 < x → 4 ≤ N.primeFactors.card) := by
  obtain ⟨a,b,hab,⟨ha,hna,hda⟩,⟨hb,hnb,hdb⟩,hxa,hxb⟩ := manyPrimes hx ho he hd
  have inN {q : ℕ} (hq : q.Prime) (hdq : (q : ℤ) ∣ (x : ℤ)^d-1) : q ∈ N.primeFactors := by
    apply Nat.mem_primeFactors.mpr ⟨hq,?_,hn.ne'⟩
    exact_mod_cast (hN ▸ dvd_mul_of_dvd_right hdq 2 : (q : ℤ) ∣ N)
  have h2 : 2 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, by
    exact_mod_cast (hN ▸ dvd_mul_right 2 _ : (2 : ℤ) ∣ N), hn.ne'⟩
  have hsub : ({2,a,b} : Finset ℕ) ⊆ N.primeFactors := by
    simpa [Finset.insert_subset_iff] using And.intro h2 (And.intro (inN ha hda) (inN hb hdb))
  have hc : ({2,a,b} : Finset ℕ).card = 3 := by simp [hab,hna.symm,hnb.symm]
  refine ⟨hc ▸ Finset.card_le_card hsub,?_⟩
  intro hx'
  obtain ⟨c,hc',hnc,hdc⟩ := atBase hx' ho
  have hw := Finset.card_le_card (Finset.insert_subset (inN hc' (hdc.trans
    (dvd_pow_sub_one_of_dvd he))) hsub)
  have hca : c ≠ a := by rintro rfl; contradiction
  have hcb : c ≠ b := by rintro rfl; contradiction
  simpa [hnc,hca,hcb,hc] using hw

lemma fourthPowerLeft {x N : ℕ} (hx : 3 < x) (ho : x%2=1)
    (hN : (N:ℤ) = 2*((x:ℤ)^4-1)) (hn : 0 < N) :
    3 ≤ N.primeFactors.card := by
  obtain ⟨a,ha,hna,hda⟩ := atBase hx ho
  obtain ⟨b,hb,hnb,hdb⟩ := sqPlusPrime (z := (x:ℤ)) (by omega) (by exact_mod_cast ho)
  have hab : a ≠ b := by rintro rfl; exact apartTwo ha hna hda hdb
  have heq : (N:ℤ) = 2*(((x:ℤ)^2-1)*((x:ℤ)^2+1)) := by rw [hN]; ring
  have hm {q : ℕ} (hp : q.Prime) (hq : (q : ℤ) ∣ (N:ℤ)) : q ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,by exact_mod_cast hq,hn.ne'⟩
  have hsub : ({2,a,b} : Finset ℕ) ⊆ N.primeFactors := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    rw [heq] at hm
    exact ⟨hm Nat.prime_two (dvd_mul_right ..), hm ha ((dvd_mul_of_dvd_left hda _).trans (dvd_mul_left ..)),
      hm hb ((dvd_mul_of_dvd_right hdb _).trans (dvd_mul_left ..))⟩
  simpa [hab,hna.symm,hnb.symm] using Finset.card_le_card hsub

-- In a putative four-term run, the term congruent to two modulo four
-- is twice a d-th power. The other even term is two units away.
lemma boundThree {k d : ℕ} (hk : 1 < k) (he : 2 ∣ d)
    (hd : ∀ a, a ∣ k → d ∣ a-1) (h3 : ¬ 3 ∣ 2*k)
    (hleft : ∀ x N : ℕ, 3 ≤ x → x%2=1 → (x^d).divisors.card = k → 0 < N →
      (N:ℤ) = 2*((x:ℤ)^d-1) → N.divisors.card ≠ 2*k) :
    ∀ L ∈ runs (2*k), L ≤ 3 := by
  rintro L ⟨m,hm,hh⟩
  by_contra! hL
  let j := (6 - m%4)%4
  let z := (m+j)/2
  have hj : j < 4 := Nat.mod_lt _ (by decide)
  have hz : m+j=2*z := by dsimp [z,j]; omega
  have hodd : z%2=1 := by dsimp [z,j]; omega
  have hcop := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ z)
  have hτ := hh j (by omega)
  rw [hz, hcop.card_divisors_mul, show (2:ℕ).divisors.card=2 by decide] at hτ
  have hcount : z.divisors.card=k := by omega
  obtain ⟨x,hx⟩ := powerOfCount (by omega : 0 < z) (fun a ha => hd a (hcount ▸ ha))
  have hx1 : x ≠ 1 := by rintro rfl; simp_all
  have hdn : d ≠ 0 := by rintro rfl; simp_all
  have ho : x%2=1 := by
    by_contra! hw
    have hdiv : 2 ∣ x := by omega
    have hdv := hdiv.trans (dvd_pow_self x hdn)
    omega
  by_cases h : j < 2
  · have ht := hh (j+2) (by omega)
    obtain ⟨e,he'⟩ := he
    have hz' : z = (x^e)^2 := by rw [hx,he',mul_comm,pow_mul]
    have hodd' : x^e % 2 = 1 := by rw [Nat.pow_mod,ho,one_pow]; decide
    have h8 := Nat.eight_dvd_sq_sub_one_of_odd (k := x^e) (by exact Nat.odd_iff.mpr hodd')
    have hval : m+(j+2) = 4*(2*((m+(j+2))/8)+1) := by omega
    have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ 2*((m+(j+2))/8)+1)).pow_left 2
    apply h3
    rw [← ht,hval,hc.card_divisors_mul,show (2^2 : ℕ).divisors.card=3 by decide]
    exact dvd_mul_right _ _
  · have hh' := hh (j-2) (by omega)
    apply hleft x (m+(j-2)) (by omega) ho (hx ▸ hcount) (by omega) _ hh'
    have hw : m+(j-2)+2 = 2*x^d := by omega
    have hw' : (m+(j-2):ℕ) + (2:ℤ) = 2*(x:ℤ)^d := by exact_mod_cast hw
    linarith

lemma firstUpper {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) : ∀ L ∈ runs (2*p), L ≤ 3 := by
  have h3p : ¬ 3 ∣ p := fun h => (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h; omega)
  apply boundThree (d := p-1) hp.one_lt (by have := hp.odd_of_ne_two (by omega); obtain ⟨t,ht⟩ := this; omega)
  · intro a h
    rcases (Nat.dvd_prime hp).mp h with rfl|rfl <;> simp
  · simp [Nat.prime_three.dvd_mul, h3p]
  · intro x N hx ho hcount hn hN hτ
    have hu := primeCountBound hn.ne'
    rw [hτ,cardFactors_mul (by decide) hp.ne_zero,cardFactors_apply_prime hp,cardFactors_apply_prime Nat.prime_two] at hu
    by_cases h4 : 4 < p-1
    · have he : 2 ∣ p-1 := by obtain ⟨t,ht⟩ := hp.odd_of_ne_two (by omega); omega
      have := (bigLeft hx ho he h4 hN hn).1
      omega
    · have : p=5 := by have := hp.odd_of_ne_two (by omega); obtain ⟨t,ht⟩ := this; omega
      subst p
      by_cases hx' : x=3
      · subst x
        have : N=160 := by norm_num at hN; omega
        subst N
        exact (by decide : (160:ℕ).divisors.card ≠ 2*5) hτ
      · have := fourthPowerLeft (by omega : 3 < x) ho hN hn
        omega

lemma secondUpper {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hg : 4 < Nat.gcd (p-1) (q-1)) :
    ∀ L ∈ runs (2*p*q), L ≤ 3 := by
  let d := Nat.gcd (p-1) (q-1)
  have hd : 4 < d := hg
  have hdp : d ∣ p-1 := Nat.gcd_dvd_left ..
  have hdq : d ∣ q-1 := Nat.gcd_dvd_right ..
  have hpp := Nat.le_of_dvd (by have := hp.two_le; omega : 0 < p-1) hdp
  have hqq := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q-1) hdq
  have h2 (t : ℕ) (ht : t.Prime) (hb : 3 < t) : 2 ∣ t-1 := by
    obtain ⟨a,ha⟩ := ht.odd_of_ne_two (by omega); omega
  have he : 2 ∣ d := Nat.dvd_gcd (h2 p hp (by omega)) (h2 q hq (by omega))
  have h3 (t : ℕ) (ht : t.Prime) (hb : 3 < t) : ¬3 ∣ t :=
    fun h => (by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ht).mp h; omega)
  have hppq : p < p*q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
  rw [Nat.mul_assoc]
  apply boundThree (d := d) (by have := hp.two_le; omega : 1 < p*q) he
  · intro a ha
    obtain ⟨b,c,hb,hc,rfl⟩ := Nat.dvd_mul.mp ha
    have hp' : 1 ≡ p [MOD d] := (Nat.modEq_iff_dvd' hp.one_le).mpr hdp
    have hq' : 1 ≡ q [MOD d] := (Nat.modEq_iff_dvd' hq.one_le).mpr hdq
    rcases (Nat.dvd_prime hp).mp hb with rfl|rfl <;> rcases (Nat.dvd_prime hq).mp hc with rfl|rfl <;>
      first | (simp only [one_mul, mul_one]; assumption) | simp | skip
    exact (Nat.modEq_iff_dvd' (by have := hp.two_le; omega : 1 ≤ b*c)).mp (by simpa using hp'.mul hq')
  · simp [Nat.prime_three.dvd_mul, h3 p hp (by omega), h3 q hq (by omega)]
  · intro x N hx ho hcount hn hN hτ
    have hu := primeCountBound hn.ne'
    rw [hτ,cardFactors_mul (by decide) (mul_ne_zero hp.ne_zero hq.ne_zero),
      cardFactors_mul hp.ne_zero hq.ne_zero,cardFactors_apply_prime hp,cardFactors_apply_prime hq,
      cardFactors_apply_prime Nat.prime_two] at hu
    have hx' : 3 < x := by
      by_contra! hl
      have : x = 3 := by omega
      rw [this,Nat.divisors_prime_pow Nat.prime_three] at hcount
      simp only [Finset.card_map,Finset.card_range] at hcount
      omega
    have := (bigLeft hx ho he hd hN hn).2 hx'
    omega

-- Split x² - 1 into x - 1 and x + 1. Both factors are even, one has
-- exactly one factor of two, and one is divisible by the odd prime q.
lemma aroundPower {x e c q : ℕ} (hx : 1 < x) (ho : x%2 = 1) (hq : q.Prime) (hq2 : q ≠ 2)
    (h : x^2-1 = 2*(2^e)*c*q) :
    x ≤ 2^e*c+1 ∧ ∃ i : ℕ, i ≤ c+2 ∧ (x+1 = 2^e*i ∨ x = 2^e*i+1) := by
  let f := x-1
  let g := x+1
  have hf : f+1=x := by dsimp [f]; omega
  have hg : g=x+1 := rfl
  have hprod : f*g = 2*(2^e)*c*q := by
    have hx1 : 1 ≤ x := by omega
    have hlt : 1 ≤ x^2 := Nat.one_le_pow _ _ (by omega)
    dsimp [f,g]; zify [hx1, hlt] at h ⊢; nlinarith
  have hfg : q ∣ f*g := hprod ▸ dvd_mul_left _ _
  have hcop := (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)
  have bound {a b : ℕ} (hab : a*b=2*(2^e)*c*q) (ha : q ∣ a) (ha2 : 2 ∣ a)
      (hap : 0 < a) : b ≤ 2^e*c := by
    have hle := Nat.le_of_dvd hap (hcop.mul_dvd_of_dvd_of_dvd ha2 ha)
    by_contra! hw
    have := calc 2*q*(2^e*c) < 2*q*b := Nat.mul_lt_mul_of_pos_left hw (by have := hq.pos; omega)
                 _ ≤ a*b := Nat.mul_le_mul_right _ hle
    nlinarith
  have hxle : x ≤ 2^e*c+1 := by
    rcases hq.dvd_mul.mp hfg with hd|hd
    · have := bound hprod hd (by omega) (by omega); omega
    · have := bound ((Nat.mul_comm _ _).trans hprod) hd (by omega) (by omega); omega
  refine ⟨hxle,?_⟩
  have div {a b : ℕ} (hab : a*b = 2*(2^e)*c*q) (ha : a%4=2) : 2^e ∣ b := by
    have hy : (a/2)*b = 2^e*c*q := by
      have ht : 2*(a/2)=a := by omega
      nlinarith only [hab,congrArg (· * b) ht]
    have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬2 ∣ a/2)).pow_left e
    exact cop.dvd_of_dvd_mul_left (hy ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hw : 2^e ∣ g ∨ 2^e ∣ f := by
    by_cases h4 : f%4=2
    · exact Or.inl (div hprod h4)
    · exact Or.inr (div ((Nat.mul_comm _ _).trans hprod) (by omega))
  have hpow : 0 < 2^e := by positivity
  rcases hw with ⟨i,hi⟩|⟨i,hi⟩ <;>
    refine ⟨i,?_,by omega⟩ <;> by_contra! hb <;>
    have := Nat.mul_le_mul_left (2^e) (show c+3 ≤ i by omega) <;> nlinarith

-- The two representations of the lower even term imply 2t² + 1 = 3s².
-- Reducing this equation using t and s near multiples of powers of two
-- bounds the larger power. The remaining square test is finite.
set_option maxHeartbeats 1800000 in
lemma pellRestricted {a q t s : ℕ} (ha : 4 ≤ a) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (ht : 1 < t) (ho : t%2=1) (he : 2*t^2+1=3*s^2) (hn : 2*(t^2-1) = 2^a*9*q) : False := by
  let A := 2^(a-2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hp : 2^a=4*A := by dsimp [A]; nth_rw 1 [show a=(a-2)+2 by omega, pow_add]; ring
  have htt : t^2-1=2*A*9*q := by rw [hp] at hn; nlinarith
  have hss : s^2-1=2*(2^(a-2+1))*3*q := by
    change s^2-1=2*(2^(a-2)*2)*3*q
    change s^2-1=2*(A*2)*3*q
    rw [hp] at hn
    have ht1 : 1 ≤ t^2 := Nat.one_le_pow _ _ (by omega)
    have hs1 : 1 ≤ s^2 := by omega
    have h1 : s^2-1+1=s^2 := by omega
    have h2 : t^2-1+1=t^2 := by omega
    nlinarith
  have hs : 1 < s := by by_contra! h; interval_cases s <;> nlinarith
  have hsodd : s%2=1 := by
    have hz := congrArg (· % 2) he
    simp [Nat.add_mod,Nat.mul_mod,Nat.pow_mod] at hz
    by_contra! hw
    have hh : s%2=0 := by omega
    simp [hh] at hz
  obtain ⟨hb, i,hi,hie⟩ := aroundPower ht ho hq hq2 htt
  obtain ⟨_,j,hj,hje⟩ := aroundPower hs hsodd hq hq2 hss
  rw [pow_succ] at hje
  have large : A ≤ 104 := by
    by_contra! hA'
    have hhelp {T S I J U V : ℤ} (heq : 2*T^2+1=3*S^2)
        (hI : 0 ≤ I) (hI' : I ≤ 11) (hJ : 0 ≤ J) (hJ' : J ≤ 5)
        (hu : U=1 ∨ U= -1) (hv : V=1 ∨ V= -1)
        (hT : T=A*I+U) (hS : S=(A:ℤ)*2*J+V) : T ≤ 1 := by
      have hAz : (104 : ℤ) < A := by exact_mod_cast hA'
      have hident : (A:ℤ)*(I^2-6*J^2)=6*J*V-2*I*U := by
        have hh : (A:ℤ)*((A:ℤ)*(I^2-6*J^2)-(6*J*V-2*I*U))=0 := by
          rw [hT,hS] at heq
          rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> nlinarith only [heq]
        rcases mul_eq_zero.mp hh with h|h <;> omega
      have hz : I^2=6*J^2 := by
        have hbd : -104 ≤ 6*J*V-2*I*U ∧ 6*J*V-2*I*U ≤ 104 := by
          rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> omega
        rcases lt_trichotomy (I^2) (6*J^2) with h|h|h
        · have := mul_le_mul_of_nonneg_left (show I^2-6*J^2 ≤ -1 by omega) (by omega : 0 ≤ (A:ℤ))
          omega
        · exact h
        · have := mul_le_mul_of_nonneg_left (show 1 ≤ I^2-6*J^2 by omega) (by omega : 0 ≤ (A:ℤ))
          linarith
      have h0 : I=0 := by clear * - I J hz hI hJ hI' hJ'; interval_cases J <;> interval_cases I <;> norm_num at *
      rw [hT,h0]; rcases hu with rfl|rfl <;> norm_num
    have hT : ∃ U : ℤ, (U=1 ∨ U= -1) ∧ (t:ℤ)=(A:ℤ)*i+U := by
      rcases hie with h|h
      · exact ⟨-1,Or.inr rfl,by
                                 have h' : (t:ℤ)+1=(A:ℤ)*i := by exact_mod_cast h
                                 linarith⟩
      · exact ⟨1,Or.inl rfl,by exact_mod_cast h⟩
    have hS : ∃ V : ℤ, (V=1 ∨ V= -1) ∧ (s:ℤ)=(A:ℤ)*2*j+V := by
      rcases hje with h|h
      · exact ⟨-1,Or.inr rfl,by
                                 have h' : (s:ℤ)+1=(A:ℤ)*2*j := by exact_mod_cast h
                                 linarith⟩
      · exact ⟨1,Or.inl rfl,by exact_mod_cast h⟩
    obtain ⟨U,hu,hT'⟩ := hT
    obtain ⟨V,hv,hS'⟩ := hS
    have := hhelp (by exact_mod_cast he : 2*(t:ℤ)^2+1=3*(s:ℤ)^2) (by positivity) (by exact_mod_cast hi : (i:ℤ) ≤ 11)
      (by positivity) (by exact_mod_cast hj : (j:ℤ) ≤ 5) hu hv hT' hS'
    omega
  have h9 : 9 ∣ 2*(t^2-1) := hn ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h27 : ¬27 ∣ 2*(t^2-1) := by
    rw [hn, show 2^a*9*q=9*(2^a*q) by ring, show 27 = 9*3 by decide, Nat.mul_dvd_mul_iff_left (by decide : 0<9)]
    intro h
    rcases Nat.prime_three.dvd_mul.mp h with h|h
    · exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    · exact hq3.symm ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h)
  have htB : t < 939 := by change t ≤ A*9+1 at hb; omega
  have test : ∀ x : Fin 939, let y := (2*x.val^2+1)/3
      9 ∣ 2*(x.val^2-1) → ¬27 ∣ 2*(x.val^2-1) → 3*y.sqrt^2 ≠ 2*x.val^2+1 := by decide +kernel
  have htst := test ⟨t,htB⟩ h9 h27
  simp [he,Nat.sqrt_eq'] at htst

lemma squarePart {N Q e b p : ℕ} (hQ : Q.Prime) (hp : Odd p) (hc : ¬Q ∣ b)
    (he : Odd e) (hN : N=Q^e*b) (hτ : N.divisors.card=6*p) : ∃ y, N = Q*y^2 := by
  have hb : 0 < b := by by_contra! h; simp [show b=0 by omega] at hc
  rw [hN, ((hQ.coprime_iff_not_dvd.mpr hc).pow_left e).card_divisors_mul, Nat.divisors_prime_pow hQ] at hτ
  simp only [Finset.card_map, Finset.card_range] at hτ
  obtain ⟨v,hv⟩ := he
  obtain ⟨w,hw⟩ := hp
  have hodd : ¬2 ∣ b.divisors.card := by
    rintro ⟨k,hk⟩
    have hmul : (v+1)*k*4 = 6*p := by rw [← hτ,hv,hk]; ring
    omega
  obtain ⟨y,hy⟩ := powerOfCount (d := 2) hb fun a ha => by
    have : ¬2 ∣ a := fun h => hodd (h.trans ha)
    omega
  use Q^v*y
  rw [hN,hy, hv,pow_succ, mul_comm 2 v, pow_mul, mul_pow]
  ring

lemma singlePrimeSquare {N Q p : ℕ} (hQ : Q.Prime) (hp : Odd p) (hd : Q ∣ N)
    (hn : ¬Q^2 ∣ N) (hh : N.divisors.card=6*p) : ∃ y, N=Q*y^2 := by
  obtain ⟨b,rfl⟩ := hd
  apply squarePart (e := 1) (b := b) hQ hp _ (by decide) (by simp) hh
  intro hb
  exact hn (by rw [sq]; exact Nat.mul_dvd_mul_left Q hb)

lemma noSuccSquares {u v : ℕ} (hu : 0 < u) (h : u^2+1=v^2) : False := by
  by_cases hle : v ≤ u
  · nlinarith [Nat.pow_le_pow_left hle 2]
  · have hv : u+1 ≤ v := by omega
    nlinarith [Nat.pow_le_pow_left hv 2]

lemma squareResidues (x : ℕ) : (x^2%8=0 ∨ x^2%8=1 ∨ x^2%8=4) ∧
    (x^2%3=0 ∨ x^2%3=1) := by
  constructor
  · rw [Nat.pow_mod]; have h := Nat.mod_lt x (by decide : 0 < 8)
    interval_cases x%8 <;> decide
  · rw [Nat.pow_mod]; have h := Nat.mod_lt x (by decide : 0 < 3)
    interval_cases x%3 <;> decide

lemma primeOfTwoCount {n : ℕ} (hc : n.divisors.card=2) : n.Prime := by
  have hn : n ≠ 0 := by rintro rfl; simp at hc
  have hn1 : n ≠ 1 := by rintro rfl; simp at hc
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hn1
  by_contra! hh
  have hqn : q ≠ n := by rintro rfl; contradiction
  have hs : ({1,q,n} : Finset ℕ) ⊆ n.divisors := by
    simp [Finset.insert_subset_iff,Nat.mem_divisors,hd,hn]
  have := Finset.card_le_card hs
  simp [hq.ne_one.symm,hn1.symm,hqn,hc] at this

-- In six consecutive terms there would be a term 2t² flanked on the
-- left by N = 2t² - 2 and on the right by N + 3. Their divisibility
-- by two and three forces N = 2ᵃ · 9 · q and N + 3 = 3s².
set_option maxHeartbeats 850000 in
lemma fiveUpper {p : ℕ} (hp : p.Prime) (hpo : Odd p) : ∀ L ∈ runs (6*p), L ≤ 5 := by
  rintro L ⟨m,hm,hτ⟩
  by_contra! hL
  have hs2 (i : ℕ) (hi : i < 6) (hm4 : (m+i)%4=2) : ∃ t, m+i=2*t^2 :=
    singlePrimeSquare Nat.prime_two hpo (by omega) (by norm_num; omega) (hτ _ (by omega))
  have h2mod (i : ℕ) (hi : i < 6) (h4 : (m+i)%4=2) : (m+i)%8=2 := by
    obtain ⟨t,ht⟩ := hs2 i hi h4
    rcases (squareResidues t).1 with h|h|h <;> omega
  let j := (6-m%4)%4
  have hj0 : j < 4 := Nat.mod_lt _ (by decide)
  have hr4 : (m+j)%4=2 := by dsimp [j]; omega
  have hr8 := h2mod j (by omega) hr4
  have hj : j=2 ∨ j=3 := by
    by_contra! h
    have := h2mod (j+4) (by omega) (by omega)
    omega
  obtain ⟨t,ht⟩ := hs2 j (by omega) hr4
  let N := m+(j-2)
  have hN : N+2=2*t^2 := by dsimp [N]; omega
  have hτN : N.divisors.card = 6*p := hτ _ (by omega)
  have hN0 : 0 < N := by dsimp [N]; omega
  have ht1 : 1 < t := by by_contra! h; interval_cases t <;> omega
  have htsqodd : t % 2=1 := by
    by_contra! h
    have hh : t%2=0 := by omega
    have hh' : t^2%2=0 := by rw [Nat.pow_mod,hh]
    omega
  have h16 : 16 ∣ N := by
    rcases (squareResidues t).1 with h|h|h <;> omega
  have ht3 : ¬3 ∣ t := by
    intro h
    have h9 := pow_dvd_pow_of_dvd h 2
    let i := if j=2 then j+3 else j-3
    have hi : i < 6 := by dsimp [i]; split <;> omega
    have hval : m+i=m+j+3 ∨ m+i+3=m+j := by dsimp [i]; split <;> omega
    have hz : 3 ∣ m+i ∧ ¬3^2 ∣ m+i := by norm_num at h9 ⊢; rcases hval with h|h <;> omega
    obtain ⟨u,hu⟩ := singlePrimeSquare Nat.prime_three hpo hz.1 hz.2 (hτ i (by omega))
    rcases (squareResidues u).1 with h|h|h <;> rcases hval with h|h <;> omega
  have ht3' : t^2%3=1 := by
    rcases (squareResidues t).2 with h|h
    · exact False.elim (ht3 (Nat.prime_three.dvd_of_dvd_pow (by omega : 3 ∣ t^2)))
    · exact h
  have hτM : (N+3).divisors.card=6*p := by
    have heq : N+3=m+(j+1) := by omega
    rw [heq]; exact hτ _ (by omega)
  have no3sq : ¬∃ u, N=3*u^2 := by
    rintro ⟨u,hu⟩
    have hh : ¬3^2 ∣ N+3 := by rcases (squareResidues u).2 with h|h <;> norm_num <;> omega
    obtain ⟨v,hv⟩ := singlePrimeSquare Nat.prime_three hpo (by omega) hh hτM
    exact noSuccSquares (u := u) (v := v) (by by_contra! h; simp [show u=0 by omega] at hu; omega) (by omega)
  have h9 : 9 ∣ N := by
    by_contra! hn
    exact no3sq (singlePrimeSquare Nat.prime_three hpo (by omega) hn hτN)
  obtain ⟨s,hs⟩ := singlePrimeSquare Nat.prime_three hpo (by omega : 3 ∣ N+3) (by norm_num; omega) hτM
  obtain ⟨a,b,hb,hab⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN0.ne' 2 (by decide)
  have ha4 : 4 ≤ a := by
    by_contra! ha
    interval_cases a <;> norm_num at hab <;> omega
  have haeven : ¬Odd a := by
    intro hh
    obtain ⟨v,hv⟩ := squarePart Nat.prime_two hpo hb hh hab hτN
    exact noSuccSquares (u := v) (v := t) (by by_contra! h; simp [show v=0 by omega] at hv; omega) (by omega)
  have hb0 : b ≠ 0 := by rintro rfl; simp at hab; omega
  obtain ⟨e,c,hc,hec⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb0 3 (by decide)
  have hco := ((Nat.coprime_primes Nat.prime_three Nat.prime_two).mpr (by decide)).pow_right a
  have heb : 9 ∣ b := (hco.pow_left 2).dvd_of_dvd_mul_left (hab ▸ h9)
  have he2 : 2 ≤ e := by
    by_contra! h
    interval_cases e <;> norm_num at hec <;> omega
  have heeven : ¬Odd e := by
    intro h
    apply no3sq
    apply squarePart (b := 2^a*c) Nat.prime_three hpo _ h _ hτN
    · exact fun hd => hc ((hco.dvd_mul_left).mp hd)
    · rw [hab,hec]; ring
  have hcard := hτN
  rw [hab,((Nat.prime_two.coprime_iff_not_dvd.mpr hb).pow_left a).card_divisors_mul,
    hec,((Nat.prime_three.coprime_iff_not_dvd.mpr hc).pow_left e).card_divisors_mul,
    Nat.divisors_prime_pow Nat.prime_two, Nat.divisors_prime_pow Nat.prime_three] at hcard
  simp only [Finset.card_range,Finset.card_map] at hcard
  have hdiv : a+1 ∣ 3*p := by
    have cop := Nat.prime_two.coprime_iff_not_dvd.mpr (by rw [Nat.odd_iff] at haeven; omega : ¬2 ∣ a+1)
    apply cop.symm.dvd_of_dvd_mul_left
    use (e+1)*c.divisors.card
    omega
  obtain ⟨f,g,hf,hg,hfg⟩ := Nat.dvd_mul.mp hdiv
  have hg' : 0 < c.divisors.card := by by_contra! h; simp [show c.divisors.card=0 by omega] at hcard; have := hp.pos; omega
  have hmin : 3 ≤ (e+1)*c.divisors.card := by simpa using Nat.mul_le_mul (show 3 ≤ e+1 by omega) hg'
  have hap : a+1=p := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hf with h|h <;>
      rcases (Nat.dvd_prime hp).mp hg with h'|h' <;> rw [h,h'] at hfg <;> (try simp only [one_mul,mul_one] at hfg) <;>
      first | omega | (rw [← hfg] at hcard; nlinarith [Nat.mul_le_mul_left (3*p) hmin, hp.two_le])
  have hr : (e+1)*c.divisors.card=6 := by
    rw [hap, mul_comm 6] at hcard
    exact Nat.eq_of_mul_eq_mul_left hp.pos hcard
  have he' : e=2 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 6) (hr ▸ dvd_mul_right (e+1) c.divisors.card)
    rw [Nat.odd_iff] at heeven
    have h5 : e ≤ 5 := by omega
    clear * - hr heeven he2 h5; interval_cases e <;> simp_all; omega
  have hcc : c.divisors.card=2 := by rw [he'] at hr; omega
  have hcp := primeOfTwoCount hcc
  have hc2 : c ≠ 2 := by rintro rfl; apply hb; rw [hec]; exact dvd_mul_left _ _
  have hc3 : c ≠ 3 := by rintro rfl; exact hc (dvd_refl _)
  apply pellRestricted (s := s) ha4 hcp hc2 hc3 ht1 htsqodd (by omega)
  rw [he'] at hec
  have h' : N=2^a*9*c := by rw [hab,hec]; ring
  omega

-- A simple root modulo q lifts one power of q at a time.
lemma liftQuad {q a b z inv : ℤ} (hb : q ∣ a*z^2+b) (hinv : q ∣ 2*a*z*inv-1) (k : ℕ) :
    ∃ t : ℤ, q ∣ t-z ∧ q^(k+1) ∣ a*t^2+b := by
  induction k with
  | zero => exact ⟨z,by simp,by simpa using hb⟩
  | succ k ih =>
    obtain ⟨t,⟨l,hl⟩,⟨w,hw⟩⟩ := ih
    obtain ⟨u,hu⟩ := hinv
    refine ⟨t-q^(k+1)*w*inv,?_,?_⟩
    · use l-q^k*w*inv
      rw [pow_succ]; linear_combination hl
    · use -w*(u+2*a*l*inv)+a*q^k*w^2*inv^2
      simp only [pow_succ q] at hw ⊢
      linear_combination hw - (q^k*q*w)*hu - (2*a*inv*q^k*q*w)*hl

lemma exactQuad {q a b z inv : ℤ} (hq : 1 < q) (hb : q ∣ a*z^2+b)
    (hinv : q ∣ 2*a*z*inv-1) {e : ℕ} (he : 0 < e) :
    ∃ c : ℤ, q ∣ c-z ∧ q^e ∣ a*c^2+b ∧ ¬ q^(e+1) ∣ a*c^2+b := by
  have hqp := dvd_pow_self q he.ne'
  obtain ⟨t,ht,⟨w,hw⟩⟩ := liftQuad (b := b-q^e) (by
    simpa [← add_sub_assoc] using dvd_sub hb hqp) hinv e
  use t,ht
  have hval : a*t^2+b=q^e*(1+q*w) := by rw [pow_succ q] at hw; linear_combination hw
  rw [hval,pow_succ]
  refine ⟨dvd_mul_right ..,?_⟩
  intro hh
  have hh' := (mul_dvd_mul_iff_left (by positivity : q^e ≠ 0)).mp hh
  have hd := dvd_sub hh' (dvd_mul_right q w)
  simp only [add_sub_cancel_right] at hd
  exact (by have := Int.le_of_dvd (by decide : (0:ℤ)<1) hd; omega)

-- The first form controls s. The other four describe the neighbors
-- of 2s², with s² + 1 accounting for half of 2s² + 2.
def runForms {R : Type*} [Ring R] (x : R) : Fin 5 → R := ![x,2*x^2-1,2*x^2+1,x^2+1,2*x^2+3]

lemma oneRow (q z : ℤ) (j : Fin 5) (e : ℕ)
    (hw : ∃ t : ℤ, q ∣ t-z ∧ q^e ∣ (runForms (X : ℤ[X]) j).eval t ∧ ¬q^(e+1) ∣ (runForms (X : ℤ[X]) j).eval t)
    (ho : ∀ i, i ≠ j → ¬q ∣ (runForms (X : ℤ[X]) i).eval z) :
    ∃ t : ℤ, ∀ i : Fin 5, let v := if i = j then e else 0
      q^v ∣ (runForms (X : ℤ[X]) i).eval t ∧ ¬q^(v+1) ∣ (runForms (X : ℤ[X]) i).eval t := by
  obtain ⟨t,ht,h1,h2⟩ := hw
  use t
  intro i
  by_cases hij : i=j
  · subst i; simpa using And.intro h1 h2
  · simp only [if_neg hij,pow_zero,one_dvd,zero_add,pow_one,true_and]
    exact fun h => ho i hij ((dvd_iff_dvd_of_dvd_sub (ht.trans (sub_dvd_eval_sub _ _ _))).mp h)

lemma runFormsDegree : ∀ i, (runForms (X : ℤ[X]) i).natDegree=1 ∨ (runForms (X : ℤ[X]) i).natDegree=2 := by
  intro i
  fin_cases i <;> simp [runForms] <;> right <;> compute_degree <;> norm_num

lemma runFormsPositive : ∀ i, 0 < (runForms (X : ℤ[X]) i).leadingCoeff := by
  intro i
  have help (f : ℤ[X]) (hd : f.natDegree=2) (hc : f.coeff 2=2) :
      0 < f.leadingCoeff := by rw [leadingCoeff,hd]; omega
  fin_cases i <;> simp [runForms] <;> apply help
    <;> first | (compute_degree; norm_num) | compute_degree

lemma runFormsRoots (i : Fin 5) (hi : (runForms (X : ℤ[X]) i).natDegree=2) (x : ℚ) :
    ¬ ((runForms (X : ℤ[X]) i).map (Int.castRingHom ℚ)).IsRoot x := by
  intro hx
  have hn : ¬ IsSquare (2:ℚ) := by norm_num
  have hx' := hx.eq_zero
  fin_cases i
  · norm_num [runForms] at hi
  · norm_num [runForms] at hx'
    exact hn ⟨2*x,by nlinarith⟩
  all_goals norm_num [runForms] at hx'; nlinarith [sq_nonneg x]

def runBases : Fin 6 → ℕ := ![13,7,3,5,11,2]

def runExponents (h : ℕ) : Fin 6 → ℕ := ![h,6*h+2,6*h+2,2*h,6*h+2,1]

def runOrders (h : ℕ) (j : Fin 6) (i : Fin 5) : ℕ :=
  if j.val = i.val then runExponents h j else if j=5 ∧ i=3 then 1 else 0

lemma localFive (h : ℕ) (hh : 0 < h) (j : Fin 6) :
    ∃ c : ℤ, ∀ i, (runBases j : ℤ)^runOrders h j i ∣ (runForms (X : ℤ[X]) i).eval c ∧
      ¬(runBases j : ℤ)^(runOrders h j i+1) ∣ (runForms (X : ℤ[X]) i).eval c := by
  have row (j : Fin 5) (q z : ℤ) (e : ℕ)
      (hw : ∃ c : ℤ, q ∣ c-z ∧ q^e ∣ (runForms (X : ℤ[X]) j).eval c ∧ ¬q^(e+1) ∣ (runForms (X : ℤ[X]) j).eval c)
      (ho : ∀ i, i ≠ j → ¬q ∣ (runForms (X : ℤ[X]) i).eval z) := oneRow q z j e hw ho
  fin_cases j
  · convert row 0 13 0 h ?_ ?_ using 3
    · rename_i t i; fin_cases i <;> rfl
    · use 13^h
      simp only [runForms,Matrix.cons_val_zero,eval_X,sub_zero,dvd_refl,true_and]
      refine ⟨dvd_pow_self 13 hh.ne',?_⟩
      rw [pow_succ]; intro hd
      exact (by norm_num : ¬(13:ℤ) ∣ 1) ((mul_dvd_mul_iff_left (by positivity : (13:ℤ)^h ≠ 0)).mp (by simpa using hd))
    · intro i hi; fin_cases i <;> first | contradiction | norm_num [runForms]
  · convert row 1 7 2 (6*h+2) ?_ ?_ using 3
    · rename_i t i; fin_cases i <;> rfl
    · simpa [runForms,sub_eq_add_neg] using exactQuad (q:=7) (a:=2) (b:= -1) (z:=2) (inv:=1)
        (by decide) (by decide) (by decide) (by omega : 0 < 6*h+2)
    · intro i hi; fin_cases i <;> first | contradiction | norm_num [runForms]
  · convert row 2 3 1 (6*h+2) ?_ ?_ using 3
    · rename_i t i; fin_cases i <;> rfl
    · simpa [runForms] using exactQuad (q:=3) (a:=2) (b:=1) (z:=1) (inv:=1)
        (by decide) (by decide) (by decide) (by omega : 0 < 6*h+2)
    · intro i hi; fin_cases i <;> first | contradiction | norm_num [runForms]
  · convert row 3 5 2 (2*h) ?_ ?_ using 3
    · rename_i t i; fin_cases i <;> rfl
    · simpa [runForms] using exactQuad (q:=5) (a:=1) (b:=1) (z:=2) (inv:=4)
        (by decide) (by decide) (by decide) (by omega : 0 < 2*h)
    · intro i hi; fin_cases i <;> first | contradiction | norm_num [runForms]
  · convert row 4 11 2 (6*h+2) ?_ ?_ using 3
    · rename_i t i; fin_cases i <;> rfl
    · simpa [runForms] using exactQuad (q:=11) (a:=2) (b:=3) (z:=2) (inv:=7)
        (by decide) (by decide) (by decide) (by omega : 0 < 6*h+2)
    · intro i hi; fin_cases i <;> first | contradiction | norm_num [runForms]
  · use 1
    intro i; fin_cases i <;> norm_num [runBases,runOrders,runForms,Matrix.cons_val] <;> decide

lemma countPair {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hne : a ≠ b) (e f : ℕ) :
    (a^e*b^f).divisors.card = (e+1)*(f+1) := by
  rw [((((Nat.coprime_primes ha hb).mpr hne).pow_left e).pow_right f).card_divisors_mul]
  simp [Nat.divisors_prime_pow ha,Nat.divisors_prime_pow hb]

lemma countTriple {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (e f g : ℕ) :
    (a^e*b^f*c^g).divisors.card=(e+1)*(f+1)*(g+1) := by
  have hcop := ((((Nat.coprime_primes ha hc).mpr hac).pow_left e).mul_left
    (((Nat.coprime_primes hb hc).mpr hbc).pow_left f)).pow_right g
  rw [hcop.card_divisors_mul,countPair ha hb hab]
  simp [Nat.divisors_prime_pow hc]

set_option maxHeartbeats 1000000 in
lemma fiveLower (H : HypothesisH) (h : ℕ) (hh : 0 < h) : 5 ∈ runs (6*(2*h+1)) := by
  let D (i : Fin 5) := ∏ j, runBases j ^ runOrders h j i
  have hbound (j i) : runOrders h j i ≤ runExponents h j := by
    dsimp [runOrders]
    split
    · rfl
    · split
      · rename_i he
        rw [he.1]
        rfl
      · omega
  have hother (q : ℕ) (hq : q.Prime) (hn : ∀ j, q ≠ runBases j) (i : Fin 5) :
      ¬ (q:ℤ) ∣ (runForms (X:ℤ[X]) i).eval 1 := by
    have h3 : q ≠ 3 := hn 2
    have h2 : q ≠ 2 := hn 5
    have h5 : q ≠ 5 := hn 3
    have help {z : ℕ} (hz : z.Prime) (hne : q ≠ z) : ¬(q:ℤ) ∣ (z:ℤ) :=
      fun hd => hne ((Nat.prime_dvd_prime_iff_eq hq hz).mp (by exact_mod_cast hd))
    fin_cases i <;> norm_num [runForms] <;>
      first | (exact_mod_cast hq.not_dvd_one) | exact help Nat.prime_three h3 | exact help Nat.prime_two h2 |
        exact help (by decide : Nat.Prime 5) h5
  obtain ⟨s,hs,hform⟩ := polynomialFamily H runBases (runExponents h) (runOrders h)
    (runForms (X:ℤ[X])) (by decide) (by decide) hbound (localFive h hh) hother runFormsDegree
    runFormsRoots runFormsPositive (13*(∑ i, D i)+2)
  choose y hyp heq using hform
  have heq' (i : Fin 5) : (runForms (X:ℤ[X]) i).eval (s:ℤ) = (D i : ℤ)*y i := by
    simpa [D] using heq i
  have hy (i : Fin 5) : 13 < y i := by
    have hs2 : 2 < s := by omega
    have hD := Finset.single_le_sum (f := D) (fun j _ => Nat.zero_le (D j)) (Finset.mem_univ i)
    have hDs : 13 * D i < s := by omega
    have hval : (s : ℤ) ≤ (runForms (X:ℤ[X]) i).eval (s:ℤ) := by
      have hsz : 2 < (s:ℤ) := by exact_mod_cast hs2
      fin_cases i <;> norm_num [runForms] <;> nlinarith [sq_nonneg ((s:ℤ)-2)]
    rw [heq'] at hval
    have hval' : s ≤ D i*y i := by exact_mod_cast hval
    by_contra! hbad
    nlinarith [Nat.mul_le_mul_left (D i) hbad]
  have hevals : ∀ i : Fin 5, D i =
      ![13^h,7^(6*h+2),3^(6*h+2),5^(2*h)*2,11^(6*h+2)] i := by
    intro i
    fin_cases i <;> simp +decide [D,Fin.prod_univ_succ,runBases,runOrders,runExponents,Matrix.cons_val]
  have eq0 := heq' 0
  have eq1 := heq' 1
  have eq2 := heq' 2
  have eq3 := heq' 3
  have eq4 := heq' 4
  simp [hevals,runForms] at eq0 eq1 eq2 eq3 eq4
  have h0 : s=13^h*y 0 := by exact_mod_cast eq0
  have h1 : 2*s^2=7^(6*h+2)*y 1+1 := by exact_mod_cast (by linarith only [eq1] : 2*(s:ℤ)^2=7^(6*h+2)*(y 1:ℤ)+1)
  have h2 : 2*s^2+1=3^(6*h+2)*y 2 := by exact_mod_cast eq2
  have h3 : s^2+1=5^(2*h)*2*y 3 := by exact_mod_cast eq3
  have h4 : 2*s^2+3=11^(6*h+2)*y 4 := by exact_mod_cast eq4
  have hs2 : 1 ≤ s^2 := Nat.one_le_pow _ _ (by omega)
  refine ⟨2*s^2-1, by omega,?_⟩
  intro i hi
  interval_cases i
  · rw [show 2*s^2-1+0=7^(6*h+2)*(y 1)^1 by rw [pow_one]; omega,countPair (by decide) (hyp _) (by have := hy 1; omega)]
    ring
  · have ht : 2*s^2-1+1=2^1*13^(2*h)*(y 0)^2 := by
      rw [Nat.sub_add_cancel (by omega),h0,mul_comm 2 h,pow_mul]; ring
    rw [ht,countTriple Nat.prime_two (by decide) (hyp _) (by decide) (by have := hy 0; omega) (by have := hy 0; omega)]
    ring
  · rw [show 2*s^2-1+2=3^(6*h+2)*(y 2)^1 by rw [pow_one]; omega,countPair Nat.prime_three (hyp _) (by have := hy 2; omega)]
    ring
  · rw [show 2*s^2-1+3=2^2*5^(2*h)*(y 3)^1 by rw [pow_one]; nlinarith only [h3,Nat.sub_add_cancel (show 1 ≤ 2*s^2 by omega)],
      countTriple Nat.prime_two (by decide) (hyp _) (by decide) (by have := hy 3; omega) (by have := hy 3; omega)]
    ring
  · rw [show 2*s^2-1+4=11^(6*h+2)*(y 4)^1 by rw [pow_one]; omega,countPair (by decide) (hyp _) (by have := hy 4; omega)]
    ring

end OMA.A119479Proof

open OMA.A119479Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a119479.main := by
  intro H
  refine ⟨?_, ?_, ?_, fun _ => fourth H⟩
  · intro p hp hp3
    exact ⟨by simpa [Nat.sub_add_cancel (by omega : 2 ≤ p)] using triple H (p-2),
      firstUpper hp hp3⟩
  · intro p q hp hq _ hg
    have hpq : 2 ≤ p*q := hp.two_le.trans (Nat.le_mul_of_pos_right p hq.pos)
    exact ⟨by simpa [Nat.sub_add_cancel hpq, Nat.mul_assoc] using triple H (p*q-2),
      secondUpper hp hq hg⟩
  · intro p hp ho
    refine ⟨?_, fiveUpper hp ho⟩
    obtain ⟨h, he⟩ := ho
    rw [he]
    exact fiveLower H h (by have := hp.two_le; omega)
