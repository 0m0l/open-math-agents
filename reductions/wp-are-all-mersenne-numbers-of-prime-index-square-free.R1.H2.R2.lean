import OMAReductions.R_wp_are_all_mersenne_numbers_of_prime_index_square_free_R1

/-
An index certificate and complementary divisor restrictions for prime-index
Mersenne numbers. The binary powering argument adapts the certificate of
PigeonLabs in proofs/oeis-a330382.lean to general bases and Lucas tests.
The table below was generated with SymPy and FactorDB hints for the last
three indices. All witnesses are checked by the kernel.
-/
namespace OMA.R_wp_are_all_mersenne_numbers_of_prime_index_square_free_R1_H2_R2

theorem lucas_list (n a b : ℕ) (L : List ℕ)
    (hn : n < 2^b) (prod : L.prod = n-1) (primes : ∀ q ∈ L, Nat.Prime q)
    (checks :
      let f : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
        (fun _ prev e => (prev (e/2)^2 * a^(e%2)) % n)
      f b (n-1) ≡ 1 [MOD n] ∧
        ∀ q ∈ L.dedup, ¬ f b ((n-1)/q) ≡ 1 [MOD n]) : n.Prime := by
  let f : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ prev e => (prev (e/2)^2 * a^(e%2)) % n)
  have spec (s e : ℕ) (he : e < 2^s) : f s e ≡ a^e [MOD n] := by
    induction s generalizing e with
    | zero =>
      rw [pow_zero] at he
      rw [show e = 0 by omega, pow_zero]
      rfl
    | succ s ih =>
      rw [pow_succ] at he
      have h := ((ih (e/2) (by omega)).pow 2).mul_right (a^(e%2))
      rw [← pow_mul, ← pow_add, show e/2*2+e%2=e by omega] at h
      exact (Nat.mod_modEq _ _).trans h
  have test (e : ℕ) (he : e < 2^b) : (a:ZMod n)^e = 1 ↔ f b e ≡ 1 [MOD n] := by
    rw [← ZMod.natCast_eq_natCast_iff, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (spec b e he),
      Nat.cast_pow, Nat.cast_one]
  apply lucas_primality n (a:ZMod n) ((test _ (by omega)).mpr checks.1)
  intro q hq hd
  have mem : q ∈ L := (Nat.primeFactorsList_unique prod primes).mem_iff.mpr
    ((Nat.mem_primeFactorsList (by
      intro he
      have h : L.prod = 0 := prod.trans he
      exact (List.prod_ne_zero (fun hx => (primes 0 hx).ne_zero rfl)) h)).mpr ⟨hq,hd⟩)
  exact mt (test _ (lt_of_le_of_lt (Nat.div_le_self _ q) (by omega))).mp
    (checks.2 q (List.mem_dedup.mpr mem))

theorem squarefree_list (p : ℕ) (L : List ℕ) (prod : L.prod = 2^p-1)
    (nz : 2^p-1 ≠ (0:ℕ)) (primes : ∀ q ∈ L, Nat.Prime q) (distinct : L.Nodup) :
    Squarefree (2^p-1 : ℕ) :=
  (Nat.squarefree_iff_nodup_primeFactorsList nz).mpr
    ((Nat.primeFactorsList_unique prod primes).nodup_iff.mp distinct)


theorem mersenne_residues {p : ℕ} (hp : p.Prime) (big : 3 < p) :
    2^p-1 ≡ 1 [MOD 2*p] ∧ 2^p-1 ≡ 7 [MOD 24] := by
  have cop : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p))).symm
  have odd := hp.eq_two_or_odd
  have aux (k : ℕ) : 2^(3+2*k) ≡ 8 [MOD 24] := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 3+2*(k+1) = 3+2*k+2 by omega, pow_add]
      exact (ih.mul_right (2^2)).trans (by decide)
  have a : 2^p ≡ 8 [MOD 24] := by
    convert aux ((p-3)/2) using 2
    omega
  have b : 2^p ≡ 2 [MOD 2*p] := by
    apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    constructor
    · exact (a.of_dvd (by decide : 2 ∣ 24)).trans (by decide)
    · have h := (Nat.ModEq.pow_card_sub_one_eq_one hp cop).mul_right 2
      rwa [← pow_succ, Nat.sub_add_cancel hp.one_le, one_mul] at h
  have e : 2^p-1 + 1 = 2^p := Nat.sub_add_cancel Nat.one_le_two_pow
  constructor
  · exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (by rw [e]; exact b)
  · exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) (by rw [e]; exact a)

theorem cofactor_residues {p q h : ℕ} (hp : p.Prime) (big : 3 < p)
    (hq : q.Prime) (qb : 100000 < q) (qc : q % (2*p) = 1)
    (eq : 2^p-1 = q^2*h) : h ≡ 1 [MOD 2*p] ∧ h ≡ 7 [MOD 24] := by
  have q1 : q ≡ 1 [MOD 2*p] := qc.trans (Nat.mod_eq_of_lt (by omega : 1 < 2*p)).symm
  have q2 : q^2 ≡ 1 [MOD 24] := by
    have no3 : q%3 ≠ 0 := by
      intro e
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp (Nat.dvd_of_mod_eq_zero e)
      omega
    have odd := hq.eq_two_or_odd
    have table : ∀ r ∈ List.range 24, r%2=1 → r%3≠0 → r^2%24=1 := by decide
    exact ((Nat.mod_modEq q 24).symm.pow 2).trans
      (table (q%24) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) (by omega) (by omega))
  obtain ⟨m1,m2⟩ := mersenne_residues hp big
  rw [eq] at m1 m2
  exact ⟨by simpa using (((q1.pow 2).mul_right h).symm.trans m1),
    by simpa using ((q2.mul_right h).symm.trans m2)⟩


-- The square root calculation also occurs in the mod-eight split
-- by galkatz373. Here it is applied to a divisor of the cofactor.
theorem prime_divisor {p r : ℕ} (hp : p.Prime) (big : 3 < p) (hr : r.Prime)
    (hd : r ∣ 2^p-1) : r ≡ 1 [MOD 2*p] ∧ (r%8=1 ∨ r%8=7) := by
  have : Fact r.Prime := ⟨hr⟩
  have hodd := (mersenne_residues hp big).2.of_dvd (by decide : 2 ∣ 24)
  have ne : r ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ 2 ∣ 7) ((hodd.dvd_iff (dvd_refl _)).mp hd)
  have pow : (2 : ZMod r)^p = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
    exact sub_eq_zero.mp h
  have order : orderOf (2 : ZMod r) = p := by
    apply (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one pow)).resolve_left
    intro h
    have eq := orderOf_eq_one_iff.mp h
    have bad : (1 : ZMod r) = 0 := by linear_combination eq
    exact one_ne_zero bad
  have nz : (2 : ZMod r) ≠ 0 := by
    intro h
    rw [h,zero_pow hp.ne_zero] at pow
    exact zero_ne_one pow
  have div : p ∣ r-1 := order ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have modp : r ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' hr.one_le).mpr div).symm
  have cop : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p))).symm
  have odd := hp.eq_two_or_odd
  refine ⟨(Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨hr.eq_two_or_odd.resolve_left ne,modp⟩, ?_⟩
  apply (ZMod.exists_sq_eq_two_iff ne).mp
  refine ⟨(2 : ZMod r)^((p+1)/2), ?_⟩
  rw [← pow_add, show (p+1)/2+(p+1)/2=p+1 by omega, pow_succ, pow, one_mul]

theorem factor_floor {p a b : ℕ} (hp : p.Prime) (big : 3 < p)
    (ha : 1 < a) (hb : 1 < b) (ma : a ≡ 1 [MOD 2*p]) (mb : b ≡ 1 [MOD 2*p])
    (a8 : a%8 = 1) (b8 : b%8 = 7) :
    (8*p+1) * (if p%4=1 then 6*p+1 else 2*p+1) ≤ a*b := by
  have cop : Nat.Coprime 8 p := by
    have h : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2 < p))).symm
    exact h.pow_left 3
  have a1 := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
    ⟨show a ≡ 1 [MOD 8] from a8,ma.of_dvd (dvd_mul_left p 2)⟩
  have la := Nat.le_of_dvd (by omega : 0 < a-1) a1.symm.dvd'
  apply Nat.mul_le_mul (by omega : 8*p+1 ≤ a)
  obtain ⟨t,ht⟩ := mb.symm.dvd'
  have tp : 0 < t := Nat.pos_of_ne_zero fun z => by simp [z] at ht; omega
  split
  · next pm =>
    have h3 : 3 ≤ t := by
      by_contra! h
      interval_cases t <;> norm_num at ht <;> omega
    have := Nat.mul_le_mul_left (2*p) h3
    omega
  · have := Nat.mul_le_mul_left (2*p) tp
    omega


theorem composite_floor {p h : ℕ} (hp : p.Prime) (big : 3 < p) (comp : ¬ h.Prime)
    (dh : h ∣ 2^p-1) (m1 : h ≡ 1 [MOD 2*p]) (m2 : h ≡ 7 [MOD 24]) :
    (8*p+1) * (if p%4=1 then 6*p+1 else 2*p+1) ≤ h := by
  have m8 : h%8=7 := m2.of_dvd (by decide : 8 ∣ 24)
  have prime := Nat.minFac_prime (by omega : h ≠ 1)
  obtain ⟨b,eq⟩ := Nat.minFac_dvd h
  have apos := prime.one_lt
  have bpos : 1 < b := by
    by_contra! he
    interval_cases b
    · simp at eq
      omega
    · rw [mul_one] at eq
      exact comp (eq.symm ▸ prime)
  obtain ⟨ma,a8⟩ := prime_divisor hp big prime ((Nat.minFac_dvd h).trans dh)
  have mb : b ≡ 1 [MOD 2*p] := by
    have res : h.minFac*b ≡ 1 [MOD 2*p] := eq ▸ m1
    simpa using (ma.mul_right b).symm.trans res
  rw [eq,Nat.mul_mod] at m8
  rw [eq]
  rcases a8 with a8|a8
  · rw [a8,one_mul,Nat.mod_mod] at m8
    exact factor_floor hp big apos bpos ma mb a8 m8
  · rw [a8] at m8
    rw [mul_comm h.minFac b]
    exact factor_floor hp big bpos apos mb ma (by omega) a8

theorem cofactor_progression {p h : ℕ} (hp : p.Prime) (big : 3 < p)
    (m1 : h ≡ 1 [MOD 2*p]) (m2 : h ≡ 7 [MOD 24]) :
    ∃ j : ℕ, h = 1 + 2*p*(12*j + if p%4=1 then 3 else 9) := by
  have h24 : h%24=7 := m2
  obtain ⟨t,ht⟩ := m1.symm.dvd'
  have eq : h = 1+2*p*t := by omega
  have no3 : p%3 ≠ 0 := by
    intro e
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero e)
    omega
  have odd := hp.eq_two_or_odd
  have test : ∀ x ∈ List.range 24, ∀ y ∈ List.range 24,
      x%2=1 → x%3≠0 → (1+2*x*y)%24=7 → y%12 = if x%4=1 then 3 else 9 := by
    decide +kernel
  have r : (1+2*(p%24)*(t%24)) ≡ 7 [MOD 24] := by
    rw [eq] at m2
    exact ((((Nat.mod_modEq p 24).mul_left 2).mul (Nat.mod_modEq t 24)).add_left 1).trans m2
  have htest := test (p%24) (List.mem_range.mpr (Nat.mod_lt _ (by decide))) (t%24)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide))) (by omega) (by omega) r
  refine ⟨t/12, ?_⟩
  rw [eq]
  have tt : t = 12*(t/12) + (if p%4=1 then 3 else 9) := by split <;> split at htest <;> omega
  exact congrArg (fun v => 1+2*p*v) tt


-- Prime certificates in dependency order, followed by the coverage check.

private theorem cons_prime {q : ℕ} {L : List ℕ} (hq : q.Prime)
    (hL : ∀ r ∈ L, Nat.Prime r) : ∀ r ∈ q :: L, Nat.Prime r :=
  List.forall_mem_cons.mpr ⟨hq,hL⟩

private theorem no_primes_needed : ∀ r ∈ ([] : List ℕ), Nat.Prime r := by simp

private theorem pr3 : Nat.Prime 3 := by norm_num

private theorem sf2 : Squarefree (2^2-1 : ℕ) :=
  squarefree_list _ [3] (by decide) (by decide)
    (cons_prime pr3 no_primes_needed) (by decide)

private theorem pr7 : Nat.Prime 7 := by norm_num

private theorem sf3 : Squarefree (2^3-1 : ℕ) :=
  squarefree_list _ [7] (by decide) (by decide)
    (cons_prime pr7 no_primes_needed) (by decide)

private theorem pr31 : Nat.Prime 31 := by norm_num

private theorem sf5 : Squarefree (2^5-1 : ℕ) :=
  squarefree_list _ [31] (by decide) (by decide)
    (cons_prime pr31 no_primes_needed) (by decide)

private theorem pr127 : Nat.Prime 127 := by norm_num

private theorem sf7 : Squarefree (2^7-1 : ℕ) :=
  squarefree_list _ [127] (by decide) (by decide)
    (cons_prime pr127 no_primes_needed) (by decide)

private theorem pr23 : Nat.Prime 23 := by norm_num
private theorem pr89 : Nat.Prime 89 := by norm_num

private theorem sf11 : Squarefree (2^11-1 : ℕ) :=
  squarefree_list _ [23, 89] (by decide) (by decide)
    (cons_prime pr23 (cons_prime pr89 no_primes_needed)) (by decide)

private theorem pr2 : Nat.Prime 2 := by norm_num
private theorem pr5 : Nat.Prime 5 := by norm_num
private theorem pr13 : Nat.Prime 13 := by norm_num

private theorem pr8191 : Nat.Prime 8191 :=
  lucas_list _ 17 13 [2, 3, 3, 5, 7, 13]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr5 (cons_prime pr7 (cons_prime pr13 no_primes_needed)))))) (by decide +kernel)

private theorem sf13 : Squarefree (2^13-1 : ℕ) :=
  squarefree_list _ [8191] (by decide) (by decide)
    (cons_prime pr8191 no_primes_needed) (by decide)

private theorem pr17 : Nat.Prime 17 := by norm_num
private theorem pr257 : Nat.Prime 257 := by norm_num

private theorem pr131071 : Nat.Prime 131071 :=
  lucas_list _ 3 17 [2, 3, 5, 17, 257]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr17 (cons_prime pr257 no_primes_needed))))) (by decide +kernel)

private theorem sf17 : Squarefree (2^17-1 : ℕ) :=
  squarefree_list _ [131071] (by decide) (by decide)
    (cons_prime pr131071 no_primes_needed) (by decide)

private theorem pr19 : Nat.Prime 19 := by norm_num
private theorem pr73 : Nat.Prime 73 := by norm_num

private theorem pr524287 : Nat.Prime 524287 :=
  lucas_list _ 3 19 [2, 3, 3, 3, 7, 19, 73]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr7 (cons_prime pr19 (cons_prime pr73 no_primes_needed))))))) (by decide +kernel)

private theorem sf19 : Squarefree (2^19-1 : ℕ) :=
  squarefree_list _ [524287] (by decide) (by decide)
    (cons_prime pr524287 no_primes_needed) (by decide)

private theorem pr47 : Nat.Prime 47 := by norm_num
private theorem pr97 : Nat.Prime 97 := by norm_num

private theorem pr178481 : Nat.Prime 178481 :=
  lucas_list _ 3 18 [2, 2, 2, 2, 5, 23, 97]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr23 (cons_prime pr97 no_primes_needed))))))) (by decide +kernel)

private theorem sf23 : Squarefree (2^23-1 : ℕ) :=
  squarefree_list _ [47, 178481] (by decide) (by decide)
    (cons_prime pr47 (cons_prime pr178481 no_primes_needed)) (by decide)

private theorem pr233 : Nat.Prime 233 := by norm_num
private theorem pr29 : Nat.Prime 29 := by norm_num

private theorem pr1103 : Nat.Prime 1103 :=
  lucas_list _ 5 11 [2, 19, 29]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr19 (cons_prime pr29 no_primes_needed))) (by decide +kernel)

private theorem pr2089 : Nat.Prime 2089 :=
  lucas_list _ 7 12 [2, 2, 2, 3, 3, 29]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr29 no_primes_needed)))))) (by decide +kernel)

private theorem sf29 : Squarefree (2^29-1 : ℕ) :=
  squarefree_list _ [233, 1103, 2089] (by decide) (by decide)
    (cons_prime pr233 (cons_prime pr1103 (cons_prime pr2089 no_primes_needed))) (by decide)

private theorem pr11 : Nat.Prime 11 := by norm_num
private theorem pr151 : Nat.Prime 151 := by norm_num
private theorem pr331 : Nat.Prime 331 := by norm_num

set_option maxRecDepth 4096 in
private theorem pr2147483647 : Nat.Prime 2147483647 :=
  lucas_list _ 7 31 [2, 3, 3, 7, 11, 31, 151, 331]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr7 (cons_prime pr11 (cons_prime pr31 (cons_prime pr151 (cons_prime pr331 no_primes_needed)))))))) (by decide +kernel)

private theorem sf31 : Squarefree (2^31-1 : ℕ) :=
  squarefree_list _ [2147483647] (by decide) (by decide)
    (cons_prime pr2147483647 no_primes_needed) (by decide)

private theorem pr223 : Nat.Prime 223 := by norm_num
private theorem pr37 : Nat.Prime 37 := by norm_num
private theorem pr167 : Nat.Prime 167 := by norm_num
private theorem pr173 : Nat.Prime 173 := by norm_num

private theorem pr1039 : Nat.Prime 1039 :=
  lucas_list _ 3 11 [2, 3, 173]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr173 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr616318177 : Nat.Prime 616318177 :=
  lucas_list _ 5 30 [2, 2, 2, 2, 2, 3, 37, 167, 1039]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr37 (cons_prime pr167 (cons_prime pr1039 no_primes_needed))))))))) (by decide +kernel)

private theorem sf37 : Squarefree (2^37-1 : ℕ) :=
  squarefree_list _ [223, 616318177] (by decide) (by decide)
    (cons_prime pr223 (cons_prime pr616318177 no_primes_needed)) (by decide)

private theorem pr41 : Nat.Prime 41 := by norm_num
private theorem pr163 : Nat.Prime 163 := by norm_num

private theorem pr13367 : Nat.Prime 13367 :=
  lucas_list _ 5 14 [2, 41, 163]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr41 (cons_prime pr163 no_primes_needed))) (by decide +kernel)
private theorem pr59 : Nat.Prime 59 := by norm_num

private theorem pr8501 : Nat.Prime 8501 :=
  lucas_list _ 7 14 [2, 2, 5, 5, 5, 17]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr5 (cons_prime pr5 (cons_prime pr17 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr164511353 : Nat.Prime 164511353 :=
  lucas_list _ 3 28 [2, 2, 2, 41, 59, 8501]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr41 (cons_prime pr59 (cons_prime pr8501 no_primes_needed)))))) (by decide +kernel)

private theorem sf41 : Squarefree (2^41-1 : ℕ) :=
  squarefree_list _ [13367, 164511353] (by decide) (by decide)
    (cons_prime pr13367 (cons_prime pr164511353 no_primes_needed)) (by decide)

private theorem pr431 : Nat.Prime 431 := by norm_num
private theorem pr43 : Nat.Prime 43 := by norm_num
private theorem pr113 : Nat.Prime 113 := by norm_num

private theorem pr9719 : Nat.Prime 9719 :=
  lucas_list _ 17 14 [2, 43, 113]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr43 (cons_prime pr113 no_primes_needed))) (by decide +kernel)

private theorem pr2713 : Nat.Prime 2713 :=
  lucas_list _ 5 12 [2, 2, 2, 3, 113]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr113 no_primes_needed))))) (by decide +kernel)

private theorem pr2099863 : Nat.Prime 2099863 :=
  lucas_list _ 3 22 [2, 3, 3, 43, 2713]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr43 (cons_prime pr2713 no_primes_needed))))) (by decide +kernel)

private theorem sf43 : Squarefree (2^43-1 : ℕ) :=
  squarefree_list _ [431, 9719, 2099863] (by decide) (by decide)
    (cons_prime pr431 (cons_prime pr9719 (cons_prime pr2099863 no_primes_needed))) (by decide)


private theorem pr2351 : Nat.Prime 2351 :=
  lucas_list _ 13 12 [2, 5, 5, 47]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr5 (cons_prime pr47 no_primes_needed)))) (by decide +kernel)

private theorem pr4513 : Nat.Prime 4513 :=
  lucas_list _ 7 13 [2, 2, 2, 2, 2, 3, 47]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr47 no_primes_needed))))))) (by decide +kernel)
private theorem pr569 : Nat.Prime 569 := by norm_num

private theorem pr13264529 : Nat.Prime 13264529 :=
  lucas_list _ 3 24 [2, 2, 2, 2, 31, 47, 569]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr31 (cons_prime pr47 (cons_prime pr569 no_primes_needed))))))) (by decide +kernel)

private theorem sf47 : Squarefree (2^47-1 : ℕ) :=
  squarefree_list _ [2351, 4513, 13264529] (by decide) (by decide)
    (cons_prime pr2351 (cons_prime pr4513 (cons_prime pr13264529 no_primes_needed))) (by decide)

private theorem pr53 : Nat.Prime 53 := by norm_num

private theorem pr6361 : Nat.Prime 6361 :=
  lucas_list _ 19 13 [2, 2, 2, 3, 5, 53]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr53 no_primes_needed)))))) (by decide +kernel)
private theorem pr131 : Nat.Prime 131 := by norm_num

private theorem pr69431 : Nat.Prime 69431 :=
  lucas_list _ 13 17 [2, 5, 53, 131]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr53 (cons_prime pr131 no_primes_needed)))) (by decide +kernel)

private theorem pr20394401 : Nat.Prime 20394401 :=
  lucas_list _ 3 25 [2, 2, 2, 2, 2, 5, 5, 13, 37, 53]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr5 (cons_prime pr13 (cons_prime pr37 (cons_prime pr53 no_primes_needed)))))))))) (by decide +kernel)

private theorem sf53 : Squarefree (2^53-1 : ℕ) :=
  squarefree_list _ [6361, 69431, 20394401] (by decide) (by decide)
    (cons_prime pr6361 (cons_prime pr69431 (cons_prime pr20394401 no_primes_needed))) (by decide)

private theorem pr61 : Nat.Prime 61 := by norm_num

private theorem pr179951 : Nat.Prime 179951 :=
  lucas_list _ 7 18 [2, 5, 5, 59, 61]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr5 (cons_prime pr59 (cons_prime pr61 no_primes_needed))))) (by decide +kernel)
private theorem pr421 : Nat.Prime 421 := by norm_num
private theorem pr71 : Nat.Prime 71 := by norm_num
private theorem pr617 : Nat.Prime 617 := by norm_num

private theorem pr8060489 : Nat.Prime 8060489 :=
  lucas_list _ 3 23 [2, 2, 2, 23, 71, 617]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr23 (cons_prime pr71 (cons_prime pr617 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr3203431780337 : Nat.Prime 3203431780337 :=
  lucas_list _ 3 42 [2, 2, 2, 2, 59, 421, 8060489]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr59 (cons_prime pr421 (cons_prime pr8060489 no_primes_needed))))))) (by decide +kernel)

private theorem sf59 : Squarefree (2^59-1 : ℕ) :=
  squarefree_list _ [179951, 3203431780337] (by decide) (by decide)
    (cons_prime pr179951 (cons_prime pr3203431780337 no_primes_needed)) (by decide)


private theorem pr1321 : Nat.Prime 1321 :=
  lucas_list _ 13 11 [2, 2, 2, 3, 5, 11]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr11 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr2305843009213693951 : Nat.Prime 2305843009213693951 :=
  lucas_list _ 37 61 [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr5 (cons_prime pr5 (cons_prime pr7 (cons_prime pr11 (cons_prime pr13 (cons_prime pr31 (cons_prime pr41 (cons_prime pr61 (cons_prime pr151 (cons_prime pr331 (cons_prime pr1321 no_primes_needed)))))))))))))) (by decide +kernel)

private theorem sf61 : Squarefree (2^61-1 : ℕ) :=
  squarefree_list _ [2305843009213693951] (by decide) (by decide)
    (cons_prime pr2305843009213693951 no_primes_needed) (by decide)

private theorem pr67 : Nat.Prime 67 := by norm_num

private theorem pr2677 : Nat.Prime 2677 :=
  lucas_list _ 2 12 [2, 2, 3, 223]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr223 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr193707721 : Nat.Prime 193707721 :=
  lucas_list _ 59 28 [2, 2, 2, 3, 3, 3, 5, 67, 2677]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr5 (cons_prime pr67 (cons_prime pr2677 no_primes_needed))))))))) (by decide +kernel)

private theorem pr2551 : Nat.Prime 2551 :=
  lucas_list _ 6 12 [2, 3, 5, 5, 17]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr5 (cons_prime pr17 no_primes_needed))))) (by decide +kernel)
private theorem pr79 : Nat.Prime 79 := by norm_num

private theorem pr1423 : Nat.Prime 1423 :=
  lucas_list _ 3 11 [2, 3, 3, 79]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr79 no_primes_needed)))) (by decide +kernel)

private theorem pr8539 : Nat.Prime 8539 :=
  lucas_list _ 2 14 [2, 3, 1423]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr1423 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr761838257287 : Nat.Prime 761838257287 :=
  lucas_list _ 3 40 [2, 3, 3, 29, 67, 2551, 8539]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr29 (cons_prime pr67 (cons_prime pr2551 (cons_prime pr8539 no_primes_needed))))))) (by decide +kernel)

private theorem sf67 : Squarefree (2^67-1 : ℕ) :=
  squarefree_list _ [193707721, 761838257287] (by decide) (by decide)
    (cons_prime pr193707721 (cons_prime pr761838257287 no_primes_needed)) (by decide)


private theorem pr1609 : Nat.Prime 1609 :=
  lucas_list _ 7 11 [2, 2, 2, 3, 67]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr67 no_primes_needed))))) (by decide +kernel)

private theorem pr228479 : Nat.Prime 228479 :=
  lucas_list _ 11 18 [2, 71, 1609]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr71 (cons_prime pr1609 no_primes_needed))) (by decide +kernel)

private theorem pr4273 : Nat.Prime 4273 :=
  lucas_list _ 5 13 [2, 2, 2, 2, 3, 89]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr89 no_primes_needed)))))) (by decide +kernel)

private theorem pr17093 : Nat.Prime 17093 :=
  lucas_list _ 2 15 [2, 2, 4273]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr4273 no_primes_needed))) (by decide +kernel)

private theorem pr48544121 : Nat.Prime 48544121 :=
  lucas_list _ 3 26 [2, 2, 2, 5, 71, 17093]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr71 (cons_prime pr17093 no_primes_needed)))))) (by decide +kernel)

private theorem pr7349 : Nat.Prime 7349 :=
  lucas_list _ 2 13 [2, 2, 11, 167]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr11 (cons_prime pr167 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr212885833 : Nat.Prime 212885833 :=
  lucas_list _ 11 28 [2, 2, 2, 3, 17, 71, 7349]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr17 (cons_prime pr71 (cons_prime pr7349 no_primes_needed))))))) (by decide +kernel)

private theorem sf71 : Squarefree (2^71-1 : ℕ) :=
  squarefree_list _ [228479, 48544121, 212885833] (by decide) (by decide)
    (cons_prime pr228479 (cons_prime pr48544121 (cons_prime pr212885833 no_primes_needed))) (by decide)

private theorem pr439 : Nat.Prime 439 := by norm_num
private theorem pr787 : Nat.Prime 787 := by norm_num

private theorem pr2298041 : Nat.Prime 2298041 :=
  lucas_list _ 13 22 [2, 2, 2, 5, 73, 787]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr73 (cons_prime pr787 no_primes_needed)))))) (by decide +kernel)
private theorem pr263 : Nat.Prime 263 := by norm_num

set_option maxRecDepth 4096 in
private theorem pr105465631 : Nat.Prime 105465631 :=
  lucas_list _ 3 27 [2, 3, 5, 263, 13367]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr263 (cons_prime pr13367 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr9361973132609 : Nat.Prime 9361973132609 :=
  lucas_list _ 3 44 [2, 2, 2, 2, 2, 2, 19, 73, 105465631]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr19 (cons_prime pr73 (cons_prime pr105465631 no_primes_needed))))))))) (by decide +kernel)

private theorem sf73 : Squarefree (2^73-1 : ℕ) :=
  squarefree_list _ [439, 2298041, 9361973132609] (by decide) (by decide)
    (cons_prime pr439 (cons_prime pr2298041 (cons_prime pr9361973132609 no_primes_needed))) (by decide)


private theorem pr2687 : Nat.Prime 2687 :=
  lucas_list _ 5 12 [2, 17, 79]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr17 (cons_prime pr79 no_primes_needed))) (by decide +kernel)

private theorem pr60889 : Nat.Prime 60889 :=
  lucas_list _ 21 16 [2, 2, 2, 3, 43, 59]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr43 (cons_prime pr59 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr202029703 : Nat.Prime 202029703 :=
  lucas_list _ 3 28 [2, 3, 7, 79, 60889]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr7 (cons_prime pr79 (cons_prime pr60889 no_primes_needed))))) (by decide +kernel)
private theorem pr821 : Nat.Prime 821 := by norm_num

private theorem pr11177 : Nat.Prime 11177 :=
  lucas_list _ 3 14 [2, 2, 2, 11, 127]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr11 (cons_prime pr127 no_primes_needed))))) (by decide +kernel)

private theorem pr8583937 : Nat.Prime 8583937 :=
  lucas_list _ 7 24 [2, 2, 2, 2, 2, 2, 2, 2, 3, 11177]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr11177 no_primes_needed)))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1113491139767 : Nat.Prime 1113491139767 :=
  lucas_list _ 5 41 [2, 79, 821, 8583937]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr79 (cons_prime pr821 (cons_prime pr8583937 no_primes_needed)))) (by decide +kernel)

private theorem sf79 : Squarefree (2^79-1 : ℕ) :=
  squarefree_list _ [2687, 202029703, 1113491139767] (by decide) (by decide)
    (cons_prime pr2687 (cons_prime pr202029703 (cons_prime pr1113491139767 no_primes_needed))) (by decide)

private theorem pr83 : Nat.Prime 83 := by norm_num
private theorem pr383 : Nat.Prime 383 := by norm_num

private theorem pr4049 : Nat.Prime 4049 :=
  lucas_list _ 3 12 [2, 2, 2, 2, 11, 23]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr11 (cons_prime pr23 no_primes_needed)))))) (by decide +kernel)
private theorem pr379 : Nat.Prime 379 := by norm_num

private theorem pr4481 : Nat.Prime 4481 :=
  lucas_list _ 3 13 [2, 2, 2, 2, 2, 2, 2, 5, 7]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr7 no_primes_needed))))))))) (by decide +kernel)

private theorem pr8963 : Nat.Prime 8963 :=
  lucas_list _ 2 14 [2, 4481]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr4481 no_primes_needed)) (by decide +kernel)

private theorem pr19628971 : Nat.Prime 19628971 :=
  lucas_list _ 2 25 [2, 3, 5, 73, 8963]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr73 (cons_prime pr8963 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr2812085643403 : Nat.Prime 2812085643403 :=
  lucas_list _ 3 42 [2, 3, 3, 3, 7, 379, 19628971]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr7 (cons_prime pr379 (cons_prime pr19628971 no_primes_needed))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr11248342573613 : Nat.Prime 11248342573613 :=
  lucas_list _ 2 44 [2, 2, 2812085643403]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2812085643403 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr57912614113275649087721 : Nat.Prime 57912614113275649087721 :=
  lucas_list _ 6 76 [2, 2, 2, 5, 83, 383, 4049, 11248342573613]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr83 (cons_prime pr383 (cons_prime pr4049 (cons_prime pr11248342573613 no_primes_needed)))))))) (by decide +kernel)

private theorem sf83 : Squarefree (2^83-1 : ℕ) :=
  squarefree_list _ [167, 57912614113275649087721] (by decide) (by decide)
    (cons_prime pr167 (cons_prime pr57912614113275649087721 no_primes_needed)) (by decide)

private theorem pr353 : Nat.Prime 353 := by norm_num
private theorem pr397 : Nat.Prime 397 := by norm_num
private theorem pr683 : Nat.Prime 683 := by norm_num

private theorem pr2113 : Nat.Prime 2113 :=
  lucas_list _ 5 12 [2, 2, 2, 2, 2, 2, 3, 11]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr11 no_primes_needed)))))))) (by decide +kernel)
private theorem pr239 : Nat.Prime 239 := by norm_num

private theorem pr1913 : Nat.Prime 1913 :=
  lucas_list _ 3 11 [2, 2, 2, 239]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr239 no_primes_needed)))) (by decide +kernel)

private theorem pr1451 : Nat.Prime 1451 :=
  lucas_list _ 2 11 [2, 5, 5, 29]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr5 (cons_prime pr29 no_primes_needed)))) (by decide +kernel)

private theorem pr8707 : Nat.Prime 8707 :=
  lucas_list _ 5 14 [2, 3, 1451]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr1451 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr2931542417 : Nat.Prime 2931542417 :=
  lucas_list _ 3 32 [2, 2, 2, 2, 11, 1913, 8707]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr11 (cons_prime pr1913 (cons_prime pr8707 no_primes_needed))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr618970019642690137449562111 : Nat.Prime 618970019642690137449562111 :=
  lucas_list _ 3 89 [2, 3, 5, 17, 23, 89, 353, 397, 683, 2113, 2931542417]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr17 (cons_prime pr23 (cons_prime pr89 (cons_prime pr353 (cons_prime pr397 (cons_prime pr683 (cons_prime pr2113 (cons_prime pr2931542417 no_primes_needed))))))))))) (by decide +kernel)

private theorem sf89 : Squarefree (2^89-1 : ℕ) :=
  squarefree_list _ [618970019642690137449562111] (by decide) (by decide)
    (cons_prime pr618970019642690137449562111 no_primes_needed) (by decide)


private theorem pr11447 : Nat.Prime 11447 :=
  lucas_list _ 5 14 [2, 59, 97]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr59 (cons_prime pr97 no_primes_needed))) (by decide +kernel)

private theorem pr1297 : Nat.Prime 1297 :=
  lucas_list _ 10 11 [2, 2, 2, 2, 3, 3, 3, 3]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 no_primes_needed)))))))) (by decide +kernel)

private theorem pr12959 : Nat.Prime 12959 :=
  lucas_list _ 7 14 [2, 11, 19, 31]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr11 (cons_prime pr19 (cons_prime pr31 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr224968241 : Nat.Prime 224968241 :=
  lucas_list _ 6 28 [2, 2, 2, 2, 5, 7, 31, 12959]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr7 (cons_prime pr31 (cons_prime pr12959 no_primes_needed)))))))) (by decide +kernel)
private theorem pr179 : Nat.Prime 179 := by norm_num
private theorem pr311 : Nat.Prime 311 := by norm_num

private theorem pr3415403 : Nat.Prime 3415403 :=
  lucas_list _ 2 22 [2, 17, 17, 19, 311]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr17 (cons_prime pr17 (cons_prime pr19 (cons_prime pr311 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr6113571371 : Nat.Prime 6113571371 :=
  lucas_list _ 2 33 [2, 5, 179, 3415403]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr179 (cons_prime pr3415403 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr13753593975618284111 : Nat.Prime 13753593975618284111 :=
  lucas_list _ 11 64 [2, 5, 224968241, 6113571371]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr224968241 (cons_prime pr6113571371 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr13842607235828485645766393 : Nat.Prime 13842607235828485645766393 :=
  lucas_list _ 3 84 [2, 2, 2, 97, 1297, 13753593975618284111]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr97 (cons_prime pr1297 (cons_prime pr13753593975618284111 no_primes_needed)))))) (by decide +kernel)

private theorem sf97 : Squarefree (2^97-1 : ℕ) :=
  squarefree_list _ [11447, 13842607235828485645766393] (by decide) (by decide)
    (cons_prime pr11447 (cons_prime pr13842607235828485645766393 no_primes_needed)) (by decide)

private theorem pr101 : Nat.Prime 101 := by norm_num

private theorem pr1223 : Nat.Prime 1223 :=
  lucas_list _ 5 11 [2, 13, 47]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr13 (cons_prime pr47 no_primes_needed))) (by decide +kernel)

private theorem pr44029 : Nat.Prime 44029 :=
  lucas_list _ 6 16 [2, 2, 3, 3, 1223]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr1223 no_primes_needed))))) (by decide +kernel)
private theorem pr139 : Nat.Prime 139 := by norm_num

private theorem pr278557 : Nat.Prime 278557 :=
  lucas_list _ 2 19 [2, 2, 3, 139, 167]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr139 (cons_prime pr167 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr7432339208719 : Nat.Prime 7432339208719 :=
  lucas_list _ 3 43 [2, 3, 101, 44029, 278557]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr101 (cons_prime pr44029 (cons_prime pr278557 no_primes_needed))))) (by decide +kernel)
private theorem pr283 : Nat.Prime 283 := by norm_num

private theorem pr79241 : Nat.Prime 79241 :=
  lucas_list _ 3 17 [2, 2, 2, 5, 7, 283]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr7 (cons_prime pr283 no_primes_needed)))))) (by decide +kernel)
private theorem pr271 : Nat.Prime 271 := by norm_num

private theorem pr1627 : Nat.Prime 1627 :=
  lucas_list _ 3 11 [2, 3, 271]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr271 no_primes_needed))) (by decide +kernel)

private theorem pr195241 : Nat.Prime 195241 :=
  lucas_list _ 11 18 [2, 2, 2, 3, 5, 1627]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr1627 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr295985357 : Nat.Prime 295985357 :=
  lucas_list _ 2 29 [2, 2, 379, 195241]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr379 (cons_prime pr195241 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr341117531003194129 : Nat.Prime 341117531003194129 :=
  lucas_list _ 13 59 [2, 2, 2, 2, 3, 3, 101, 79241, 295985357]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr101 (cons_prime pr79241 (cons_prime pr295985357 no_primes_needed))))))))) (by decide +kernel)

private theorem sf101 : Squarefree (2^101-1 : ℕ) :=
  squarefree_list _ [7432339208719, 341117531003194129] (by decide) (by decide)
    (cons_prime pr7432339208719 (cons_prime pr341117531003194129 no_primes_needed)) (by decide)

private theorem pr103 : Nat.Prime 103 := by norm_num
private theorem pr599 : Nat.Prime 599 := by norm_num

set_option maxRecDepth 4096 in
private theorem pr2550183799 : Nat.Prime 2550183799 :=
  lucas_list _ 11 32 [2, 3, 83, 83, 103, 599]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr83 (cons_prime pr83 (cons_prime pr103 (cons_prime pr599 no_primes_needed)))))) (by decide +kernel)
private theorem pr149 : Nat.Prime 149 := by norm_num

private theorem pr4657 : Nat.Prime 4657 :=
  lucas_list _ 15 13 [2, 2, 2, 2, 3, 97]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr97 no_primes_needed)))))) (by decide +kernel)

private theorem pr71429 : Nat.Prime 71429 :=
  lucas_list _ 2 17 [2, 2, 7, 2551]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr7 (cons_prime pr2551 no_primes_needed)))) (by decide +kernel)

private theorem pr7451 : Nat.Prime 7451 :=
  lucas_list _ 2 13 [2, 5, 5, 149]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr5 (cons_prime pr149 no_primes_needed)))) (by decide +kernel)

private theorem pr5409427 : Nat.Prime 5409427 :=
  lucas_list _ 3 23 [2, 3, 11, 11, 7451]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr11 (cons_prime pr11 (cons_prime pr7451 no_primes_needed))))) (by decide +kernel)

private theorem pr32456563 : Nat.Prime 32456563 :=
  lucas_list _ 3 25 [2, 3, 5409427]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5409427 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr3976656429941438590393 : Nat.Prime 3976656429941438590393 :=
  lucas_list _ 5 72 [2, 2, 2, 3, 103, 149, 4657, 71429, 32456563]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr103 (cons_prime pr149 (cons_prime pr4657 (cons_prime pr71429 (cons_prime pr32456563 no_primes_needed))))))))) (by decide +kernel)

private theorem sf103 : Squarefree (2^103-1 : ℕ) :=
  squarefree_list _ [2550183799, 3976656429941438590393] (by decide) (by decide)
    (cons_prime pr2550183799 (cons_prime pr3976656429941438590393 no_primes_needed)) (by decide)

private theorem pr107 : Nat.Prime 107 := by norm_num
private theorem pr137 : Nat.Prime 137 := by norm_num

private theorem pr1097 : Nat.Prime 1097 :=
  lucas_list _ 3 11 [2, 2, 2, 137]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr137 no_primes_needed)))) (by decide +kernel)

private theorem pr67254877 : Nat.Prime 67254877 :=
  lucas_list _ 2 27 [2, 2, 3, 3, 13, 131, 1097]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr13 (cons_prime pr131 (cons_prime pr1097 no_primes_needed))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr28059810762433 : Nat.Prime 28059810762433 :=
  lucas_list _ 5 45 [2, 2, 2, 2, 2, 2, 3, 41, 53, 67254877]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr41 (cons_prime pr53 (cons_prime pr67254877 no_primes_needed)))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr162259276829213363391578010288127 : Nat.Prime 162259276829213363391578010288127 :=
  lucas_list _ 3 107 [2, 3, 107, 6361, 69431, 20394401, 28059810762433]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr107 (cons_prime pr6361 (cons_prime pr69431 (cons_prime pr20394401 (cons_prime pr28059810762433 no_primes_needed))))))) (by decide +kernel)

private theorem sf107 : Squarefree (2^107-1 : ℕ) :=
  squarefree_list _ [162259276829213363391578010288127] (by decide) (by decide)
    (cons_prime pr162259276829213363391578010288127 no_primes_needed) (by decide)

private theorem pr109 : Nat.Prime 109 := by norm_num

private theorem pr31981 : Nat.Prime 31981 :=
  lucas_list _ 6 15 [2, 2, 3, 5, 13, 41]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr13 (cons_prime pr41 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr745988807 : Nat.Prime 745988807 :=
  lucas_list _ 5 30 [2, 107, 109, 31981]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr107 (cons_prime pr109 (cons_prime pr31981 no_primes_needed)))) (by decide +kernel)
private theorem pr227 : Nat.Prime 227 := by norm_num

private theorem pr13049 : Nat.Prime 13049 :=
  lucas_list _ 3 14 [2, 2, 2, 7, 233]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr7 (cons_prime pr233 no_primes_needed))))) (by decide +kernel)

private theorem pr26099 : Nat.Prime 26099 :=
  lucas_list _ 2 15 [2, 13049]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr13049 no_primes_needed)) (by decide +kernel)

private theorem pr521981 : Nat.Prime 521981 :=
  lucas_list _ 2 19 [2, 2, 5, 26099]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr26099 no_primes_needed)))) (by decide +kernel)

private theorem pr88736771 : Nat.Prime 88736771 :=
  lucas_list _ 2 27 [2, 5, 17, 521981]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr17 (cons_prime pr521981 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr5895671065241 : Nat.Prime 5895671065241 :=
  lucas_list _ 6 43 [2, 2, 2, 5, 11, 151, 88736771]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr11 (cons_prime pr151 (cons_prime pr88736771 no_primes_needed))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr11791342130483 : Nat.Prime 11791342130483 :=
  lucas_list _ 2 44 [2, 5895671065241]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5895671065241 no_primes_needed)) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr16910977804748891839 : Nat.Prime 16910977804748891839 :=
  lucas_list _ 3 64 [2, 3, 3, 3, 3, 3, 13, 227, 11791342130483]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr13 (cons_prime pr227 (cons_prime pr11791342130483 no_primes_needed))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr870035986098720987332873 : Nat.Prime 870035986098720987332873 :=
  lucas_list _ 3 80 [2, 2, 2, 59, 109, 16910977804748891839]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr59 (cons_prime pr109 (cons_prime pr16910977804748891839 no_primes_needed)))))) (by decide +kernel)

private theorem sf109 : Squarefree (2^109-1 : ℕ) :=
  squarefree_list _ [745988807, 870035986098720987332873] (by decide) (by decide)
    (cons_prime pr745988807 (cons_prime pr870035986098720987332873 no_primes_needed)) (by decide)


private theorem pr3391 : Nat.Prime 3391 :=
  lucas_list _ 3 12 [2, 3, 5, 113]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr113 no_primes_needed)))) (by decide +kernel)

private theorem pr23279 : Nat.Prime 23279 :=
  lucas_list _ 7 15 [2, 103, 113]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr103 (cons_prime pr113 no_primes_needed))) (by decide +kernel)

private theorem pr65993 : Nat.Prime 65993 :=
  lucas_list _ 3 17 [2, 2, 2, 73, 113]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr73 (cons_prime pr113 no_primes_needed))))) (by decide +kernel)

private theorem pr1868569 : Nat.Prime 1868569 :=
  lucas_list _ 11 21 [2, 2, 2, 3, 13, 53, 113]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr13 (cons_prime pr53 (cons_prime pr113 no_primes_needed))))))) (by decide +kernel)
private theorem pr181 : Nat.Prime 181 := by norm_num

private theorem pr6451 : Nat.Prime 6451 :=
  lucas_list _ 3 13 [2, 3, 5, 5, 43]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr5 (cons_prime pr43 no_primes_needed))))) (by decide +kernel)

private theorem pr838631 : Nat.Prime 838631 :=
  lucas_list _ 31 20 [2, 5, 13, 6451]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr13 (cons_prime pr6451 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr122440127 : Nat.Prime 122440127 :=
  lucas_list _ 5 27 [2, 73, 838631]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr73 (cons_prime pr838631 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1066818132868207 : Nat.Prime 1066818132868207 :=
  lucas_list _ 5 50 [2, 3, 71, 113, 181, 122440127]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr71 (cons_prime pr113 (cons_prime pr181 (cons_prime pr122440127 no_primes_needed)))))) (by decide +kernel)

private theorem sf113 : Squarefree (2^113-1 : ℕ) :=
  squarefree_list _ [3391, 23279, 65993, 1868569, 1066818132868207] (by decide) (by decide)
    (cons_prime pr3391 (cons_prime pr23279 (cons_prime pr65993 (cons_prime pr1868569 (cons_prime pr1066818132868207 no_primes_needed))))) (by decide)

private theorem pr337 : Nat.Prime 337 := by norm_num

private theorem pr5419 : Nat.Prime 5419 :=
  lucas_list _ 3 13 [2, 3, 3, 7, 43]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr7 (cons_prime pr43 no_primes_needed))))) (by decide +kernel)

private theorem pr92737 : Nat.Prime 92737 :=
  lucas_list _ 5 17 [2, 2, 2, 2, 2, 2, 3, 3, 7, 23]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr7 (cons_prime pr23 no_primes_needed)))))))))) (by decide +kernel)

private theorem pr1289 : Nat.Prime 1289 :=
  lucas_list _ 6 11 [2, 2, 2, 7, 23]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr7 (cons_prime pr23 no_primes_needed))))) (by decide +kernel)

private theorem pr649657 : Nat.Prime 649657 :=
  lucas_list _ 5 20 [2, 2, 2, 3, 3, 7, 1289]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr7 (cons_prime pr1289 no_primes_needed))))))) (by decide +kernel)

private theorem pr174763 : Nat.Prime 174763 :=
  lucas_list _ 17 18 [2, 3, 3, 7, 19, 73]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr7 (cons_prime pr19 (cons_prime pr73 no_primes_needed)))))) (by decide +kernel)

private theorem pr699053 : Nat.Prime 699053 :=
  lucas_list _ 2 20 [2, 2, 174763]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr174763 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr77158673929 : Nat.Prime 77158673929 :=
  lucas_list _ 11 37 [2, 2, 2, 3, 3, 3, 7, 73, 699053]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr7 (cons_prime pr73 (cons_prime pr699053 no_primes_needed))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr170141183460469231731687303715884105727 : Nat.Prime 170141183460469231731687303715884105727 :=
  lucas_list _ 43 127 [2, 3, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr7 (cons_prime pr7 (cons_prime pr19 (cons_prime pr43 (cons_prime pr73 (cons_prime pr127 (cons_prime pr337 (cons_prime pr5419 (cons_prime pr92737 (cons_prime pr649657 (cons_prime pr77158673929 no_primes_needed))))))))))))))) (by decide +kernel)

private theorem sf127 : Squarefree (2^127-1 : ℕ) :=
  squarefree_list _ [170141183460469231731687303715884105727] (by decide) (by decide)
    (cons_prime pr170141183460469231731687303715884105727 no_primes_needed) (by decide)

private theorem pr877 : Nat.Prime 877 := by norm_num

private theorem pr12329 : Nat.Prime 12329 :=
  lucas_list _ 3 14 [2, 2, 2, 23, 67]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr23 (cons_prime pr67 no_primes_needed))))) (by decide +kernel)

private theorem pr64875199 : Nat.Prime 64875199 :=
  lucas_list _ 3 26 [2, 3, 877, 12329]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr877 (cons_prime pr12329 no_primes_needed)))) (by decide +kernel)

private theorem pr5077 : Nat.Prime 5077 :=
  lucas_list _ 2 13 [2, 2, 3, 3, 3, 47]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr47 no_primes_needed)))))) (by decide +kernel)

private theorem pr1238789 : Nat.Prime 1238789 :=
  lucas_list _ 2 21 [2, 2, 61, 5077]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr61 (cons_prime pr5077 no_primes_needed)))) (by decide +kernel)

private theorem pr1777 : Nat.Prime 1777 :=
  lucas_list _ 5 11 [2, 2, 2, 2, 3, 37]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr37 no_primes_needed)))))) (by decide +kernel)

private theorem pr7109 : Nat.Prime 7109 :=
  lucas_list _ 2 13 [2, 2, 1777]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr1777 no_primes_needed))) (by decide +kernel)

private theorem pr227489 : Nat.Prime 227489 :=
  lucas_list _ 3 18 [2, 2, 2, 2, 2, 7109]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr7109 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr114282372716711 : Nat.Prime 114282372716711 :=
  lucas_list _ 11 47 [2, 5, 11, 23, 29, 41, 167, 227489]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr11 (cons_prime pr23 (cons_prime pr29 (cons_prime pr41 (cons_prime pr167 (cons_prime pr227489 no_primes_needed)))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr4114641232003272535381657 : Nat.Prime 4114641232003272535381657 :=
  lucas_list _ 10 82 [2, 2, 2, 3, 7, 173, 1238789, 114282372716711]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr7 (cons_prime pr173 (cons_prime pr1238789 (cons_prime pr114282372716711 no_primes_needed)))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr10350794431055162386718619237468234569 : Nat.Prime 10350794431055162386718619237468234569 :=
  lucas_list _ 3 123 [2, 2, 2, 37, 131, 64875199, 4114641232003272535381657]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr37 (cons_prime pr131 (cons_prime pr64875199 (cons_prime pr4114641232003272535381657 no_primes_needed))))))) (by decide +kernel)

private theorem sf131 : Squarefree (2^131-1 : ℕ) :=
  squarefree_list _ [263, 10350794431055162386718619237468234569] (by decide) (by decide)
    (cons_prime pr263 (cons_prime pr10350794431055162386718619237468234569 no_primes_needed)) (by decide)


private theorem pr8779 : Nat.Prime 8779 :=
  lucas_list _ 11 14 [2, 3, 7, 11, 19]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr7 (cons_prime pr11 (cons_prime pr19 no_primes_needed))))) (by decide +kernel)

private theorem pr59497 : Nat.Prime 59497 :=
  lucas_list _ 15 16 [2, 2, 2, 3, 37, 67]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr37 (cons_prime pr67 no_primes_needed)))))) (by decide +kernel)

private theorem pr6994333 : Nat.Prime 6994333 :=
  lucas_list _ 6 23 [2, 2, 3, 3, 37, 59, 89]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr37 (cons_prime pr59 (cons_prime pr89 no_primes_needed))))))) (by decide +kernel)

private theorem pr27977333 : Nat.Prime 27977333 :=
  lucas_list _ 2 25 [2, 2, 6994333]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr6994333 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr32032215596496435569 : Nat.Prime 32032215596496435569 :=
  lucas_list _ 3 65 [2, 2, 2, 2, 137, 8779, 59497, 27977333]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr137 (cons_prime pr8779 (cons_prime pr59497 (cons_prime pr27977333 no_primes_needed)))))))) (by decide +kernel)
private theorem pr157 : Nat.Prime 157 := by norm_num

private theorem pr1571 : Nat.Prime 1571 :=
  lucas_list _ 2 11 [2, 5, 157]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr157 no_primes_needed))) (by decide +kernel)

private theorem pr483869 : Nat.Prime 483869 :=
  lucas_list _ 2 19 [2, 2, 7, 11, 1571]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr7 (cons_prime pr11 (cons_prime pr1571 no_primes_needed))))) (by decide +kernel)

private theorem pr195677 : Nat.Prime 195677 :=
  lucas_list _ 2 18 [2, 2, 13, 53, 71]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr13 (cons_prime pr53 (cons_prime pr71 no_primes_needed))))) (by decide +kernel)

private theorem pr397073 : Nat.Prime 397073 :=
  lucas_list _ 3 19 [2, 2, 2, 2, 13, 23, 83]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr13 (cons_prime pr23 (cons_prime pr83 no_primes_needed))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr104827273 : Nat.Prime 104827273 :=
  lucas_list _ 5 27 [2, 2, 2, 3, 11, 397073]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr11 (cons_prime pr397073 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr41024572597643 : Nat.Prime 41024572597643 :=
  lucas_list _ 2 46 [2, 195677, 104827273]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr195677 (cons_prime pr104827273 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr5439042183600204290159 : Nat.Prime 5439042183600204290159 :=
  lucas_list _ 11 73 [2, 137, 483869, 41024572597643]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr137 (cons_prime pr483869 (cons_prime pr41024572597643 no_primes_needed)))) (by decide +kernel)

private theorem sf137 : Squarefree (2^137-1 : ℕ) :=
  squarefree_list _ [32032215596496435569, 5439042183600204290159] (by decide) (by decide)
    (cons_prime pr32032215596496435569 (cons_prime pr5439042183600204290159 no_primes_needed)) (by decide)

private theorem pr193 : Nat.Prime 193 := by norm_num
private theorem pr457 : Nat.Prime 457 := by norm_num

set_option maxRecDepth 4096 in
private theorem pr5625767248687 : Nat.Prime 5625767248687 :=
  lucas_list _ 3 43 [2, 3, 3, 13, 37, 53, 139, 193, 457]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr13 (cons_prime pr37 (cons_prime pr53 (cons_prime pr139 (cons_prime pr193 (cons_prime pr457 no_primes_needed))))))))) (by decide +kernel)

private theorem pr2857 : Nat.Prime 2857 :=
  lucas_list _ 11 12 [2, 2, 2, 3, 7, 17]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr7 (cons_prime pr17 no_primes_needed)))))) (by decide +kernel)

private theorem pr28571 : Nat.Prime 28571 :=
  lucas_list _ 2 15 [2, 5, 2857]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr2857 no_primes_needed))) (by decide +kernel)

private theorem pr4285651 : Nat.Prime 4285651 :=
  lucas_list _ 2 23 [2, 3, 5, 5, 28571]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr5 (cons_prime pr28571 no_primes_needed))))) (by decide +kernel)

private theorem pr22247 : Nat.Prime 22247 :=
  lucas_list _ 5 15 [2, 7, 7, 227]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr7 (cons_prime pr7 (cons_prime pr227 no_primes_needed)))) (by decide +kernel)

private theorem pr1973 : Nat.Prime 1973 :=
  lucas_list _ 2 11 [2, 2, 17, 29]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr17 (cons_prime pr29 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr168513931 : Nat.Prime 168513931 :=
  lucas_list _ 2 28 [2, 3, 3, 5, 13, 73, 1973]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr5 (cons_prime pr13 (cons_prime pr73 (cons_prime pr1973 no_primes_needed))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr19254501516307153 : Nat.Prime 19254501516307153 :=
  lucas_list _ 5 55 [2, 2, 2, 2, 3, 107, 22247, 168513931]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr107 (cons_prime pr22247 (cons_prime pr168513931 no_primes_needed)))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr123876132205208335762278423601 : Nat.Prime 123876132205208335762278423601 :=
  lucas_list _ 7 97 [2, 2, 2, 2, 3, 3, 3, 5, 5, 139, 4285651, 19254501516307153]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr5 (cons_prime pr5 (cons_prime pr139 (cons_prime pr4285651 (cons_prime pr19254501516307153 no_primes_needed)))))))))))) (by decide +kernel)

private theorem sf139 : Squarefree (2^139-1 : ℕ) :=
  squarefree_list _ [5625767248687, 123876132205208335762278423601] (by decide) (by decide)
    (cons_prime pr5625767248687 (cons_prime pr123876132205208335762278423601 no_primes_needed)) (by decide)

private theorem pr307 : Nat.Prime 307 := by norm_num
private theorem pr317 : Nat.Prime 317 := by norm_num

private theorem pr344263 : Nat.Prime 344263 :=
  lucas_list _ 6 19 [2, 3, 181, 317]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr181 (cons_prime pr317 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr7175817973 : Nat.Prime 7175817973 :=
  lucas_list _ 2 33 [2, 2, 3, 3, 3, 193, 344263]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr193 (cons_prime pr344263 no_primes_needed))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr37888318897441 : Nat.Prime 37888318897441 :=
  lucas_list _ 14 46 [2, 2, 2, 2, 2, 3, 5, 11, 7175817973]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr11 (cons_prime pr7175817973 no_primes_needed))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr86656268566282183151 : Nat.Prime 86656268566282183151 :=
  lucas_list _ 11 67 [2, 5, 5, 149, 307, 37888318897441]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr5 (cons_prime pr149 (cons_prime pr307 (cons_prime pr37888318897441 no_primes_needed)))))) (by decide +kernel)

private theorem pr7673 : Nat.Prime 7673 :=
  lucas_list _ 3 13 [2, 2, 2, 7, 137]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr7 (cons_prime pr137 no_primes_needed))))) (by decide +kernel)

private theorem pr3581 : Nat.Prime 3581 :=
  lucas_list _ 2 12 [2, 2, 5, 179]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr179 no_primes_needed)))) (by decide +kernel)

private theorem pr21487 : Nat.Prime 21487 :=
  lucas_list _ 3 15 [2, 3, 3581]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3581 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr174775259 : Nat.Prime 174775259 :=
  lucas_list _ 2 28 [2, 7, 7, 83, 21487]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr7 (cons_prime pr7 (cons_prime pr83 (cons_prime pr21487 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr3145954663 : Nat.Prime 3145954663 :=
  lucas_list _ 3 32 [2, 3, 3, 174775259]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr174775259 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr572381836983566689 : Nat.Prime 572381836983566689 :=
  lucas_list _ 11 59 [2, 2, 2, 2, 2, 3, 13, 19, 7673, 3145954663]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr13 (cons_prime pr19 (cons_prime pr7673 (cons_prime pr3145954663 no_primes_needed)))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr8235109336690846723986161 : Nat.Prime 8235109336690846723986161 :=
  lucas_list _ 15 83 [2, 2, 2, 2, 5, 17, 71, 149, 572381836983566689]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr17 (cons_prime pr71 (cons_prime pr149 (cons_prime pr572381836983566689 no_primes_needed))))))))) (by decide +kernel)

private theorem sf149 : Squarefree (2^149-1 : ℕ) :=
  squarefree_list _ [86656268566282183151, 8235109336690846723986161] (by decide) (by decide)
    (cons_prime pr86656268566282183151 (cons_prime pr8235109336690846723986161 no_primes_needed)) (by decide)


private theorem pr18121 : Nat.Prime 18121 :=
  lucas_list _ 23 15 [2, 2, 2, 3, 5, 151]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr151 no_primes_needed)))))) (by decide +kernel)

private theorem pr55871 : Nat.Prime 55871 :=
  lucas_list _ 7 16 [2, 5, 37, 151]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr37 (cons_prime pr151 no_primes_needed)))) (by decide +kernel)

private theorem pr165799 : Nat.Prime 165799 :=
  lucas_list _ 7 18 [2, 3, 3, 61, 151]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr61 (cons_prime pr151 no_primes_needed))))) (by decide +kernel)

private theorem pr2332951 : Nat.Prime 2332951 :=
  lucas_list _ 21 22 [2, 3, 5, 5, 103, 151]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr5 (cons_prime pr103 (cons_prime pr151 no_primes_needed)))))) (by decide +kernel)

private theorem pr1123 : Nat.Prime 1123 :=
  lucas_list _ 2 11 [2, 3, 11, 17]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr11 (cons_prime pr17 no_primes_needed)))) (by decide +kernel)

private theorem pr4703 : Nat.Prime 4703 :=
  lucas_list _ 5 13 [2, 2351]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2351 no_primes_needed)) (by decide +kernel)

private theorem pr1033 : Nat.Prime 1033 :=
  lucas_list _ 5 11 [2, 2, 2, 3, 43]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr43 no_primes_needed))))) (by decide +kernel)

private theorem pr196271 : Nat.Prime 196271 :=
  lucas_list _ 11 18 [2, 5, 19, 1033]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr19 (cons_prime pr1033 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr77537251093 : Nat.Prime 77537251093 :=
  lucas_list _ 22 37 [2, 2, 3, 7, 4703, 196271]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr7 (cons_prime pr4703 (cons_prime pr196271 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr13009975360894471 : Nat.Prime 13009975360894471 :=
  lucas_list _ 3 54 [2, 3, 5, 7, 17, 47, 77537251093]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr7 (cons_prime pr17 (cons_prime pr47 (cons_prime pr77537251093 no_primes_needed))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr7289088383388253664437433 : Nat.Prime 7289088383388253664437433 :=
  lucas_list _ 3 83 [2, 2, 2, 7, 59, 151, 1123, 13009975360894471]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr7 (cons_prime pr59 (cons_prime pr151 (cons_prime pr1123 (cons_prime pr13009975360894471 no_primes_needed)))))))) (by decide +kernel)

private theorem sf151 : Squarefree (2^151-1 : ℕ) :=
  squarefree_list _ [18121, 55871, 165799, 2332951, 7289088383388253664437433] (by decide) (by decide)
    (cons_prime pr18121 (cons_prime pr55871 (cons_prime pr165799 (cons_prime pr2332951 (cons_prime pr7289088383388253664437433 no_primes_needed))))) (by decide)


private theorem pr4523 : Nat.Prime 4523 :=
  lucas_list _ 5 13 [2, 7, 17, 19]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr7 (cons_prime pr17 (cons_prime pr19 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr852133201 : Nat.Prime 852133201 :=
  lucas_list _ 17 30 [2, 2, 2, 2, 3, 5, 5, 157, 4523]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr5 (cons_prime pr157 (cons_prime pr4523 no_primes_needed))))))))) (by decide +kernel)

private theorem pr5688127 : Nat.Prime 5688127 :=
  lucas_list _ 3 23 [2, 3, 3, 43, 7349]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr43 (cons_prime pr7349 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr193396319 : Nat.Prime 193396319 :=
  lucas_list _ 7 28 [2, 17, 5688127]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr17 (cons_prime pr5688127 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr60726444167 : Nat.Prime 60726444167 :=
  lucas_list _ 5 36 [2, 157, 193396319]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr157 (cons_prime pr193396319 no_primes_needed))) (by decide +kernel)

private theorem pr5431 : Nat.Prime 5431 :=
  lucas_list _ 3 13 [2, 3, 5, 181]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr181 no_primes_needed)))) (by decide +kernel)

private theorem pr3911 : Nat.Prime 3911 :=
  lucas_list _ 13 12 [2, 5, 17, 23]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr17 (cons_prime pr23 no_primes_needed)))) (by decide +kernel)

private theorem pr242483 : Nat.Prime 242483 :=
  lucas_list _ 2 18 [2, 31, 3911]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr31 (cons_prime pr3911 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1654058017289 : Nat.Prime 1654058017289 :=
  lucas_list _ 3 41 [2, 2, 2, 157, 5431, 242483]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr157 (cons_prime pr5431 (cons_prime pr242483 no_primes_needed)))))) (by decide +kernel)
private theorem pr199 : Nat.Prime 199 := by norm_num

private theorem pr11953 : Nat.Prime 11953 :=
  lucas_list _ 5 14 [2, 2, 2, 2, 3, 3, 83]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr83 no_primes_needed))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr158138191 : Nat.Prime 158138191 :=
  lucas_list _ 6 28 [2, 3, 3, 3, 5, 7, 7, 11953]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr5 (cons_prime pr7 (cons_prime pr7 (cons_prime pr11953 no_primes_needed)))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr2134387368610417 : Nat.Prime 2134387368610417 :=
  lucas_list _ 11 51 [2, 2, 2, 2, 3, 3, 3, 157, 199, 158138191]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr157 (cons_prime pr199 (cons_prime pr158138191 no_primes_needed)))))))))) (by decide +kernel)

private theorem sf157 : Squarefree (2^157-1 : ℕ) :=
  squarefree_list _ [852133201, 60726444167, 1654058017289, 2134387368610417] (by decide) (by decide)
    (cons_prime pr852133201 (cons_prime pr60726444167 (cons_prime pr1654058017289 (cons_prime pr2134387368610417 no_primes_needed)))) (by decide)

private theorem pr461 : Nat.Prime 461 := by norm_num

private theorem pr150287 : Nat.Prime 150287 :=
  lucas_list _ 5 18 [2, 163, 461]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr163 (cons_prime pr461 no_primes_needed))) (by decide +kernel)

private theorem pr704161 : Nat.Prime 704161 :=
  lucas_list _ 19 20 [2, 2, 2, 2, 2, 3, 3, 3, 5, 163]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr5 (cons_prime pr163 no_primes_needed)))))))))) (by decide +kernel)
private theorem pr503 : Nat.Prime 503 := by norm_num

private theorem pr6037 : Nat.Prime 6037 :=
  lucas_list _ 5 13 [2, 2, 3, 503]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr503 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr110211473 : Nat.Prime 110211473 :=
  lucas_list _ 3 27 [2, 2, 2, 2, 7, 163, 6037]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr7 (cons_prime pr163 (cons_prime pr6037 no_primes_needed))))))) (by decide +kernel)

private theorem pr10061 : Nat.Prime 10061 :=
  lucas_list _ 3 14 [2, 2, 5, 503]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr503 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr27669118297 : Nat.Prime 27669118297 :=
  lucas_list _ 11 35 [2, 2, 2, 3, 19, 37, 163, 10061]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr19 (cons_prime pr37 (cons_prime pr163 (cons_prime pr10061 no_primes_needed)))))))) (by decide +kernel)

private theorem pr51341 : Nat.Prime 51341 :=
  lucas_list _ 2 16 [2, 2, 5, 17, 151]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr17 (cons_prime pr151 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr22392890561 : Nat.Prime 22392890561 :=
  lucas_list _ 3 35 [2, 2, 2, 2, 2, 2, 5, 29, 47, 51341]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr29 (cons_prime pr47 (cons_prime pr51341 no_primes_needed)))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr36230454570129675721 : Nat.Prime 36230454570129675721 :=
  lucas_list _ 7 65 [2, 2, 2, 3, 5, 163, 181, 457, 22392890561]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr163 (cons_prime pr181 (cons_prime pr457 (cons_prime pr22392890561 no_primes_needed))))))))) (by decide +kernel)

private theorem sf163 : Squarefree (2^163-1 : ℕ) :=
  squarefree_list _ [150287, 704161, 110211473, 27669118297, 36230454570129675721] (by decide) (by decide)
    (cons_prime pr150287 (cons_prime pr704161 (cons_prime pr110211473 (cons_prime pr27669118297 (cons_prime pr36230454570129675721 no_primes_needed))))) (by decide)

private theorem pr541 : Nat.Prime 541 := by norm_num

private theorem pr2349023 : Nat.Prime 2349023 :=
  lucas_list _ 5 22 [2, 13, 167, 541]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr13 (cons_prime pr167 (cons_prime pr541 no_primes_needed)))) (by decide +kernel)

private theorem pr1171 : Nat.Prime 1171 :=
  lucas_list _ 2 11 [2, 3, 3, 5, 13]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr5 (cons_prime pr13 no_primes_needed))))) (by decide +kernel)

private theorem pr7541 : Nat.Prime 7541 :=
  lucas_list _ 2 13 [2, 2, 5, 13, 29]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr13 (cons_prime pr29 no_primes_needed))))) (by decide +kernel)

private theorem pr17661023 : Nat.Prime 17661023 :=
  lucas_list _ 5 25 [2, 1171, 7541]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr1171 (cons_prime pr7541 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr211932277 : Nat.Prime 211932277 :=
  lucas_list _ 5 28 [2, 2, 3, 17661023]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr17661023 no_primes_needed)))) (by decide +kernel)

private theorem pr11491 : Nat.Prime 11491 :=
  lucas_list _ 3 14 [2, 3, 5, 383]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr383 no_primes_needed)))) (by decide +kernel)

private theorem pr432589 : Nat.Prime 432589 :=
  lucas_list _ 2 19 [2, 2, 3, 13, 47, 59]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr13 (cons_prime pr47 (cons_prime pr59 no_primes_needed)))))) (by decide +kernel)

private theorem pr1730357 : Nat.Prime 1730357 :=
  lucas_list _ 2 21 [2, 2, 432589]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr432589 no_primes_needed))) (by decide +kernel)

private theorem pr3469 : Nat.Prime 3469 :=
  lucas_list _ 2 12 [2, 2, 3, 17, 17]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr17 (cons_prime pr17 no_primes_needed))))) (by decide +kernel)

private theorem pr71593 : Nat.Prime 71593 :=
  lucas_list _ 5 17 [2, 2, 2, 3, 19, 157]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr19 (cons_prime pr157 no_primes_needed)))))) (by decide +kernel)

private theorem pr2633 : Nat.Prime 2633 :=
  lucas_list _ 3 12 [2, 2, 2, 7, 47]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr7 (cons_prime pr47 no_primes_needed))))) (by decide +kernel)

private theorem pr147449 : Nat.Prime 147449 :=
  lucas_list _ 3 18 [2, 2, 2, 7, 2633]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr7 (cons_prime pr2633 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr25707142489064167 : Nat.Prime 25707142489064167 :=
  lucas_list _ 5 55 [2, 3, 3, 3, 13, 3469, 71593, 147449]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr13 (cons_prime pr3469 (cons_prime pr71593 (cons_prime pr147449 no_primes_needed)))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr172768293618482115228229856003 : Nat.Prime 172768293618482115228229856003 :=
  lucas_list _ 2 98 [2, 13, 13, 11491, 1730357, 25707142489064167]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr13 (cons_prime pr13 (cons_prime pr11491 (cons_prime pr1730357 (cons_prime pr25707142489064167 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr79638304766856507377778616296087448490695649 : Nat.Prime 79638304766856507377778616296087448490695649 :=
  lucas_list _ 3 146 [2, 2, 2, 2, 2, 11, 37, 167, 211932277, 172768293618482115228229856003]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr11 (cons_prime pr37 (cons_prime pr167 (cons_prime pr211932277 (cons_prime pr172768293618482115228229856003 no_primes_needed)))))))))) (by decide +kernel)

private theorem sf167 : Squarefree (2^167-1 : ℕ) :=
  squarefree_list _ [2349023, 79638304766856507377778616296087448490695649] (by decide) (by decide)
    (cons_prime pr2349023 (cons_prime pr79638304766856507377778616296087448490695649 no_primes_needed)) (by decide)


private theorem pr730753 : Nat.Prime 730753 :=
  lucas_list _ 5 20 [2, 2, 2, 2, 2, 2, 2, 3, 11, 173]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr11 (cons_prime pr173 no_primes_needed)))))))))) (by decide +kernel)
private theorem pr229 : Nat.Prime 229 := by norm_num

private theorem pr1505447 : Nat.Prime 1505447 :=
  lucas_list _ 5 21 [2, 19, 173, 229]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr19 (cons_prime pr173 (cons_prime pr229 no_primes_needed)))) (by decide +kernel)

private theorem pr3181 : Nat.Prime 3181 :=
  lucas_list _ 7 12 [2, 2, 3, 5, 53]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr53 no_primes_needed))))) (by decide +kernel)
private theorem pr487 : Nat.Prime 487 := by norm_num

private theorem pr37987 : Nat.Prime 37987 :=
  lucas_list _ 5 16 [2, 3, 13, 487]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr13 (cons_prime pr487 no_primes_needed)))) (by decide +kernel)

private theorem pr1676281 : Nat.Prime 1676281 :=
  lucas_list _ 7 21 [2, 2, 2, 3, 5, 61, 229]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr61 (cons_prime pr229 no_primes_needed))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr70084436712553223 : Nat.Prime 70084436712553223 :=
  lucas_list _ 5 56 [2, 173, 3181, 37987, 1676281]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr173 (cons_prime pr3181 (cons_prime pr37987 (cons_prime pr1676281 no_primes_needed))))) (by decide +kernel)

private theorem pr1049 : Nat.Prime 1049 :=
  lucas_list _ 3 11 [2, 2, 2, 131]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr131 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr179299534877 : Nat.Prime 179299534877 :=
  lucas_list _ 2 38 [2, 2, 7, 11, 53, 73, 379, 397]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr7 (cons_prime pr11 (cons_prime pr53 (cons_prime pr73 (cons_prime pr379 (cons_prime pr397 no_primes_needed)))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr155285743288572277679887 : Nat.Prime 155285743288572277679887 :=
  lucas_list _ 7 78 [2, 3, 7, 37, 37, 83, 173, 1049, 179299534877]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr7 (cons_prime pr37 (cons_prime pr37 (cons_prime pr83 (cons_prime pr173 (cons_prime pr1049 (cons_prime pr179299534877 no_primes_needed))))))))) (by decide +kernel)

private theorem sf173 : Squarefree (2^173-1 : ℕ) :=
  squarefree_list _ [730753, 1505447, 70084436712553223, 155285743288572277679887] (by decide) (by decide)
    (cons_prime pr730753 (cons_prime pr1505447 (cons_prime pr70084436712553223 (cons_prime pr155285743288572277679887 no_primes_needed)))) (by decide)

private theorem pr359 : Nat.Prime 359 := by norm_num

private theorem pr1433 : Nat.Prime 1433 :=
  lucas_list _ 3 11 [2, 2, 2, 179]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr179 no_primes_needed)))) (by decide +kernel)
private theorem pr643 : Nat.Prime 643 := by norm_num
private theorem pr919 : Nat.Prime 919 := by norm_num
private theorem pr241 : Nat.Prime 241 := by norm_num

private theorem pr2411 : Nat.Prime 2411 :=
  lucas_list _ 6 12 [2, 5, 241]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr241 no_primes_needed))) (by decide +kernel)

private theorem pr43399 : Nat.Prime 43399 :=
  lucas_list _ 13 16 [2, 3, 3, 2411]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr2411 no_primes_needed)))) (by decide +kernel)
private theorem pr773 : Nat.Prime 773 := by norm_num

private theorem pr1071379 : Nat.Prime 1071379 :=
  lucas_list _ 2 21 [2, 3, 3, 7, 11, 773]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr7 (cons_prime pr11 (cons_prime pr773 no_primes_needed)))))) (by decide +kernel)

private theorem pr553873 : Nat.Prime 553873 :=
  lucas_list _ 7 20 [2, 2, 2, 2, 3, 11, 1049]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr11 (cons_prime pr1049 no_primes_needed))))))) (by decide +kernel)

private theorem pr23262667 : Nat.Prime 23262667 :=
  lucas_list _ 2 25 [2, 3, 7, 553873]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr7 (cons_prime pr553873 no_primes_needed)))) (by decide +kernel)
private theorem pr587 : Nat.Prime 587 := by norm_num

private theorem pr11467 : Nat.Prime 11467 :=
  lucas_list _ 5 14 [2, 3, 3, 7, 7, 13]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr7 (cons_prime pr7 (cons_prime pr13 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr329227890301 : Nat.Prime 329227890301 :=
  lucas_list _ 2 39 [2, 2, 3, 3, 5, 5, 19, 23, 73, 11467]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr5 (cons_prime pr5 (cons_prime pr19 (cons_prime pr23 (cons_prime pr73 (cons_prime pr11467 no_primes_needed)))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1159540629640123 : Nat.Prime 1159540629640123 :=
  lucas_list _ 2 51 [2, 3, 587, 329227890301]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr587 (cons_prime pr329227890301 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1489459109360039866456940197095433721664951999121 : Nat.Prime 1489459109360039866456940197095433721664951999121 :=
  lucas_list _ 19 161 [2, 2, 2, 2, 3, 5, 7, 41, 163, 179, 643, 919, 43399, 1071379, 23262667, 1159540629640123]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr7 (cons_prime pr41 (cons_prime pr163 (cons_prime pr179 (cons_prime pr643 (cons_prime pr919 (cons_prime pr43399 (cons_prime pr1071379 (cons_prime pr23262667 (cons_prime pr1159540629640123 no_primes_needed)))))))))))))))) (by decide +kernel)

private theorem sf179 : Squarefree (2^179-1 : ℕ) :=
  squarefree_list _ [359, 1433, 1489459109360039866456940197095433721664951999121] (by decide) (by decide)
    (cons_prime pr359 (cons_prime pr1433 (cons_prime pr1489459109360039866456940197095433721664951999121 no_primes_needed))) (by decide)


private theorem pr43441 : Nat.Prime 43441 :=
  lucas_list _ 11 16 [2, 2, 2, 2, 3, 5, 181]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr181 no_primes_needed))))))) (by decide +kernel)

private theorem pr1164193 : Nat.Prime 1164193 :=
  lucas_list _ 5 21 [2, 2, 2, 2, 2, 3, 67, 181]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr67 (cons_prime pr181 no_primes_needed)))))))) (by decide +kernel)

private theorem pr7648337 : Nat.Prime 7648337 :=
  lucas_list _ 3 23 [2, 2, 2, 2, 19, 139, 181]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr19 (cons_prime pr139 (cons_prime pr181 no_primes_needed))))))) (by decide +kernel)

private theorem pr7043 : Nat.Prime 7043 :=
  lucas_list _ 2 13 [2, 7, 503]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr7 (cons_prime pr503 no_primes_needed))) (by decide +kernel)

private theorem pr14087 : Nat.Prime 14087 :=
  lucas_list _ 5 14 [2, 7043]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr7043 no_primes_needed)) (by decide +kernel)

private theorem pr253567 : Nat.Prime 253567 :=
  lucas_list _ 5 18 [2, 3, 3, 14087]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr14087 no_primes_needed)))) (by decide +kernel)
private theorem pr719 : Nat.Prime 719 := by norm_num

private theorem pr135173 : Nat.Prime 135173 :=
  lucas_list _ 2 18 [2, 2, 47, 719]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr47 (cons_prime pr719 no_primes_needed)))) (by decide +kernel)

private theorem pr811039 : Nat.Prime 811039 :=
  lucas_list _ 3 20 [2, 3, 135173]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr135173 no_primes_needed))) (by decide +kernel)
private theorem pr367 : Nat.Prime 367 := by norm_num

private theorem pr2293751 : Nat.Prime 2293751 :=
  lucas_list _ 11 22 [2, 5, 5, 5, 5, 5, 367]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr5 (cons_prime pr5 (cons_prime pr5 (cons_prime pr5 (cons_prime pr367 no_primes_needed))))))) (by decide +kernel)
private theorem pr563 : Nat.Prime 563 := by norm_num

private theorem pr7883 : Nat.Prime 7883 :=
  lucas_list _ 2 13 [2, 7, 563]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr7 (cons_prime pr563 no_primes_needed))) (by decide +kernel)

private theorem pr15767 : Nat.Prime 15767 :=
  lucas_list _ 5 14 [2, 7883]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr7883 no_primes_needed)) (by decide +kernel)

private theorem pr94603 : Nat.Prime 94603 :=
  lucas_list _ 5 17 [2, 3, 15767]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr15767 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr32910082955041 : Nat.Prime 32910082955041 :=
  lucas_list _ 7 45 [2, 2, 2, 2, 2, 3, 5, 61, 109, 109, 94603]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr61 (cons_prime pr109 (cons_prime pr109 (cons_prime pr94603 no_primes_needed))))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr4377829335516737914555053958986007 : Nat.Prime 4377829335516737914555053958986007 :=
  lucas_list _ 5 112 [2, 3, 47, 253567, 811039, 2293751, 32910082955041]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr47 (cons_prime pr253567 (cons_prime pr811039 (cons_prime pr2293751 (cons_prime pr32910082955041 no_primes_needed))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr7923871097285295625344647665764672671 : Nat.Prime 7923871097285295625344647665764672671 :=
  lucas_list _ 11 123 [2, 5, 181, 4377829335516737914555053958986007]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr181 (cons_prime pr4377829335516737914555053958986007 no_primes_needed)))) (by decide +kernel)

private theorem sf181 : Squarefree (2^181-1 : ℕ) :=
  squarefree_list _ [43441, 1164193, 7648337, 7923871097285295625344647665764672671] (by decide) (by decide)
    (cons_prime pr43441 (cons_prime pr1164193 (cons_prime pr7648337 (cons_prime pr7923871097285295625344647665764672671 no_primes_needed)))) (by decide)

private theorem pr191 : Nat.Prime 191 := by norm_num
private theorem pr757 : Nat.Prime 757 := by norm_num

set_option maxRecDepth 4096 in
private theorem pr7068569257 : Nat.Prime 7068569257 :=
  lucas_list _ 5 33 [2, 2, 2, 3, 3, 7, 97, 191, 757]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr7 (cons_prime pr97 (cons_prime pr191 (cons_prime pr757 no_primes_needed))))))))) (by decide +kernel)

private theorem pr9901 : Nat.Prime 9901 :=
  lucas_list _ 2 14 [2, 2, 3, 3, 5, 5, 11]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr5 (cons_prime pr5 (cons_prime pr11 no_primes_needed))))))) (by decide +kernel)

private theorem pr217823 : Nat.Prime 217823 :=
  lucas_list _ 5 18 [2, 11, 9901]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr11 (cons_prime pr9901 no_primes_needed))) (by decide +kernel)

private theorem pr435647 : Nat.Prime 435647 :=
  lucas_list _ 5 19 [2, 217823]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr217823 no_primes_needed)) (by decide +kernel)

private theorem pr2613883 : Nat.Prime 2613883 :=
  lucas_list _ 5 22 [2, 3, 435647]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr435647 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr39940132241 : Nat.Prime 39940132241 :=
  lucas_list _ 3 36 [2, 2, 2, 2, 5, 191, 2613883]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr191 (cons_prime pr2613883 no_primes_needed))))))) (by decide +kernel)

private theorem pr7297 : Nat.Prime 7297 :=
  lucas_list _ 5 13 [2, 2, 2, 2, 2, 2, 2, 3, 19]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr19 no_primes_needed))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr332584516519201 : Nat.Prime 332584516519201 :=
  lucas_list _ 13 49 [2, 2, 2, 2, 2, 3, 3, 5, 5, 11, 23, 131, 191, 7297]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr5 (cons_prime pr5 (cons_prime pr11 (cons_prime pr23 (cons_prime pr131 (cons_prime pr191 (cons_prime pr7297 no_primes_needed)))))))))))))) (by decide +kernel)

private theorem pr1871 : Nat.Prime 1871 :=
  lucas_list _ 14 11 [2, 5, 11, 17]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr11 (cons_prime pr17 no_primes_needed)))) (by decide +kernel)

private theorem pr22453 : Nat.Prime 22453 :=
  lucas_list _ 5 15 [2, 2, 3, 1871]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr1871 no_primes_needed)))) (by decide +kernel)

private theorem pr1032839 : Nat.Prime 1032839 :=
  lucas_list _ 11 20 [2, 23, 22453]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr23 (cons_prime pr22453 no_primes_needed))) (by decide +kernel)

private theorem pr2973161 : Nat.Prime 2973161 :=
  lucas_list _ 15 22 [2, 2, 2, 5, 239, 311]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr239 (cons_prime pr311 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr594632201 : Nat.Prime 594632201 :=
  lucas_list _ 3 30 [2, 2, 2, 5, 5, 2973161]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr5 (cons_prime pr2973161 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr87274497124602996457 : Nat.Prime 87274497124602996457 :=
  lucas_list _ 5 67 [2, 2, 2, 3, 31, 191, 1032839, 594632201]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr31 (cons_prime pr191 (cons_prime pr1032839 (cons_prime pr594632201 no_primes_needed)))))))) (by decide +kernel)

private theorem sf191 : Squarefree (2^191-1 : ℕ) :=
  squarefree_list _ [383, 7068569257, 39940132241, 332584516519201, 87274497124602996457] (by decide) (by decide)
    (cons_prime pr383 (cons_prime pr7068569257 (cons_prime pr39940132241 (cons_prime pr332584516519201 (cons_prime pr87274497124602996457 no_primes_needed))))) (by decide)


private theorem pr13821503 : Nat.Prime 13821503 :=
  lucas_list _ 5 24 [2, 61, 193, 587]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr61 (cons_prime pr193 (cons_prime pr587 no_primes_needed)))) (by decide +kernel)
private theorem pr211 : Nat.Prime 211 := by norm_num
private theorem pr661 : Nat.Prime 661 := by norm_num

private theorem pr1394711 : Nat.Prime 1394711 :=
  lucas_list _ 26 21 [2, 5, 211, 661]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr211 (cons_prime pr661 no_primes_needed)))) (by decide +kernel)
private theorem pr761 : Nat.Prime 761 := by norm_num

private theorem pr101089 : Nat.Prime 101089 :=
  lucas_list _ 31 17 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 13]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr13 no_primes_needed))))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1817825866271 : Nat.Prime 1817825866271 :=
  lucas_list _ 7 41 [2, 5, 17, 139, 761, 101089]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr17 (cons_prime pr139 (cons_prime pr761 (cons_prime pr101089 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr61654440233248340616559 : Nat.Prime 61654440233248340616559 :=
  lucas_list _ 7 76 [2, 3, 3, 7, 193, 1394711, 1817825866271]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr7 (cons_prime pr193 (cons_prime pr1394711 (cons_prime pr1817825866271 no_primes_needed))))))) (by decide +kernel)

private theorem pr13267 : Nat.Prime 13267 :=
  lucas_list _ 3 14 [2, 3, 3, 11, 67]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr11 (cons_prime pr67 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1357028363 : Nat.Prime 1357028363 :=
  lucas_list _ 2 31 [2, 199, 257, 13267]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr199 (cons_prime pr257 (cons_prime pr13267 no_primes_needed)))) (by decide +kernel)

private theorem pr3541 : Nat.Prime 3541 :=
  lucas_list _ 7 12 [2, 2, 3, 5, 59]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr59 no_primes_needed))))) (by decide +kernel)

private theorem pr7649 : Nat.Prime 7649 :=
  lucas_list _ 3 13 [2, 2, 2, 2, 2, 239]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr239 no_primes_needed)))))) (by decide +kernel)

private theorem pr15299 : Nat.Prime 15299 :=
  lucas_list _ 2 14 [2, 7649]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr7649 no_primes_needed)) (by decide +kernel)

private theorem pr22795511 : Nat.Prime 22795511 :=
  lucas_list _ 7 25 [2, 5, 149, 15299]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr149 (cons_prime pr15299 no_primes_needed)))) (by decide +kernel)

private theorem pr45591023 : Nat.Prime 45591023 :=
  lucas_list _ 5 26 [2, 22795511]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr22795511 no_primes_needed)) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr461066392337209 : Nat.Prime 461066392337209 :=
  lucas_list _ 11 49 [2, 2, 2, 3, 7, 17, 3541, 45591023]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr7 (cons_prime pr17 (cons_prime pr3541 (cons_prime pr45591023 no_primes_needed)))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr14732265321145317331353282383 : Nat.Prime 14732265321145317331353282383 :=
  lucas_list _ 5 94 [2, 61, 193, 1357028363, 461066392337209]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr61 (cons_prime pr193 (cons_prime pr1357028363 (cons_prime pr461066392337209 no_primes_needed))))) (by decide +kernel)

private theorem sf193 : Squarefree (2^193-1 : ℕ) :=
  squarefree_list _ [13821503, 61654440233248340616559, 14732265321145317331353282383] (by decide) (by decide)
    (cons_prime pr13821503 (cons_prime pr61654440233248340616559 (cons_prime pr14732265321145317331353282383 no_primes_needed))) (by decide)

private theorem pr197 : Nat.Prime 197 := by norm_num

private theorem pr7487 : Nat.Prime 7487 :=
  lucas_list _ 5 13 [2, 19, 197]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr19 (cons_prime pr197 no_primes_needed))) (by decide +kernel)
private theorem pr433 : Nat.Prime 433 := by norm_num

private theorem pr1193 : Nat.Prime 1193 :=
  lucas_list _ 3 11 [2, 2, 2, 149]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr149 no_primes_needed)))) (by decide +kernel)

private theorem pr1579 : Nat.Prime 1579 :=
  lucas_list _ 3 11 [2, 3, 263]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr263 no_primes_needed))) (by decide +kernel)
private theorem pr911 : Nat.Prime 911 := by norm_num

private theorem pr2399 : Nat.Prime 2399 :=
  lucas_list _ 11 12 [2, 11, 109]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr11 (cons_prime pr109 no_primes_needed))) (by decide +kernel)

private theorem pr4799 : Nat.Prime 4799 :=
  lucas_list _ 7 13 [2, 2399]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2399 no_primes_needed)) (by decide +kernel)

private theorem pr67187 : Nat.Prime 67187 :=
  lucas_list _ 2 17 [2, 7, 4799]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr7 (cons_prime pr4799 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1468976569 : Nat.Prime 1468976569 :=
  lucas_list _ 13 31 [2, 2, 2, 3, 911, 67187]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr911 (cons_prime pr67187 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr5875906277 : Nat.Prime 5875906277 :=
  lucas_list _ 2 33 [2, 2, 1468976569]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr1468976569 no_primes_needed))) (by decide +kernel)
private theorem pr577 : Nat.Prime 577 := by norm_num

private theorem pr5641 : Nat.Prime 5641 :=
  lucas_list _ 14 13 [2, 2, 2, 3, 5, 47]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr47 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr756209897 : Nat.Prime 756209897 :=
  lucas_list _ 3 30 [2, 2, 2, 13, 1289, 5641]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr13 (cons_prime pr1289 (cons_prime pr5641 no_primes_needed)))))) (by decide +kernel)

private theorem pr11783 : Nat.Prime 11783 :=
  lucas_list _ 5 14 [2, 43, 137]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr43 (cons_prime pr137 no_primes_needed))) (by decide +kernel)

private theorem pr164963 : Nat.Prime 164963 :=
  lucas_list _ 2 18 [2, 7, 11783]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr7 (cons_prime pr11783 no_primes_needed))) (by decide +kernel)

private theorem pr314953 : Nat.Prime 314953 :=
  lucas_list _ 13 19 [2, 2, 2, 3, 11, 1193]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr11 (cons_prime pr1193 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr203459639 : Nat.Prime 203459639 :=
  lucas_list _ 11 28 [2, 17, 19, 314953]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr17 (cons_prime pr19 (cons_prime pr314953 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1006899372850711 : Nat.Prime 1006899372850711 :=
  lucas_list _ 7 50 [2, 3, 5, 164963, 203459639]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr164963 (cons_prime pr203459639 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr5272122424631112473919174709 : Nat.Prime 5272122424631112473919174709 :=
  lucas_list _ 6 93 [2, 2, 3, 577, 756209897, 1006899372850711]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr577 (cons_prime pr756209897 (cons_prime pr1006899372850711 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr443986517867884505878629378943727 : Nat.Prime 443986517867884505878629378943727 :=
  lucas_list _ 7 109 [2, 13, 41, 79, 5272122424631112473919174709]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr13 (cons_prime pr41 (cons_prime pr79 (cons_prime pr5272122424631112473919174709 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr26828803997912886929710867041891989490486893845712448833 : Nat.Prime 26828803997912886929710867041891989490486893845712448833 :=
  lucas_list _ 3 185 [2, 2, 2, 2, 2, 2, 197, 433, 1193, 1579, 5875906277, 443986517867884505878629378943727]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr197 (cons_prime pr433 (cons_prime pr1193 (cons_prime pr1579 (cons_prime pr5875906277 (cons_prime pr443986517867884505878629378943727 no_primes_needed)))))))))))) (by decide +kernel)

private theorem sf197 : Squarefree (2^197-1 : ℕ) :=
  squarefree_list _ [7487, 26828803997912886929710867041891989490486893845712448833] (by decide) (by decide)
    (cons_prime pr7487 (cons_prime pr26828803997912886929710867041891989490486893845712448833 no_primes_needed)) (by decide)


private theorem pr5333 : Nat.Prime 5333 :=
  lucas_list _ 2 13 [2, 2, 31, 43]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr31 (cons_prime pr43 no_primes_needed)))) (by decide +kernel)

private theorem pr3690437 : Nat.Prime 3690437 :=
  lucas_list _ 2 22 [2, 2, 173, 5333]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr173 (cons_prime pr5333 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr164504919713 : Nat.Prime 164504919713 :=
  lucas_list _ 3 38 [2, 2, 2, 2, 2, 7, 199, 3690437]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr7 (cons_prime pr199 (cons_prime pr3690437 no_primes_needed)))))))) (by decide +kernel)

private theorem pr63691 : Nat.Prime 63691 :=
  lucas_list _ 15 16 [2, 3, 5, 11, 193]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr11 (cons_prime pr193 no_primes_needed))))) (by decide +kernel)

private theorem pr66863 : Nat.Prime 66863 :=
  lucas_list _ 5 17 [2, 101, 331]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr101 (cons_prime pr331 no_primes_needed))) (by decide +kernel)
private theorem pr349 : Nat.Prime 349 := by norm_num

private theorem pr1021 : Nat.Prime 1021 :=
  lucas_list _ 10 10 [2, 2, 3, 5, 17]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr17 no_primes_needed))))) (by decide +kernel)

private theorem pr3361 : Nat.Prime 3361 :=
  lucas_list _ 22 12 [2, 2, 2, 2, 2, 3, 5, 7]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr7 no_primes_needed)))))))) (by decide +kernel)

private theorem pr20407993 : Nat.Prime 20407993 :=
  lucas_list _ 5 25 [2, 2, 2, 3, 11, 23, 3361]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr11 (cons_prime pr23 (cons_prime pr3361 no_primes_needed))))))) (by decide +kernel)
private theorem pr887 : Nat.Prime 887 := by norm_num

private theorem pr2729 : Nat.Prime 2729 :=
  lucas_list _ 3 12 [2, 2, 2, 11, 31]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr11 (cons_prime pr31 no_primes_needed))))) (by decide +kernel)

private theorem pr1201 : Nat.Prime 1201 :=
  lucas_list _ 11 11 [2, 2, 2, 2, 3, 5, 5]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr5 no_primes_needed))))))) (by decide +kernel)

private theorem pr12011 : Nat.Prime 12011 :=
  lucas_list _ 2 14 [2, 5, 1201]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr1201 no_primes_needed))) (by decide +kernel)

private theorem pr86743 : Nat.Prime 86743 :=
  lucas_list _ 3 17 [2, 3, 3, 61, 79]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr61 (cons_prime pr79 no_primes_needed))))) (by decide +kernel)

private theorem pr4684123 : Nat.Prime 4684123 :=
  lucas_list _ 3 23 [2, 3, 3, 3, 86743]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr86743 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr112522002707 : Nat.Prime 112522002707 :=
  lucas_list _ 2 37 [2, 12011, 4684123]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr12011 (cons_prime pr4684123 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr544746695517252923 : Nat.Prime 544746695517252923 :=
  lucas_list _ 2 59 [2, 887, 2729, 112522002707]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr887 (cons_prime pr2729 (cons_prime pr112522002707 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr10894933910345058461 : Nat.Prime 10894933910345058461 :=
  lucas_list _ 3 64 [2, 2, 5, 544746695517252923]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr544746695517252923 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr21789867820690116923 : Nat.Prime 21789867820690116923 :=
  lucas_list _ 2 65 [2, 10894933910345058461]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr10894933910345058461 no_primes_needed)) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr950730248890788022133396044477987 : Nat.Prime 950730248890788022133396044477987 :=
  lucas_list _ 2 110 [2, 3, 349, 1021, 20407993, 21789867820690116923]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr349 (cons_prime pr1021 (cons_prime pr20407993 (cons_prime pr21789867820690116923 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr4884164093883941177660049098586324302977543600799 : Nat.Prime 4884164093883941177660049098586324302977543600799 :=
  lucas_list _ 7 162 [2, 7, 199, 433, 63691, 66863, 950730248890788022133396044477987]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr7 (cons_prime pr199 (cons_prime pr433 (cons_prime pr63691 (cons_prime pr66863 (cons_prime pr950730248890788022133396044477987 no_primes_needed))))))) (by decide +kernel)

private theorem sf199 : Squarefree (2^199-1 : ℕ) :=
  squarefree_list _ [164504919713, 4884164093883941177660049098586324302977543600799] (by decide) (by decide)
    (cons_prime pr164504919713 (cons_prime pr4884164093883941177660049098586324302977543600799 no_primes_needed)) (by decide)


private theorem pr15193 : Nat.Prime 15193 :=
  lucas_list _ 5 14 [2, 2, 2, 3, 3, 211]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr211 no_primes_needed)))))) (by decide +kernel)

private theorem pr9311 : Nat.Prime 9311 :=
  lucas_list _ 7 14 [2, 5, 7, 7, 19]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr7 (cons_prime pr7 (cons_prime pr19 no_primes_needed))))) (by decide +kernel)

private theorem pr353819 : Nat.Prime 353819 :=
  lucas_list _ 2 19 [2, 19, 9311]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr19 (cons_prime pr9311 no_primes_needed))) (by decide +kernel)
private theorem pr593 : Nat.Prime 593 := by norm_num

private theorem pr36767 : Nat.Prime 36767 :=
  lucas_list _ 5 16 [2, 31, 593]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr31 (cons_prime pr593 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr504590309 : Nat.Prime 504590309 :=
  lucas_list _ 2 29 [2, 2, 47, 73, 36767]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr47 (cons_prime pr73 (cons_prime pr36767 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1009180619 : Nat.Prime 1009180619 :=
  lucas_list _ 2 30 [2, 504590309]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr504590309 no_primes_needed)) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr20183612381 : Nat.Prime 20183612381 :=
  lucas_list _ 2 35 [2, 2, 5, 1009180619]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr1009180619 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr60272956433838849161 : Nat.Prime 60272956433838849161 :=
  lucas_list _ 3 66 [2, 2, 2, 5, 211, 353819, 20183612381]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr211 (cons_prime pr353819 (cons_prime pr20183612381 no_primes_needed))))))) (by decide +kernel)

private theorem pr9547 : Nat.Prime 9547 :=
  lucas_list _ 2 14 [2, 3, 37, 43]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr37 (cons_prime pr43 no_primes_needed)))) (by decide +kernel)

private theorem pr38189 : Nat.Prime 38189 :=
  lucas_list _ 2 16 [2, 2, 9547]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr9547 no_primes_needed))) (by decide +kernel)

private theorem pr47889007 : Nat.Prime 47889007 :=
  lucas_list _ 3 26 [2, 3, 11, 19, 38189]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr11 (cons_prime pr19 (cons_prime pr38189 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr15516038269 : Nat.Prime 15516038269 :=
  lucas_list _ 2 34 [2, 2, 3, 3, 3, 3, 47889007]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr47889007 no_primes_needed))))))) (by decide +kernel)

private theorem pr4157 : Nat.Prime 4157 :=
  lucas_list _ 2 13 [2, 2, 1039]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr1039 no_primes_needed))) (by decide +kernel)

private theorem pr1429 : Nat.Prime 1429 :=
  lucas_list _ 6 11 [2, 2, 3, 7, 17]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr7 (cons_prime pr17 no_primes_needed))))) (by decide +kernel)

private theorem pr3635377 : Nat.Prime 3635377 :=
  lucas_list _ 13 22 [2, 2, 2, 2, 3, 53, 1429]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr53 (cons_prime pr1429 no_primes_needed))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1390328121389 : Nat.Prime 1390328121389 :=
  lucas_list _ 3 41 [2, 2, 23, 4157, 3635377]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr23 (cons_prime pr4157 (cons_prime pr3635377 no_primes_needed))))) (by decide +kernel)

private theorem pr15739 : Nat.Prime 15739 :=
  lucas_list _ 2 14 [2, 3, 43, 61]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr43 (cons_prime pr61 no_primes_needed)))) (by decide +kernel)

private theorem pr15401 : Nat.Prime 15401 :=
  lucas_list _ 6 14 [2, 2, 2, 5, 5, 7, 11]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr5 (cons_prime pr7 (cons_prime pr11 no_primes_needed))))))) (by decide +kernel)

private theorem pr30803 : Nat.Prime 30803 :=
  lucas_list _ 2 15 [2, 15401]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr15401 no_primes_needed)) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr10669663641337 : Nat.Prime 10669663641337 :=
  lucas_list _ 5 44 [2, 2, 2, 3, 7, 131, 15739, 30803]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr7 (cons_prime pr131 (cons_prime pr15739 (cons_prime pr30803 no_primes_needed)))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr3593875704495823757388199894268773153439 : Nat.Prime 3593875704495823757388199894268773153439 :=
  lucas_list _ 7 132 [2, 37, 211, 15516038269, 1390328121389, 10669663641337]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr37 (cons_prime pr211 (cons_prime pr15516038269 (cons_prime pr1390328121389 (cons_prime pr10669663641337 no_primes_needed)))))) (by decide +kernel)

private theorem sf211 : Squarefree (2^211-1 : ℕ) :=
  squarefree_list _ [15193, 60272956433838849161, 3593875704495823757388199894268773153439] (by decide) (by decide)
    (cons_prime pr15193 (cons_prime pr60272956433838849161 (cons_prime pr3593875704495823757388199894268773153439 no_primes_needed))) (by decide)


private theorem pr18287 : Nat.Prime 18287 :=
  lucas_list _ 5 15 [2, 41, 223]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr41 (cons_prime pr223 no_primes_needed))) (by decide +kernel)

private theorem pr196687 : Nat.Prime 196687 :=
  lucas_list _ 3 18 [2, 3, 3, 7, 7, 223]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr7 (cons_prime pr7 (cons_prime pr223 no_primes_needed)))))) (by decide +kernel)

private theorem pr1466449 : Nat.Prime 1466449 :=
  lucas_list _ 7 21 [2, 2, 2, 2, 3, 137, 223]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr137 (cons_prime pr223 no_primes_needed))))))) (by decide +kernel)

private theorem pr2916841 : Nat.Prime 2916841 :=
  lucas_list _ 13 22 [2, 2, 2, 3, 5, 109, 223]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr109 (cons_prime pr223 no_primes_needed))))))) (by decide +kernel)

private theorem pr411743 : Nat.Prime 411743 :=
  lucas_list _ 10 19 [2, 29, 31, 229]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr29 (cons_prime pr31 (cons_prime pr229 no_primes_needed)))) (by decide +kernel)

private theorem pr1609403 : Nat.Prime 1609403 :=
  lucas_list _ 2 21 [2, 23, 59, 593]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr23 (cons_prime pr59 (cons_prime pr593 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr3402277943 : Nat.Prime 3402277943 :=
  lucas_list _ 5 32 [2, 7, 151, 1609403]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr7 (cons_prime pr151 (cons_prime pr1609403 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1469495262398780123809 : Nat.Prime 1469495262398780123809 :=
  lucas_list _ 17 71 [2, 2, 2, 2, 2, 3, 7, 7, 223, 411743, 3402277943]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr7 (cons_prime pr7 (cons_prime pr223 (cons_prime pr411743 (cons_prime pr3402277943 no_primes_needed))))))))))) (by decide +kernel)
private theorem pr463 : Nat.Prime 463 := by norm_num
private theorem pr613 : Nat.Prime 613 := by norm_num

private theorem pr217003 : Nat.Prime 217003 :=
  lucas_list _ 3 18 [2, 3, 59, 613]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr59 (cons_prime pr613 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1764234391 : Nat.Prime 1764234391 :=
  lucas_list _ 3 31 [2, 3, 5, 271, 217003]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr271 (cons_prime pr217003 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr34741861125639557 : Nat.Prime 34741861125639557 :=
  lucas_list _ 13 55 [2, 2, 7, 7, 7, 31, 463, 1764234391]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr7 (cons_prime pr7 (cons_prime pr7 (cons_prime pr31 (cons_prime pr463 (cons_prime pr1764234391 no_primes_needed)))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr36131535570665139281 : Nat.Prime 36131535570665139281 :=
  lucas_list _ 3 65 [2, 2, 2, 2, 5, 13, 34741861125639557]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr13 (cons_prime pr34741861125639557 no_primes_needed))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr596242599987116128415063 : Nat.Prime 596242599987116128415063 :=
  lucas_list _ 5 79 [2, 37, 223, 36131535570665139281]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr37 (cons_prime pr223 (cons_prime pr36131535570665139281 no_primes_needed)))) (by decide +kernel)

private theorem sf223 : Squarefree (2^223-1 : ℕ) :=
  squarefree_list _ [18287, 196687, 1466449, 2916841, 1469495262398780123809, 596242599987116128415063] (by decide) (by decide)
    (cons_prime pr18287 (cons_prime pr196687 (cons_prime pr1466449 (cons_prime pr2916841 (cons_prime pr1469495262398780123809 (cons_prime pr596242599987116128415063 no_primes_needed)))))) (by decide)


private theorem pr7812551 : Nat.Prime 7812551 :=
  lucas_list _ 13 23 [2, 5, 5, 37, 41, 103]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr5 (cons_prime pr37 (cons_prime pr41 (cons_prime pr103 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1218757957 : Nat.Prime 1218757957 :=
  lucas_list _ 5 31 [2, 2, 3, 13, 7812551]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr13 (cons_prime pr7812551 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr26986333437777017 : Nat.Prime 26986333437777017 :=
  lucas_list _ 3 55 [2, 2, 2, 89, 137, 227, 1218757957]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr89 (cons_prime pr137 (cons_prime pr227 (cons_prime pr1218757957 no_primes_needed))))))) (by decide +kernel)

private theorem pr2417 : Nat.Prime 2417 :=
  lucas_list _ 3 12 [2, 2, 2, 2, 151]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr151 no_primes_needed))))) (by decide +kernel)
private theorem pr269 : Nat.Prime 269 := by norm_num

private theorem pr51339727 : Nat.Prime 51339727 :=
  lucas_list _ 3 26 [2, 3, 3, 23, 269, 461]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr23 (cons_prime pr269 (cons_prime pr461 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1232153449 : Nat.Prime 1232153449 :=
  lucas_list _ 11 31 [2, 2, 2, 3, 51339727]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr51339727 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr89343446586991 : Nat.Prime 89343446586991 :=
  lucas_list _ 7 47 [2, 3, 5, 2417, 1232153449]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr2417 (cons_prime pr1232153449 no_primes_needed))))) (by decide +kernel)
private theorem pr281 : Nat.Prime 281 := by norm_num

private theorem pr7307 : Nat.Prime 7307 :=
  lucas_list _ 2 13 [2, 13, 281]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr13 (cons_prime pr281 no_primes_needed))) (by decide +kernel)

private theorem pr24517 : Nat.Prime 24517 :=
  lucas_list _ 5 15 [2, 2, 3, 3, 3, 227]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr227 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr58471012932973 : Nat.Prime 58471012932973 :=
  lucas_list _ 2 46 [2, 2, 3, 59, 461, 7307, 24517]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr59 (cons_prime pr461 (cons_prime pr7307 (cons_prime pr24517 no_primes_needed))))))) (by decide +kernel)
private theorem pr857 : Nat.Prime 857 := by norm_num

private theorem pr15427 : Nat.Prime 15427 :=
  lucas_list _ 2 14 [2, 3, 3, 857]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr857 no_primes_needed)))) (by decide +kernel)

private theorem pr225299 : Nat.Prime 225299 :=
  lucas_list _ 2 18 [2, 127, 887]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr127 (cons_prime pr887 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr11627230793 : Nat.Prime 11627230793 :=
  lucas_list _ 3 34 [2, 2, 2, 6451, 225299]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr6451 (cons_prime pr225299 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr358746578887223 : Nat.Prime 358746578887223 :=
  lucas_list _ 5 49 [2, 15427, 11627230793]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr15427 (cons_prime pr11627230793 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr629288275613239038714753119371 : Nat.Prime 629288275613239038714753119371 :=
  lucas_list _ 2 99 [2, 3, 5, 58471012932973, 358746578887223]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr58471012932973 (cons_prime pr358746578887223 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr79290322727268118878058893040747 : Nat.Prime 79290322727268118878058893040747 :=
  lucas_list _ 3 106 [2, 3, 3, 7, 629288275613239038714753119371]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr7 (cons_prime pr629288275613239038714753119371 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr7992177738205979626491506950867720953545660121688631 : Nat.Prime 7992177738205979626491506950867720953545660121688631 :=
  lucas_list _ 7 173 [2, 5, 7, 71, 227, 89343446586991, 79290322727268118878058893040747]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr7 (cons_prime pr71 (cons_prime pr227 (cons_prime pr89343446586991 (cons_prime pr79290322727268118878058893040747 no_primes_needed))))))) (by decide +kernel)

private theorem sf227 : Squarefree (2^227-1 : ℕ) :=
  squarefree_list _ [26986333437777017, 7992177738205979626491506950867720953545660121688631] (by decide) (by decide)
    (cons_prime pr26986333437777017 (cons_prime pr7992177738205979626491506950867720953545660121688631 no_primes_needed)) (by decide)


private theorem pr1504073 : Nat.Prime 1504073 :=
  lucas_list _ 3 21 [2, 2, 2, 229, 821]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr229 (cons_prime pr821 no_primes_needed))))) (by decide +kernel)

private theorem pr20492753 : Nat.Prime 20492753 :=
  lucas_list _ 3 25 [2, 2, 2, 2, 7, 17, 47, 229]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr7 (cons_prime pr17 (cons_prime pr47 (cons_prime pr229 no_primes_needed)))))))) (by decide +kernel)

private theorem pr2861 : Nat.Prime 2861 :=
  lucas_list _ 2 12 [2, 2, 5, 11, 13]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr11 (cons_prime pr13 no_primes_needed))))) (by decide +kernel)
private theorem pr809 : Nat.Prime 809 := by norm_num

private theorem pr6473 : Nat.Prime 6473 :=
  lucas_list _ 3 13 [2, 2, 2, 809]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr809 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1097821317841 : Nat.Prime 1097821317841 :=
  lucas_list _ 14 40 [2, 2, 2, 2, 3, 5, 13, 19, 2861, 6473]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr13 (cons_prime pr19 (cons_prime pr2861 (cons_prime pr6473 no_primes_needed)))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr59833457464970183 : Nat.Prime 59833457464970183 :=
  lucas_list _ 5 56 [2, 7, 17, 229, 1097821317841]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr7 (cons_prime pr17 (cons_prime pr229 (cons_prime pr1097821317841 no_primes_needed))))) (by decide +kernel)

private theorem pr27644251 : Nat.Prime 27644251 :=
  lucas_list _ 2 25 [2, 3, 5, 5, 5, 29, 31, 41]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr5 (cons_prime pr5 (cons_prime pr29 (cons_prime pr31 (cons_prime pr41 no_primes_needed)))))))) (by decide +kernel)

private theorem pr16481 : Nat.Prime 16481 :=
  lucas_list _ 6 15 [2, 2, 2, 2, 2, 5, 103]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr103 no_primes_needed))))))) (by decide +kernel)

private theorem pr197773 : Nat.Prime 197773 :=
  lucas_list _ 2 18 [2, 2, 3, 16481]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr16481 no_primes_needed)))) (by decide +kernel)

private theorem pr136421 : Nat.Prime 136421 :=
  lucas_list _ 3 18 [2, 2, 5, 19, 359]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr19 (cons_prime pr359 no_primes_needed))))) (by decide +kernel)

private theorem pr19917467 : Nat.Prime 19917467 :=
  lucas_list _ 2 25 [2, 73, 136421]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr73 (cons_prime pr136421 no_primes_needed))) (by decide +kernel)
private theorem pr677 : Nat.Prime 677 := by norm_num

private theorem pr5417 : Nat.Prime 5417 :=
  lucas_list _ 3 13 [2, 2, 2, 677]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr677 no_primes_needed)))) (by decide +kernel)

private theorem pr2220971 : Nat.Prime 2220971 :=
  lucas_list _ 6 22 [2, 5, 41, 5417]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr41 (cons_prime pr5417 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1199324341 : Nat.Prime 1199324341 :=
  lucas_list _ 2 31 [2, 2, 3, 3, 3, 5, 2220971]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr5 (cons_prime pr2220971 no_primes_needed))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr4618440943201902735074770153 : Nat.Prime 4618440943201902735074770153 :=
  lucas_list _ 5 92 [2, 2, 2, 3, 7, 11, 23, 23, 197773, 19917467, 1199324341]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr7 (cons_prime pr11 (cons_prime pr23 (cons_prime pr23 (cons_prime pr197773 (cons_prime pr19917467 (cons_prime pr1199324341 no_primes_needed))))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr467795120187583723534280000348743236593 : Nat.Prime 467795120187583723534280000348743236593 :=
  lucas_list _ 3 129 [2, 2, 2, 2, 229, 27644251, 4618440943201902735074770153]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr229 (cons_prime pr27644251 (cons_prime pr4618440943201902735074770153 no_primes_needed))))))) (by decide +kernel)

private theorem sf229 : Squarefree (2^229-1 : ℕ) :=
  squarefree_list _ [1504073, 20492753, 59833457464970183, 467795120187583723534280000348743236593] (by decide) (by decide)
    (cons_prime pr1504073 (cons_prime pr20492753 (cons_prime pr59833457464970183 (cons_prime pr467795120187583723534280000348743236593 no_primes_needed)))) (by decide)


private theorem pr1399 : Nat.Prime 1399 :=
  lucas_list _ 13 11 [2, 3, 233]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr233 no_primes_needed))) (by decide +kernel)

private theorem pr135607 : Nat.Prime 135607 :=
  lucas_list _ 3 18 [2, 3, 97, 233]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr97 (cons_prime pr233 no_primes_needed)))) (by decide +kernel)

private theorem pr622577 : Nat.Prime 622577 :=
  lucas_list _ 3 20 [2, 2, 2, 2, 167, 233]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr167 (cons_prime pr233 no_primes_needed)))))) (by decide +kernel)

private theorem pr445789 : Nat.Prime 445789 :=
  lucas_list _ 10 19 [2, 2, 3, 3, 7, 29, 61]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr7 (cons_prime pr29 (cons_prime pr61 no_primes_needed))))))) (by decide +kernel)

private theorem pr1147621 : Nat.Prime 1147621 :=
  lucas_list _ 6 21 [2, 2, 3, 5, 31, 617]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr31 (cons_prime pr617 no_primes_needed)))))) (by decide +kernel)
private theorem pr313 : Nat.Prime 313 := by norm_num

private theorem pr4133 : Nat.Prime 4133 :=
  lucas_list _ 2 13 [2, 2, 1033]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr1033 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr340721180537 : Nat.Prime 340721180537 :=
  lucas_list _ 3 39 [2, 2, 2, 11, 41, 73, 313, 4133]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr11 (cons_prime pr41 (cons_prime pr73 (cons_prime pr313 (cons_prime pr4133 no_primes_needed)))))))) (by decide +kernel)

private theorem pr1087 : Nat.Prime 1087 :=
  lucas_list _ 3 11 [2, 3, 181]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr181 no_primes_needed))) (by decide +kernel)

private theorem pr18401 : Nat.Prime 18401 :=
  lucas_list _ 3 15 [2, 2, 2, 2, 2, 5, 5, 23]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr5 (cons_prime pr23 no_primes_needed)))))))) (by decide +kernel)

private theorem pr772843 : Nat.Prime 772843 :=
  lucas_list _ 2 20 [2, 3, 7, 18401]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr7 (cons_prime pr18401 no_primes_needed)))) (by decide +kernel)

private theorem pr1362421 : Nat.Prime 1362421 :=
  lucas_list _ 10 21 [2, 2, 3, 3, 3, 3, 5, 29, 29]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr5 (cons_prime pr29 (cons_prime pr29 no_primes_needed))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1886207025941644529 : Nat.Prime 1886207025941644529 :=
  lucas_list _ 3 61 [2, 2, 2, 2, 103, 1087, 772843, 1362421]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr103 (cons_prime pr1087 (cons_prime pr772843 (cons_prime pr1362421 no_primes_needed)))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr22502449819483819230971 : Nat.Prime 22502449819483819230971 :=
  lucas_list _ 2 75 [2, 5, 1193, 1886207025941644529]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr1193 (cons_prime pr1886207025941644529 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1729586057112292441473210838016372059864829552367799 : Nat.Prime 1729586057112292441473210838016372059864829552367799 :=
  lucas_list _ 3 171 [2, 3, 3, 11, 17, 131, 445789, 1147621, 340721180537, 22502449819483819230971]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr11 (cons_prime pr17 (cons_prime pr131 (cons_prime pr445789 (cons_prime pr1147621 (cons_prime pr340721180537 (cons_prime pr22502449819483819230971 no_primes_needed)))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr116868129879077600270344856324766260085066532853492178431 : Nat.Prime 116868129879077600270344856324766260085066532853492178431 :=
  lucas_list _ 11 187 [2, 5, 29, 233, 1729586057112292441473210838016372059864829552367799]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr29 (cons_prime pr233 (cons_prime pr1729586057112292441473210838016372059864829552367799 no_primes_needed))))) (by decide +kernel)

private theorem sf233 : Squarefree (2^233-1 : ℕ) :=
  squarefree_list _ [1399, 135607, 622577, 116868129879077600270344856324766260085066532853492178431] (by decide) (by decide)
    (cons_prime pr1399 (cons_prime pr135607 (cons_prime pr622577 (cons_prime pr116868129879077600270344856324766260085066532853492178431 no_primes_needed)))) (by decide)

private theorem pr479 : Nat.Prime 479 := by norm_num

private theorem pr5737 : Nat.Prime 5737 :=
  lucas_list _ 5 13 [2, 2, 2, 3, 239]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr239 no_primes_needed))))) (by decide +kernel)

private theorem pr176383 : Nat.Prime 176383 :=
  lucas_list _ 3 18 [2, 3, 3, 41, 239]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr41 (cons_prime pr239 no_primes_needed))))) (by decide +kernel)

private theorem pr2503 : Nat.Prime 2503 :=
  lucas_list _ 3 12 [2, 3, 3, 139]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr139 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr134000609 : Nat.Prime 134000609 :=
  lucas_list _ 11 27 [2, 2, 2, 2, 2, 7, 239, 2503]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr7 (cons_prime pr239 (cons_prime pr2503 no_primes_needed)))))))) (by decide +kernel)

private theorem pr4327 : Nat.Prime 4327 :=
  lucas_list _ 3 13 [2, 3, 7, 103]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr7 (cons_prime pr103 no_primes_needed)))) (by decide +kernel)

private theorem pr1753 : Nat.Prime 1753 :=
  lucas_list _ 7 11 [2, 2, 2, 3, 73]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr73 no_primes_needed))))) (by decide +kernel)

private theorem pr7013 : Nat.Prime 7013 :=
  lucas_list _ 2 13 [2, 2, 1753]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr1753 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr546214519 : Nat.Prime 546214519 :=
  lucas_list _ 3 30 [2, 3, 3, 4327, 7013]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr4327 (cons_prime pr7013 no_primes_needed))))) (by decide +kernel)

private theorem pr19273 : Nat.Prime 19273 :=
  lucas_list _ 5 15 [2, 2, 2, 3, 11, 73]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr11 (cons_prime pr73 no_primes_needed)))))) (by decide +kernel)

private theorem pr36643 : Nat.Prime 36643 :=
  lucas_list _ 3 16 [2, 3, 31, 197]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr31 (cons_prime pr197 no_primes_needed)))) (by decide +kernel)

private theorem pr1889 : Nat.Prime 1889 :=
  lucas_list _ 3 11 [2, 2, 2, 2, 2, 59]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr59 no_primes_needed)))))) (by decide +kernel)

private theorem pr3779 : Nat.Prime 3779 :=
  lucas_list _ 2 12 [2, 1889]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr1889 no_primes_needed)) (by decide +kernel)

private theorem pr7559 : Nat.Prime 7559 :=
  lucas_list _ 13 13 [2, 3779]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3779 no_primes_needed)) (by decide +kernel)

private theorem pr18617 : Nat.Prime 18617 :=
  lucas_list _ 3 15 [2, 2, 2, 13, 179]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr13 (cons_prime pr179 no_primes_needed))))) (by decide +kernel)

private theorem pr1867 : Nat.Prime 1867 :=
  lucas_list _ 2 11 [2, 3, 311]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr311 no_primes_needed))) (by decide +kernel)

private theorem pr67213 : Nat.Prime 67213 :=
  lucas_list _ 2 17 [2, 2, 3, 3, 1867]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr1867 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr45046959157 : Nat.Prime 45046959157 :=
  lucas_list _ 2 36 [2, 2, 3, 3, 18617, 67213]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr18617 (cons_prime pr67213 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr27240797141421041 : Nat.Prime 27240797141421041 :=
  lucas_list _ 3 55 [2, 2, 2, 2, 5, 7559, 45046959157]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr7559 (cons_prime pr45046959157 no_primes_needed))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr54645039065690608247 : Nat.Prime 54645039065690608247 :=
  lucas_list _ 5 66 [2, 17, 59, 27240797141421041]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr17 (cons_prime pr59 (cons_prime pr27240797141421041 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr161135893658601063335775999629882191 : Nat.Prime 161135893658601063335775999629882191 :=
  lucas_list _ 3 117 [2, 3, 5, 7, 59, 337, 19273, 36643, 54645039065690608247]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr7 (cons_prime pr59 (cons_prime pr337 (cons_prime pr19273 (cons_prime pr36643 (cons_prime pr54645039065690608247 no_primes_needed))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr7110008717824458123105014279253754096863768062879 : Nat.Prime 7110008717824458123105014279253754096863768062879 :=
  lucas_list _ 7 163 [2, 13, 13, 239, 546214519, 161135893658601063335775999629882191]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr13 (cons_prime pr13 (cons_prime pr239 (cons_prime pr546214519 (cons_prime pr161135893658601063335775999629882191 no_primes_needed)))))) (by decide +kernel)

private theorem sf239 : Squarefree (2^239-1 : ℕ) :=
  squarefree_list _ [479, 1913, 5737, 176383, 134000609, 7110008717824458123105014279253754096863768062879] (by decide) (by decide)
    (cons_prime pr479 (cons_prime pr1913 (cons_prime pr5737 (cons_prime pr176383 (cons_prime pr134000609 (cons_prime pr7110008717824458123105014279253754096863768062879 no_primes_needed)))))) (by decide)


private theorem pr11411 : Nat.Prime 11411 :=
  lucas_list _ 7 14 [2, 5, 7, 163]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr7 (cons_prime pr163 no_primes_needed)))) (by decide +kernel)

private theorem pr22000409 : Nat.Prime 22000409 :=
  lucas_list _ 3 25 [2, 2, 2, 241, 11411]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr241 (cons_prime pr11411 no_primes_needed))))) (by decide +kernel)

private theorem pr1061 : Nat.Prime 1061 :=
  lucas_list _ 2 11 [2, 2, 5, 53]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr53 no_primes_needed)))) (by decide +kernel)

private theorem pr21221 : Nat.Prime 21221 :=
  lucas_list _ 2 15 [2, 2, 5, 1061]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr1061 no_primes_needed)))) (by decide +kernel)

private theorem pr6737 : Nat.Prime 6737 :=
  lucas_list _ 3 13 [2, 2, 2, 2, 421]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr421 no_primes_needed))))) (by decide +kernel)

private theorem pr6949 : Nat.Prime 6949 :=
  lucas_list _ 2 13 [2, 2, 3, 3, 193]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr193 no_primes_needed))))) (by decide +kernel)

private theorem pr93630827 : Nat.Prime 93630827 :=
  lucas_list _ 2 27 [2, 6737, 6949]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr6737 (cons_prime pr6949 no_primes_needed))) (by decide +kernel)
private theorem pr547 : Nat.Prime 547 := by norm_num

private theorem pr540437 : Nat.Prime 540437 :=
  lucas_list _ 2 20 [2, 2, 13, 19, 547]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr13 (cons_prime pr19 (cons_prime pr547 no_primes_needed))))) (by decide +kernel)

private theorem pr3242623 : Nat.Prime 3242623 :=
  lucas_list _ 3 22 [2, 3, 540437]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr540437 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr8223291929 : Nat.Prime 8223291929 :=
  lucas_list _ 3 33 [2, 2, 2, 317, 3242623]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr317 (cons_prime pr3242623 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1874910559813 : Nat.Prime 1874910559813 :=
  lucas_list _ 2 41 [2, 2, 3, 19, 8223291929]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr19 (cons_prime pr8223291929 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr11249463358879 : Nat.Prime 11249463358879 :=
  lucas_list _ 6 44 [2, 3, 1874910559813]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr1874910559813 no_primes_needed))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr26012211786441160350193369 : Nat.Prime 26012211786441160350193369 :=
  lucas_list _ 19 85 [2, 2, 2, 3, 3, 7, 7, 7, 93630827, 11249463358879]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr7 (cons_prime pr7 (cons_prime pr7 (cons_prime pr93630827 (cons_prime pr11249463358879 no_primes_needed)))))))))) (by decide +kernel)
private theorem pr401 : Nat.Prime 401 := by norm_num

private theorem pr34487 : Nat.Prime 34487 :=
  lucas_list _ 5 16 [2, 43, 401]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr43 (cons_prime pr401 no_primes_needed))) (by decide +kernel)
private theorem pr607 : Nat.Prime 607 := by norm_num

private theorem pr54631 : Nat.Prime 54631 :=
  lucas_list _ 6 16 [2, 3, 3, 5, 607]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr5 (cons_prime pr607 no_primes_needed))))) (by decide +kernel)

private theorem pr1063 : Nat.Prime 1063 :=
  lucas_list _ 3 11 [2, 3, 3, 59]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr59 no_primes_needed)))) (by decide +kernel)

private theorem pr195593 : Nat.Prime 195593 :=
  lucas_list _ 3 18 [2, 2, 2, 23, 1063]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr23 (cons_prime pr1063 no_primes_needed))))) (by decide +kernel)

private theorem pr6042277 : Nat.Prime 6042277 :=
  lucas_list _ 2 23 [2, 2, 3, 3, 3, 3, 17, 1097]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr17 (cons_prime pr1097 no_primes_needed)))))))) (by decide +kernel)

private theorem pr24169109 : Nat.Prime 24169109 :=
  lucas_list _ 2 25 [2, 2, 6042277]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr6042277 no_primes_needed))) (by decide +kernel)

private theorem pr156941 : Nat.Prime 156941 :=
  lucas_list _ 2 18 [2, 2, 5, 7, 19, 59]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr7 (cons_prime pr19 (cons_prime pr59 no_primes_needed)))))) (by decide +kernel)

private theorem pr37038077 : Nat.Prime 37038077 :=
  lucas_list _ 2 26 [2, 2, 59, 156941]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr59 (cons_prime pr156941 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr603681734184069586580090396931991 : Nat.Prime 603681734184069586580090396931991 :=
  lucas_list _ 21 109 [2, 3, 5, 61, 34487, 54631, 195593, 24169109, 37038077]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr61 (cons_prime pr34487 (cons_prime pr54631 (cons_prime pr195593 (cons_prime pr24169109 (cons_prime pr37038077 no_primes_needed))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr160619474372352289412737508720216839225805656328990879953332340439 : Nat.Prime 160619474372352289412737508720216839225805656328990879953332340439 :=
  lucas_list _ 7 217 [2, 241, 21221, 26012211786441160350193369, 603681734184069586580090396931991]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr241 (cons_prime pr21221 (cons_prime pr26012211786441160350193369 (cons_prime pr603681734184069586580090396931991 no_primes_needed))))) (by decide +kernel)

private theorem sf241 : Squarefree (2^241-1 : ℕ) :=
  squarefree_list _ [22000409, 160619474372352289412737508720216839225805656328990879953332340439] (by decide) (by decide)
    (cons_prime pr22000409 (cons_prime pr160619474372352289412737508720216839225805656328990879953332340439 no_primes_needed)) (by decide)

private theorem pr251 : Nat.Prime 251 := by norm_num

private theorem pr54217 : Nat.Prime 54217 :=
  lucas_list _ 5 16 [2, 2, 2, 3, 3, 3, 251]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr251 no_primes_needed))))))) (by decide +kernel)

private theorem pr5881 : Nat.Prime 5881 :=
  lucas_list _ 31 13 [2, 2, 2, 3, 5, 7, 7]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr7 (cons_prime pr7 no_primes_needed))))))) (by decide +kernel)

private theorem pr235241 : Nat.Prime 235241 :=
  lucas_list _ 3 18 [2, 2, 2, 5, 5881]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr5881 no_primes_needed))))) (by decide +kernel)

private theorem pr127973 : Nat.Prime 127973 :=
  lucas_list _ 2 17 [2, 2, 13, 23, 107]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr13 (cons_prime pr23 (cons_prime pr107 no_primes_needed))))) (by decide +kernel)

private theorem pr16124599 : Nat.Prime 16124599 :=
  lucas_list _ 3 24 [2, 3, 3, 7, 127973]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr7 (cons_prime pr127973 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr386990377 : Nat.Prime 386990377 :=
  lucas_list _ 5 29 [2, 2, 2, 3, 16124599]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr16124599 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr301852494061 : Nat.Prime 301852494061 :=
  lucas_list _ 2 39 [2, 2, 3, 5, 13, 386990377]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr13 (cons_prime pr386990377 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr178230287214063289511 : Nat.Prime 178230287214063289511 :=
  lucas_list _ 11 68 [2, 5, 251, 235241, 301852494061]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr251 (cons_prime pr235241 (cons_prime pr301852494061 no_primes_needed))))) (by decide +kernel)

private theorem pr1901 : Nat.Prime 1901 :=
  lucas_list _ 2 11 [2, 2, 5, 5, 19]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr5 (cons_prime pr19 no_primes_needed))))) (by decide +kernel)

private theorem pr582689 : Nat.Prime 582689 :=
  lucas_list _ 3 20 [2, 2, 2, 2, 2, 131, 139]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr131 (cons_prime pr139 no_primes_needed))))))) (by decide +kernel)

private theorem pr64095791 : Nat.Prime 64095791 :=
  lucas_list _ 7 26 [2, 5, 11, 582689]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr5 (cons_prime pr11 (cons_prime pr582689 no_primes_needed)))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr7181151156516637 : Nat.Prime 7181151156516637 :=
  lucas_list _ 2 53 [2, 2, 3, 3, 3, 13, 199, 401, 64095791]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr13 (cons_prime pr199 (cons_prime pr401 (cons_prime pr64095791 no_primes_needed))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr61676882198695257501367 : Nat.Prime 61676882198695257501367 :=
  lucas_list _ 5 76 [2, 3, 3, 251, 1901, 7181151156516637]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr251 (cons_prime pr1901 (cons_prime pr7181151156516637 no_primes_needed)))))) (by decide +kernel)

private theorem pr40429 : Nat.Prime 40429 :=
  lucas_list _ 14 16 [2, 2, 3, 3, 1123]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr1123 no_primes_needed))))) (by decide +kernel)

private theorem pr2678551 : Nat.Prime 2678551 :=
  lucas_list _ 3 22 [2, 3, 5, 5, 7, 2551]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr5 (cons_prime pr7 (cons_prime pr2551 no_primes_needed)))))) (by decide +kernel)

private theorem pr219647 : Nat.Prime 219647 :=
  lucas_list _ 15 18 [2, 7, 29, 541]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr7 (cons_prime pr29 (cons_prime pr541 no_primes_needed)))) (by decide +kernel)

private theorem pr51397399 : Nat.Prime 51397399 :=
  lucas_list _ 3 26 [2, 3, 3, 13, 219647]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr13 (cons_prime pr219647 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr200371782507468343957 : Nat.Prime 200371782507468343957 :=
  lucas_list _ 2 68 [2, 2, 3, 3, 40429, 2678551, 51397399]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr40429 (cons_prime pr2678551 (cons_prime pr51397399 no_primes_needed))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr12070396178249893039969681 : Nat.Prime 12070396178249893039969681 :=
  lucas_list _ 13 84 [2, 2, 2, 2, 3, 5, 251, 200371782507468343957]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr251 (cons_prime pr200371782507468343957 no_primes_needed)))))))) (by decide +kernel)

private theorem sf251 : Squarefree (2^251-1 : ℕ) :=
  squarefree_list _ [503, 54217, 178230287214063289511, 61676882198695257501367, 12070396178249893039969681] (by decide) (by decide)
    (cons_prime pr503 (cons_prime pr54217 (cons_prime pr178230287214063289511 (cons_prime pr61676882198695257501367 (cons_prime pr12070396178249893039969681 no_primes_needed))))) (by decide)


set_option maxRecDepth 4096 in
private theorem pr2328563701 : Nat.Prime 2328563701 :=
  lucas_list _ 2 32 [2, 2, 3, 3, 3, 3, 5, 5, 23, 29, 431]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr3 (cons_prime pr5 (cons_prime pr5 (cons_prime pr23 (cons_prime pr29 (cons_prime pr431 no_primes_needed))))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr535006138814359 : Nat.Prime 535006138814359 :=
  lucas_list _ 3 49 [2, 3, 149, 257, 2328563701]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr149 (cons_prime pr257 (cons_prime pr2328563701 no_primes_needed))))) (by decide +kernel)

private theorem pr9931 : Nat.Prime 9931 :=
  lucas_list _ 10 14 [2, 3, 5, 331]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr331 no_primes_needed)))) (by decide +kernel)

private theorem pr119173 : Nat.Prime 119173 :=
  lucas_list _ 2 17 [2, 2, 3, 9931]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr9931 no_primes_needed)))) (by decide +kernel)

private theorem pr7001 : Nat.Prime 7001 :=
  lucas_list _ 3 13 [2, 2, 2, 5, 5, 5, 7]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr5 (cons_prime pr5 (cons_prime pr5 (cons_prime pr7 no_primes_needed))))))) (by decide +kernel)

private theorem pr1050151 : Nat.Prime 1050151 :=
  lucas_list _ 7 21 [2, 3, 5, 5, 7001]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr5 (cons_prime pr7001 no_primes_needed))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr1155685395246619182673033 : Nat.Prime 1155685395246619182673033 :=
  lucas_list _ 5 80 [2, 2, 2, 3, 3, 19, 19, 47, 67, 257, 439, 119173, 1050151]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr19 (cons_prime pr19 (cons_prime pr47 (cons_prime pr67 (cons_prime pr257 (cons_prime pr439 (cons_prime pr119173 (cons_prime pr1050151 no_primes_needed))))))))))))) (by decide +kernel)

private theorem pr3433 : Nat.Prime 3433 :=
  lucas_list _ 5 12 [2, 2, 2, 3, 11, 13]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr11 (cons_prime pr13 no_primes_needed)))))) (by decide +kernel)
private theorem pr347 : Nat.Prime 347 := by norm_num

private theorem pr6247 : Nat.Prime 6247 :=
  lucas_list _ 5 13 [2, 3, 3, 347]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr347 no_primes_needed)))) (by decide +kernel)
private theorem pr691 : Nat.Prime 691 := by norm_num

private theorem pr251257 : Nat.Prime 251257 :=
  lucas_list _ 7 18 [2, 2, 2, 3, 19, 19, 29]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr19 (cons_prime pr19 (cons_prime pr29 no_primes_needed))))))) (by decide +kernel)

private theorem pr137737 : Nat.Prime 137737 :=
  lucas_list _ 5 18 [2, 2, 2, 3, 3, 1913]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr1913 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr171895777 : Nat.Prime 171895777 :=
  lucas_list _ 5 28 [2, 2, 2, 2, 2, 3, 13, 137737]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr13 (cons_prime pr137737 no_primes_needed)))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr764248624543 : Nat.Prime 764248624543 :=
  lucas_list _ 3 40 [2, 3, 3, 13, 19, 171895777]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr3 (cons_prime pr13 (cons_prime pr19 (cons_prime pr171895777 no_primes_needed)))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr202251981553113810728084071 : Nat.Prime 202251981553113810728084071 :=
  lucas_list _ 3 88 [2, 3, 5, 11, 31, 149, 691, 251257, 764248624543]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr3 (cons_prime pr5 (cons_prime pr11 (cons_prime pr31 (cons_prime pr149 (cons_prime pr691 (cons_prime pr251257 (cons_prime pr764248624543 no_primes_needed))))))))) (by decide +kernel)

set_option maxRecDepth 4096 in
private theorem pr374550598501810936581776630096313181393 : Nat.Prime 374550598501810936581776630096313181393 :=
  lucas_list _ 5 129 [2, 2, 2, 2, 3, 7, 257, 3433, 6247, 202251981553113810728084071]
    (by decide) (by decide) (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr2 (cons_prime pr3 (cons_prime pr7 (cons_prime pr257 (cons_prime pr3433 (cons_prime pr6247 (cons_prime pr202251981553113810728084071 no_primes_needed)))))))))) (by decide +kernel)

private theorem sf257 : Squarefree (2^257-1 : ℕ) :=
  squarefree_list _ [535006138814359, 1155685395246619182673033, 374550598501810936581776630096313181393] (by decide +kernel) (by decide +kernel)
    (cons_prime pr535006138814359 (cons_prime pr1155685395246619182673033 (cons_prime pr374550598501810936581776630096313181393 no_primes_needed))) (by decide)


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem finite_indices (p : ℕ) (hp : p.Prime) (h : p ≤ 257) :
    Squarefree (2^p-1 : ℕ) := by
  have cover : ∀ n ∈ List.range 258, Nat.Prime n → n ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257] := by decide +kernel
  have mem := cover p (List.mem_range.mpr (by omega)) hp
  have table : ∀ n ∈ [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257], Squarefree (2^n-1 : ℕ) := by
    simp only [List.forall_mem_cons, sf2, sf3, sf5, sf7, sf11, sf13, sf17, sf19, sf23, sf29, sf31, sf37, sf41, sf43, sf47, sf53, sf59, sf61, sf67, sf71, sf73, sf79, sf83, sf89, sf97, sf101, sf103, sf107, sf109, sf113, sf127, sf131, sf137, sf139, sf149, sf151, sf157, sf163, sf167, sf173, sf179, sf181, sf191, sf193, sf197, sf199, sf211, sf223, sf227, sf229, sf233, sf239, sf241, sf251, sf257]
    simp
  exact table p mem

/-- For each remaining exponent, check the short progression of possible
prime cofactors. The bound on h leaves only linearly many j. -/
def H1 : Prop := ∀ p j : ℕ, p.Prime → 257 < p →
    let h := 1 + 2*p*(12*j + if p%4=1 then 3 else 9)
    h < (8*p+1) * (if p%4=1 then 6*p+1 else 2*p+1) →
    h.Prime → h ∣ 2^p-1 → ¬ IsSquare ((2^p-1)/h)

/-- For smaller candidate primes only a test modulo q is required. -/
def H2 : Prop := ∀ p q : ℕ, p.Prime → 257 < p → q.Prime → 100000 < q →
    2^(q-1) % q^2 = 1 → q % (2*p) = 1 → (q%8=1 ∨ q%8=7) →
    q^2 * ((8*p+1) * (if p%4=1 then 6*p+1 else 2*p+1)) ≤ 2^p-1 →
    ¬ q ∣ 2^p-1

theorem main : H1 → H2 → OMA.R_wp_are_all_mersenne_numbers_of_prime_index_square_free_R1.H2 := by
  intro short small p q hp hq hw hc hbig hd
  by_cases finite : p ≤ 257
  · exact Nat.squarefree_iff_prime_squarefree.mp (finite_indices p hp finite) q hq
      (by simpa only [pow_two] using hd)
  have big : 3 < p := by omega
  have dq : q ∣ 2^p-1 := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hd
  obtain ⟨h,eq⟩ := hd
  have dh : h ∣ 2^p-1 := eq ▸ dvd_mul_left _ _
  by_cases bound : (8*p+1)*(if p%4=1 then 6*p+1 else 2*p+1) ≤ h
  · have size : q^2 * ((8*p+1)*(if p%4=1 then 6*p+1 else 2*p+1)) ≤ 2^p-1 :=
      (Nat.mul_le_mul_left (q^2) bound).trans_eq eq.symm
    exact small p q hp (by omega) hq hbig hw hc (prime_divisor hp big hq dq).2 size dq
  obtain ⟨m1,m2⟩ := cofactor_residues hp big hq hbig hc eq
  have prime : h.Prime := by
    by_contra bad
    exact bound (composite_floor hp big bad dh m1 m2)
  obtain ⟨j,hj⟩ := cofactor_progression hp big m1 m2
  have stop := short p j hp (by omega)
  dsimp only at stop
  rw [← hj] at stop
  apply stop (lt_of_not_ge bound) prime dh
  rw [eq,Nat.mul_div_cancel _ prime.pos]
  exact ⟨q,pow_two q⟩

end OMA.R_wp_are_all_mersenne_numbers_of_prime_index_square_free_R1_H2_R2

