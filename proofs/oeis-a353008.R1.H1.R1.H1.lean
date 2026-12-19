import OMAReductions.R_oeis_a353008_R1_H1_R1

-- Step oeis-a353008.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a353008.R1.H1.R1
-- Credit: @shingokmg

open OMA.S_oeis_a353008 OMA.R_oeis_a353008_R1_H1_R1

private def powModAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let x := powModAux fuel a (e / 2) m
      let sq := x * x % m
      if e % 2 = 0 then sq else sq * a % m

private lemma powModAux_eq : ∀ fuel a e m, e < 2 ^ fuel → powModAux fuel a e m = a ^ e % m
  | 0, a, e, m, h => by
      have : e = 0 := by omega
      subst this; simp [powModAux]
  | fuel + 1, a, e, m, h => by
      unfold powModAux
      dsimp only
      split_ifs with h0 h2
      · subst h0; simp
      · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
        rw [powModAux_eq fuel a (e / 2) m hlt]
        have he : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [he, pow_add]
        rw [Nat.mul_mod]; simp [Nat.mod_mod]
      · have hlt : e / 2 < 2 ^ fuel := by rw [pow_succ] at h; omega
        rw [powModAux_eq fuel a (e / 2) m hlt]
        have he : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [he, pow_succ, pow_add]
        simp [Nat.mul_mod]

private def powMod (a e m : ℕ) : ℕ := powModAux 100 a e m

private lemma powMod_eq {a e m : ℕ} (he : e < 2 ^ 100) : powMod a e m = a ^ e % m :=
  powModAux_eq 100 a e m he

private lemma prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ L : List (ℕ × ℕ), (∀ x ∈ L, x.1.Prime) → p ∣ (L.map fun x => x.1 ^ x.2).prod →
      ∃ x ∈ L, p = x.1
  | [], _, hd => by
      simp only [List.map_nil, List.prod_nil] at hd
      exact absurd (Nat.le_of_dvd (by norm_num) hd) (by have := hp.two_le; omega)
  | x :: xs, hL, hd => by
      simp only [List.map_cons, List.prod_cons] at hd
      rcases hp.dvd_mul.mp hd with h1 | h2
      · have hx : x.1.Prime := hL x (List.mem_cons_self ..)
        exact ⟨x, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hp hx).mp (hp.dvd_of_dvd_pow h1)⟩
      · obtain ⟨y, hy, rfl⟩ :=
          prime_dvd_list_prod hp xs (fun z hz => hL z (List.mem_cons_of_mem _ hz)) h2
        exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

private lemma pocklington_prime {q F R a : ℕ} {L : List (ℕ × ℕ)}
    (hq : 1 < q) (hq_lt : q < 2 ^ 100) (hF : 0 < F) (hFL : F = (L.map fun x => x.1 ^ x.2).prod)
    (hFR : F * R = q - 1) (hsq : q < F ^ 2)
    (hLprime : ∀ x ∈ L, x.1.Prime)
    (ha : powMod a (q - 1) q = 1)
    (hcheck : ∀ x ∈ L,
      1 ≤ powMod a ((q - 1) / x.1) q ∧
      Nat.gcd (powMod a ((q - 1) / x.1) q - 1) q = 1) :
    q.Prime := by
  by_contra hqnp
  set r := q.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hrq : r ∣ q := Nat.minFac_dvd q
  have hrsq : r ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hqnp
  haveI : Fact r.Prime := ⟨hr⟩
  have hqm1 : q - 1 ≠ 0 := by omega
  have har : (a : ZMod r) ^ (q - 1) = 1 := by
    have h1 : a ^ (q - 1) % q = 1 := by rw [← powMod_eq (by omega)]; exact ha
    have h2 : a ^ (q - 1) % r = 1 % r := by
      rw [← Nat.mod_mod_of_dvd (a ^ (q - 1)) hrq, h1]
    have h3 : ((a ^ (q - 1) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h2
    simpa using h3
  have ha0 : (a : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hqm1] at har
    exact zero_ne_one har
  set d := orderOf (a : ZMod r)
  have hd_dvd_q : d ∣ q - 1 := orderOf_dvd_of_pow_eq_one har
  have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero hqm1 hd_dvd_q
  have hd_dvd_r : d ∣ r - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha0)
  have hF_dvd_q : F ∣ q - 1 := ⟨R, hFR.symm⟩
  have hF_dvd_d : F ∣ d := by
    rw [← Nat.factorization_le_iff_dvd hF.ne' hd_ne]
    intro p
    by_cases hp0 : F.factorization p = 0
    · simp [hp0]
    · have hp_mem : p ∈ F.primeFactors := Finsupp.mem_support_iff.mpr hp0
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpF : p ∣ F := Nat.dvd_of_mem_primeFactors hp_mem
      by_contra hlt
      push_neg at hlt
      have hd_dvd_div : d ∣ (q - 1) / p := by
        have hpq : p ∣ q - 1 := hpF.trans hF_dvd_q
        have hdiv_ne : (q - 1) / p ≠ 0 :=
          Nat.div_ne_zero_iff.mpr ⟨hp.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hqm1) hpq⟩
        rw [← Nat.factorization_le_iff_dvd hd_ne hdiv_ne]
        intro s
        rw [Nat.factorization_div hpq, Finsupp.tsub_apply, hp.factorization]
        by_cases hsp : s = p
        · subst hsp
          simp only [Finsupp.single_eq_same]
          have hFq : F.factorization s ≤ (q - 1).factorization s :=
            (Nat.factorization_le_iff_dvd hF.ne' hqm1).mpr hF_dvd_q s
          omega
        · simp only [Finsupp.single_apply, if_neg (Ne.symm hsp), Nat.sub_zero]
          exact (Nat.factorization_le_iff_dvd hd_ne hqm1).mpr hd_dvd_q s
      have hpow1 : (a : ZMod r) ^ ((q - 1) / p) = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp hd_dvd_div
      obtain ⟨x, hxL, rfl⟩ := prime_dvd_list_prod hp L hLprime (hFL ▸ hpF)
      obtain ⟨hb1, hbgcd⟩ := hcheck x hxL
      set b := powMod a ((q - 1) / x.1) q
      have hbmod : b = a ^ ((q - 1) / x.1) % q :=
        powMod_eq (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))
      have hbr : (b : ZMod r) = 1 := by
        have h1 : b % r = a ^ ((q - 1) / x.1) % r := by
          rw [hbmod, Nat.mod_mod_of_dvd _ hrq]
        have h2 : (b : ZMod r) = ((a ^ ((q - 1) / x.1) : ℕ) : ZMod r) :=
          (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h1
        rw [h2]
        simpa using hpow1
      have hbm1 : ((b - 1 : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_sub hb1, Nat.cast_one, hbr, sub_self]
      have hrdvd : r ∣ b - 1 := (ZMod.natCast_eq_zero_iff (b - 1) r).mp hbm1
      have hr1 : r ∣ 1 := hbgcd ▸ Nat.dvd_gcd hrdvd hrq
      exact absurd (Nat.le_of_dvd (by norm_num) hr1) (by have := hr.two_le; omega)
  have hFr : F ∣ r - 1 := hF_dvd_d.trans hd_dvd_r
  have hF_le : F ≤ r - 1 := Nat.le_of_dvd (by have := hr.two_le; omega) hFr
  have hF_lt : F < r := by have := hr.two_le; omega
  have hFsq : F ^ 2 < r ^ 2 := Nat.pow_lt_pow_left hF_lt (by norm_num)
  omega

private lemma witness_prime_5pow {n k q : ℕ} (hk : 0 < k) (hfac : k ^ 2 + 1 = 5 ^ (n - 1) * q)
    (hn : 1 ≤ n) (hq : q.Prime) (hq5 : q ≠ 5) : IsWitness n k := by
  refine ⟨hk, ?_⟩
  rw [hfac]
  have hp5 : Nat.Prime 5 := by norm_num
  have hc : Nat.Coprime (5 ^ (n - 1)) q := coprime_pow_prime hp5 hq hq5.symm
  rw [hc.card_divisors_mul, card_divisors_prime_pow hp5, card_divisors_prime hq]
  omega

private lemma witness_11 : IsWitness 11 15905182 := by
  have hq : Nat.Prime 25904621 :=
    pocklington_prime (F := 25904620) (R := 1) (a := 2)
      (L := [(2, 2), (5, 1), (7, 1), (41, 1), (4513, 1)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by decide +kernel)
      (by decide +kernel)
  exact witness_prime_5pow (by norm_num) (by norm_num) (by norm_num) hq (by norm_num)

private lemma witness_13 : IsWitness 13 1832311432 := by
  have hq : Nat.Prime 13751767793 :=
    pocklington_prime (F := 920528) (R := 14939) (a := 3)
      (L := [(2, 4), (7, 1), (8219, 1)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl <;> norm_num)
      (by decide +kernel)
      (by decide +kernel)
  exact witness_prime_5pow (by norm_num) (by norm_num) (by norm_num) hq (by norm_num)

private lemma witness_17 : IsWitness 17 2491331751068 := by
  have hq : Nat.Prime 40676451246929 :=
    pocklington_prime (F := 13710256) (R := 2966863) (a := 3)
      (L := [(2, 4), (7, 1), (163, 1), (751, 1)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
      (by decide +kernel)
      (by decide +kernel)
  exact witness_prime_5pow (by norm_num) (by norm_num) (by norm_num) hq (by norm_num)

private lemma witness_19 : IsWitness 19 320079469030182 := by
  have hq : Nat.Prime 26856879946371757 :=
    pocklington_prime (F := 1218607012404) (R := 22039) (a := 2)
      (L := [(2, 2), (3, 3), (857, 1), (3181, 1), (4139, 1)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by decide +kernel)
      (by decide +kernel)
  exact witness_prime_5pow (by norm_num) (by norm_num) (by norm_num) hq (by norm_num)

private lemma witness_23 : IsWitness 23 21346690797155182 := by
  have hq : Nat.Prime 191126551339456157 :=
    pocklington_prime (F := 528493228) (R := 361644277) (a := 2)
      (L := [(2, 2), (127, 1), (227, 1), (4583, 1)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> norm_num)
      (by decide +kernel)
      (by decide +kernel)
  exact witness_prime_5pow (by norm_num) (by norm_num) (by norm_num) hq (by norm_num)

private lemma witness_29 : IsWitness 29 64060876480457640344818 := by
  have hq : Nat.Prime 110160432252455949292535669 :=
    pocklington_prime (F := 88390642281724) (R := 1246290663907) (a := 3)
      (L := [(2, 2), (73, 1), (5441, 1), (7187, 1), (7741, 1)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by decide +kernel)
      (by decide +kernel)
  exact witness_prime_5pow (by norm_num) (by norm_num) (by norm_num) hq (by norm_num)

private lemma witness_31 : IsWitness 31 192434380165455198938568 := by
  have hq : Nat.Prime 39761723466170863738523353 :=
    pocklington_prime (F := 16121381013288) (R := 2466396857279) (a := 5)
      (L := [(2, 3), (3, 2), (67, 1), (683, 1), (1063, 1), (4603, 1)])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
      (by decide +kernel)
      (by decide +kernel)
  exact witness_prime_5pow (by norm_num) (by norm_num) (by norm_num) hq (by norm_num)

theorem OMA.solution : OMA.R_oeis_a353008_R1_H1_R1.H1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨15905182, witness_11⟩
  · exact ⟨1832311432, witness_13⟩
  · exact ⟨2491331751068, witness_17⟩
  · exact ⟨320079469030182, witness_19⟩
  · exact ⟨21346690797155182, witness_23⟩
  · exact ⟨64060876480457640344818, witness_29⟩
  · exact ⟨192434380165455198938568, witness_31⟩
