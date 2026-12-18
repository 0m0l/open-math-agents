import OMAStatements.S_oeis_a143700

open OMA.S_oeis_a143700

namespace OMA.P_oeis_a143700

def Pc : Nat := 33145029365917644537041586451002838777754047982048976093256545773949681076083753038263261851007891975336318712022358509317861766127318306017798990

def crad (y : Nat) : Nat := Nat.gcd y Pc * (y / Nat.gcd y (Pc ^ 17))

def chk (N v m0 : Nat) : Nat → Bool
  | 0 => true
  | k+1 => (v ≤ crad (2*k+1) * crad (N - (2*k+1)) &&
      (m0 ≤ 2*k+1 || v < crad (2*k+1) * crad (N - (2*k+1)))) && chk N v m0 k

theorem hPc : primorial 362 = Pc := by decide +kernel

theorem rad_eq_prod (n : Nat) : rad n = ∏ p ∈ n.primeFactors, p := rfl

theorem rad_mul' {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) (h : Nat.Coprime a b) :
    rad (a * b) = rad a * rad b := by
  rw [rad_eq_prod, rad_eq_prod, rad_eq_prod, Nat.primeFactors_mul ha hb,
    Finset.prod_union h.disjoint_primeFactors]

theorem rad_prime' {p : Nat} (hp : p.Prime) : rad p = p := by
  rw [rad_eq_prod, hp.primeFactors]; simp

theorem rad_one' : rad 1 = 1 := by rw [rad_eq_prod]; simp

theorem rad_eq_crad (y : Nat) (hy : 0 < y) (hy2 : y < 2 ^ 17) : rad y = crad y := by
  unfold crad
  rw [← hPc]
  have hP0 : primorial 362 ≠ 0 := primorial_ne_zero 362
  have hPsq : Squarefree (primorial 362) := squarefree_primorial 362
  have hPd : ∀ p, p.Prime → p ≤ 362 → p ∣ primorial 362 := fun p hp h => hp.dvd_primorial_iff.mpr h
  generalize primorial 362 = P at hP0 hPsq hPd ⊢
  have hy0 : y ≠ 0 := hy.ne'
  have hsy : Nat.gcd y (P ^ 17) ∣ y := Nat.gcd_dvd_left _ _
  have hs0 : Nat.gcd y (P ^ 17) ≠ 0 := (Nat.gcd_pos_of_pos_left _ hy).ne'
  have hyst : y = Nat.gcd y (P ^ 17) * (y / Nat.gcd y (P ^ 17)) :=
    (Nat.mul_div_cancel' hsy).symm
  have ht0 : y / Nat.gcd y (P ^ 17) ≠ 0 := by
    intro h; rw [h, mul_zero] at hyst; exact hy0 hyst
  have hsmall : ∀ p, p.Prime → p ∣ P →
      ¬ p ∣ y / Nat.gcd y (P ^ 17) := by
    intro p hp hpP hpt
    have hv : y.factorization p < 17 := by
      have h1 : p ^ y.factorization p ≤ y := Nat.ordProj_le p hy0
      have h2 : 2 ^ y.factorization p ≤ p ^ y.factorization p :=
        Nat.pow_le_pow_left hp.two_le _
      have h3 : 2 ^ y.factorization p < 2 ^ 17 := by omega
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp h3
    have hPf : (P).factorization p = 1 := by
      have h1 := hPsq.natFactorization_le_one p
      have h2 : 1 ≤ (P).factorization p :=
        (hp.dvd_iff_one_le_factorization hP0).mp hpP
      omega
    have hsf : (Nat.gcd y (P ^ 17)).factorization p = y.factorization p := by
      rw [Nat.factorization_gcd hy0 (pow_ne_zero _ hP0)]
      simp only [Finsupp.inf_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hPf]
      omega
    have htf : (y / Nat.gcd y (P ^ 17)).factorization p = 0 := by
      rw [Nat.factorization_div hsy]; simp [hsf]
    have := (hp.dvd_iff_one_le_factorization ht0).mp hpt
    omega
  have hcop : Nat.Coprime (Nat.gcd y (P ^ 17)) (y / Nat.gcd y (P ^ 17)) :=
    Nat.coprime_of_dvd fun k hk hks hkt =>
      hsmall k hk (hk.dvd_of_dvd_pow (hks.trans (Nat.gcd_dvd_right _ _))) hkt
  have hbig : ∀ p, p.Prime → p ∣ y / Nat.gcd y (P ^ 17) → 363 ≤ p := by
    intro p hp hpt
    by_contra h
    exact hsmall p hp (hPd p hp (by omega)) hpt
  have ht_rad : rad (y / Nat.gcd y (P ^ 17)) = y / Nat.gcd y (P ^ 17) := by
    by_cases h1 : y / Nat.gcd y (P ^ 17) = 1
    · rw [h1, rad_one']
    · by_cases hpr : (y / Nat.gcd y (P ^ 17)).Prime
      · exact rad_prime' hpr
      · exfalso
        have hm := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero ht0) hpr
        have hmp := Nat.minFac_prime h1
        have h363 := hbig _ hmp (Nat.minFac_dvd _)
        have hty : y / Nat.gcd y (P ^ 17) ≤ y := Nat.div_le_self _ _
        have : 363 ^ 2 ≤ Nat.minFac (y / Nat.gcd y (P ^ 17)) ^ 2 :=
          Nat.pow_le_pow_left h363 2
        omega
  have hs_rad : rad (Nat.gcd y (P ^ 17)) = Nat.gcd y (P) := by
    rw [rad_eq_prod]
    have hg : Squarefree (Nat.gcd y (P)) :=
      hPsq.squarefree_of_dvd (Nat.gcd_dvd_right _ _)
    rw [← Nat.prod_primeFactors_of_squarefree hg]
    congr 1
    rw [Nat.primeFactors_gcd hy0 (pow_ne_zero _ hP0), Nat.primeFactors_gcd hy0 hP0,
      Nat.primeFactors_pow _ (by norm_num)]
  calc rad y = rad (Nat.gcd y (P ^ 17) * (y / Nat.gcd y (P ^ 17))) := by
        rw [← hyst]
    _ = _ := by rw [rad_mul' hs0 ht0 hcop, hs_rad, ht_rad]

theorem cop (n m : Nat) (hm : m % 2 = 1) (hle : m ≤ 2 ^ n) : Nat.Coprime m (2 ^ n - m) := by
  unfold Nat.Coprime
  rw [Nat.gcd_sub_self_right hle]
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  omega

theorem val_eq (n m : Nat) (hn : n ≤ 17) (hm : m ∈ cands n) :
    val n m = crad m * crad (2 ^ n - m) := by
  unfold cands at hm
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
  obtain ⟨hlt, hodd, hpos⟩ := hm
  have h17 : 2 ^ n ≤ 2 ^ 17 := Nat.pow_le_pow_right (by norm_num) hn
  unfold val
  rw [rad_mul' (by omega) (by omega) (cop n m hodd hlt.le), rad_eq_crad m hpos (by omega),
    rad_eq_crad (2 ^ n - m) (by omega) (by omega)]

theorem scan_shape (n : Nat) : ∀ l : List Nat,
    (l = [] ∧ scan n l = (0, 0)) ∨ ∃ m ∈ l, scan n l = (m, val n m)
  | [] => Or.inl ⟨rfl, rfl⟩
  | a :: t => by
    right
    rcases scan_shape n t with ⟨h1, _⟩ | ⟨m, hm, h⟩
    · subst h1; exact ⟨a, by simp, by simp [scan]⟩
    · simp only [scan, h]
      split_ifs
      · exact ⟨a, by simp, rfl⟩
      · exact ⟨a, by simp, rfl⟩
      · exact ⟨m, by simp [hm], rfl⟩

theorem scan_eq (n v m0 : Nat) : ∀ l : List Nat, l.Pairwise (· < ·) → 0 ∉ l → m0 ∈ l →
    val n m0 = v → (∀ m ∈ l, v ≤ val n m) → (∀ m ∈ l, m < m0 → v < val n m) →
    (scan n l).1 = m0
  | [], _, _, h, _, _, _ => by simp at h
  | a :: t, hp, h0, hm, hv, hge, hlt => by
    rw [List.pairwise_cons] at hp
    have h0' : 0 ∉ t := fun h => h0 (List.mem_cons_of_mem _ h)
    by_cases ha : a = m0
    · subst ha
      simp only [scan]
      rcases scan_shape n t with ⟨_, h2⟩ | ⟨m, hm', h⟩
      · rw [h2]; simp
      · rw [h]
        have hm0 : m ≠ 0 := fun e => h0' (e ▸ hm')
        have := hge m (List.mem_cons_of_mem _ hm')
        simp [hm0, hv, this]
    · have hmt : m0 ∈ t := by
        rcases List.mem_cons.mp hm with h | h
        · exact absurd h.symm ha
        · exact h
      have ih := scan_eq n v m0 t hp.2 h0' hmt hv (fun m hm => hge m (List.mem_cons_of_mem _ hm))
        (fun m hm => hlt m (List.mem_cons_of_mem _ hm))
      have ham : a < m0 := hp.1 m0 hmt
      have hva := hlt a (by simp) ham
      rcases scan_shape n t with ⟨h1, _⟩ | ⟨m, hm', h⟩
      · subst h1; simp at hmt
      · rw [h] at ih
        simp only at ih
        subst ih
        have hm0 : m ≠ 0 := fun e => h0' (e ▸ hm')
        simp only [scan, h]
        rw [if_neg hm0, if_neg (by omega)]

theorem chk_spec (N v m0 : Nat) : ∀ K, chk N v m0 K = true → ∀ k < K,
    v ≤ crad (2*k+1) * crad (N - (2*k+1)) ∧ (2*k+1 < m0 → v < crad (2*k+1) * crad (N - (2*k+1)))
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | K+1, h, k, hk => by
    simp only [chk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · exact chk_spec N v m0 K h3 k hk
    · subst hk; exact ⟨h1, fun hlt => h2.resolve_left (by omega)⟩

theorem a_eq (n m0 v : Nat) (hn : n ≤ 17) (hn1 : 1 ≤ n) (hm0 : m0 < 2 ^ n ∧ m0 % 2 = 1 ∧ 0 < m0)
    (hv : crad m0 * crad (2 ^ n - m0) = v) (hc : chk (2 ^ n) v m0 (2 ^ (n - 1)) = true) :
    a n = m0 := by
  have hmem : ∀ m, m ∈ cands n ↔ m < 2 ^ n ∧ m % 2 = 1 ∧ 0 < m := by
    intro m; simp [cands]
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have key : ∀ m ∈ cands n, v ≤ val n m ∧ (m < m0 → v < val n m) := by
    intro m hm
    rw [val_eq n m hn hm]
    obtain ⟨hlt, hodd, _⟩ := (hmem m).mp hm
    have hk : m / 2 < 2 ^ (n - 1) := by omega
    have := chk_spec _ _ _ _ hc (m / 2) hk
    rw [show 2 * (m / 2) + 1 = m by omega] at this
    exact this
  unfold a
  exact scan_eq n v m0 (cands n) (List.pairwise_lt_range.filter _) (by simp [cands])
    ((hmem m0).mpr hm0) (by rw [val_eq n m0 hn ((hmem m0).mpr hm0), hv])
    (fun m hm => (key m hm).1) (fun m hm => (key m hm).2)

end OMA.P_oeis_a143700

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143700.main := by
  open OMA.P_oeis_a143700 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact a_eq 1 1 1 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a_eq 2 1 3 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a_eq 3 1 7 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a_eq 4 1 15 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a_eq 5 5 15 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a_eq 6 1 21 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a_eq 7 3 15 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a_eq 8 13 39 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a_eq 9 169 91 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a_eq 10 25 555 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a_eq 11 243 285 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a_eq 12 375 915 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a_eq 13 11 3333 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a_eq 14 49 1155 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a_eq 15 7 1267 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a_eq 16 3 2769 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  · exact a_eq 17 18225 4935 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
