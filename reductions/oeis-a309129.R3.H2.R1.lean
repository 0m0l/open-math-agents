import OMAReductions.R_oeis_a309129_R3

/-!
# Reduction of OEIS A309129 (R3.H2): minimal descent and splitting into three independent leaves

Let `k > 1848` be the least counterexample to `¬ IsTerm k`. Every `k` in `(1848, 7392]` has an odd
splitting prime `p ≤ 53` with `p^2 ≤ k`, so `k > 7392`. Moreover every `n` in `[1, 1848]` has at
least two distinct odd splitting primes `q₁, q₂ ≤ 61` (and `61^2 = 3721 < 7392 < k`), so for any
prime `p` with `p^2 ∣ k`, the quotient `n = k / p^2` cannot lie in `[1, 1848]`. By minimality of `k`,
`¬ IsTerm n`, and the witnessing odd splitting prime `q ≤ √n` of `n` must equal `p` (otherwise `q`
also splits `k = p^2 * n`).

Hence for every prime `p` with `p^2 ∣ k` we have `p ≠ 2`, `¬ p^3 ∣ k`, `p^4 ≤ k`, and `-k / p^2`
is a nonzero square modulo `p`. Factoring `k = f^2 * m` with `f` the product of primes whose square
divides `k` yields squarefree `m`, odd squarefree `f`, `Nat.Coprime f m`, `p^4 ≤ f^2 * m`, and
`-m` a nonzero square modulo every `p ∣ f`. This splits `OMA.R_oeis_a309129_R3.H2` cleanly into:
* `H1`: squarefree `m > 7392` with `m % 8 ≠ 7`;
* `H2`: squarefree `m > 7392` with `m % 8 = 7`;
* `H3`: square-factor terms `k = f^2 * m > 7392` with `1 < f` satisfying the minimal descent bounds.
-/

namespace OMA.R_oeis_a309129_R3_H2_R1

open OMA.S_oeis_a309129 OMA.R_oeis_a309129_R3

/-- Squarefree terms `m > 7392` with `m % 8 ≠ 7` do not exist. -/
def H1 : Prop :=
  ∀ m : ℕ, 7392 < m → Squarefree m → m % 8 ≠ 7 → IsTerm m → False

/-- Squarefree terms `m > 7392` with `m % 8 = 7` do not exist. -/
def H2 : Prop :=
  ∀ m : ℕ, 7392 < m → Squarefree m → m % 8 = 7 → IsTerm m → False

/-- Minimal square-factor terms `k = f^2 * m > 7392` with `1 < f` do not exist. -/
def H3 : Prop :=
  ∀ m f : ℕ, 7392 < f ^ 2 * m → Squarefree m → Squarefree f → 1 < f → Odd f →
    Nat.Coprime f m →
    (∀ p : ℕ, p.Prime → p ∣ f → p ^ 4 ≤ f ^ 2 * m) →
    (∀ p : ℕ, p.Prime → p ∣ f → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0) →
    IsTerm (f ^ 2 * m) → False

section

set_option maxRecDepth 200000 in
private theorem tbl17_valid :
    ∀ pm ∈ ([(3, 4), (5, 18), (7, 104), (11, 1476), (13, 5658), (17, 107286), (19, 324876),
      (23, 8047776), (29, 332473074), (31, 1843574856), (37, 96068509338),
      (41, 1870503675702), (43, 5117392458156), (47, 136111353015328),
      (53, 5310023542746834), (59, 420134283961986372),
      (61, 1662926210933060154)] : List (ℕ × ℕ)),
      pm.1.Prime ∧ pm.1 ≠ 2 ∧ pm.1 ≤ 61 ∧
      ∀ r : Fin pm.1, ((pm.2 >>> r.val) &&& 1) = 1 →
        r.val ≠ 0 ∧ ∃ x : Fin pm.1, (x.val * x.val + r.val) % pm.1 = 0 := by
  decide +kernel

private theorem tbl17_nodup :
    (([(3, 4), (5, 18), (7, 104), (11, 1476), (13, 5658), (17, 107286), (19, 324876),
      (23, 8047776), (29, 332473074), (31, 1843574856), (37, 96068509338),
      (41, 1870503675702), (43, 5117392458156), (47, 136111353015328),
      (53, 5310023542746834), (59, 420134283961986372),
      (61, 1662926210933060154)] : List (ℕ × ℕ)).map Prod.fst).Nodup := by
  decide

set_option maxRecDepth 200000 in
private theorem low_7392_check :
    ∀ i : Fin 5544,
      ∃ pm ∈ ([(3, 4), (5, 18), (7, 104), (11, 1476), (13, 5658), (17, 107286), (19, 324876),
        (23, 8047776), (29, 332473074), (31, 1843574856), (37, 96068509338),
        (41, 1870503675702), (43, 5117392458156), (47, 136111353015328),
        (53, 5310023542746834), (59, 420134283961986372),
        (61, 1662926210933060154)] : List (ℕ × ℕ)),
        pm.1 * pm.1 ≤ 1849 + i.val ∧ ((pm.2 >>> ((1849 + i.val) % pm.1)) &&& 1) = 1 := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem two_splits_1848_check :
    ∀ i : Fin 1848,
      2 ≤ (([(3, 4), (5, 18), (7, 104), (11, 1476), (13, 5658), (17, 107286), (19, 324876),
        (23, 8047776), (29, 332473074), (31, 1843574856), (37, 96068509338),
        (41, 1870503675702), (43, 5117392458156), (47, 136111353015328),
        (53, 5310023542746834), (59, 420134283961986372),
        (61, 1662926210933060154)] : List (ℕ × ℕ)).filter
        (fun pm => ((pm.2 >>> ((1 + i.val) % pm.1)) &&& 1) == 1)).length := by
  decide +kernel

private theorem split_of_tbl_hit {n p : ℕ}
    (hhit : (n % p ≠ 0) ∧ ∃ x : ℕ, (x * x + n % p) % p = 0) :
    ¬ p ∣ n ∧ IsSquare ((-(n : ℤ) : ZMod p)) := by
  refine ⟨by rw [Nat.dvd_iff_mod_eq_zero]; exact hhit.1, ?_⟩
  obtain ⟨x, hx⟩ := hhit.2
  have hdvd : p ∣ x * x + n % p := Nat.dvd_of_mod_eq_zero hx
  have hz : ((x * x + n % p : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  push_cast at hz
  rw [ZMod.natCast_mod] at hz
  refine ⟨(x : ZMod p), ?_⟩
  rw [Int.cast_natCast]
  linear_combination -hz

private theorem not_term_low {k : ℕ} (hlo : 1848 < k) (hhi : k ≤ 7392) : ¬ IsTerm k := by
  intro ht
  let idx : Fin 5544 := ⟨k - 1849, by omega⟩
  obtain ⟨pm, hmem, hsq, hbit⟩ := low_7392_check idx
  have hk_eq : 1849 + idx.val = k := by dsimp [idx]; omega
  rw [hk_eq] at hsq hbit
  obtain ⟨hpr, hne2, -, hval⟩ := tbl17_valid pm hmem
  have hlt : k % pm.1 < pm.1 := Nat.mod_lt k hpr.pos
  obtain ⟨hr0, x, hx⟩ := hval ⟨k % pm.1, hlt⟩ hbit
  obtain ⟨hnd, hsqz⟩ := split_of_tbl_hit ⟨hr0, x.val, hx⟩
  exact ht.2 pm.1 hpr hne2 hsq hnd hsqz

private theorem two_splits_le_1848 {n : ℕ} (hn1 : 0 < n) (hn2 : n ≤ 1848) (p : ℕ) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ p ∧ q ≤ 61 ∧ ¬ q ∣ n ∧ IsSquare ((-(n : ℤ) : ZMod q)) := by
  let idx : Fin 1848 := ⟨n - 1, by omega⟩
  have hlen := two_splits_1848_check idx
  have hn_eq : 1 + idx.val = n := by dsimp [idx]; omega
  rw [hn_eq] at hlen
  set L := ([(3, 4), (5, 18), (7, 104), (11, 1476), (13, 5658), (17, 107286), (19, 324876),
      (23, 8047776), (29, 332473074), (31, 1843574856), (37, 96068509338),
      (41, 1870503675702), (43, 5117392458156), (47, 136111353015328),
      (53, 5310023542746834), (59, 420134283961986372),
      (61, 1662926210933060154)] : List (ℕ × ℕ))
  set F := L.filter (fun pm => ((pm.2 >>> (n % pm.1)) &&& 1) == 1)
  have hnodupF : (F.map Prod.fst).Nodup :=
    tbl17_nodup.sublist ((List.filter_sublist).map Prod.fst)
  match hF : F with
  | [] => simp at hlen
  | [_] => simp at hlen
  | a :: b :: rest =>
    have hab : a.1 ≠ b.1 := by
      simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnodupF
      exact hnodupF.1.1
    have hmemF : ∀ x ∈ F, x ∈ L ∧ ((x.2 >>> (n % x.1)) &&& 1) = 1 := by
      intro x hx
      have := List.mem_filter.mp hx
      exact ⟨this.1, by simpa using this.2⟩
    have haF : a ∈ F := by rw [hF]; simp
    have hbF : b ∈ F := by rw [hF]; simp
    by_cases hap : a.1 ≠ p
    · obtain ⟨haL, habit⟩ := hmemF a haF
      obtain ⟨hpr, hne2, hle, hval⟩ := tbl17_valid a haL
      obtain ⟨hr0, x, hx⟩ := hval ⟨n % a.1, Nat.mod_lt n hpr.pos⟩ habit
      obtain ⟨hnd, hsqz⟩ := split_of_tbl_hit ⟨hr0, x.val, hx⟩
      exact ⟨a.1, hpr, hne2, hap, hle, hnd, hsqz⟩
    · have hbp : b.1 ≠ p := by intro h; exact hab (by omega)
      obtain ⟨hbL, hbbit⟩ := hmemF b hbF
      obtain ⟨hpr, hne2, hle, hval⟩ := tbl17_valid b hbL
      obtain ⟨hr0, x, hx⟩ := hval ⟨n % b.1, Nat.mod_lt n hpr.pos⟩ hbbit
      obtain ⟨hnd, hsqz⟩ := split_of_tbl_hit ⟨hr0, x.val, hx⟩
      exact ⟨b.1, hpr, hne2, hbp, hle, hnd, hsqz⟩

private theorem sq_mul_isSquare {p q n : ℕ} (hsq : IsSquare ((-(n : ℤ) : ZMod q))) :
    IsSquare ((-((p ^ 2 * n : ℕ) : ℤ) : ZMod q)) := by
  obtain ⟨r, hr⟩ := hsq
  refine ⟨(p : ZMod q) * r, ?_⟩
  push_cast
  have hr' : -(n : ZMod q) = r * r := by simpa [Int.cast_natCast] using hr
  calc -((p : ZMod q) ^ 2 * (n : ZMod q))
      = (p : ZMod q) ^ 2 * (-(n : ZMod q)) := by ring
    _ = (p : ZMod q) ^ 2 * (r * r) := by rw [hr']
    _ = ((p : ZMod q) * r) * ((p : ZMod q) * r) := by ring

end

theorem main : H1 → H2 → H3 → OMA.R_oeis_a309129_R3.H2 := by
  classical
  intro hH1 hH2 hH3
  intro k₀ hk₀ _ _ _ ht₀
  have hex : ∃ k : ℕ, 1848 < k ∧ IsTerm k := ⟨k₀, hk₀, ht₀⟩
  let k := Nat.find hex
  have hk_spec : 1848 < k ∧ IsTerm k := Nat.find_spec hex
  have hk_min : ∀ n : ℕ, n < k → ¬ (1848 < n ∧ IsTerm n) := fun n hn => Nat.find_min hex hn
  have hk_gt : 7392 < k := by
    by_contra hle
    exact not_term_low hk_spec.1 (by omega) hk_spec.2
  have hsq_dvd : ∀ p : ℕ, p.Prime → p ^ 2 ∣ k →
      p ≠ 2 ∧ ¬ p ^ 3 ∣ k ∧ p ^ 4 ≤ k ∧
      IsSquare ((-((k / p ^ 2 : ℕ) : ℤ) : ZMod p)) := by
    intro p hp hp2
    set n := k / p ^ 2
    have hkn : p ^ 2 * n = k := Nat.mul_div_cancel' hp2
    have hn_pos : 0 < n := by
      have hk0 : 0 < k := hk_spec.2.1
      have : p ^ 2 ≤ k := Nat.le_of_dvd hk0 hp2
      exact Nat.div_pos this (pow_pos hp.pos 2)
    have hn_lt : n < k := by
      have hp4 : 4 ≤ p ^ 2 := by have := hp.two_le; nlinarith
      nlinarith
    have hn_gt : 1848 < n := by
      by_contra hle
      obtain ⟨q, hq, hq2, hqp, hq61, hqnd, hqsq⟩ := two_splits_le_1848 hn_pos (by omega) p
      have hq_sqk : q * q ≤ k := by nlinarith
      have hq_ndk : ¬ q ∣ k := by
        rw [← hkn]
        intro hd
        rcases hq.dvd_mul.mp hd with hd1 | hd2
        · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd1))
        · exact hqnd hd2
      have hq_sqk' : IsSquare ((-(k : ℤ) : ZMod q)) := by
        rw [← hkn]
        exact sq_mul_isSquare hqsq
      exact hk_spec.2.2 q hq hq2 hq_sqk hq_ndk hq_sqk'
    have hn_not : ¬ IsTerm n := fun htn => hk_min n hn_lt ⟨hn_gt, htn⟩
    unfold IsTerm at hn_not
    push Not at hn_not
    obtain ⟨q, hq, hq2, hq_le, hq_nd, hq_sq⟩ := hn_not hn_pos
    have hqp : q = p := by
      by_contra hne
      have hq_sqk : q * q ≤ k := le_trans hq_le (le_of_lt hn_lt)
      have hq_ndk : ¬ q ∣ k := by
        rw [← hkn]
        intro hd
        rcases hq.dvd_mul.mp hd with hd1 | hd2
        · exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd1))
        · exact hq_nd hd2
      have hq_sqk' : IsSquare ((-(k : ℤ) : ZMod q)) := by
        rw [← hkn]
        exact sq_mul_isSquare hq_sq
      exact hk_spec.2.2 q hq hq2 hq_sqk hq_ndk hq_sqk'
    subst hqp
    refine ⟨hq2, ?_, ?_, hq_sq⟩
    · intro hp3
      apply hq_nd
      obtain ⟨t, ht⟩ := hp3
      have : q ^ 2 * n = q ^ 2 * (q * t) := by rw [hkn, ht]; ring
      have hn_eq : n = q * t := mul_left_cancel₀ (pow_ne_zero 2 hq.ne_zero) this
      exact ⟨t, hn_eq⟩
    · have : q ^ 4 = q ^ 2 * (q * q) := by ring
      rw [this, ← hkn]
      exact Nat.mul_le_mul_left (q ^ 2) hq_le
  let S : Finset ℕ := k.primeFactors.filter (fun p => p ^ 2 ∣ k)
  let f : ℕ := ∏ p ∈ S, p
  have hf_pos : 0 < f := Finset.prod_pos fun p hp =>
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.pos
  have hf2_dvd : f ^ 2 ∣ k := by
    have hpow : f ^ 2 = ∏ p ∈ S, p ^ 2 := by
      dsimp [f]
      rw [Finset.prod_pow]
    rw [hpow]
    have hsub : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ^ 2 ∣ k) → (∏ p ∈ T, p ^ 2) ∣ k := by
      intro T
      refine Finset.induction_on T (fun _ => by simp) ?_
      intro a s has ih hT
      rw [Finset.prod_insert has]
      have ha := hT a (Finset.mem_insert_self a s)
      have hs : (∏ p ∈ s, p ^ 2) ∣ k := ih fun p hp => hT p (Finset.mem_insert_of_mem hp)
      have hcop_as : Nat.Coprime (a ^ 2) (∏ p ∈ s, p ^ 2) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hp' := (hT p (Finset.mem_insert_of_mem hp)).1
        have hne : a ≠ p := fun h => has (h ▸ hp)
        exact ((Nat.coprime_primes ha.1 hp').mpr hne).pow 2 2
      exact hcop_as.mul_dvd_of_dvd_of_dvd ha.2 hs
    exact hsub S fun p hp => ⟨(Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1,
      (Finset.mem_filter.mp hp).2⟩
  let m : ℕ := k / f ^ 2
  have hkm : f ^ 2 * m = k := Nat.mul_div_cancel' hf2_dvd
  have hp_dvd_f_iff : ∀ p : ℕ, p.Prime → (p ∣ f ↔ p ∈ S) := by
    intro p hp
    constructor
    · intro hpf
      obtain ⟨q, hqS, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hpf
      have hq := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hqS).1).1
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
      exact heq ▸ hqS
    · intro hpS
      exact Finset.dvd_prod_of_mem _ hpS
  have hsq_f : Squarefree f := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hp2
    have hpf : p ∣ f := dvd_trans (dvd_mul_left p p) hp2
    have hpS : p ∈ S := (hp_dvd_f_iff p hp).mp hpf
    have hfac : f = p * ∏ q ∈ S.erase p, q := (Finset.mul_prod_erase S id hpS).symm
    have hp_rest : p ∣ ∏ q ∈ S.erase p, q := by
      have : p * p ∣ p * ∏ q ∈ S.erase p, q := by rwa [← hfac]
      exact (mul_dvd_mul_iff_left hp.ne_zero).mp this
    obtain ⟨q, hq_er, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hp_rest
    have hqS := Finset.mem_of_mem_erase hq_er
    have hq := (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hqS).1).1
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
    exact (Finset.ne_of_mem_erase hq_er) heq.symm
  have hf_odd : Odd f := by
    rw [Nat.odd_iff]
    by_contra hne
    have h2f : 2 ∣ f := by omega
    have h2S : 2 ∈ S := (hp_dvd_f_iff 2 Nat.prime_two).mp h2f
    have h22 : 2 ^ 2 ∣ k := (Finset.mem_filter.mp h2S).2
    exact (hsq_dvd 2 Nat.prime_two h22).1 rfl
  have hcop : Nat.Coprime f m := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpf : p ∣ f := hpg.trans (Nat.gcd_dvd_left f m)
    have hpm : p ∣ m := hpg.trans (Nat.gcd_dvd_right f m)
    have hpS : p ∈ S := (hp_dvd_f_iff p hp).mp hpf
    have hp2 : p ^ 2 ∣ k := (Finset.mem_filter.mp hpS).2
    have hp3 : p ^ 3 ∣ k := by
      rw [← hkm]
      have h1 : p ^ 2 ∣ f ^ 2 := pow_dvd_pow_of_dvd hpf 2
      have : p ^ 2 * p ∣ f ^ 2 * m := mul_dvd_mul h1 hpm
      simpa [pow_succ] using this
    exact (hsq_dvd p hp hp2).2.1 hp3
  have hsq_m : Squarefree m := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hp2m
    have hp2k : p ^ 2 ∣ k := by
      rw [← hkm]
      exact dvd_trans (by simpa [sq] using hp2m) (dvd_mul_left m (f ^ 2))
    have hpS : p ∈ S := Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2k,
        hk_spec.2.1.ne'⟩, hp2k⟩
    have hpf : p ∣ f := (hp_dvd_f_iff p hp).mpr hpS
    have hpm : p ∣ m := dvd_trans (dvd_mul_left p p) hp2m
    have h1 : p ∣ Nat.gcd f m := Nat.dvd_gcd hpf hpm
    rw [hcop.gcd_eq_one] at h1
    exact hp.not_dvd_one h1
  by_cases hf1 : f = 1
  · have hmk : m = k := by rw [← hkm, hf1]; ring
    rw [← hmk] at hk_gt hk_spec
    by_cases h8 : m % 8 = 7
    · exact hH2 m hk_gt hsq_m h8 hk_spec.2
    · exact hH1 m hk_gt hsq_m h8 hk_spec.2
  · have hf_gt1 : 1 < f := by omega
    have hmin : ∀ p : ℕ, p.Prime → p ∣ f → p ^ 4 ≤ f ^ 2 * m := by
      intro p hp hpf
      rw [hkm]
      have hpS : p ∈ S := (hp_dvd_f_iff p hp).mp hpf
      exact (hsq_dvd p hp (Finset.mem_filter.mp hpS).2).2.2.1
    have hsplit : ∀ p : ℕ, p.Prime → p ∣ f → ∃ t : ZMod p, t ≠ 0 ∧ t ^ 2 + (m : ZMod p) = 0 := by
      intro p hp hpf
      have : Fact p.Prime := ⟨hp⟩
      have hpS : p ∈ S := (hp_dvd_f_iff p hp).mp hpf
      have hsq_quot := (hsq_dvd p hp (Finset.mem_filter.mp hpS).2).2.2.2
      obtain ⟨g, hfg⟩ := hpf
      have hpg : ¬ p ∣ g := by
        intro h
        apply Nat.squarefree_iff_prime_squarefree.mp hsq_f p hp
        rw [hfg]
        obtain ⟨u, rfl⟩ := h
        exact ⟨u, by ring⟩
      have hpm : ¬ p ∣ m := by
        intro h
        have h1 : p ∣ Nat.gcd f m := Nat.dvd_gcd (⟨g, hfg⟩) h
        rw [hcop.gcd_eq_one] at h1
        exact hp.not_dvd_one h1
      have hquot : k / p ^ 2 = g ^ 2 * m := by
        have hk_eq : k = p ^ 2 * (g ^ 2 * m) := by rw [← hkm, hfg]; ring
        rw [hk_eq, Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
      rw [hquot] at hsq_quot
      obtain ⟨r, hr⟩ := hsq_quot
      have hg0 : (g : ZMod p) ≠ 0 := by
        intro hz
        exact hpg ((ZMod.natCast_eq_zero_iff g p).mp hz)
      have hm0 : (m : ZMod p) ≠ 0 := by
        intro hz
        exact hpm ((ZMod.natCast_eq_zero_iff m p).mp hz)
      let t : ZMod p := r * (g : ZMod p)⁻¹
      have hsqt : t ^ 2 + (m : ZMod p) = 0 := by
        have hr' : -((g : ZMod p) ^ 2 * (m : ZMod p)) = r * r := by
          simpa [Int.cast_natCast] using hr
        have hmul : (t ^ 2 + (m : ZMod p)) * (g : ZMod p) ^ 2 = 0 := by
          dsimp [t]
          have hginv : (g : ZMod p)⁻¹ * (g : ZMod p) = 1 := inv_mul_cancel₀ hg0
          calc ((r * (g : ZMod p)⁻¹) ^ 2 + (m : ZMod p)) * (g : ZMod p) ^ 2
              = r * r * ((g : ZMod p)⁻¹ * (g : ZMod p)) ^ 2 + (g : ZMod p) ^ 2 * (m : ZMod p) := by ring
            _ = r * r + (g : ZMod p) ^ 2 * (m : ZMod p) := by rw [hginv]; ring
            _ = -((g : ZMod p) ^ 2 * (m : ZMod p)) + (g : ZMod p) ^ 2 * (m : ZMod p) := by rw [← hr']
            _ = 0 := by ring
        exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero 2 hg0)
      have ht0 : t ≠ 0 := by
        intro hz
        rw [hz] at hsqt
        simp at hsqt
        exact hm0 hsqt
      exact ⟨t, ht0, hsqt⟩
    exact hH3 m f (by rw [hkm]; exact hk_gt) hsq_m hsq_f hf_gt1 hf_odd hcop hmin hsplit
      (by rw [hkm]; exact hk_spec.2)

end OMA.R_oeis_a309129_R3_H2_R1
