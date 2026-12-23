import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3
  (forced successor)

private theorem cancel_left_dvd {a b c : ℕ} (ha : 0 < a)
    (h : a * b ∣ a * c) : b ∣ c := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, Nat.eq_of_mul_eq_mul_left ha (by simpa only [Nat.mul_assoc] using hk)⟩

private theorem absent_prime_not_dvd {p : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hS : ∀ q ∈ S, q.Prime) (h : p ∉ S) :
    ¬ p ∣ ∏ q ∈ S, q := by
  intro hd
  obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
  apply h
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hS q hq)).mp hdq]

private theorem no_square {e N p : ℕ} {C : Finset ℕ}
    (hC : ∀ q ∈ C, q.Prime)
    (bal : N * 256 * (∏ q ∈ C, (q+1)) = 2^(e+1) * 243 * (∏ q ∈ C, q))
    (hp : p.Prime) (hbig : 3 < p) :
    ¬ p^2 ∣ N * 256 * (∏ q ∈ C, (q+1)) := by
  intro hd
  have hm := forced bal hC hp (by omega) (by omega)
    ((dvd_pow_self p (by decide : (2 : ℕ) ≠ 0)).trans hd)
  have hfac := Finset.mul_prod_erase C (fun q : ℕ => q) hm
  rw [bal, pow_two, ← hfac] at hd
  have hd' : p * p ∣ p * (2^(e+1) * 243 * (∏ q ∈ C.erase p, q)) := by
    convert hd using 1 <;> ac_rfl
  rcases hp.dvd_mul.mp (cancel_left_dvd hp.pos hd') with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow h)
      omega
    · rw [show (243 : ℕ) = 3^5 by decide] at h
      have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
        (hp.dvd_of_dvd_pow h)
      omega
  · exact absent_prime_not_dvd hp (fun q hq => hC q (Finset.mem_of_mem_erase hq))
      (by simp) h

private theorem two_successors {C : Finset ℕ} {d a b : ℕ}
    (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b)
    (hda : d ∣ a+1) (hdb : d ∣ b+1) :
    d * d ∣ ∏ q ∈ C, (q+1) := by
  have hbe : b ∈ C.erase a := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
  rw [← Finset.mul_prod_erase C (fun q => q+1) ha]
  exact mul_dvd_mul hda (hdb.trans (Finset.dvd_prod_of_mem (fun q => q+1) hbe))

private theorem seed_successor_conflict {e N p a : ℕ} {C : Finset ℕ}
    (hC : ∀ q ∈ C, q.Prime)
    (bal : N * 256 * (∏ q ∈ C, (q+1)) = 2^(e+1) * 243 * (∏ q ∈ C, q))
    (hp : p.Prime) (hbig : 3 < p) (ha : a ∈ C)
    (hN : p ∣ N) (hd : p ∣ a+1) : False := by
  apply no_square hC bal hp hbig
  rw [pow_two]
  exact mul_dvd_mul (hN.trans (dvd_mul_right N 256))
    (hd.trans (Finset.dvd_prod_of_mem (fun q => q+1) ha))

private theorem successor_conflict {e N p a b : ℕ} {C : Finset ℕ}
    (hC : ∀ q ∈ C, q.Prime)
    (bal : N * 256 * (∏ q ∈ C, (q+1)) = 2^(e+1) * 243 * (∏ q ∈ C, q))
    (hp : p.Prime) (hbig : 3 < p) (ha : a ∈ C) (hb : b ∈ C)
    (hne : a ≠ b) (hda : p ∣ a+1) (hdb : p ∣ b+1) : False := by
  apply no_square hC bal hp hbig
  rw [pow_two]
  exact (two_successors ha hb hne hda hdb).trans (dvd_mul_left ..)

private theorem no_three_sixth {e N : ℕ} {C : Finset ℕ}
    (hC : ∀ q ∈ C, q.Prime ∧ 3 < q)
    (bal : N * 256 * (∏ q ∈ C, (q+1)) = 2^(e+1) * 243 * (∏ q ∈ C, q)) :
    ¬ (3 : ℕ)^6 ∣ N * 256 * (∏ q ∈ C, (q+1)) := by
  intro hd
  rw [bal] at hd
  have hd' : 243 * 3 ∣ 243 * (2^(e+1) * (∏ q ∈ C, q)) := by
    rw [show (243 : ℕ) * 3 = 3^6 by decide]
    convert hd using 1 <;> ac_rfl
  rcases Nat.prime_three.dvd_mul.mp (cancel_left_dvd (by decide : 0 < 243) hd') with h | h
  · exact (by decide : ¬ (3 : ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  · exact absent_prime_not_dvd Nat.prime_three (fun q hq => (hC q hq).1)
      (by intro hm; have := (hC 3 hm).2; omega) h

private theorem successor_prod_dvd {S C : Finset ℕ} (hS : S ⊆ C) :
    (∏ q ∈ S, (q+1)) ∣ ∏ q ∈ C, (q+1) := by
  classical
  first
  | exact Finset.prod_dvd_prod_of_subset hS _
  | exact Finset.prod_dvd_prod_of_subset hS
  | refine ⟨∏ q ∈ C \ S, (q+1), ?_⟩
    rw [mul_comm]
    exact (Finset.prod_sdiff hS).symm

private theorem three_pow_card_dvd (D : Finset ℕ) :
    (∀ q ∈ D, 3 ∣ q+1) → (3 : ℕ)^D.card ∣ ∏ q ∈ D, (q+1) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert q D hq ih =>
    intro h
    have hc : (insert q D).card = D.card + 1 := by simp [hq]
    rw [hc, pow_succ', Finset.prod_insert hq]
    exact mul_dvd_mul (h q (by simp))
      (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))

private theorem prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p % 3 = 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases hpmod : p % 3 = 2
    · exact ⟨p, hp, hd, hpmod⟩
    · obtain ⟨m, hm⟩ := hd
      have hn' : (p * m) % 3 = 2 := by rwa [← hm]
      rw [Nat.mul_mod] at hn'
      have hm' : m % 3 = 2 := by
        rcases (show p % 3 = 0 ∨ p % 3 = 1 by omega) with hz | ho
        · simp [hz] at hn'
        · simpa only [ho, one_mul, Nat.mod_mod] using hn'
      have hle : 2 * m ≤ p * m := Nat.mul_le_mul_right m hp.two_le
      obtain ⟨q, hq, hqd, hqmod⟩ := ih m (by omega) hm'
      refine ⟨q, hq, ?_, hqmod⟩
      rw [hm]
      exact hqd.trans (dvd_mul_left ..)

private theorem successor_two_mod_three {p : ℕ}
    (hp : p.Prime) (hbig : 3 < p) (h8 : p % 8 = 3) (h3 : ¬ 3 ∣ p+1) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ p+1 ∧ 3 ∣ q+1 := by
  let m := (p+1)/4
  have heq : p+1 = 4*m := by dsimp [m]; omega
  have hmOdd : m % 2 = 1 := by dsimp [m]; omega
  have hn0 : p % 3 ≠ 0 := by
    intro hz
    have h := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero hz)
    omega
  have hn1 : (p+1) % 3 ≠ 0 := fun hz => h3 (Nat.dvd_of_mod_eq_zero hz)
  have hadd : (p+1) % 3 = (p % 3 + 1) % 3 := Nat.add_mod p 1 3
  have hp1 : p % 3 = 1 := by
    rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h | h | h
    · exact (hn0 h).elim
    · exact h
    · exact (hn1 (hadd.trans (by rw [h] <;> decide))).elim
  have hm3 : m % 3 = 2 := by
    have h : (p+1) % 3 = 2 := by rw [hadd, hp1] <;> decide
    rw [heq, Nat.mul_mod 4 m 3] at h
    simpa only [show (4 : ℕ) % 3 = 1 by decide, one_mul, Nat.mod_mod] using h
  obtain ⟨q, hq, hqd, hq3⟩ := prime_two_mod_three hm3
  have hq2 : q ≠ 2 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hqd
    omega
  have hqbig : 3 < q := by have := hq.two_le; omega
  refine ⟨q, hq, hqbig, ?_, Nat.dvd_of_mod_eq_zero (by omega)⟩
  rw [heq]
  exact hqd.trans (dvd_mul_left ..)

def H1 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, 33 ≤ t → Odd t →
    (2^(2^t)+1).Prime →
    (∀ k ∈ ([73,106,166,194,226,236,239,283,298,303,333,377,428,431,556,719,911,1121,1486] :
      List ℕ), ¬ k ∣ t) →
    (∀ k ∈ ([9,21,33,35,77,121] : List ℕ), ¬ k ∣ t) →
    let N := 2^(2^t-1)+1
    let R := N.primeFactors.filter (fun p => 3 < p)
    let S := R ∪ R.biUnion (fun p => (p+1).primeFactors.filter (fun q => 3 < q))
    23 ∉ S → 137 ∉ S → 547 ∉ S →
    (∀ p : ℕ, p.Prime → 3 < p → ¬ p^2 ∣ N * (∏ q ∈ S, (q+1))) →
    (¬ (3 : ℕ)^5 ∣ ∏ q ∈ S, (q+1)) →
    (R.filter (fun p => p % 8 = 3 ∨ 3 ∣ p+1)).card ≤
      min 4 (S.filter (fun q => 3 ∣ q+1)).card →
    t ≤ T

def H2 : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, 33 ≤ t → 2 ∣ t →
    (2^(2^t)+1).Prime →
    (∀ k ∈ ([73,106,166,194,226,236,239,283,298,303,333,377,428,431,556,719,911,1121,1486] :
      List ℕ), ¬ k ∣ t) →
    (∀ k ∈ ([6,8,10,22,28,46,52] : List ℕ), ¬ k ∣ t) →
    let N := 2^(2^t-1)+1
    let R := N.primeFactors.filter (fun p => 3 < p)
    let S := R ∪ R.biUnion (fun p => (p+1).primeFactors.filter (fun q => 3 < q))
    23 ∉ S → 137 ∉ S → 547 ∉ S →
    (∀ p : ℕ, p.Prime → 3 < p → ¬ p^2 ∣ N * (∏ q ∈ S, (q+1))) →
    (¬ (3 : ℕ)^4 ∣ ∏ q ∈ S, (q+1)) →
    (R.filter (fun p => p % 8 = 3 ∨ 3 ∣ p+1)).card ≤
      min 3 (S.filter (fun q => 3 ∣ q+1)).card →
    t ≤ T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3.H1 := by
  classical
  intro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro t ht prime allowed e N supportStep C h23 h137 h547 bal
  let R := N.primeFactors.filter (fun p => 3 < p)
  let S := R ∪ R.biUnion (fun p => (p+1).primeFactors.filter (fun q => 3 < q))
  let U := R.filter (fun p => p % 8 = 3 ∨ 3 ∣ p+1)
  let D := S.filter (fun q => 3 ∣ q+1)
  have rootFacts {p : ℕ} (hp : p ∈ R) : p.Prime ∧ p ∣ N ∧ 3 < p := by
    obtain ⟨hm, hb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hm
    exact ⟨hpp, hd, hb⟩
  have good (n : ℕ) : ∀ p ∈ supportStep^[n] R, p.Prime ∧ 3 < p := by
    induction n with
    | zero =>
      intro p hp
      change p ∈ R at hp
      exact ⟨(rootFacts hp).1, (rootFacts hp).2.2⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro p hp
      change p ∈ supportStep^[n] R ∪ (supportStep^[n] R).biUnion
        (fun a => (a+1).primeFactors.filter (fun b => 3 < b ∧ b < a)) at hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact ih p hp
      · obtain ⟨a, _, hm⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨hpf, hb, _⟩ := Finset.mem_filter.mp hm
        exact ⟨(Nat.mem_primeFactors.mp hpf).1, hb⟩
  have hC : ∀ q ∈ C, q.Prime ∧ 3 < q := good e
  have primeC : ∀ q ∈ C, q.Prime := fun q hq => (hC q hq).1
  have inC {p : ℕ} (hp : p.Prime) (hb : 3 < p) (hd : p ∣ N) : p ∈ C :=
    forced bal primeC hp (by omega) (by omega)
      ((hd.trans (dvd_mul_right N 256)).trans (dvd_mul_right ..))
  have rootC {p : ℕ} (hp : p ∈ R) : p ∈ C := by
    obtain ⟨hpp, hd, hb⟩ := rootFacts hp
    exact inC hpp hb hd
  have next {p q : ℕ} (hp : p ∈ C) (hq : q.Prime) (hb : 3 < q)
      (hd : q ∣ p+1) : q ∈ C :=
    successor bal primeC hp hq (by omega) (by omega) hd
  have hS : S ⊆ C := by
    intro p hp
    change p ∈ R ∪ R.biUnion (fun q => (q+1).primeFactors.filter (fun r => 3 < r)) at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact rootC hp
    · obtain ⟨q, hq, hm⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hpf, hb⟩ := Finset.mem_filter.mp hm
      obtain ⟨hpp, hd, _⟩ := Nat.mem_primeFactors.mp hpf
      exact next (rootC hq) hpp hb hd
  have localDvd : N * (∏ q ∈ S, (q+1)) ∣ N * 256 * (∏ q ∈ C, (q+1)) :=
    mul_dvd_mul (dvd_mul_right N 256) (successor_prod_dvd hS)
  have localSquare (p : ℕ) (hp : p.Prime) (hb : 3 < p) :
      ¬ p^2 ∣ N * (∏ q ∈ S, (q+1)) :=
    fun hd => no_square primeC bal hp hb (hd.trans localDvd)
  have localBudget {a b : ℕ} (ha : (3 : ℕ)^a ∣ N) (hab : a+b = 6) :
      ¬ (3 : ℕ)^b ∣ ∏ q ∈ S, (q+1) := by
    intro hb
    have hd := mul_dvd_mul ha hb
    rw [← pow_add, hab] at hd
    exact no_three_sixth hC bal (hd.trans localDvd)
  have hS23 : 23 ∉ S := fun h => h23 (hS h)
  have hS137 : 137 ∉ S := fun h => h137 (hS h)
  have hS547 : 547 ∉ S := fun h => h547 (hS h)
  have chooseCharge (p : ℕ) : ∃ q : ℕ, p ∈ U → q ∈ D ∧ (q = p ∨ q ∣ p+1) := by
    by_cases hp : p ∈ U
    · obtain ⟨hr, hcase⟩ := Finset.mem_filter.mp hp
      by_cases h3 : 3 ∣ p+1
      · exact ⟨p, fun _ =>
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hr, h3⟩, Or.inl rfl⟩⟩
      · obtain ⟨hpp, _, hb⟩ := rootFacts hr
        obtain ⟨q, hq, hqb, hqd, hq3⟩ :=
          successor_two_mod_three hpp hb (hcase.resolve_right h3) h3
        have hqS : q ∈ S := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨p, hr, Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hq, hqd, Nat.succ_ne_zero p⟩, hqb⟩⟩)
        exact ⟨q, fun _ => ⟨Finset.mem_filter.mpr ⟨hqS, hq3⟩, Or.inr hqd⟩⟩
    · exact ⟨0, fun hm => (hp hm).elim⟩
  choose f hf using chooseCharge
  have hCharge : U.card ≤ D.card := by
    refine Finset.card_le_card_of_injOn f (fun p hp => (hf p hp).1) ?_
    intro a ha b hb hab
    have har : a ∈ R := (Finset.mem_filter.mp ha).1
    have hbr : b ∈ R := (Finset.mem_filter.mp hb).1
    have hsa := (hf a ha).2
    have hsb := (hf b hb).2
    have hq := hC (f a) (hS (Finset.mem_filter.mp (hf a ha).1).1)
    rw [← hab] at hsb
    rcases hsa with ha' | ha' <;> rcases hsb with hb' | hb'
    · exact ha'.symm.trans hb'
    · have hd : f a ∣ N := by rw [ha']; exact (rootFacts har).2.1
      exact (seed_successor_conflict primeC bal hq.1 hq.2 (rootC hbr) hd hb').elim
    · have hd : f a ∣ N := by rw [hb']; exact (rootFacts hbr).2.1
      exact (seed_successor_conflict primeC bal hq.1 hq.2 (rootC har) hd ha').elim
    · by_contra hne
      exact successor_conflict primeC bal hq.1 hq.2 (rootC har) (rootC hbr) hne ha' hb'
  have chargeBudget {b : ℕ} (hb : ¬ (3 : ℕ)^b ∣ ∏ q ∈ S, (q+1)) : U.card < b := by
    have hDS : D ⊆ S := fun _ h => (Finset.mem_filter.mp h).1
    have hd : (3 : ℕ)^D.card ∣ ∏ q ∈ S, (q+1) :=
      (three_pow_card_dvd D (fun _ h => (Finset.mem_filter.mp h).2)).trans
        (successor_prod_dvd hDS)
    suffices hlt : D.card < b from lt_of_le_of_lt hCharge hlt
    by_contra! hge
    apply hb
    refine Dvd.dvd.trans ?_ hd
    have heq : b + (D.card - b) = D.card := by omega
    exact ⟨3^(D.card - b), by rw [← pow_add, heq]⟩
  have heOdd : e % 2 = 1 := by
    have hpos : 0 < (2 : ℕ)^t := by positivity
    have htmod : (2 : ℕ)^t % 2 = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega : t ≠ 0))
    dsimp [e]
    omega
  have seed_dvd {d : ℕ} (h : d ∣ e) : 2^d+1 ∣ N := by
    obtain ⟨j, hj⟩ := h
    have hm := congrArg (fun k : ℕ => k % 2) hj
    change e % 2 = (d*j) % 2 at hm
    rw [heOdd, Nat.mul_mod] at hm
    have hjmod : j % 2 = 1 := by
      by_contra hn
      have hz : j % 2 = 0 := by omega
      simp [hz] at hm
    have hd := (Nat.odd_iff.mpr hjmod).nat_add_dvd_pow_add_pow (2^d) 1
    rw [one_pow, ← pow_mul, ← hj] at hd
    exact hd
  have rootDvd {k d p : ℕ} (hk : k ∣ t) (hd : d ∣ 2^k-1)
      (hz : (2 : ZMod p)^d + 1 = 0) : p ∣ N := by
    have hperiod : (2^k-1 : ℕ) ∣ e := Nat.pow_sub_one_dvd_pow_sub_one _ hk
    have hdiv : p ∣ (2^d+1 : ℕ) := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using hz
    exact hdiv.trans (seed_dvd (hd.trans hperiod))
  have root {k d p : ℕ} (hk : k ∣ t) (hd : d ∣ 2^k-1)
      (hz : (2 : ZMod p)^d + 1 = 0) (hp : p.Prime) (hb : 3 < p) : p ∈ C :=
    inC hp hb (rootDvd hk hd hz)
  by_cases hOdd : Odd t
  · have avoid : ∀ k ∈ ([9,21,33,35,77,121] : List ℕ), ¬ k ∣ t := by
      intro k hk hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
      · have h43 := root (d := 7) (p := 43) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        have h1753 := root (d := 73) (p := 1753) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        have h877 := next (q := 877) h1753 (by norm_num) (by decide) (by decide)
        have h439 := next (q := 439) h877 (by norm_num) (by decide) (by decide)
        exact successor_conflict primeC bal (p := 11) (by norm_num) (by decide)
          h43 h439 (by decide) (by decide) (by decide)
      · have h21569 := root (d := 337) (p := 21569) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        have h719 := next (q := 719) h21569 (by norm_num) (by decide) (by decide)
        exact successor_conflict primeC bal (p := 5) (by norm_num) (by decide)
          h21569 h719 (by decide) (by decide) (by decide)
      · have h179 := root (d := 89) (p := 179) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        have h59809 := root (d := 623) (p := 59809) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        exact successor_conflict primeC bal (p := 5) (by norm_num) (by decide)
          h179 h59809 (by decide) (by decide) (by decide)
      · have h17609 := root (d := 2201) (p := 17609) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        have h105649 := root (d := 2201) (p := 105649) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        exact successor_conflict primeC bal (p := 5) (by norm_num) (by decide)
          h17609 h105649 (by decide) (by decide) (by decide)
      · have h179 := root (d := 89) (p := 179) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        have h67819 := root (d := 11303) (p := 67819) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        exact successor_conflict primeC bal (p := 5) (by norm_num) (by decide)
          h179 h67819 (by decide) (by decide) (by decide)
      · have h179 := root (d := 89) (p := 179) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        have h11633 := root (d := 727) (p := 11633) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        have h277 := next (q := 277) h11633 (by norm_num) (by decide) (by decide)
        have h139 := next (q := 139) h277 (by norm_num) (by decide) (by decide)
        exact successor_conflict primeC bal (p := 5) (by norm_num) (by decide)
          h179 h139 (by decide) (by decide) (by decide)
    have h3 : (3 : ℕ)^1 ∣ N := by
      change (2^1+1 : ℕ) ∣ N
      exact seed_dvd (one_dvd e)
    have hb := localBudget h3 (by decide : 1+5 = 6)
    have hu : U.card < 5 := chargeBudget hb
    have hu' : U.card ≤ min 4 D.card := le_min (by omega) hCharge
    exact (hA t ht hOdd prime allowed avoid hS23 hS137 hS547 localSquare hb hu').trans
      (Nat.le_max_left A B)
  · have hEven : 2 ∣ t := (Nat.not_odd_iff_even.mp hOdd).two_dvd
    have h3e : 3 ∣ e := by
      change (2^2-1 : ℕ) ∣ 2^t-1
      exact Nat.pow_sub_one_dvd_pow_sub_one _ hEven
    have h9 : (3 : ℕ)^2 ∣ N := by
      change (2^3+1 : ℕ) ∣ N
      exact seed_dvd h3e
    have excess {a b : ℕ} (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b)
        (hda : 9 ∣ a+1) (hdb : 9 ∣ b+1) : False := by
      have hfour : (3 : ℕ)^4 ∣ ∏ q ∈ C, (q+1) :=
        two_successors (d := 9) ha hb hne hda hdb
      have hd := mul_dvd_mul (h9.trans (dvd_mul_right N 256)) hfour
      rw [← pow_add] at hd
      exact no_three_sixth hC bal hd
    have avoid : ∀ k ∈ ([6,8,10,22,28,46,52] : List ℕ), ¬ k ∣ t := by
      intro k hk hit
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have h19 := root (d := 9) (p := 19) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        have h5419 := root (d := 21) (p := 5419) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        exact successor_conflict primeC bal (p := 5) (by norm_num) (by decide)
          h19 h5419 (by decide) (by decide) (by decide)
      · have h11 := rootDvd (d := 5) (p := 11) hit (by decide) (by reduce_mod_char)
        have h43691 := root (d := 17) (p := 43691) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        exact seed_successor_conflict primeC bal (by norm_num) (by decide)
          h43691 h11 (by decide)
      · have h67 := root (d := 33) (p := 67) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        have h683 := root (d := 11) (p := 683) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        have h17 := next (q := 17) h67 (by norm_num) (by decide) (by decide)
        exact excess h683 h17 (by decide) (by decide) (by decide)
      · have h139 := root (d := 69) (p := 139) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        have h179 := root (d := 89) (p := 179) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        exact successor_conflict primeC bal (p := 5) (by norm_num) (by decide)
          h139 h179 (by decide) (by decide) (by decide)
      · have h11 := rootDvd (d := 5) (p := 11) hit (by decide) (by reduce_mod_char)
        have h1033 := root (d := 129) (p := 1033) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        exact seed_successor_conflict primeC bal (by norm_num) (by decide)
          h1033 h11 (by decide)
      · have h283 := root (d := 47) (p := 283) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        have h1681003 := root (d := 141) (p := 1681003) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        have h71 := next (q := 71) h283 (by norm_num) (by decide) (by decide)
        have h32327 := next (q := 32327) h1681003 (by norm_num) (by decide) (by decide)
        exact excess h71 h32327 (by decide) (by decide) (by decide)
      · have h11 := rootDvd (d := 5) (p := 11) hit (by decide) (by reduce_mod_char)
        have h1571 := root (d := 785) (p := 1571) hit (by decide)
          (by reduce_mod_char) (by norm_num) (by decide)
        have h131 := next (q := 131) h1571 (by norm_num) (by decide) (by decide)
        exact seed_successor_conflict primeC bal (by norm_num) (by decide)
          h131 h11 (by decide)
    have hb := localBudget h9 (by decide : 2+4 = 6)
    have hu : U.card < 4 := chargeBudget hb
    have hu' : U.card ≤ min 3 D.card := le_min (by omega) hCharge
    exact (hB t ht hEven prime allowed avoid hS23 hS137 hS547 localSquare hb hu').trans
      (Nat.le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R3_H1_R2
