import OMAStatements.S_oeis_a091529
import Mathlib

namespace OMA.S_oeis_a091529

open Filter Topology

private lemma prod_Icc_one_eq_factorial (k : ℕ) :
    ∏ i ∈ Finset.Icc 1 k, i = k.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), ih, Nat.factorial_succ]

private lemma dvd_factorial_div {k j d : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hd1 : 1 ≤ d) (hd2 : 2 * d ≤ k) : d ∣ k.factorial / j := by
  have hjmem : j ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hj1, hjk⟩
  have hprod : j * ∏ i ∈ (Finset.Icc 1 k).erase j, i = k.factorial := by
    have h := Finset.mul_prod_erase (Finset.Icc 1 k) (fun i => i) hjmem
    rwa [prod_Icc_one_eq_factorial] at h
  have hdiv : k.factorial / j = ∏ i ∈ (Finset.Icc 1 k).erase j, i := by
    rw [← hprod, Nat.mul_div_cancel_left _ (by omega)]
  rw [hdiv]
  by_cases hjd : j = d
  · have h2d_mem : 2 * d ∈ (Finset.Icc 1 k).erase j := by
      rw [Finset.mem_erase, Finset.mem_Icc]
      omega
    exact dvd_trans (dvd_mul_left d 2) (Finset.dvd_prod_of_mem _ h2d_mem)
  · have hd_mem : d ∈ (Finset.Icc 1 k).erase j := by
      rw [Finset.mem_erase, Finset.mem_Icc]
      omega
    exact Finset.dvd_prod_of_mem _ hd_mem

private lemma dvd_summand_of_three_mul_le {n d k j : ℕ} (hd1 : 1 ≤ d) (h3d : 3 * d ≤ n + 1)
    (hk : k ∈ Finset.Icc 1 n) (hj : j ∈ Finset.Icc 1 k) :
    d ∣ (k.factorial / j) * (n - k).factorial := by
  rw [Finset.mem_Icc] at hk hj
  by_cases h2d : 2 * d ≤ k
  · exact dvd_mul_of_dvd_left (dvd_factorial_div hj.1 hj.2 hd1 h2d) _
  · have hdnk : d ≤ n - k := by omega
    exact dvd_mul_of_dvd_right (Nat.dvd_factorial hd1 hdnk) _

private lemma nat_prod_dvd_of_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (N : ℕ) (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ N) : (∏ i ∈ s, f i) ∣ N := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    have ha_dvd : f a ∣ N := hdvd a (Finset.mem_insert_self a t)
    have ht_dvd : (∏ i ∈ t, f i) ∣ N :=
      ih (fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j
          (Finset.mem_insert_of_mem hj) hij)
        (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
    have ha_cop : Nat.Coprime (f a) (∏ i ∈ t, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi) (fun h => hat (h ▸ hi))
    exact ha_cop.mul_dvd_of_dvd_of_dvd ha_dvd ht_dvd

private lemma residue_eq_zero_of_all_ppow_le {n : ℕ} (hn : 1 ≤ n)
    (hall : ∀ p ∈ (n + 1).primeFactors, 3 * p ^ ((n + 1).factorization p) ≤ n + 1) :
    residue n = 0 := by
  unfold residue
  apply Nat.mod_eq_zero_of_dvd
  have hprod_eq : ∏ p ∈ (n + 1).primeFactors, p ^ ((n + 1).factorization p) = n + 1 :=
    Nat.prod_factorization_pow_eq_self (by omega)
  rw [← hprod_eq]
  refine nat_prod_dvd_of_coprime (n + 1).primeFactors (fun p => p ^ ((n + 1).factorization p)) _ ?_ ?_
  · intro p hp q hq hpq
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    exact ((Nat.coprime_primes hpp hqp).mpr hpq).pow _ _
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hd1 : 1 ≤ p ^ ((n + 1).factorization p) := Nat.one_le_pow _ _ hpp.pos
    refine Finset.dvd_sum fun k hk => Finset.dvd_sum fun j hj => ?_
    exact dvd_summand_of_three_mul_le hd1 (hall p hp) hk hj

private lemma exists_ppow_of_residue_ne_zero {n : ℕ} (hn : 1 ≤ n) (hres : residue n ≠ 0) :
    ∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ (n + 1 = p ^ e ∨ n + 1 = 2 * p ^ e) := by
  by_contra hall
  push Not at hall
  apply hres
  apply residue_eq_zero_of_all_ppow_le hn
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  set e := (n + 1).factorization p
  have he1 : 1 ≤ e := by
    have he0 : e ≠ 0 := Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
    omega
  have hdvd : p ^ e ∣ n + 1 := Nat.ordProj_dvd (n + 1) p
  rcases hdvd with ⟨c, hc⟩
  have hpe_pos : 0 < p ^ e := pow_pos hpp.pos e
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hc; omega
  have hc1 : c ≠ 1 := by
    intro h1
    rw [h1, mul_one] at hc
    exact (hall p e hpp he1).1 hc
  have hc2 : c ≠ 2 := by
    intro h2
    rw [h2, mul_comm] at hc
    exact (hall p e hpp he1).2 hc
  have hc3 : 3 ≤ c := by omega
  calc 3 * p ^ e ≤ c * p ^ e := Nat.mul_le_mul_right _ hc3
    _ = p ^ e * c := mul_comm _ _
    _ = n + 1 := hc.symm

private lemma harmonic_lower (m : ℕ) :
    1 + (m : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m), (1 : ℝ) / (k : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (m + 1)) =
        Finset.Icc 1 (2 ^ m) ∪ Finset.Icc (2 ^ m + 1) (2 ^ (m + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ m)) (Finset.Icc (2 ^ m + 1) (2 ^ (m + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1 hx2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : (1 / 2 : ℝ) ≤
        ∑ k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) := by
      have hle : ∑ _k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)),
            (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) ≤
          ∑ k ∈ Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1)), (1 : ℝ) / (k : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
        exact one_div_le_one_div_of_le hkpos (Nat.cast_le.mpr hk.2)
      have hcard : (Finset.Icc (2 ^ m + 1 : ℕ) (2 ^ (m + 1))).card = 2 ^ m := by
        rw [Nat.card_Icc]
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
        omega
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hle
      push_cast at hle
      have hval : (2 : ℝ) ^ m * (1 / (2 : ℝ) ^ (m + 1)) = 1 / 2 := by
        rw [pow_succ]
        have hpos : (2 : ℝ) ^ m ≠ 0 := by positivity
        field_simp
      linarith
    push_cast
    linarith

private lemma totient_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (Nat.totient (∏ p ∈ S, p) : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) =
      ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    have ha : a.Prime := hS a (Finset.mem_insert_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hne : a ≠ p := fun heq => has (heq ▸ hp)
      exact (Nat.coprime_primes ha (hs p hp)).mpr hne
    rw [Finset.prod_insert has, Finset.prod_insert has, Nat.totient_mul hcop, Nat.totient_prime ha]
    rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, ih hs]
    congr 1
    have hapos : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne_zero
    have ha1 : 1 ≤ a := ha.one_lt.le
    rw [Nat.cast_sub ha1, Nat.cast_one]
    field_simp

private lemma harmonic_le_euler_prod_aux (B : ℕ) (P : Finset ℕ)
    (hP : ∀ p, p ∈ P ↔ (1 ≤ p ∧ p ≤ B) ∧ p.Prime) :
    ∑ k ∈ Finset.Icc (1 : ℕ) B, (1 : ℝ) / (k : ℝ) ≤
      ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ := by
  classical
  have hgeom : ∀ p ∈ P, ∑ e ∈ Finset.range (B + 1), (1 / (p : ℝ)) ^ e ≤ (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    have hpp : p.Prime := ((hP p).mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr hpp.two_le
    have h1r : 0 < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hsum_mul : (∑ e ∈ Finset.range (B + 1), (1 / (p : ℝ)) ^ e) * (1 - 1 / (p : ℝ)) =
        1 - (1 / (p : ℝ)) ^ (B + 1) := by
      have h := geom_sum_mul (1 / (p : ℝ)) (B + 1)
      linarith
    have hnn : 0 ≤ (1 / (p : ℝ)) ^ (B + 1) := by positivity
    rw [← one_div, le_div_iff₀ h1r]
    linarith
  have hprod_le :
      ∏ p ∈ P, (∑ e ∈ Finset.range (B + 1), (1 / (p : ℝ)) ^ e) ≤
        ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ := by
    refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg fun _ _ => by positivity) hgeom
  refine le_trans ?_ hprod_le
  rw [← Finset.prod_coe_sort P, Finset.prod_univ_sum]
  let φ : ℕ → (P → ℕ) := fun k p => k.factorization p.val
  have hmem : ∀ k ∈ Finset.Icc 1 B,
      φ k ∈ Fintype.piFinset (fun _ : P => Finset.range (B + 1)) := by
    intro k hk
    rw [Fintype.mem_piFinset]
    intro p
    rw [Finset.mem_range]
    dsimp only [φ]
    have hpp : p.val.Prime := ((hP p.val).mp p.property).2
    rw [Finset.mem_Icc] at hk
    have hpow : p.val ^ (k.factorization p.val) ≤ k :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k p.val)
    have hlt : k.factorization p.val < p.val ^ (k.factorization p.val) :=
      Nat.lt_pow_self hpp.one_lt
    omega
  have hinj : Set.InjOn φ (Finset.Icc 1 B) := by
    intro k1 hk1 k2 hk2 heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hk1 hk2
    have hfac1 : ∏ p ∈ k1.primeFactors, p ^ (k1.factorization p) = k1 :=
      Nat.prod_factorization_pow_eq_self (by omega)
    have hfac2 : ∏ p ∈ k2.primeFactors, p ^ (k2.factorization p) = k2 :=
      Nat.prod_factorization_pow_eq_self (by omega)
    have hsub1 : k1.primeFactors ⊆ P := by
      intro p hp
      rw [hP]
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨⟨hpp.pos, le_trans hle hk1.2⟩, hpp⟩
    have hsub2 : k2.primeFactors ⊆ P := by
      intro p hp
      rw [hP]
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨⟨hpp.pos, le_trans hle hk2.2⟩, hpp⟩
    have hprod1 : ∏ p ∈ P, p ^ (k1.factorization p) = k1 := by
      rw [← Finset.prod_subset hsub1]
      · exact hfac1
      · intro p _ hnot
        have : k1.factorization p = 0 := by
          by_contra hne
          exact hnot (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne)
        rw [this, pow_zero]
    have hprod2 : ∏ p ∈ P, p ^ (k2.factorization p) = k2 := by
      rw [← Finset.prod_subset hsub2]
      · exact hfac2
      · intro p _ hnot
        have : k2.factorization p = 0 := by
          by_contra hne
          exact hnot (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne)
        rw [this, pow_zero]
    rw [← hprod1, ← hprod2]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpeq : k1.factorization p = k2.factorization p := congrFun heq ⟨p, hp⟩
    rw [hpeq]
  have hval : ∀ k ∈ Finset.Icc 1 B,
      ∏ p : P, (1 / (p.val : ℝ)) ^ (φ k p) = (1 : ℝ) / (k : ℝ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hsub : k.primeFactors ⊆ P := by
      intro p hp
      rw [hP]
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hle := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
      exact ⟨⟨hpp.pos, le_trans hle hk.2⟩, hpp⟩
    have hprod : ∏ p ∈ P, p ^ (k.factorization p) = k := by
      rw [← Finset.prod_subset hsub]
      · exact Nat.prod_factorization_pow_eq_self (by omega)
      · intro p _ hnot
        have : k.factorization p = 0 := by
          by_contra hne
          exact hnot (by simpa [Nat.support_factorization] using Finsupp.mem_support_iff.mpr hne)
        rw [this, pow_zero]
    have h1 : ∏ p : P, (1 / (p.val : ℝ)) ^ (φ k p) =
        ∏ p ∈ P, (((p ^ (k.factorization p) : ℕ) : ℝ)⁻¹) := by
      rw [Finset.prod_coe_sort P (fun p => (1 / (p : ℝ)) ^ (k.factorization p))]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [one_div, inv_pow, Nat.cast_pow]
    rw [h1, Finset.prod_inv_distrib, ← Nat.cast_prod, hprod, one_div]
  calc ∑ k ∈ Finset.Icc 1 B, (1 : ℝ) / (k : ℝ)
      = ∑ k ∈ Finset.Icc 1 B, ∏ p : P, (1 / (p.val : ℝ)) ^ (φ k p) :=
        Finset.sum_congr rfl fun k hk => (hval k hk).symm
    _ = ∑ f ∈ (Finset.Icc 1 B).image φ, ∏ p : P, (1 / (p.val : ℝ)) ^ (f p) :=
        (Finset.sum_image (f := fun f : P → ℕ => ∏ p : P, (1 / (p.val : ℝ)) ^ (f p))
          (fun x hx y hy hxy => hinj hx hy hxy)).symm
    _ ≤ ∑ f ∈ Fintype.piFinset (fun _ : P => Finset.range (B + 1)),
          ∏ p : P, (1 / (p.val : ℝ)) ^ (f p) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
          Finset.prod_nonneg fun _ _ => by positivity
        intro f hf
        rcases Finset.mem_image.mp hf with ⟨k, hk, rfl⟩
        exact hmem k hk

private lemma harmonic_le_euler_prod (B : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) B, (1 : ℝ) / (k : ℝ) ≤
      ∏ p ∈ (Finset.Icc 1 B).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ :=
  harmonic_le_euler_prod_aux B ((Finset.Icc 1 B).filter Nat.Prime) (fun p => by
    simp [Finset.mem_filter, Finset.mem_Icc])

private lemma coprime_card_le (X M : ℕ) (hM : 0 < M) :
    ((Finset.Icc 1 X).filter (fun m => Nat.Coprime m M)).card ≤ (X / M + 1) * Nat.totient M := by
  let S := (Finset.Icc 1 X).filter (fun m => Nat.Coprime m M)
  let T := (Finset.range (X / M + 1)) ×ˢ ((Finset.range M).filter (fun r => Nat.Coprime r M))
  have hinj : Set.InjOn (fun m => (m / M, m % M)) (S : Set ℕ) := by
    intro a _ b _ hab
    have hq : a / M = b / M := congrArg Prod.fst hab
    have hr : a % M = b % M := congrArg Prod.snd hab
    have ha := Nat.div_add_mod a M
    have hb := Nat.div_add_mod b M
    rw [hq, hr] at ha
    omega
  have hmap : S.image (fun m => (m / M, m % M)) ⊆ T := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨m, hm, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hm
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right hm.1.2), Nat.mod_lt m hM, ?_⟩
    have hcop : Nat.Coprime M m := hm.2.symm
    have hgcd : Nat.gcd (m % M) M = Nat.gcd M m := (Nat.gcd_rec M m).symm
    exact Nat.coprime_iff_gcd_eq_one.mpr (hgcd.trans hcop.gcd_eq_one)
  have hcard_le : S.card ≤ T.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hmap
  have hTcard : T.card = (X / M + 1) * Nat.totient M := by
    rw [Finset.card_product, Finset.card_range]
    congr 1
    rw [Nat.totient_eq_card_coprime]
    congr 1
    ext r
    simp [Nat.coprime_comm]
  exact hTcard ▸ hcard_le

private lemma prime_count_le_sieve (X B : ℕ) :
    let P := (Finset.Icc 1 B).filter Nat.Prime
    let M := ∏ p ∈ P, p
    ((Finset.Icc 1 X).filter Nat.Prime).card ≤ B + (X / M + 1) * Nat.totient M := by
  intro P M
  have hMpos : 0 < M := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hsub : (Finset.Icc 1 X).filter Nat.Prime ⊆
      Finset.Icc 1 B ∪ (Finset.Icc 1 X).filter (fun m => Nat.Coprime m M) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Icc] at hq
    by_cases hqB : q ≤ B
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hq.1.1, hqB⟩)
    · apply Finset.mem_union_right
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨hq.1, Nat.Coprime.prod_right fun p hp => ?_⟩
      have hpp : p.Prime := (Finset.mem_filter.mp hp).2
      have hpB : p ≤ B := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
      have hne : q ≠ p := by omega
      exact (Nat.coprime_primes hq.2 hpp).mpr hne
  calc ((Finset.Icc 1 X).filter Nat.Prime).card
      ≤ (Finset.Icc 1 B ∪ (Finset.Icc 1 X).filter (fun m => Nat.Coprime m M)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 B).card + ((Finset.Icc 1 X).filter (fun m => Nat.Coprime m M)).card :=
        Finset.card_union_le _ _
    _ ≤ B + (X / M + 1) * Nat.totient M := by
        have hIcc : (Finset.Icc 1 B).card = B := by rw [Nat.card_Icc]; omega
        rw [hIcc]
        exact Nat.add_le_add_left (coprime_card_le X M hMpos) B

private lemma prime_density_zero :
    Tendsto (fun N : ℕ => (((Finset.Icc 1 (N + 1)).filter Nat.Prime).card : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (6 / ε)
  let B := 2 ^ m
  let P := (Finset.Icc 1 B).filter Nat.Prime
  let M := ∏ p ∈ P, p
  have hMpos : 0 < M := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hMpos
  have hphi_div : (Nat.totient M : ℝ) / (M : ℝ) ≤ ε / 3 := by
    have hprod_pos : 0 < ∏ p ∈ P, (1 - 1 / (p : ℝ)) := by
      refine Finset.prod_pos fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := Nat.cast_le.mpr (Finset.mem_filter.mp hp).2.two_le
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hharm : 3 / ε ≤ ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ := by
      have h1 : 1 + (m : ℝ) / 2 ≤ ∑ k ∈ Finset.Icc (1 : ℕ) B, (1 : ℝ) / (k : ℝ) :=
        harmonic_lower m
      have h2 : ∑ k ∈ Finset.Icc (1 : ℕ) B, (1 : ℝ) / (k : ℝ) ≤
          ∏ p ∈ P, (1 - 1 / (p : ℝ))⁻¹ := harmonic_le_euler_prod B
      have h63 : 6 / ε = 2 * (3 / ε) := by ring
      linarith
    rw [Finset.prod_inv_distrib] at hharm
    have hinv : ∏ p ∈ P, (1 - 1 / (p : ℝ)) ≤ ε / 3 := by
      have h3e : (0 : ℝ) < 3 / ε := by positivity
      have := (le_inv_comm₀ hprod_pos h3e).mpr hharm
      simpa [inv_div] using this
    rwa [totient_prod_primes P (fun p hp => (Finset.mem_filter.mp hp).2)]
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((3 * ((B : ℝ) + 2 * (M : ℝ))) / ε + 1)
  refine ⟨max N0 1, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hNpos : (0 : ℝ) < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN))
  have hNge : (3 * ((B : ℝ) + 2 * (M : ℝ))) / ε + 1 < (N : ℝ) :=
    lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
  have hcard := prime_count_le_sieve (N + 1) B
  have hdiv_le : (((N + 1) / M : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) / (M : ℝ) :=
    Nat.cast_div_le
  have hphi_le_M : (Nat.totient M : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.totient_le M)
  have hbound : (((Finset.Icc 1 (N + 1)).filter Nat.Prime).card : ℝ) ≤
      (B : ℝ) + ((N : ℝ) + 1) * ((Nat.totient M : ℝ) / (M : ℝ)) + (M : ℝ) := by
    have h1 : (((Finset.Icc 1 (N + 1)).filter Nat.Prime).card : ℝ) ≤
        (B : ℝ) + ((((N + 1) / M : ℕ) : ℝ) + 1) * (Nat.totient M : ℝ) := by
      exact_mod_cast hcard
    have h2 : ((((N + 1) / M : ℕ) : ℝ) + 1) * (Nat.totient M : ℝ) ≤
        (((N + 1 : ℕ) : ℝ) / (M : ℝ) + 1) * (Nat.totient M : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have h3 : (((N + 1 : ℕ) : ℝ) / (M : ℝ) + 1) * (Nat.totient M : ℝ) =
        ((N : ℝ) + 1) * ((Nat.totient M : ℝ) / (M : ℝ)) + (Nat.totient M : ℝ) := by
      push_cast; ring
    linarith
  have hdiv_bd : (((Finset.Icc 1 (N + 1)).filter Nat.Prime).card : ℝ) / (N : ℝ) ≤
      ((B : ℝ) + 2 * (M : ℝ)) / (N : ℝ) + (Nat.totient M : ℝ) / (M : ℝ) := by
    rw [div_le_iff₀ hNpos]
    have h1 : (((B : ℝ) + 2 * (M : ℝ)) / (N : ℝ) + (Nat.totient M : ℝ) / (M : ℝ)) * (N : ℝ) =
        (B : ℝ) + 2 * (M : ℝ) + (N : ℝ) * ((Nat.totient M : ℝ) / (M : ℝ)) := by
      field_simp [ne_of_gt hNpos]
    rw [h1]
    have hle1 : (Nat.totient M : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMR).mpr hphi_le_M
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hMpos
    nlinarith
  have hsmall : ((B : ℝ) + 2 * (M : ℝ)) / (N : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hNpos]
    have hNgt : (3 * ((B : ℝ) + 2 * (M : ℝ))) / ε < (N : ℝ) := by linarith
    have := (mul_lt_mul_iff_left₀ hε).mpr hNgt
    rw [div_mul_cancel₀ _ (ne_of_gt hε)] at this
    linarith
  linarith

private lemma pow_four_le_two_pow : ∀ t : ℕ, 16 ≤ t → t ^ 4 ≤ 2 ^ t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht ih =>
    rw [pow_succ' 2 t]
    have h1 : 16 * t ^ 3 ≤ t ^ 4 := by
      calc 16 * t ^ 3 ≤ t * t ^ 3 := Nat.mul_le_mul_right _ ht
        _ = t ^ 4 := by ring
    have h2 : 16 * t ^ 2 ≤ t ^ 3 := by
      calc 16 * t ^ 2 ≤ t * t ^ 2 := Nat.mul_le_mul_right _ ht
        _ = t ^ 3 := by ring
    have h3 : 16 * t ≤ t ^ 2 := by
      calc 16 * t ≤ t * t := Nat.mul_le_mul_right _ ht
        _ = t ^ 2 := by ring
    have hstep : (t + 1) ^ 4 ≤ 2 * t ^ 4 := by
      have hexp : (t + 1) ^ 4 = t ^ 4 + 4 * t ^ 3 + 6 * t ^ 2 + 4 * t + 1 := by ring
      omega
    calc (t + 1) ^ 4 ≤ 2 * t ^ 4 := hstep
      _ ≤ 2 * 2 ^ t := Nat.mul_le_mul_left 2 ih

private noncomputable def ppowSet (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 X).filter (fun m => ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ m = p ^ e)

private lemma mem_ppowSet {X m : ℕ} :
    m ∈ ppowSet X ↔ (1 ≤ m ∧ m ≤ X) ∧ ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ m = p ^ e := by
  classical
  simp [ppowSet]

private lemma ppow_count_le (X : ℕ) :
    (ppowSet X).card ≤ (Nat.sqrt X + 1) * (Nat.sqrt (Nat.sqrt X) + 17) := by
  let T := (Finset.range (Nat.sqrt X + 1)) ×ˢ (Finset.range (Nat.sqrt (Nat.sqrt X) + 17))
  have hsub : ppowSet X ⊆ T.image (fun q => q.1 ^ q.2) := by
    intro m hm
    rw [mem_ppowSet] at hm
    rcases hm.2 with ⟨p, e, hp, he2, rfl⟩
    rw [Finset.mem_image]
    refine ⟨(p, e), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    have hp2 : p ^ 2 ≤ X := le_trans (Nat.pow_le_pow_right hp.pos he2) hm.1.2
    have hp_le : p ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by rwa [← sq])
    have he_pow : 2 ^ e ≤ X := le_trans (Nat.pow_le_pow_left hp.two_le e) hm.1.2
    have he_le : e < Nat.sqrt (Nat.sqrt X) + 17 := by
      by_cases h16 : e < 16
      · omega
      · push Not at h16
        have h4 : e ^ 4 ≤ X := le_trans (pow_four_le_two_pow e h16) he_pow
        have he2_le : e ^ 2 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by
          calc e ^ 2 * e ^ 2 = e ^ 4 := by ring
            _ ≤ X := h4)
        have he1_le : e ≤ Nat.sqrt (Nat.sqrt X) := Nat.le_sqrt.mpr (by rwa [← sq])
        omega
    exact ⟨Nat.lt_succ_of_le hp_le, he_le⟩
  calc (ppowSet X).card ≤ (T.image (fun q => q.1 ^ q.2)).card := Finset.card_le_card hsub
    _ ≤ T.card := Finset.card_image_le
    _ = (Nat.sqrt X + 1) * (Nat.sqrt (Nat.sqrt X) + 17) := by
        rw [Finset.card_product, Finset.card_range, Finset.card_range]

private lemma ppow_density_zero :
    Tendsto (fun N : ℕ => ((ppowSet (N + 1)).card : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (200 / ε)
  refine ⟨max ((K + 1) ^ 4) 10000, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  have hN10000 : 10000 ≤ N := le_trans (le_max_right _ _) hN
  have hNK : (K + 1) ^ 4 ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard : ((ppowSet (N + 1)).card : ℝ) ≤
      ((Nat.sqrt (N + 1) : ℝ) + 1) * ((Nat.sqrt (Nat.sqrt (N + 1)) : ℝ) + 17) := by
    exact_mod_cast ppow_count_le (N + 1)
  have hs_pos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : Real.sqrt ((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt (by positivity)
  generalize Real.sqrt ((N : ℝ) + 1) = s at hs_pos hs2
  have ht_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have ht2 : Real.sqrt s ^ 2 = s := Real.sq_sqrt (le_of_lt hs_pos)
  generalize Real.sqrt s = t at ht_pos ht2
  have ht4 : t ^ 4 = (N : ℝ) + 1 := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = s ^ 2 := by rw [ht2]
      _ = (N : ℝ) + 1 := hs2
  have ht10 : 10 ≤ t := by
    by_contra hlt
    push Not at hlt
    have h4 : t ^ 4 < (10 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt (le_of_lt ht_pos) (by norm_num)
    have h3 : (10000 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN10000
    linarith
  have htK : (K : ℝ) + 1 ≤ t := by
    by_contra hlt
    push Not at hlt
    have h4 : t ^ 4 < ((K : ℝ) + 1) ^ 4 := pow_lt_pow_left₀ hlt (le_of_lt ht_pos) (by norm_num)
    have h3 : (((K + 1) ^ 4 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hNK
    push_cast at h3
    linarith
  have hns1 : (Nat.sqrt (N + 1) : ℝ) ≤ s := by
    have hsq : (Nat.sqrt (N + 1) : ℝ) ^ 2 ≤ s ^ 2 := by
      rw [hs2]
      have h1 : ((Nat.sqrt (N + 1) * Nat.sqrt (N + 1) : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.sqrt_le (N + 1))
      push_cast at h1
      linarith [sq (Nat.sqrt (N + 1) : ℝ)]
    exact le_of_sq_le_sq hsq (le_of_lt hs_pos)
  have hns2 : (Nat.sqrt (Nat.sqrt (N + 1)) : ℝ) ≤ t := by
    have hsq : (Nat.sqrt (Nat.sqrt (N + 1)) : ℝ) ^ 2 ≤ t ^ 2 := by
      rw [ht2]
      have h1 : ((Nat.sqrt (Nat.sqrt (N + 1)) * Nat.sqrt (Nat.sqrt (N + 1)) : ℕ) : ℝ) ≤
          (Nat.sqrt (N + 1) : ℝ) := Nat.cast_le.mpr (Nat.sqrt_le _)
      push_cast at h1
      linarith [sq (Nat.sqrt (Nat.sqrt (N + 1)) : ℝ)]
    exact le_of_sq_le_sq hsq (le_of_lt ht_pos)
  have hprod_bd : ((Nat.sqrt (N + 1) : ℝ) + 1) * ((Nat.sqrt (Nat.sqrt (N + 1)) : ℝ) + 17) ≤
      100 * t ^ 3 := by
    have ht2_ge : (1 : ℝ) ≤ t ^ 2 := by
      have : (10 : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) ht10 2
      linarith
    have h1 : (Nat.sqrt (N + 1) : ℝ) + 1 ≤ 2 * t ^ 2 := by linarith
    have h2 : (Nat.sqrt (Nat.sqrt (N + 1)) : ℝ) + 17 ≤ 18 * t := by linarith
    have h2nn : 0 ≤ (Nat.sqrt (Nat.sqrt (N + 1)) : ℝ) + 17 := by positivity
    have h3 : ((Nat.sqrt (N + 1) : ℝ) + 1) * ((Nat.sqrt (Nat.sqrt (N + 1)) : ℝ) + 17) ≤
        (2 * t ^ 2) * (18 * t) := mul_le_mul h1 h2 h2nn (by positivity)
    have h4 : (2 * t ^ 2) * (18 * t) = 36 * t ^ 3 := by ring
    have ht3 : 0 ≤ t ^ 3 := by positivity
    linarith
  have hN_ge : t ^ 4 / 2 ≤ (N : ℝ) := by
    have : (10000 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN10000
    linarith
  have hfin : 100 * t ^ 3 / (N : ℝ) < ε := by
    rw [div_lt_iff₀ hNpos]
    have h200 : 200 < ε * (K : ℝ) := by
      have := (mul_lt_mul_iff_left₀ hε).mpr hK
      rw [div_mul_cancel₀ _ (ne_of_gt hε)] at this
      linarith
    have h200t : 200 < ε * t := by
      have hKt : ε * (K : ℝ) ≤ ε * t := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε)
      linarith
    have ht3 : 0 < t ^ 3 := by positivity
    have hmul : 200 * t ^ 3 < (ε * t) * t ^ 3 := mul_lt_mul_of_pos_right h200t ht3
    have hrew : (ε * t) * t ^ 3 = ε * t ^ 4 := by ring
    have hεN : ε * (t ^ 4 / 2) ≤ ε * (N : ℝ) := mul_le_mul_of_nonneg_left hN_ge (le_of_lt hε)
    linarith
  calc ((ppowSet (N + 1)).card : ℝ) / (N : ℝ)
      ≤ (((Nat.sqrt (N + 1) : ℝ) + 1) * ((Nat.sqrt (Nat.sqrt (N + 1)) : ℝ) + 17)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hcard (le_of_lt hNpos)
    _ ≤ (100 * t ^ 3) / (N : ℝ) := div_le_div_of_nonneg_right hprod_bd (le_of_lt hNpos)
    _ < ε := hfin

private lemma nonzero_card_le (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun n => residue n ≠ 0)).card ≤
      2 * ((Finset.Icc 1 (N + 1)).filter Nat.Prime).card + 2 * (ppowSet (N + 1)).card := by
  let A := (Finset.Icc 1 (N + 1)).filter Nat.Prime
  let B := ppowSet (N + 1)
  let S := (Finset.Icc 1 N).filter (fun n => residue n ≠ 0)
  have hsub : S.image (· + 1) ⊆ A ∪ A.image (2 * ·) ∪ B ∪ B.image (2 * ·) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases exists_ppow_of_residue_ne_zero hn.1.1 hn.2 with ⟨p, e, hp, he1, heq | heq⟩
    · by_cases he : e = 1
      · subst he; rw [pow_one] at heq
        apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_left
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, heq ▸ hp⟩
      · apply Finset.mem_union_left; apply Finset.mem_union_right
        rw [mem_ppowSet]
        exact ⟨⟨by omega, by omega⟩, p, e, hp, by omega, heq⟩
    · by_cases he : e = 1
      · subst he; rw [pow_one] at heq
        apply Finset.mem_union_left; apply Finset.mem_union_left; apply Finset.mem_union_right
        rw [Finset.mem_image]
        refine ⟨p, ?_, heq.symm⟩
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hp.pos, by omega⟩, hp⟩
      · apply Finset.mem_union_right
        rw [Finset.mem_image]
        refine ⟨p ^ e, ?_, heq.symm⟩
        rw [mem_ppowSet]
        exact ⟨⟨pow_pos hp.pos e, by omega⟩, p, e, hp, by omega, rfl⟩
  have hinj : Function.Injective (fun n : ℕ => n + 1) := fun _ _ h => Nat.succ.inj h
  calc S.card = (S.image (· + 1)).card := (Finset.card_image_of_injective S hinj).symm
    _ ≤ (A ∪ A.image (2 * ·) ∪ B ∪ B.image (2 * ·)).card := Finset.card_le_card hsub
    _ ≤ (A ∪ A.image (2 * ·) ∪ B).card + (B.image (2 * ·)).card := Finset.card_union_le _ _
    _ ≤ ((A ∪ A.image (2 * ·)).card + B.card) + (B.image (2 * ·)).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ ((A.card + (A.image (2 * ·)).card) + B.card) + (B.image (2 * ·)).card :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    _ ≤ ((A.card + A.card) + B.card) + B.card :=
        Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left Finset.card_image_le _) _)
          Finset.card_image_le
    _ = 2 * A.card + 2 * B.card := by ring

private lemma main_proof :
    Tendsto (fun N : ℕ =>
      (((Finset.Icc 1 N).filter (fun n => residue n ≠ 0)).card : ℝ) / (N : ℝ))
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun N : ℕ =>
      2 * ((((Finset.Icc 1 (N + 1)).filter Nat.Prime).card : ℝ) / (N : ℝ)) +
      2 * (((ppowSet (N + 1)).card : ℝ) / (N : ℝ)))
      atTop (𝓝 (2 * 0 + 2 * 0)) :=
    (prime_density_zero.const_mul 2).add (ppow_density_zero.const_mul 2)
  rw [mul_zero, add_zero] at hupper
  refine squeeze_zero (fun N => by positivity) (fun N => ?_) hupper
  by_cases hN : N = 0
  · subst hN; simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hle : (((Finset.Icc 1 N).filter (fun n => residue n ≠ 0)).card : ℝ) ≤
        2 * (((Finset.Icc 1 (N + 1)).filter Nat.Prime).card : ℝ) +
        2 * ((ppowSet (N + 1)).card : ℝ) := by
      exact_mod_cast nonzero_card_le N
    have := div_le_div_of_nonneg_right hle (le_of_lt hNpos)
    simpa [add_div, mul_div_assoc] using this

end OMA.S_oeis_a091529

theorem OMA.solution : type_of% @OMA.S_oeis_a091529.main :=
  OMA.S_oeis_a091529.main_proof
