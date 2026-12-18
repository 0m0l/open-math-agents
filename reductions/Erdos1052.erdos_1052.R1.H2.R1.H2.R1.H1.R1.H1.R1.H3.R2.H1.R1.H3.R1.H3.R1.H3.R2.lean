import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1
import Mathlib

/-! At half-order 12928 the binary seed forces 51713 to repeat. A simple 155137 forces its successor 77569 to repeat, because a second simple supplier to 5 contradicts the component from 19. The half-orders 2944 and 9088 each force an additional repeated prime from a coprime residual factor. H1, H3 and H4 each isolate one of these half-orders and H2 keeps the seven remaining rows. The simple-component and duplicate-supplier lemmas follow Draconna’s reduction 63120. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1_H3_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.Erdos1052H3R2H1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private theorem simple_factorization {n q : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n) (hnot : q ∉ S) :
    n.factorization q = 1 := by
  have hp := hq.factorization_pos_of_dvd hn hd
  have hlt : ¬ 2 ≤ n.factorization q :=
    fun h => hnot ((hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization hn).mpr h⟩)
  omega

private theorem no_repeated_small_supplier {n b q c : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hmin : ∀ p ∈ S, 128 ≤ p) (hb : b.Prime) (hb2 : b ≠ 2) (hbd : b ∣ n) (hbmin : b < 128)
    (hq : q.Prime) (hqd : q ∣ n) (hqb : q ≠ b)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcmin : c < 128)
    (hsrc : c ∣ b + 1) (hdup : c ∣ q ^ n.factorization q + 1) : False := by
  let f := fun x : ℕ => 1 + x ^ n.factorization x
  have hbout : b ∉ S := fun hh => (not_le_of_gt hbmin) (hmin _ hh)
  have he := simple_factorization hn.2.ne' hS hb hb2 hbd hbout
  have hbmem := Nat.mem_primeFactors.mpr ⟨hb, hbd, hn.2.ne'⟩
  have hqmem := Finset.mem_erase.mpr ⟨hqb, Nat.mem_primeFactors.mpr ⟨hq, hqd, hn.2.ne'⟩⟩
  have hfirst : c ∣ f b := by simpa [f, he, add_comm] using hsrc
  have hsecond : c ∣ ∏ x ∈ n.primeFactors.erase b, f x :=
    (by simpa only [f, add_comm] using hdup : c ∣ f q).trans (Finset.dvd_prod_of_mem f hqmem)
  have hsq : c ^ 2 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase n.primeFactors f hbmem]
    simpa [pow_two] using mul_dvd_mul hfirst hsecond
  have hcop : (c ^ 2).Coprime 2 :=
    (hc.coprime_iff_not_dvd.mpr
      (fun h => hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h))).pow_left 2
  have hcn : c ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hsq
  exact (not_le_of_gt hcmin) (hmin _ ((hS c).mpr ⟨hc, hc2, hcn⟩))

set_option maxRecDepth 65536 in
private theorem forced_pair {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z) (h5 : 5 ∣ n) (h19 : 19 ∣ n)
    (hres : padicValNat 2 n % (2 * 12928) = 12928) :
    51713 ∈ S ∧ (155137 ∈ S ∨ 77569 ∈ S) := by
  have ha : 0 < padicValNat 2 n := by omega
  have hrp : Nat.Prime 51713 := by norm_num
  have hrs := charge_repeats hn hS hmin h5 hrp (by decide) (by decide)
    (seed_member hn ha hres hrp (by decide) (by decide +kernel)) (by decide)
  have hu : ∃ u : ℕ, (u = 77569 ∨ u = 155137) ∧ u ∈ S := by
    by_cases h155 : 155137 ∈ S
    · exact ⟨155137, Or.inr rfl, h155⟩
    have p155 : Nat.Prime 155137 := by norm_num
    have p77 : Nat.Prime 77569 := by norm_num
    have d155 := seed_member hn ha hres p155 (by decide) (by decide +kernel)
    have e155 := simple_factorization hn.2.ne' hS p155 (by decide) d155 h155
    have d77 := component_dvd hn p155 d155 p77 (by decide) (by rw [e155]; decide)
    refine ⟨77569, Or.inl rfl, ?_⟩
    by_contra h77
    have e77 := simple_factorization hn.2.ne' hS p77 (by decide) d77 h77
    exact no_repeated_small_supplier hn hS hmin (by decide : Nat.Prime 19) (by decide) h19 (by decide)
      p77 d77 (by decide) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide) (by rw [e77]; decide)
  obtain ⟨u, hu, hus⟩ := hu
  refine ⟨hrs, ?_⟩
  rcases hu with rfl | rfl
  · exact Or.inr hus
  · exact Or.inl hus

private theorem charged_factor (m : ℕ) (hm : m % 3 = 2) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 3 = 2 := by
  induction m using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p, hp, dvd_refl p, hm⟩
  | mul a b ia ib =>
    have h : a % 3 = 2 ∨ b % 3 = 2 := by
      rw [Nat.mul_mod] at hm
      by_contra! hn
      have ha : a % 3 < 3 := Nat.mod_lt _ (by decide)
      have hb : b % 3 < 3 := Nat.mod_lt _ (by decide)
      interval_cases x : a % 3 <;> interval_cases y : b % 3 <;> simp_all
    rcases h with ha | hb
    · obtain ⟨p, hp, hd, hr⟩ := ia ha
      exact ⟨p, hp, hd.trans (dvd_mul_right a b), hr⟩
    · obtain ⟨p, hp, hd, hr⟩ := ib hb
      exact ⟨p, hp, hd.trans (dvd_mul_left b a), hr⟩


private theorem force_residual {n d C K : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hmin : ∀ z ∈ S, 128 ≤ z) (h5 : 5 ∣ n)
    (hres : padicValNat 2 n % (2*d) = d) (ha : 0 < padicValNat 2 n)
    (hc : C % 3 = 2) (hcop : C.Coprime (10*K)) (hdiv : C ∣ 2^d+1) :
    ∃ p ∈ S, p % 3 = 2 ∧ p ∣ 2^padicValNat 2 n+1 ∧ ¬p ∣ K := by
  obtain ⟨p,hp,hd,hm⟩ := charged_factor C hc
  have hnone : ¬p ∣ 10*K := by
    intro h
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd h)
  have h2 : p ≠ 2 := fun he => hnone (he ▸ (dvd_trans (by decide : 2 ∣ 10) (dvd_mul_right 10 K)))
  have hnot5 : p ≠ 5 := fun he => hnone (he ▸ (dvd_trans (by decide : 5 ∣ 10) (dvd_mul_right 10 K)))
  have hseed := hd.trans hdiv
  have hpn := seed_member hn ha hres hp h2 hseed
  exact ⟨p,charge_repeats hn hS hmin h5 hp h2 hnot5 hpn hm,hm,lift_odd_dvd hres hseed,
    fun h => hnone (h.trans (dvd_mul_left K 10))⟩
def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n / 2^a) →
    (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    (∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) →
    (∏ q ∈ S, (((q : ℚ)+1) / ((q : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 991 ∣ n → 1783 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
    896 ≤ a → 2501/2500 < ∏ q ∈ S, (1+5/(q : ℚ)) → S.card ≤ 20 →
    a % (2*12928) = 12928 → 59649589127497217 ∈ S → 5704689200685129054721 ∈ S →
    51713 ∈ S → (155137 ∈ S ∨ 77569 ∈ S) → False

def H2 : Prop :=
  ∀ r : ℕ, ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n/2^a) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    (∀ p ∈ S, 128 ≤ p ∧ S.card+3 ≤ p) →
    (∏ p ∈ S, (((p : ℚ)+1)/((p : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ T : Finset ℕ, S ⊆ T → (∀ p ∈ T, p.Prime ∧ 128 ≤ p ∧ T.card+3 ≤ p) →
      (∏ p ∈ T, (((p : ℚ)+1)/((p : ℚ)-2-(T.card : ℚ)))) ≤ 2101/2097 →
      (∃ p ∈ T, p ∣ 2^a+1 ∧ p%3=2) ∧ ∀ p ∈ T, p%3=2 → Even (n.factorization p)) →
    16 ∣ a → a%64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 896 ≤ a →
    2501/2500 < ∏ p ∈ S, (1+5/(p : ℚ)) → S.card ≤ 20 → r ∈ S →
    r ∣ 2^a+1 → a%256=128 →
    59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
    n.factorization 59649589127497217%128 ≠ 64 → n.factorization 59649589127497217%256 ≠ 128 →
    5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
    4 ≤ S.card → (∃ d : ℕ, (r,d) ∈ [(45569,11392), (76289,19072), (113153,28288), (183809,45952), (211457,7552), (219649,18304), (226817,56704)] ∧ a%(2*d)=d) → a ≤ A

def H3 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n / 2^a) →
    (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    (∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) →
    (∏ q ∈ S, (((q : ℚ)+1) / ((q : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 991 ∣ n → 1783 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
    896 ≤ a → 2501/2500 < ∏ q ∈ S, (1+5/(q : ℚ)) → S.card ≤ 20 →
    a % (2*2944) = 2944 → 59649589127497217 ∈ S → 5704689200685129054721 ∈ S →
    (∃ p ∈ S, p % 3 = 2 ∧ p ∣ 2^a+1 ∧ ¬p ∣ (70657 * 36167153850409708542337930782209 * 59649589127497217 * 5704689200685129054721:ℕ)) → False

def H4 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n / 2^a) →
    (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n) →
    (∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) →
    (∏ q ∈ S, (((q : ℚ)+1) / ((q : ℚ)-2-(S.card : ℚ)))) ≤ 2101/2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 991 ∣ n → 1783 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783) →
    896 ≤ a → 2501/2500 < ∏ q ∈ S, (1+5/(q : ℚ)) → S.card ≤ 20 →
    a % (2*9088) = 9088 → 59649589127497217 ∈ S → 5704689200685129054721 ∈ S →
    (∃ p ∈ S, p % 3 = 2 ∧ p ∣ 2^a+1 ∧ ¬p ∣ (36353 * 59649589127497217 * 5704689200685129054721:ℕ)) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1.H3 := by
  intro exclude other exclude2944 exclude9088 r
  obtain ⟨A,hA⟩ := other r
  refine ⟨A, ?_⟩
  intro n hn hns S hs hm hw h4 h3 h5 h7 h19 hT h16 h64 h31 hsmall h223 h991 h1783 ha
    hthick hcard hr hseed hmod hF eF e128 e256 hG eG h4S hcase
  obtain ⟨d, hd, hres⟩ := hcase
  by_cases he : d = 12928
  · subst d
    obtain ⟨h51713, hfork⟩ := forced_pair hn hs (fun q hq => (hm q hq).1) h5 h19 hres
    exact False.elim (exclude n S hn hns hs hm hw h3 h5 h7 h19 h31 h223 h991 h1783 hsmall ha
      hthick hcard hres hF hG h51713 hfork)
  by_cases hd2944 : d = 2944
  · subst d
    let K : ℕ := 70657 * 36167153850409708542337930782209 * 59649589127497217 * 5704689200685129054721
    let C : ℕ := (2^2944+1)/K
    have hK : 2^2944+1 = C*K := by decide +kernel
    have hnew := force_residual (C:=C) (K:=K) hn hs (fun z hz => (hm z hz).1) h5 hres
      ((by decide : 0 < 896).trans_le ha) (by decide +kernel) (by decide +kernel)
      (hK ▸ dvd_mul_right C K)
    exact False.elim (exclude2944 n S hn hns hs hm hw h3 h5 h7 h19 h31 h223 h991 h1783
      hsmall ha hthick hcard hres hF hG hnew)
  by_cases hd9088 : d = 9088
  · subst d
    let K : ℕ := 36353 * 59649589127497217 * 5704689200685129054721
    let C : ℕ := (2^9088+1)/K
    have hK : 2^9088+1 = C*K := by decide +kernel
    have hnew := force_residual (C:=C) (K:=K) hn hs (fun z hz => (hm z hz).1) h5 hres
      ((by decide : 0 < 896).trans_le ha) (by decide +kernel) (by decide +kernel)
      (hK ▸ dvd_mul_right C K)
    exact False.elim (exclude9088 n S hn hns hs hm hw h3 h5 h7 h19 h31 h223 h991 h1783
      hsmall ha hthick hcard hres hF hG hnew)
  have fewer : ∀ t ∈ ([(36353,9088), (45569,11392), (51713,12928), (70657,2944), (76289,19072), (113153,28288), (155137,12928), (183809,45952), (211457,7552), (219649,18304), (226817,56704)] : List (ℕ × ℕ)), t.2 ≠ 12928 → t.2 ≠ 2944 → t.2 ≠ 9088 → t ∈ [(45569,11392), (76289,19072), (113153,28288), (183809,45952), (211457,7552), (219649,18304), (226817,56704)] := by decide +kernel
  exact hA n hn hns S hs hm hw h4 h3 h5 h7 h19 hT h16 h64 h31 hsmall h223 h991 h1783 ha
      hthick hcard hr hseed hmod hF eF e128 e256 hG eG h4S ⟨d, fewer (r,d) hd he hd2944 hd9088, hres⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H3_R1_H3_R1_H3_R2
